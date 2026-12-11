import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (S : Type) (M : CoxeterMatrix S) (W : Type) [Group W]
    (cs : CoxeterSystem M W),
    let realizes : List S → W → List Bool → Prop := fun Q u mask =>
      mask.length = Q.length ∧
        cs.wordProd ((Q.zip mask).filterMap (fun p => if p.2 then some p.1 else none)) = u
    let bruhatLE : W → W → Prop := fun u w =>
      ∃ Q : List S, cs.IsReduced Q ∧ cs.wordProd Q = w ∧
        ∃ mask : List Bool, realizes Q u mask
    ∀ v w : W,
      bruhatLE v w →
      (∃ Q : List S, cs.IsReduced Q ∧ cs.wordProd Q = w ∧
        ∃! mask : List Bool, realizes Q v mask) →
      ∃ n : ℕ,
        ∃ f : {u : W // bruhatLE v u ∧ bruhatLE u w} ≃ Finset (Fin n),
          ∀ x y, bruhatLE x.val y.val ↔ f x ⊆ f y
