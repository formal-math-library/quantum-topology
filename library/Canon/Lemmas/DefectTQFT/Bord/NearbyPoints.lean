/-
The simplices of the points near a point of a labelled complex.
-/
import Canon.Lemmas.DefectTQFT.Bord.IsoComp

/-!
# Points near a point of a complex

The simplex of a point is a face of those of the points near it.
-/

open Topology

universe u

namespace DefectTQFT.StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {P : StratifiedComplex L c}

/-- Near a point every support contains that of the point. -/
theorem eventually_support_subset (x : P.Space) :
    ∀ᶠ y in 𝓝 x, P.support x.1 ⊆ P.support y.1 := by
  have h : ∀ v ∈ P.support x.1, ∀ᶠ y : P.Space in 𝓝 x, y.1 v ≠ 0 := fun v hv =>
    ((continuous_apply v).comp continuous_subtype_val).continuousAt.eventually_ne
      ((ne_zero_iff_mem_support x v).2 hv)
  filter_upwards [(Finset.eventually_all _).2 h] with y hy v hv
  exact (ne_zero_iff_mem_support y v).1 (hy v hv)

end DefectTQFT.StratifiedComplex
