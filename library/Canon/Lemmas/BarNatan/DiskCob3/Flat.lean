/-
The vertical surface over a locally flat plane curve.
-/
import Canon.Lemmas.TopManifold.FlatCurtain

/-!
# Flat charts of the surfaces over plane curves

## Main results

* `TopManifold.HasFlatChartAt.preimage_fst`: the vertical surface over a locally flat plane curve
  is locally flat.
-/

open Set

namespace TopManifold

/-- The vertical surface over a locally flat curve is locally flat. -/
theorem HasFlatChartAt.preimage_fst {M : Type*} [TopologicalSpace M] {S : Set M} {x : M}
    (h : HasFlatChartAt 2 1 S x) (t : ℝ) :
    HasFlatChartAt 3 2 (Prod.fst ⁻¹' S : Set (M × ℝ)) (x, t) :=
  Set.prod_univ (s := S) (β := ℝ) ▸ h.prod_univ t

end TopManifold
