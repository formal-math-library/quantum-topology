import Canon.DerivedGeometry.MappingStack
import Canon.DerivedGeometry.SimplicialQCoh
import Canon.InfinityCat.Dualisable
import Canon.InfinityCat.UnitAdjointValue

/-!
# Smooth and proper stacks

A `k`-linear infinity-category of small size is smooth if its diagonal bimodule is perfect, and
proper if its complexes of maps are perfect over `k`.  For the perfect complexes on a perfect stack
`X` the diagonal bimodule is the direct image of the structure sheaf along the diagonal of `X`, and
the complexes of maps are the direct images of perfect complexes to `Spec k`.

## Main definitions

* `FurtherTheorems.PerfectStacks.IsSmoothProper X`: `X` is smooth and proper over `k`.
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack

namespace FurtherTheorems.PerfectStacks

variable {k : Type u} [CommRing k]

/-- A stack `X` over `k` is *smooth and proper* if the `k`-linear infinity-category of its perfect
complexes is.

* Smooth: the direct image of the structure sheaf along the diagonal `X ⟶ X ×_k X` is perfect.
* Proper: the direct image of every perfect complex on `X` along the map to `Spec k` is perfect.

See more: bgt-universal-k-theory p.22 ; ben-zvi-francis-nadler-integral-transforms p.32
Convention: for a perfect stack these direct images are the diagonal bimodule and the complexes of maps of its k-linear infinity-category of perfect complexes (Remark 4.9); any prestack is asked the same; wider than smoothness and properness of the map to Spec k; perfect complexes are the dualisable objects. -/
def IsSmoothProper (X : Prestack k) : Prop :=
  (∃ P, IsUnitAdjointValue (qcPullback (diagonalOverGround X)) (qcPullback_proj _) P ∧
      IsDualisable (qcProj (fibreProduct (toPoint X) (toPoint X))) P) ∧
    ∀ M, IsDualisable (qcProj X) M → ∃ N, IsDualisable (qcProj (point k)) N ∧
      IsRightAdjointValueAt
        (fibreMap (qcPullback (toPoint X)) (qcPullback_proj _) (NFin.pt 1)) M N

end FurtherTheorems.PerfectStacks
