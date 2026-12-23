import Canon.Export.Higher.InnerSaturation
import Mathlib.Order.Interval.Finset.Fin

/-!
# Two consecutive faces of a simplex
-/

universe u

open CategoryTheory Simplicial

namespace Export

/-- In `Δ[m + l]`, let the initial face be spanned by the vertices up to `m` and the final face
by the vertices from `m` on.  They meet exactly in the vertex `m`, and the inclusion of their
union is inner anodyne: it is an inner anodyne extension, and it lies in the smallest saturated
class that contains the inner horn inclusions.

Catalogue: qt-thm-w-export-inneranodyne-spine -/
theorem innerAnodyne_initialFace_sup_finalFace (m l : ℕ) :
    let v : Fin (m + l + 1) := ⟨m, by omega⟩
    (SSet.stdSimplex.face.{u} (Finset.Iic v) ⊓ SSet.stdSimplex.face (Finset.Ici v) =
        SSet.stdSimplex.face {v}) ∧
      SSet.innerAnodyneExtensions
        (SSet.stdSimplex.face.{u} (Finset.Iic v) ⊔ SSet.stdSimplex.face (Finset.Ici v)).ι ∧
      innerHornSaturation
        (SSet.stdSimplex.face.{u} (Finset.Iic v) ⊔ SSet.stdSimplex.face (Finset.Ici v)).ι :=
  sorry

end Export
