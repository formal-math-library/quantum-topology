/-
Framed links of space that are apart.
-/
import Canon.Other.Proofs.Knot.Framed.FramingNumber
import Canon.Other.Proofs.Knot.Framed.Sphere
import Canon.Other.Proofs.Lemmas.Knot.SplitUnion.FramedLink

/-!
# Two framed links apart

## Main results

* `Canon.SpinModular.disjoint_image_of_isApart`
* `Canon.SpinModular.loopLinking`: the linking numbers between the two links.
-/

noncomputable section

open Set
open scoped Manifold

namespace Canon.SpinModular

open SpatialFramedLink

variable {K F : SpatialFramedLink}

/-- Framed links that are apart have disjoint images. -/
theorem disjoint_image_of_isApart (h : K.IsApart F) :
    Disjoint K.toFramedLink.image F.toFramedLink.image := by
  refine disjoint_left.2 fun x hK hF => ?_
  obtain ⟨i, s, rfl⟩ := FramedLink.mem_image.1 hK
  obtain ⟨j, t, e⟩ := FramedLink.mem_image.1 hF
  exact h i j s t e.symm

/-- The linking numbers of the loops with the components, read in the union. -/
def loopLinking (h : K.IsApart F) (i : Fin K.numComponents) (l : Fin F.numComponents) : ℤ :=
  (K.join F h).linkingMatrix (Fin.castAdd F.numComponents i) (Fin.natAdd K.numComponents l)

end Canon.SpinModular

end
