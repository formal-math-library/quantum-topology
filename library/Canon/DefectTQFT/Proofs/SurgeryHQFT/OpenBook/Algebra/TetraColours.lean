/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Algebra.CrossingDegrees
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Algebra.CrossingMaps
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.FillingData

/-!
# The colours of a tetrahedron as those of a page

The colours of the faces and the coupon of a tetrahedron with labelled edges are those of the
tetrahedra of a page with the same degrees.

## Main definitions

* `DefectTQFT.BookPage.Tetra.ofDeg`: the tetrahedron with the degrees of a labelling.

## Main results

* `DefectTQFT.BookPage.Tetra.ofDeg_eq`: it is given by the six degrees.
* `DefectTQFT.BookPage.faceColour_obj`, `tetraCoupon_hom`: the colours and the coupons.
-/

open CategoryTheory MonoidalCategory TensorCat
open DefectTQFT.SurgeryHQFT (faceColour tetraCoupon)

noncomputable section

universe w w' v u

namespace DefectTQFT.BookPage

variable {G : Type w'} [Group G]

/-- The tetrahedron with the degrees `g`. -/
def Tetra.ofDeg (g : Fin 4 → Fin 4 → G) : Tetra G :=
  ⟨g 0 1, g 0 2, g 0 3, g 1 2, g 1 3, g 2 3⟩

/-- A tetrahedron is given by the degrees from each corner to the later ones. -/
theorem Tetra.ofDeg_eq {g : Fin 4 → Fin 4 → G} {T : Tetra G}
    (h : ∀ p l, p < l → g p l = T.deg p l) : Tetra.ofDeg g = T := by
  simp only [Tetra.ofDeg, h 0 1 (by decide), h 0 2 (by decide), h 0 3 (by decide),
    h 1 2 (by decide), h 1 3 (by decide), h 2 3 (by decide)]
  rfl

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [RightRigidCategory C] [PivotalCategoryB C]
  (S : BraidedGCrossed k G C) (c : ∀ g, (S.grading.component g).FullSubcategory)
  (g : Fin 4 → Fin 4 → G) (hg : ∀ a b e, a < b → b < e → g a e = g a b * g b e)

omit [PivotalCategoryB C] in
/-- **The colours of the faces.** -/
theorem faceColour_obj (j : Fin 4) :
    (faceColour c g hg j).obj =
      ![T123 S c (Tetra.ofDeg g), T023 S c (Tetra.ofDeg g), T013 S c (Tetra.ofDeg g),
        T012 S c (Tetra.ofDeg g)] j := by
  fin_cases j <;> rfl

/-- **The coupons.** -/
theorem tetraCoupon_hom :
    (tetraCoupon c (NeutralBraiding.ofCrossed S) (fun h => h) g hg true).hom =
        positive S c (Tetra.ofDeg g) (hg 0 1 2 (by decide) (by decide)) ∧
      (tetraCoupon c (NeutralBraiding.ofCrossed S) (fun h => h) g hg false).hom =
        negative S c (Tetra.ofDeg g) (hg 0 1 2 (by decide) (by decide)) :=
  ⟨rfl, rfl⟩

end DefectTQFT.BookPage

end
