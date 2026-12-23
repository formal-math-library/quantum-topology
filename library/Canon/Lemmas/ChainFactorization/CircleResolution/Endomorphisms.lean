/-
Morphisms from the complex of cyclic words to itself.
-/
import Canon.ChainFactorization.OpenClosedMonoidal
import Canon.Lemmas.CategoryTheory.Twisted.Replacement
import Canon.Lemmas.CategoryTheory.Twisted.Units
import Canon.Lemmas.ChainFactorization.CircleResolution.Outgoing

/-!
# Morphisms from the complex of cyclic words to itself

Morphisms from the complex of cyclic words do not distinguish it from the circle, also beside other
objects.

* `ChainFactorization.CircleResolution.isHomologyIso_rightComp_closedResolution`
-/

universe u

noncomputable section

namespace CategoryTheory.RightUnit

open ChainDGCategory DGSymmetricMonoidalCategory ChainFactorization

variable {R : Type*} [CommRing R] {C : Type*} [Category C] [Preadditive C] [Linear R C]
  [ChainDGCategory R C] [DGSymmetricMonoidalCategory R C] {u X Y Z : C} (ρ : RightUnit u)
  [∀ x, IsIso (ρ.app x)]

include ρ in
/-- A closed morphism induces a quasi-isomorphism if it does beside a unit. -/
theorem isHomologyIso_rightComp {A : X ⟶ Y} (hA : closedDegZero C A)
    (h : IsHomologyIso (d Z (tensorObj X u)) (d Z (tensorObj Y u))
      (Linear.rightComp R Z (tensorHom A (𝟙 u)))) :
    IsHomologyIso (d Z X) (d Z Y) (Linear.rightComp R Z A) := by
  let i : ClosedArrow R C := ⟨X, Y, A, hA⟩
  let j : ClosedArrow R C := ⟨tensorObj X u, tensorObj Y u, tensorHom A (𝟙 u),
    closedDegZero_tensorHom hA ((closedDegZero C).id_mem u)⟩
  have he (x : C) := homotopyEquivalences_of_isIso (inv (ρ.app x))
    (closedDegZero_inv _ (ρ.app_mem x))
  exact ClosedArrow.isHomologyIso_rightComp_of_square (i := i) (j := j)
    (f := ClosedArrow.mk' (inv (ρ.app X)) (inv (ρ.app Y)) (by
      rw [IsIso.inv_comp_eq, ← Category.assoc, ← ρ.naturality, Category.assoc, IsIso.hom_inv_id,
        Category.comp_id])) (he X) (he Y)
    (homotopyEquivalences_of_isIso (𝟙 Z) ((closedDegZero C).id_mem Z)) h

end CategoryTheory.RightUnit

namespace ChainFactorization.CircleResolution

open CategoryTheory ChainDGCategory DGSymmetricMonoidalCategory TheoryCalabiYau AnnulusFreeness
  ClosedSector CellList

variable {K : Type u} [Field K] [CharZero K] {d : ℤ} {L : Type u}

/-- Composition with the annuli beside `X` is a quasi-isomorphism on the morphisms from the complex
of cyclic words. -/
theorem isHomologyIso_rightComp_annuli_beside (X : OpenClosed K d L) :
    IsHomologyIso
      (ChainDGCategory.d (closedResolution K d L) (tensorObj (closedResolution K d L)
        ((TwistedComplexes.inclusion K (OpenClosed K d L)).obj X)))
      (ChainDGCategory.d (closedResolution K d L)
        (tensorObj ((TwistedComplexes.inclusion K (OpenClosed K d L)).obj (oneCircle K d L))
          ((TwistedComplexes.inclusion K (OpenClosed K d L)).obj X)))
      (Linear.rightComp K (closedResolution K d L) (tensorHom (annuli K d L)
        (𝟙 ((TwistedComplexes.inclusion K (OpenClosed K d L)).obj X)))) :=
  Twisted.isHomologyIso_rightComp hasRank_closedResolution
    (closedDegZero_tensorHom closed_annuli ((closedDegZero _).id_mem _))
      fun W => isHomologyIso_rightComp_annuli ⟨X, 0⟩ (wordObject W) (W.size - 1)

variable (K d L) in
/-- Morphisms from the complex of cyclic words do not distinguish it from the circle. -/
theorem isHomologyIso_rightComp_closedResolution :
    IsHomologyIso (ChainDGCategory.d (closedResolution K d L) (closedResolution K d L))
      (ChainDGCategory.d (closedResolution K d L)
        ((TwistedComplexes.inclusion K (OpenClosed K d L)).obj (oneCircle K d L)))
      (Linear.rightComp K (closedResolution K d L) (annuli K d L)) :=
  (StrictUnitalDGSymmetricMonoidalCategory.rightUnit K
    (OpenClosed K d L)).twistedComplexes.isHomologyIso_rightComp closed_annuli
      (isHomologyIso_rightComp_annuli_beside _)

end ChainFactorization.CircleResolution
