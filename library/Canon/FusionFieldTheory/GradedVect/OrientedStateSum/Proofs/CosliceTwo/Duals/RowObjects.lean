import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.Duals.Objects
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.FirstRow
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.DualizablePart
import Canon.CobordismGeneral.Slices.Proofs.TruncationDuals
import Canon.CobordismGeneral.Slices.Proofs.Reindex

/-!
# Objects of the two-level lax coslice are dualizable

The objects of the two-level lax coslice of a target with duals are, up to paths, those of the
undercategory of its truncation, which are dualizable.

## Main results

* `FusionFieldTheory.CosliceTwo.isDualizable_levels`: the objects are dualizable.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart (isSymmetricMonoidal_truncation)
open HigherCat.NUpleSimplicialSpace (truncation objMap)
open FusionFieldTheory.Codiagonal (rowPlace)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

/-- The indices of the first row are those of the truncation. -/
theorem rowPlace_eq_appendZero : rowPlace = appendZeroFunctor 1 1 :=
  Functor.pi_ext _ _ (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)

/-- The first rows of a functor to bisimplicial spaces are its truncation. -/
theorem comp_rowPlace_eq_truncation (G : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) :
    G ⋙ (Functor.whiskeringLeft _ _ _).obj rowPlace.op = G ⋙ truncation 1 1 := by
  rw [rowPlace_eq_appendZero]
  rfl

/-- A map which is surjective on components of objects carries duals for objects forward. -/
theorem isDualizable_of_isWeakEquivalence {A B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1}
    (hA : IsSymmetricMonoidal A) (hB : IsSymmetricMonoidal B) (F : A ⟶ B)
    (hF : IsWeakEquivalence ((F.app ((1 : ℕ) : SegalGamma)).app (op (zeroIndex 1))))
    (h : ∀ d, CobordismLow.IsDualizable hA d) (x : (B.obj (1 : ℕ)).Obj) :
    CobordismLow.IsDualizable hB x := by
  obtain ⟨d', hd'⟩ := hF.bijective_mapπ₀.2 (SSet.π₀.mk x)
  obtain ⟨d, rfl⟩ := SSet.π₀.mk_surjective d'
  exact (CobordismLow.nonempty_hasRightDual_hoSymmMonoidal_iff hB
    ((SSet.mapπ₀_mk _ _).symm.trans hd')).1
      (CobordismLow.DualLink.isDualizable_objMap hA hB F (h d))

variable {Z : Canon.GammaSpace.{0} 3}

/-- **The objects of the two-level lax coslice of a target with duals are dualizable.** -/
theorem isDualizable_levels (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
    (hd : HasDuals (ofGammaSpace Z)) (hL : IsSymmetricMonoidal (familyObj (levels Z)))
    (x : ((familyObj (levels Z) ⋙ truncation 1 1).obj (1 : ℕ)).Obj) :
    CobordismLow.IsDualizable (isSymmetricMonoidal_truncation hL) x := by
  have hC : IsSymmetricMonoidalComplete (firstTwo.obj Z) :=
    CobordismGeneral.Slices.isSymmetricMonoidalComplete_truncation
      (isSymmetricMonoidalComplete_ofGammaSpace hZ)
  have hd₂ : HasDuals (firstTwo.obj Z) := CobordismGeneral.Slices.hasDuals_truncation one_le_two hd
  let F : Codiagonal.obj (Codiagonal.decalage (firstTwo.obj Z)) ⟶
      familyObj (levels Z) ⋙ truncation 1 1 :=
    firstRow Z ≫ eqToHom (comp_rowPlace_eq_truncation (familyObj (levels Z)))
  exact isDualizable_of_isWeakEquivalence (Codiagonal.isSymmetricMonoidalComplete_under hC).1
    (isSymmetricMonoidal_truncation hL) F
    ((isWeakEquivalence_firstRow Z 1 _).comp (isWeakEquivalence_of_isIso _))
    (isDualizable_under hC hd₂) x

end FusionFieldTheory.CosliceTwo
