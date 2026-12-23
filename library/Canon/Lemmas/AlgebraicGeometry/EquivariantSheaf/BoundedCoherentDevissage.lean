/-
Dévissage for functors on bounded coherent objects.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.BoundedCoherent
import Canon.Lemmas.Algebra.Homology.TruncationDevissage
import Mathlib.Algebra.Homology.DerivedCategory.ShortExact

/-!
# Dévissage for bounded coherent objects

By truncation a triangulated functor keeps bounded coherent cohomology as soon as it sends every
coherent sheaf in degree zero to an object with bounded coherent cohomology.

## Main results

* `AlgebraicGeometry.GradedRingDiagram.isBoundedCoherent_obj_of_single`
-/

open CategoryTheory Limits Pretriangulated ComplexShape

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram

variable {P Q : Type} [Preorder P] [Preorder Q] {X : GradedRingDiagram P}
  {Y : GradedRingDiagram Q}

/-- A triangulated functor that sends coherent sheaves to bounded coherent objects keeps bounded
coherent cohomology. -/
theorem isBoundedCoherent_obj_of_single [IsNoetherianFlat X]
    (F : DerivedCategory Y.Modules ⥤ DerivedCategory X.Modules) [F.CommShift ℤ] [F.IsTriangulated]
    (h : ∀ M : Y.Modules, IsCoherent M →
      isBoundedCoherent X (F.obj ((DerivedCategory.singleFunctor Y.Modules 0).obj M)))
    {A : DerivedCategory Y.Modules} (hA : isBoundedCoherent Y A) :
    isBoundedCoherent X (F.obj A) := by
  let K := DerivedCategory.Q.objPreimage A
  let e : DerivedCategory.Q.obj K ≅ A := DerivedCategory.Q.objObjPreimageIso A
  refine (isBoundedCoherent X).prop_of_iso (F.mapIso e) ?_
  have hK := (isBoundedCoherent Y).prop_of_iso e.symm hA
  obtain ⟨⟨a, b, hab⟩, hc⟩ := hK
  have hH (i : ℤ) : (DerivedCategory.homologyFunctor Y.Modules i).obj (DerivedCategory.Q.obj K) ≅
      K.homology i :=
    (DerivedCategory.homologyFunctorFactors Y.Modules i).app K
  have : K.IsGE a := (CochainComplex.isGE_iff _ _).2 fun i hi =>
    (HomologicalComplex.exactAt_iff_isZero_homology _ _).2
      ((hab i (Or.inl hi)).of_iso (hH i).symm)
  have : K.IsLE b := (CochainComplex.isLE_iff _ _).2 fun i hi =>
    (HomologicalComplex.exactAt_iff_isZero_homology _ _).2
      ((hab i (Or.inr hi)).of_iso (hH i).symm)
  refine CochainComplex.induction_truncation (a := a) (b := b)
    (fun L => isBoundedCoherent X (F.obj (DerivedCategory.Q.obj L))) ?_
    (fun {L L'} f hf => ?_) (fun S hS h₁ h₃ => ?_) K fun p H ⟨i⟩ => ?_
  · exact (isBoundedCoherent X).prop_of_isZero
      (F.map_isZero (DerivedCategory.Q.map_isZero (isZero_zero _)))
  · have : IsIso (DerivedCategory.Q.map f) :=
      (DerivedCategory.isIso_Q_map_iff_quasiIso _ f).2 hf
    exact ⟨(isBoundedCoherent X).prop_of_iso (F.mapIso (asIso (DerivedCategory.Q.map f))),
      (isBoundedCoherent X).prop_of_iso (F.mapIso (asIso (DerivedCategory.Q.map f))).symm⟩
  · exact isBoundedCoherent_obj₂
      (F.map_distinguished _ (DerivedCategory.triangleOfSES_distinguished hS)) h₁ h₃
  · refine (isBoundedCoherent X).prop_of_iso
      (((F.commShiftIso (-p)).app _).symm ≪≫ F.mapIso
        ((((DerivedCategory.singleFunctors Y.Modules).shiftIso (-p) p 0 (by omega)).app H) ≪≫
          (DerivedCategory.singleFunctorIsoCompQ Y.Modules p).app H)) ?_
    exact isBoundedCoherent_shift (h H ((hc p).of_iso (hH p ≪≫ i.symm))) (-p)

end AlgebraicGeometry.GradedRingDiagram
