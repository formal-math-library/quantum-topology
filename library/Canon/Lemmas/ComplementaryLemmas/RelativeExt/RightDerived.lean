import Canon.Lemmas.ComplementaryLemmas.RelativeExt.CohomologicalFunctor
import Canon.Lemmas.ClassicalLanglands.RightDerivedDegreeZero
import Canon.Lemmas.GeometricCanonicalBasis.RightDerivedPlus
import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedInjective
import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle

/-!
# Right derived functors as a cohomological functor

Let `F` be a left exact functor between abelian categories, the first with enough injective objects.
Its right derived functors form a cohomological functor, which is `F` in degree zero and vanishes on
injective objects in positive degrees.

## Main definitions

* `ComplementaryLemmas.CohomologicalFunctor.rightDerived`
-/

open CategoryTheory Limits DerivedCategory Pretriangulated ComparisonTheorems.GeometricCanonicalBasis

noncomputable section

namespace ComplementaryLemmas.CohomologicalFunctor

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]

section Triangle

variable [HasDerivedCategory C] {S S' : ShortComplex C} (hS : S.ShortExact) (hS' : S'.ShortExact)

/-- The connecting morphism of a short exact sequence in the bounded below derived category. -/
def singleδ : (Plus.singleFunctor C 0).obj S.X₃ ⟶ ((Plus.singleFunctor C 0).obj S.X₁)⟦(1 : ℤ)⟧ :=
  Plus.ι.preimage ((Plus.singleFunctorιIso C 0).hom.app _ ≫ hS.singleδ ≫
    ((Plus.singleFunctorιIso C 0).inv.app _)⟦1⟧' ≫ (Plus.ι.commShiftIso (1 : ℤ)).inv.app _)

/-- The connecting morphism is the one in the derived category. -/
@[reassoc]
theorem ι_map_singleδ : Plus.ι.map (singleδ hS) ≫ (Plus.ι.commShiftIso (1 : ℤ)).hom.app _ ≫
    ((Plus.singleFunctorιIso C 0).hom.app _)⟦1⟧' =
      (Plus.singleFunctorιIso C 0).hom.app _ ≫ hS.singleδ := by
  rw [singleδ, Functor.map_preimage]
  simp [← Functor.map_comp]

/-- The connecting morphism is natural. -/
theorem singleδ_naturality (u : S ⟶ S') : singleδ hS ≫ ((Plus.singleFunctor C 0).map u.τ₁)⟦1⟧' =
    (Plus.singleFunctor C 0).map u.τ₃ ≫ singleδ hS' := by
  apply Plus.ι.map_injective
  rw [← cancel_mono ((Plus.ι.commShiftIso (1 : ℤ)).hom.app _ ≫
    (shiftFunctor _ (1 : ℤ)).map ((Plus.singleFunctorιIso C 0).hom.app S'.X₁)), Functor.map_comp,
    Functor.map_comp, Category.assoc, Category.assoc, ι_map_singleδ hS',
    Plus.ι.commShiftIso_hom_naturality_assoc, ← Functor.map_comp]
  refine (congrArg (fun f ↦ Plus.ι.map (singleδ hS) ≫ (Plus.ι.commShiftIso (1 : ℤ)).hom.app _ ≫
    (shiftFunctor _ (1 : ℤ)).map f) ((Plus.singleFunctorιIso C 0).hom.naturality u.τ₁)).trans ?_
  refine Eq.trans ?_ ((congrArg _ (ShortComplex.ShortExact.singleTriangle.map hS hS' u).comm₃).trans
    ((Plus.singleFunctorιIso C 0).hom.naturality_assoc u.τ₃ hS'.singleδ).symm)
  simp only [Functor.map_comp]
  exact ι_map_singleδ_assoc hS _

/-- The triangle of a short exact sequence in the bounded below derived category. -/
def singleTriangle : Triangle (Plus C) :=
  .mk ((Plus.singleFunctor C 0).map S.f) ((Plus.singleFunctor C 0).map S.g) (singleδ hS)

/-- The triangle of a short exact sequence is distinguished. -/
theorem singleTriangle_distinguished : singleTriangle hS ∈ distTriang (Plus C) := by
  rw [← Plus.ι.map_distinguished_iff]
  refine isomorphic_distinguished _ hS.singleTriangle_distinguished _
    (Triangle.isoMk _ _ ((Plus.singleFunctorιIso C 0).app _) ((Plus.singleFunctorιIso C 0).app _)
      ((Plus.singleFunctorιIso C 0).app _) ?_ ?_ ?_)
  · exact (Plus.singleFunctorιIso C 0).hom.naturality S.f
  · exact (Plus.singleFunctorιIso C 0).hom.naturality S.g
  · exact (Category.assoc _ _ _).trans (ι_map_singleδ hS)

/-- The triangle of a short exact sequence is natural. -/
def singleTriangleMap (u : S ⟶ S') : singleTriangle hS ⟶ singleTriangle hS' where
  hom₁ := (Plus.singleFunctor C 0).map u.τ₁
  hom₂ := (Plus.singleFunctor C 0).map u.τ₂
  hom₃ := (Plus.singleFunctor C 0).map u.τ₃
  comm₁ := ((Plus.singleFunctor C 0).map_comp _ _).symm.trans
    ((congrArg _ u.comm₁₂.symm).trans ((Plus.singleFunctor C 0).map_comp _ _))
  comm₂ := ((Plus.singleFunctor C 0).map_comp _ _).symm.trans
    ((congrArg _ u.comm₂₃.symm).trans ((Plus.singleFunctor C 0).map_comp _ _))
  comm₃ := singleδ_naturality hS hS' u

end Triangle

variable [EnoughInjectives C] (F : C ⥤ D) [F.Additive]

section Derived

variable [HasDerivedCategory C] [HasDerivedCategory D]

/-- The right derived functor of `F` in degree `n`. -/
abbrev derivedFunctor (n : ℤ) : C ⥤ D :=
  Plus.singleFunctor C 0 ⋙ F.rightDerivedFunctorPlus ⋙ Plus.homologyFunctor D n

instance (n : ℤ) : (derivedFunctor F n).PreservesZeroMorphisms :=
  letI := commShiftRightDerivedFunctorPlus F
  have : (Plus.homologyFunctor D n).PreservesZeroMorphisms := inferInstance
  have : F.rightDerivedFunctorPlus.PreservesZeroMorphisms := inferInstance
  inferInstance

/-- In degree zero the right derived functor of a left exact functor is the functor. -/
def derivedFunctorZeroIso [PreservesFiniteLimits F] : derivedFunctor F 0 ≅ F :=
  have (X : C) : IsIso ((Functor.whiskerRight F.toRightDerivedPlusSingle
      (Plus.homologyFunctor D 0)).app X) :=
    F.isIso_homology_map_toRightDerivedPlusSingle X
  have : IsIso (Functor.whiskerRight F.toRightDerivedPlusSingle (Plus.homologyFunctor D 0)) :=
    NatIso.isIso_of_isIso_app _
  (asIso (Functor.whiskerRight F.toRightDerivedPlusSingle (Plus.homologyFunctor D 0))).symm ≪≫
    F.isoWhiskerLeft (singleFunctorCompHomologyFunctorIso D 0) ≪≫ F.rightUnitor

variable {S : ShortComplex C} (hS : S.ShortExact)

/-- The triangle in the derived category that a right derived functor makes from a short exact
sequence. -/
def derivedTriangle : Triangle (DerivedCategory D) :=
  letI := commShiftRightDerivedFunctorPlus F
  Plus.ι.mapTriangle.obj (F.rightDerivedFunctorPlus.mapTriangle.obj (singleTriangle hS))

/-- The triangle of a right derived functor is distinguished. -/
theorem derivedTriangle_distinguished : derivedTriangle F hS ∈ distTriang (DerivedCategory D) :=
  letI := commShiftRightDerivedFunctorPlus F
  Plus.ι.map_distinguished _
    (F.rightDerivedFunctorPlus.map_distinguished _ (singleTriangle_distinguished hS))

end Derived

variable [PreservesFiniteLimits F]

/-- The right derived functors of a left exact functor. -/
def rightDerived : CohomologicalFunctor C D :=
  letI := HasDerivedCategory.standard C
  letI := HasDerivedCategory.standard D
  have h {S : ShortComplex C} (hS : S.ShortExact) := derivedTriangle_distinguished F hS
  { functor n := derivedFunctor F n
    δ hS n := HomologySequence.δ (derivedTriangle F hS) n (n + 1 : ℕ) rfl
    δ_naturality hS hS' u n :=
      letI := commShiftRightDerivedFunctorPlus F
      ((homologyFunctor D 0).homologySequenceδ_naturality _ _
        (Plus.ι.mapTriangle.map (F.rightDerivedFunctorPlus.mapTriangle.map
          (singleTriangleMap hS hS' u))) n (n + 1 : ℕ) rfl).symm
    map_δ hS n := HomologySequence.comp_δ _ (h hS) n (n + 1 : ℕ) rfl
    δ_map hS n := HomologySequence.δ_comp _ (h hS) n (n + 1 : ℕ) rfl
    mono_map hS :=
      have : (derivedFunctor F 0).PreservesMonomorphisms := .of_iso (derivedFunctorZeroIso F).symm
      have := hS.mono_f
      (derivedFunctor F 0).map_mono _
    exact₂ hS n := HomologySequence.exact₂ _ (h hS) n
    exact₃ hS n := HomologySequence.exact₃ _ (h hS) n (n + 1 : ℕ) rfl
    exact₁ hS n := HomologySequence.exact₁ _ (h hS) n (n + 1 : ℕ) rfl }

/-- In degree zero the right derived functors of a left exact functor give the functor. -/
def rightDerivedZeroIso : (rightDerived F).functor 0 ≅ F :=
  letI := HasDerivedCategory.standard C
  letI := HasDerivedCategory.standard D
  derivedFunctorZeroIso F

/-- Right derived functors vanish on injective objects in positive degrees. -/
theorem isEffaceable_rightDerived : (rightDerived F).IsEffaceable := fun n X _ ↦
  letI := HasDerivedCategory.standard C
  letI := HasDerivedCategory.standard D
  F.isZero_homology_of_injective X (j := (n + 1 : ℕ)) (by omega)

end ComplementaryLemmas.CohomologicalFunctor
