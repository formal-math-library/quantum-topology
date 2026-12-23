/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Algebra.Homology.DerivedCategory.ContravariantLocus
import Canon.Lemmas.ClassicalLanglands.DModule.ChartGeneration
import Canon.Lemmas.ClassicalLanglands.SixOperations.Biduality.ChartGenerator
import Canon.Lemmas.ClassicalLanglands.SixOperations.Biduality.Split
import Canon.Lemmas.ClassicalLanglands.SixOperations.Biduality.SupportedQuasiIso
import Canon.Lemmas.ClassicalLanglands.SixOperations.DualityTriangulated
import Canon.Lemmas.ClassicalLanglands.SixOperations.HomologyIn

/-!
# Biduality for coherent D-modules

The objects on which the biduality transformation is invertible over an open `U` form a
triangulated class closed under retracts, which contains the objects vanishing on `U`. Over a
chart it contains the free module on `U`, hence all coherent modules; so biduality is invertible
on bounded complexes with coherent cohomology.

## Main results

* `ClassicalLanglands.isIso_biduality_app`: biduality for bounded coherent complexes.
* `ClassicalLanglands.isIso_biduality_app_single`: biduality for a coherent module.
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  LanglandsStatement Pretriangulated SheafOfModules

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

/-- The sections supported in `U` on the derived category of D-modules. -/
abbrev supportedDerived (U : X.left.Opens) :
    DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X)) ⥤
      DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X)) :=
  (sectionsSupportedInFunctor U).mapDerivedCategory

/-- The objects on which the biduality transformation is invertible over `U`. -/
def bidualityInvertibleOn (U : X.left.Opens) :
    ObjectProperty (DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))) :=
  fun A => IsIso ((Functor.whiskerRight (biduality X) (supportedDerived X U)).app A)

instance (U : X.left.Opens) : (bidualityInvertibleOn X U).IsClosedUnderIsomorphisms where
  of_iso e h := (NatTrans.isIso_app_iff_of_iso _ e).1 h

instance (U : X.left.Opens) : (bidualityInvertibleOn X U).IsStableUnderRetracts where
  of_retract r h := NatTrans.isIso_app_of_retract _ r h

/-- On a complex the biduality is invertible over `U` when the evaluation is a quasi-isomorphism
there. -/
theorem bidualityInvertibleOn_Q_iff (U : X.left.Opens)
    (K : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ) :
    bidualityInvertibleOn X U (DerivedCategory.Q.obj K) ↔
      QuasiIso (((sectionsSupportedInFunctor U).mapHomologicalComplex (ComplexShape.up ℤ)).map
        ((dualityEvaluation X).app K)) := by
  change IsIso ((supportedDerived X U).map ((biduality X).app (DerivedCategory.Q.obj K))) ↔ _
  rw [biduality_app_Q, Functor.map_comp, isIso_comp_right_iff]
  exact (NatIso.isIso_map_iff
    (sectionsSupportedInFunctor (R := differentialOperatorSheaf X) U).mapDerivedCategoryFactors
      ((dualityEvaluation X).app K)).trans (DerivedCategory.isIso_Q_map_iff_quasiIso _ _)

instance (U : X.left.Opens) : (bidualityInvertibleOn X U).IsTriangulated := by
  let Γ := (sectionsSupportedInFunctor (R := differentialOperatorSheaf X) U).mapHomologicalComplex
    (ComplexShape.up ℤ)
  let D := dualComplexFunctor X (dualityResolution X)
  refine DerivedCategory.isTriangulated_of_natTrans (𝟭 _ ⋙ Γ) ((D.rightOp ⋙ D) ⋙ Γ)
    (Functor.whiskerRight (dualityEvaluation X) Γ) (fun S σ => ?_) (fun S σ => ?_) _
    (bidualityInvertibleOn_Q_iff X U) fun Z hZ => ?_
  · exact HomologicalComplex.shortExact_of_degreewise_shortExact _ fun p =>
      ((σ p).map (sectionsSupportedInFunctor U)).shortExact
  · exact HomologicalComplex.shortExact_of_degreewise_shortExact _ fun p =>
      ((SheafHomComplex.splitting_map_op
        (fun W => firstFactor_mul_secondFactor X W.unop) (dualityResolution X) (S.op.map D)
        (fun n => SheafHomComplex.splitting_map_op
          (fun W => firstFactor_mul_secondFactor X W.unop) (dualityResolution X) S σ n) p).map
            (sectionsSupportedInFunctor U)).shortExact
  · exact ((supportedDerived X U).map_isZero hZ).isIso
      ((supportedDerived X U).map_isZero
        ((duality X).map_isZero ((duality X).map_isZero hZ.op).op)) _

variable {X} {U : X.left.Opens}

/-- Biduality is invertible over `U` on a module vanishing on `U`. -/
theorem bidualityInvertibleOn_of_isZero_stalks
    (N : SheafOfModules.{u} (differentialOperatorSheaf X))
    (hN : ∀ x ∈ U, IsZero ((stalkAb (differentialOperatorSheaf X) x).obj N)) :
    bidualityInvertibleOn X U ((DerivedCategory.singleFunctor _ 0).obj N) := by
  let K := (CochainComplex.singleFunctor _ 0).obj N
  refine (bidualityInvertibleOn X U).prop_of_iso
    ((DerivedCategory.singleFunctorIsoCompQ _ 0).app N).symm
    ((bidualityInvertibleOn_Q_iff X U K).2 ?_)
  have := isKInjective_firstFactor X (dualityResolution X)
  have hΓ : IsZero (sectionsSupportedIn N U) := isZero_of_stalkAb _ fun x => by
    by_cases hx : x ∈ U
    · have := isIso_stalkAb_sectionsSupportedInι N hx
      exact (hN x hx).of_iso (asIso ((stalkAb _ x).map (sectionsSupportedInι N U)))
    · exact isZero_stalkAb_sectionsSupportedIn N hx
  have h : (((sectionsSupportedInFunctor U).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      K).Acyclic := by
    refine HomologicalComplex.acyclic_of_isZero _ ((Functor.map_isZero
      (HomologicalComplex.single _ (ComplexShape.up ℤ) 0) hΓ).of_iso
        ((HomologicalComplex.singleMapHomologicalComplex (sectionsSupportedInFunctor U)
          (ComplexShape.up ℤ) 0).app N))
  exact HomologicalComplex.quasiIso_of_acyclic _ h
    (SheafHomComplex.acyclic_supported_complex
      (fun W => firstFactor_mul_secondFactor X W.unop) (dualityResolution X) _
      (SheafHomComplex.acyclic_supported_complex
        (fun W => firstFactor_mul_secondFactor X W.unop) (dualityResolution X) K h))

/-- Biduality is invertible over a chart on coherent modules. -/
theorem bidualityInvertibleOn_single {m : ℕ} (hU : IsAffineOpen U)
    (c : CoordinateSystem k Γ(X.left, U) (Fin m)) (hn : U ≤ dimensionLocus X m)
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (hM : IsCoherentDModule M) (n : ℤ) :
    bidualityInvertibleOn X U ((DerivedCategory.singleFunctor _ n).obj M) := by
  refine (bidualityInvertibleOn X U).prop_of_iso
    (((DerivedCategory.singleFunctors _).shiftIso (-n) n 0 (by omega)).app M)
    ((bidualityInvertibleOn X U).le_shift (-n) _ ?_)
  refine prop_single_of_isCoherentDModule (bidualityInvertibleOn X U)
    bidualityInvertibleOn_of_isZero_stalks ?_ hU c hM
  exact (bidualityInvertibleOn X U).prop_of_iso
    ((DerivedCategory.singleFunctorIsoCompQ _ 0).app _).symm
    ((bidualityInvertibleOn_Q_iff X U _).2
      (quasiIso_supported_dualityEvaluation_generator hU c hn))

omit [CharZero k] [Smooth X.hom] in
/-- A map invertible on the sections supported in neighbourhoods of all points is invertible. -/
theorem isIso_of_forall_supportedDerived
    {A B : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))} (f : A ⟶ B)
    (h : ∀ x : X.left, ∃ U : X.left.Opens, x ∈ U ∧ IsIso ((supportedDerived X U).map f)) :
    IsIso f := by
  rw [DerivedCategory.isIso_iff]
  intro n
  let g := (DerivedCategory.homologyFunctor _ n).map f
  refine isIso_of_stalkAb g fun x => ?_
  obtain ⟨U, hx, hU⟩ := h x
  exact (isIso_sectionsSupportedInMap_iff g).1 ((NatIso.isIso_map_iff
    ((sectionsSupportedInFunctor (R := differentialOperatorSheaf X) U).mapDerivedHomologyIso n)
      f).1 (Functor.map_isIso (DerivedCategory.homologyFunctor _ n)
        ((supportedDerived X U).map f))) x hx

variable (X)

omit [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))] in
instance : (IsCoherentDModule (X := X)).IsClosedUnderIsomorphisms where
  of_iso e h := h.of_mono e.inv ((isQuasicoherentDModule X).prop_of_iso e h.1)

/-- **Biduality**: for a bounded complex with coherent cohomology the evaluation `A ⟶ D D A` is
invertible. -/
theorem isIso_biduality_app
    (A : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X)))
    (hA : DerivedCategory.boundedHomologyIn IsCoherentDModule A) :
    IsIso ((biduality X).app A) := by
  obtain ⟨⟨⟨a, ha⟩, b, hb⟩, hH⟩ := hA
  refine isIso_of_forall_supportedDerived _ fun x => ?_
  obtain ⟨m, U, hUm, hxU, hU, ⟨c⟩⟩ := exists_coordinateChart (X := X) (U := ⊤) (x := x) trivial
  exact ⟨U, hxU, DerivedCategory.prop_of_homology_mem (bidualityInvertibleOn X U) IsCoherentDModule
    (fun n M hM => bidualityInvertibleOn_single hU c (hUm.trans inf_le_right) hM n) A a b
      fun i _ _ => hH i⟩

/-- **Biduality for a coherent module** placed in any degree. -/
theorem isIso_biduality_app_single {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hM : IsCoherentDModule M) (n : ℤ) :
    IsIso ((biduality X).app ((DerivedCategory.singleFunctor _ n).obj M)) :=
  isIso_of_forall_supportedDerived _ fun x => by
    obtain ⟨m, U, hUm, hxU, hU, ⟨c⟩⟩ := exists_coordinateChart (X := X) (U := ⊤) (x := x) trivial
    exact ⟨U, hxU, bidualityInvertibleOn_single hU c (hUm.trans inf_le_right) hM n⟩

end ClassicalLanglands

end
