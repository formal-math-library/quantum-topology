import Canon.Lemmas.Algebra.Homology.DerivedCategory.ContravariantLocus
import Canon.Lemmas.ClassicalLanglands.DModule.SheafHomUnit
import Canon.Lemmas.ClassicalLanglands.SixOperations.Biduality.Iso
import Canon.Lemmas.ClassicalLanglands.SixOperations.TensorHomGenerator

/-!
# Tensoring the dual of a coherent complex

Let `T` be flat from the right, `J` a complex with two actions, K-injective for the first, and
`b : T ⊗ I_X ⟶ J` a quasi-isomorphism. Then for a bounded complex `L` with coherent cohomology
the map `T ⊗ Hom(L, I_X) ⟶ Hom(L, J)` is a quasi-isomorphism: over a chart the complexes where it
is one form a triangulated class with the free module of the chart and the modules vanishing
there.

## Main results

* `ClassicalLanglands.quasiIso_tensorHomPostcomp_of_boundedCoherent`
-/

noncomputable section

universe w w' u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  LanglandsStatement SheafOfModules

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {Y : TopCat.{u}} {f : X.left.toTopCat ⟶ Y}
  {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}} {α : CentralConstants k R}
  {T : RelativeBimodule (𝟙 X.left.toTopCat) (inverseImageRing f R.obj).obj
    (differentialOperatorSheaf X).obj}

/-- The homomorphisms into a complex whose restriction to the first action is K-injective send
quasi-isomorphisms to isomorphisms after passing to the sections supported in an open. -/
theorem isInvertedBy_supported_functor {Z : TopCat.{u}}
    {A E S : Sheaf (Opens.grothendieckTopology Z) RingCat.{u}} {φ : A ⟶ E} {ψ : S ⟶ E}
    (hcomm : ∀ U r s, φ.hom.app U r * ψ.hom.app U s = ψ.hom.app U s * φ.hom.app U r)
    (J : CochainComplex (SheafOfModules.{u} E) ℤ)
    [CochainComplex.IsKInjective
      (((SheafOfModules.restrictScalars φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj J)]
    [HasDerivedCategory.{w'} (SheafOfModules.{u} S)] (U : Opens Z) :
    (HomologicalComplex.quasiIso (SheafOfModules.{u} A) (ComplexShape.up ℤ)).op.IsInvertedBy
      ((SheafHomComplex.functor hcomm J ⋙
        (sectionsSupportedInFunctor U).mapHomologicalComplex (ComplexShape.up ℤ)) ⋙
          DerivedCategory.Q) := fun K L g hg => by
  have : QuasiIso g.unop := hg
  have h := SheafHomComplex.quasiIso_supported_map (U := U)
    (SheafHomComplex.complexMap hcomm J g.unop) (SheafHomComplex.quasiIso_complexMap J hcomm g.unop)
  exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2 h

variable (hT : T.HasConstants (α.pullback f) (operatorConstants X))

/-- The tensor product with `T` on the second action of a module over `D_X ⊗ D_X`. -/
abbrev dualSecondTensor : SheafOfModules.{u} (biOperatorSheaf X) ⥤
    SheafOfModules.{u} (pairSheaf (operatorConstants X) (α.pullback f)) :=
  RelativeBimodule.secondTensor hT (isTensorPair_biOperators X)
    (hφ := (rfl : (firstFactor X).hom = firstFactorPresheaf X ≫ toBiOperatorSheaf X))
    (hπ := (rfl : (secondFactor X).hom = secondFactorPresheaf X ≫ toBiOperatorSheaf X))

instance : (dualSecondTensor hT).Additive := IsTensorPair.liftFunctor_additive ..

variable
  {J : CochainComplex (SheafOfModules.{u} (pairSheaf (operatorConstants X) (α.pullback f))) ℤ}
  (b : ((dualSecondTensor hT).mapHomologicalComplex (ComplexShape.up ℤ)).obj
    (dualityResolution X) ⟶ J)

/-- The map `T ⊗ Hom(L, I_X) ⟶ Hom(L, J)` given by `b`. -/
abbrev dualTensorPostcomp :=
  RelativeBimodule.tensorHomPostcomp hT (isTensorPair_biOperators X)
    (rfl : (firstFactor X).hom = firstFactorPresheaf X ≫ toBiOperatorSheaf X)
    (rfl : (secondFactor X).hom = secondFactorPresheaf X ≫ toBiOperatorSheaf X) b

variable [CochainComplex.IsKInjective
  (((SheafOfModules.restrictScalars (pairFirst (operatorConstants X)
    (α.pullback f))).mapHomologicalComplex (ComplexShape.up ℤ)).obj J)]
  [PreservesFiniteLimits T.sheafTensorOnSheaves] [PreservesFiniteColimits T.sheafTensorOnSheaves]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (inverseImageRing f R.obj))]

omit [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))] in
/-- The tensor products of the duals send quasi-isomorphisms to isomorphisms over an open. -/
theorem isInvertedBy_supported_tensor_dual (U : X.left.Opens) :
    (HomologicalComplex.quasiIso (SheafOfModules.{u} (differentialOperatorSheaf X))
      (ComplexShape.up ℤ)).op.IsInvertedBy
      (((dualComplexFunctor X (dualityResolution X) ⋙
        T.sheafTensorOnSheaves.mapHomologicalComplex (ComplexShape.up ℤ)) ⋙
        (sectionsSupportedInFunctor U).mapHomologicalComplex (ComplexShape.up ℤ)) ⋙
          DerivedCategory.Q) := fun K L g hg => by
  have := isKInjective_firstFactor X (dualityResolution X)
  have : QuasiIso g.unop := hg
  have h₁ := SheafHomComplex.quasiIso_complexMap (φ := firstFactor X) (ψ := secondFactor X)
    (dualityResolution X) (fun W => firstFactor_mul_secondFactor X W.unop) g.unop
  exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2
    (T.quasiIso_supported_map_sheafTensor _ (SheafHomComplex.quasiIso_supported_map _ h₁))

/-- The complexes where the map is a quasi-isomorphism over an open. -/
def tensorInvertibleOn (U : X.left.Opens) :
    ObjectProperty (DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))) :=
  DerivedCategory.quasiIsoLocus (isInvertedBy_supported_tensor_dual (T := T) U)
    (isInvertedBy_supported_functor (pairFirst_mul_pairSecond (operatorConstants X) (α.pullback f))
      J U)
    (Functor.whiskerRight (dualTensorPostcomp hT b)
      ((sectionsSupportedInFunctor U).mapHomologicalComplex (ComplexShape.up ℤ)))

/-- On a complex it is this. -/
theorem tensorInvertibleOn_Q_iff (U : X.left.Opens)
    (K : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ) :
    tensorInvertibleOn hT b U (DerivedCategory.Q.obj K) ↔
      QuasiIso (((sectionsSupportedInFunctor U).mapHomologicalComplex (ComplexShape.up ℤ)).map
        ((dualTensorPostcomp hT b).app (op K))) :=
  Iff.trans (b := DerivedCategory.quasiIsoObjects (Functor.whiskerRight (dualTensorPostcomp hT b)
      ((sectionsSupportedInFunctor U).mapHomologicalComplex (ComplexShape.up ℤ))) (op K))
    (DerivedCategory.quasiIsoLocus_Q_iff_quasiIsoObjects _ _ _ K)
    (DerivedCategory.quasiIsoObjects_whiskerRight_iff _ _ _)

instance (U : X.left.Opens) : (tensorInvertibleOn hT b U).IsClosedUnderIsomorphisms :=
  ⟨fun e h => (NatTrans.isIso_app_iff_of_iso _ e.op.symm).1 h⟩

instance (U : X.left.Opens) : (tensorInvertibleOn hT b U).IsStableUnderRetracts :=
  ⟨fun r h => NatTrans.isIso_app_of_retract _ r.op h⟩

instance (U : X.left.Opens) : (tensorInvertibleOn hT b U).IsTriangulated :=
  DerivedCategory.isTriangulated_quasiIsoLocus _ _ _
    (fun S σ => HomologicalComplex.shortExact_of_degreewise_shortExact _ fun p =>
      (((SheafHomComplex.splitting_map_op (fun W => firstFactor_mul_secondFactor X W.unop)
        (dualityResolution X) S σ p).map T.sheafTensorOnSheaves).map
          (sectionsSupportedInFunctor U)).shortExact)
    fun S σ => HomologicalComplex.shortExact_of_degreewise_shortExact _ fun p =>
      ((SheafHomComplex.splitting_map_op
        (pairFirst_mul_pairSecond (operatorConstants X) (α.pullback f)) J S σ p).map
          (sectionsSupportedInFunctor U)).shortExact

omit [CharZero k] [Smooth X.hom]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (inverseImageRing f R.obj))] in
/-- The tensor products keep complexes acyclic over an open. -/
theorem acyclic_supported_map_sheafTensor {U : X.left.Opens}
    (C : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ)
    (h : (((sectionsSupportedInFunctor U).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      C).Acyclic) :
    (((sectionsSupportedInFunctor U).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      ((T.sheafTensorOnSheaves.mapHomologicalComplex (ComplexShape.up ℤ)).obj C)).Acyclic := by
  have h₀ : QuasiIso (((sectionsSupportedInFunctor U).mapHomologicalComplex
      (ComplexShape.up ℤ)).map (0 : C ⟶ C)) := HomologicalComplex.quasiIso_of_acyclic _ h h
  have h₁ := T.quasiIso_supported_map_sheafTensor (0 : C ⟶ C) h₀
  rw [Functor.map_zero, Functor.map_zero] at h₁
  exact @HomologicalComplex.acyclic_of_quasiIso_zero _ _ _ _ _ _ h₁

/-- It contains the modules vanishing on the open. -/
theorem tensorInvertibleOn_of_isZero_stalks {U : X.left.Opens}
    (N : SheafOfModules.{u} (differentialOperatorSheaf X))
    (hN : ∀ x ∈ U, IsZero ((stalkAb (differentialOperatorSheaf X) x).obj N)) :
    tensorInvertibleOn hT b U ((DerivedCategory.singleFunctor _ 0).obj N) := by
  let K := (CochainComplex.singleFunctor _ 0).obj N
  refine (tensorInvertibleOn hT b U).prop_of_iso
    ((DerivedCategory.singleFunctorIsoCompQ _ 0).app N).symm
    ((tensorInvertibleOn_Q_iff @hT b U K).2 ?_)
  have := isKInjective_firstFactor X (dualityResolution X)
  have hΓ : IsZero (sectionsSupportedIn N U) := isZero_of_stalkAb _ fun x => by
    by_cases hx : x ∈ U
    · have := isIso_stalkAb_sectionsSupportedInι N hx
      exact (hN x hx).of_iso (asIso ((stalkAb _ x).map (sectionsSupportedInι N U)))
    · exact isZero_stalkAb_sectionsSupportedIn N hx
  have h : (((sectionsSupportedInFunctor U).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      K).Acyclic :=
    HomologicalComplex.acyclic_of_isZero _ ((Functor.map_isZero
      (HomologicalComplex.single _ (ComplexShape.up ℤ) 0) hΓ).of_iso
        ((HomologicalComplex.singleMapHomologicalComplex (sectionsSupportedInFunctor U)
          (ComplexShape.up ℤ) 0).app N))
  exact HomologicalComplex.quasiIso_of_acyclic _
    (acyclic_supported_map_sheafTensor (T := T) _ (SheafHomComplex.acyclic_supported_complex
      (fun W => firstFactor_mul_secondFactor X W.unop) (dualityResolution X) K h))
    (SheafHomComplex.acyclic_supported_complex
      (pairFirst_mul_pairSecond (operatorConstants X) (α.pullback f)) J K h)

variable [QuasiIso b]

/-- It contains the coherent modules, over a chart. -/
theorem tensorInvertibleOn_single {U : X.left.Opens} {m : ℕ} (hU : IsAffineOpen U)
    (c : CoordinateSystem k Γ(X.left, U) (Fin m))
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (hM : IsCoherentDModule M) (n : ℤ) :
    tensorInvertibleOn hT b U ((DerivedCategory.singleFunctor _ n).obj M) := by
  refine (tensorInvertibleOn hT b U).prop_of_iso
    (((DerivedCategory.singleFunctors _).shiftIso (-n) n 0 (by omega)).app M)
    ((tensorInvertibleOn hT b U).le_shift (-n) _ ?_)
  refine prop_single_of_isCoherentDModule (tensorInvertibleOn hT b U)
    (tensorInvertibleOn_of_isZero_stalks @hT b) ?_ hU c hM
  -- compare the two restriction functors rather than their values on `b`
  have hb := (MorphismProperty.inverseImage_iff _ _ b).2
    ((HomologicalComplex.mem_quasiIso_iff _).2 (SheafHomComplex.quasiIso_restrictScalars
      (ψ := pairSecond (operatorConstants X) (α.pullback f)) _ b))
  have h := (DerivedCategory.quasiIsoObjects_whiskerRight_iff _ _ _).2
    (RelativeBimodule.quasiIso_supported_tensorHomPostcomp_generator @hT
      (isTensorPair_biOperators X) _ _ b U
      (Iff.mp (HomologicalComplex.mem_quasiIso_iff _)
        (Iff.mp (MorphismProperty.inverseImage_iff _ _ _) hb)))
  exact (tensorInvertibleOn hT b U).prop_of_iso
    ((DerivedCategory.singleFunctorIsoCompQ _ 0).app _).symm
    ((DerivedCategory.quasiIsoLocus_Q_iff_quasiIsoObjects _ _ _ _).2 h)

/-- **`T ⊗ Hom(L, I_X) ⟶ Hom(L, J)` is a quasi-isomorphism for bounded coherent `L`.** -/
theorem quasiIso_tensorHomPostcomp_of_boundedCoherent
    (L : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ)
    (hL : DerivedCategory.boundedHomologyIn IsCoherentDModule (DerivedCategory.Q.obj L)) :
    QuasiIso ((dualTensorPostcomp hT b).app (op L)) := by
  obtain ⟨⟨⟨a, ha⟩, c, hc⟩, hH⟩ := hL
  refine quasiIso_of_forall_supported _ fun x => ?_
  obtain ⟨m, U, -, hxU, hU, ⟨co⟩⟩ := exists_coordinateChart (X := X) (U := ⊤) (x := x) trivial
  exact ⟨U, hxU, (tensorInvertibleOn_Q_iff @hT b U L).1 (DerivedCategory.prop_of_homology_mem
    (tensorInvertibleOn hT b U) IsCoherentDModule
    (fun n M hM => tensorInvertibleOn_single @hT b hU co hM n) _ a c fun i _ _ => hH i)⟩

end ClassicalLanglands

end
