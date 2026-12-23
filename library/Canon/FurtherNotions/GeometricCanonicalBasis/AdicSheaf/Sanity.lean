import Canon.Lemmas.ClassicalLanglands.RightDerivedDegreeZero
import Canon.Lemmas.GeometricCanonicalBasis.DerivedPullback
import Canon.Lemmas.GeometricCanonicalBasis.GaloisCharacter
import Canon.Lemmas.GeometricCanonicalBasis.PointCover
import Canon.Lemmas.GeometricCanonicalBasis.RightDerived
import Canon.Lemmas.GeometricCanonicalBasis.UnitEnd
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives

/-!
# Tests for sheaves with `ℓ`-adic coefficients

The endomorphism ring of the constant sheaf on a quasi-compact scheme is the ring of the continuous
functions to finite extensions of `ℚ_ℓ`, and on an irreducible scheme it is `ℚ̄_ℓ`. The morphisms
from the constant sheaf to a sheaf are its global sections. An algebraically closed field has no
higher cohomology, but a finite field has some. A section of a cohomology sheaf vanishes if it does
so on a weakly étale covering. The derived direct image is the direct image of sheaves in degree
zero and on complexes of injective sheaves. It is functorial and keeps the cohomology of a complex.
-/

namespace ComparisonTheorems.GeometricCanonicalBasis.AdicSheaf.Sanity

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry Topology

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 1100] PseudoMetricSpace.toUniformSpace

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Y Z : Scheme.{u}}

set_option backward.isDefEq.respectTransparency false in
/-- The endomorphisms of the constant sheaf, as an object of the derived category, are the sections
of the constant sheaf. -/
noncomputable def endConstantEquiv (X : Scheme.{u}) :
    End (AdicComplex.constant ℓ X) ≃+* adicFunctions ℓ X :=
  (endSingleEquiv _).symm.trans ((endUnitEquiv (MorphismProperty.Over.mkIdTerminal _ X)
    fun a b ↦ mul_comm (G := (coefficientPresheaf ℓ X).obj _) a b).trans ULift.ringEquiv)

/-- On a quasi-compact scheme the endomorphisms of the constant sheaf are the continuous functions
with values in a finite extension of `ℚ_ℓ`. -/
theorem exists_end_constant (X : Scheme.{u}) [CompactSpace X] :
    ∃ e : End (AdicComplex.constant ℓ X) →+* (X → PadicAlgCl ℓ), Function.Injective e ∧
      ∀ f, f ∈ Set.range e ↔ Continuous f ∧ ∃ E : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ),
        FiniteDimensional ℚ_[ℓ] E ∧ ∀ x, f x ∈ E := by
  refine ⟨(ContinuousMap.coeFnRingHom.comp (adicFunctions ℓ X).subtype).comp
    (endConstantEquiv X).toRingHom, ?_, fun f ↦ ⟨?_, ?_⟩⟩
  · exact (DFunLike.coe_injective.comp Subtype.val_injective).comp (endConstantEquiv X).injective
  · rintro ⟨φ, rfl⟩
    exact ⟨(endConstantEquiv X φ).1.continuous, exists_finiteDimensional ℓ _⟩
  · rintro ⟨hf, E, hE, hE'⟩
    refine ⟨(endConstantEquiv X).symm ⟨⟨f, hf⟩, fun x ↦ ⟨E, hE, .of_forall hE'⟩⟩, ?_⟩
    exact congrArg (fun g : adicFunctions ℓ X ↦ (g.1 : X → _))
      ((endConstantEquiv X).apply_symm_apply _)

/-- On an irreducible scheme the endomorphism ring of the constant sheaf is `ℚ̄_ℓ`. -/
theorem nonempty_end_constant (X : Scheme.{u}) [IrreducibleSpace X] :
    Nonempty (End (AdicComplex.constant ℓ X) ≃+* PadicAlgCl ℓ) := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  refine ⟨(endConstantEquiv X).trans (RingEquiv.ofBijective ((Pi.evalRingHom _ x).comp
    (ContinuousMap.coeFnRingHom.comp (adicFunctions ℓ X).subtype)) ⟨fun f g h ↦ ?_, fun c ↦ ?_⟩)⟩
  · have h' (f : adicFunctions ℓ X) (y : X) : f.1 y = f.1 x :=
      (((IrreducibleSpace.isIrreducible_univ X).image f.1
        f.1.continuous.continuousOn).isPreirreducible.subsingleton) ⟨y, ⟨⟩, rfl⟩ ⟨x, ⟨⟩, rfl⟩
    exact Subtype.ext (ContinuousMap.ext fun y ↦ (h' f y).trans (h.trans (h' g y).symm))
  · exact ⟨⟨.const X c, fun _ ↦ ⟨IntermediateField.adjoin ℚ_[ℓ] {c},
      IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral c),
      .of_forall fun _ ↦ IntermediateField.mem_adjoin_simple_self ℚ_[ℓ] c⟩⟩, rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- The morphisms from the constant sheaf to a sheaf are the global sections of that sheaf. -/
theorem nonempty_constant_hom (F : AdicSheaf ℓ X) :
    Nonempty ((AdicComplex.constant ℓ X ⟶ (DerivedCategory.Plus.singleFunctor _ 0).obj F) ≃+
      F.val.obj (op (Scheme.ProEt.mk (𝟙 X)))) :=
  ⟨(AddEquiv.ofBijective (DerivedCategory.Plus.singleFunctor (AdicSheaf ℓ X) 0).mapAddHom
    (bijective_singleFunctor_map _ F)).symm.trans
      (unitHomEquivTerminal (MorphismProperty.Over.mkIdTerminal _ X) F)⟩

/-- A sheaf on an algebraically closed field has no higher cohomology. -/
theorem eq_zero_of_isAlgClosed {k : Type u} [Field k] [IsAlgClosed k]
    (F : AdicSheaf ℓ (Spec (.of k))) {n : ℤ} (hn : n ≠ 0)
    (φ : AdicComplex.constant ℓ _ ⟶ (DerivedCategory.Plus.singleFunctor _ n).obj F) : φ = 0 := by
  obtain h | h := hn.lt_or_gt
  · apply DerivedCategory.Plus.ι.map_injective
    rw [Functor.map_zero]
    exact DerivedCategory.from_singleFunctor_obj_eq_zero_of_projective (i := 0)
      (L := (CochainComplex.singleFunctor _ n).obj F)
      (P := SheafOfModules.unit (coefficientSheaf ℓ (Spec (.of k))))
      (DerivedCategory.Plus.ι.map φ) n h
  · have : (AdicComplex.constant ℓ (Spec (.of k))).IsLE 0 :=
      inferInstanceAs (((DerivedCategory.Plus.singleFunctor (AdicSheaf ℓ _) 0).obj _).IsLE 0)
    exact DerivedCategory.Plus.TStructure.t.zero_of_isLE_of_isGE φ 0 n h this inferInstance

/-- A finite field has cohomology in degree one, because its Galois group has a continuous
homomorphism to the `ℓ`-adic integers. -/
theorem exists_hom_shift_ne_zero (k : Type u) [Field k] [Finite k] :
    ∃ φ : AdicComplex.constant ℓ (Spec (.of k)) ⟶
      (AdicComplex.constant ℓ (Spec (.of k)))⟦(1 : ℤ)⟧, φ ≠ 0 :=
  exists_constant_hom_shift_ne_zero_of_finite k

/-- The cohomology sheaves of a complex vanish below some degree. -/
theorem exists_isZero_homology (K : AdicComplex ℓ X) :
    ∃ n : ℤ, ∀ m < n, IsZero ((DerivedCategory.Plus.homologyFunctor _ m).obj K) := by
  obtain ⟨n, hn⟩ := K.property
  exact ⟨n, fun m hm ↦ K.obj.isZero_of_isGE n m hm⟩

/-- A section of a cohomology sheaf vanishes if its restriction along a surjective quasi-compact
weakly étale morphism does. -/
theorem eq_zero_of_cover (K : AdicComplex ℓ X) (n : ℤ) {U V : X.ProEt} (g : V ⟶ U)
    [Surjective g.left] [QuasiCompact g.left]
    (s : ((DerivedCategory.Plus.homologyFunctor _ n).obj K).val.obj (op U))
    (h : ((DerivedCategory.Plus.homologyFunctor _ n).obj K).val.map g.op s = 0) : s = 0 := by
  have hg : WeaklyEtale g.left := by
    have : WeaklyEtale (g.left ≫ U.hom) := by
      rw [show g.left ≫ U.hom = V.hom from Over.w g.hom]
      exact V.prop
    exact MorphismProperty.of_postcomp @WeaklyEtale g.left U.hom U.prop this
  have hR : Sieve.generate (Presieve.singleton g) ∈ Scheme.ProEt.topology X U := by
    apply Precoverage.generate_mem_toGrothendieck
    change (Presieve.singleton g).map _ ∈ Scheme.proetalePrecoverage _
    rw [Presieve.map_singleton]
    exact Scheme.Hom.singleton_mem_propQCPrecoverage (f := g.left) hg
  let F := (DerivedCategory.Plus.homologyFunctor _ n).obj K
  have hF := (isSheaf_iff_isSheaf_of_type _ _).1
    ((Presheaf.isSheaf_iff_isSheaf_forget _ F.val.presheaf (forget Ab)).1 F.isSheaf)
  refine (hF.isSheafFor _ hR).isSeparatedFor.ext ?_
  rintro _ _ ⟨⟩
  exact h.trans (map_zero (F.val.map g.op).hom).symm

/-- In degree zero the sections over `U` of the derived direct image of a sheaf are the sections of
that sheaf over the base change of `U`. -/
theorem homology_pushforward (f : Y ⟶ X) (F : AdicSheaf ℓ Y) (U : X.ProEt) :
    Nonempty (((DerivedCategory.Plus.homologyFunctor _ 0).obj ((AdicComplex.pushforward ℓ f).obj
      ((DerivedCategory.Plus.singleFunctor _ 0).obj F))).val.presheaf.obj (op U) ≅
        F.val.presheaf.obj (op (Scheme.ProEt.mk (pullback.snd U.hom f)))) :=
  have := (AdicSheaf.pullbackPushforwardAdjunction ℓ f).rightAdjoint_preservesLimits
  have := (AdicSheaf.pushforward ℓ f).isIso_homology_map_toRightDerivedPlusSingle F
  ⟨(SheafOfModules.toSheaf _ ⋙ sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op U)).mapIso
    ((asIso ((DerivedCategory.Plus.homologyFunctor _ 0).map
      ((AdicSheaf.pushforward ℓ f).toRightDerivedPlusSingle.app F))).symm ≪≫
        (DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app _)⟩

/-- On complexes of injective sheaves the derived direct image is given by the direct images of the
terms. -/
theorem pushforward_injective (f : Y ⟶ X)
    (K : CochainComplex.Plus (InjectiveObject (AdicSheaf ℓ Y))) :
    Nonempty ((AdicComplex.pushforward ℓ f).obj (DerivedCategory.Plus.Q.obj
        ((InjectiveObject.ι _).mapCochainComplexPlus.obj K)) ≅
      DerivedCategory.Plus.Q.obj ((AdicSheaf.pushforward ℓ f).mapCochainComplexPlus.obj
        ((InjectiveObject.ι _).mapCochainComplexPlus.obj K))) :=
  ⟨rightDerivedPlusObjIso _ K⟩

/-- The derived direct image along the identity is the identity. -/
theorem nonempty_pushforward_id (X : Scheme.{u}) :
    Nonempty (AdicComplex.pushforward ℓ (𝟙 X) ≅ 𝟭 (AdicComplex ℓ X)) :=
  ⟨AdicComplex.pushforwardId ℓ⟩

/-- The derived direct image along a composition is the composition of the derived direct images. -/
theorem nonempty_pushforward_comp (g : Z ⟶ Y) (f : Y ⟶ X) :
    Nonempty (AdicComplex.pushforward ℓ g ⋙ AdicComplex.pushforward ℓ f ≅
      AdicComplex.pushforward ℓ (g ≫ f)) :=
  ⟨AdicComplex.pushforwardComp ℓ g f⟩

/-- The derived direct image of a complex has the same cohomology as that complex. -/
theorem nonempty_constant_hom_pushforward (f : Y ⟶ X) (K : AdicComplex ℓ Y) :
    Nonempty ((AdicComplex.constant ℓ X ⟶ (AdicComplex.pushforward ℓ f).obj K) ≃
      (AdicComplex.constant ℓ Y ⟶ K)) :=
  ⟨((AdicComplex.pullbackPushforwardAdjunction ℓ f).homEquiv _ _).symm.trans
    (Iso.homCongr (AdicComplex.pullbackConstantIso ℓ f) (Iso.refl K))⟩

end ComparisonTheorems.GeometricCanonicalBasis.AdicSheaf.Sanity
