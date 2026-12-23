import Canon.Lemmas.GeometricCanonicalBasis.SheafOfModules
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
import Mathlib.Algebra.Category.Ring.Limits
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.AlgebraicGeometry.Sites.ElladicCohomology
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
import Mathlib.CategoryTheory.MorphismProperty.OverAdjunction
import Mathlib.CategoryTheory.Sites.Subsheaf
import Mathlib.NumberTheory.Padics.Complex

/-!
# Sheaves with `ℓ`-adic coefficients

For a scheme `X` and a prime number `ℓ` we define the sheaves of modules over the constant sheaf of
rings `ℚ̄_ℓ` on the pro-étale site of `X`, their bounded below derived category and the direct image
along a morphism of schemes.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry Topology

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- The ring of the functions from a topological space to an algebraic closure of `ℚ_ℓ` that are,
near every point, continuous functions to a finite extension of `ℚ_ℓ`. -/
def adicFunctions (U : Type*) [TopologicalSpace U] : Subring C(U, PadicAlgCl ℓ) where
  carrier := {f | ∀ x, ∃ E : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ),
    FiniteDimensional ℚ_[ℓ] E ∧ ∀ᶠ y in 𝓝 x, f y ∈ E}
  mul_mem' {f g} hf hg x := by
    obtain ⟨E, _, hE⟩ := hf x
    obtain ⟨E', _, hE'⟩ := hg x
    exact ⟨E ⊔ E', inferInstance, hE.mp (hE'.mono fun y h h' ↦
      mul_mem (le_sup_left (a := E) h') (le_sup_right (a := E) h))⟩
  add_mem' {f g} hf hg x := by
    obtain ⟨E, _, hE⟩ := hf x
    obtain ⟨E', _, hE'⟩ := hg x
    exact ⟨E ⊔ E', inferInstance, hE.mp (hE'.mono fun y h h' ↦
      add_mem (le_sup_left (a := E) h') (le_sup_right (a := E) h))⟩
  one_mem' x := ⟨⊥, inferInstance, .of_forall fun _ ↦ one_mem _⟩
  zero_mem' x := ⟨⊥, inferInstance, .of_forall fun _ ↦ zero_mem _⟩
  neg_mem' {f} hf x := by
    obtain ⟨E, _, hE⟩ := hf x
    exact ⟨E, inferInstance, hE.mono fun y h ↦ neg_mem h⟩

variable {ℓ} in
/-- The functions in `adicFunctions` are stable under composition with continuous maps. -/
theorem comp_mem_adicFunctions {U V : Type*} [TopologicalSpace U] [TopologicalSpace V]
    {f : C(V, PadicAlgCl ℓ)} (hf : f ∈ adicFunctions ℓ V) (g : C(U, V)) :
    f.comp g ∈ adicFunctions ℓ U := fun x ↦ by
  obtain ⟨E, hE, h⟩ := hf (g x)
  exact ⟨E, hE, g.continuous.continuousAt.eventually h⟩

/-- On a compact space a function in `adicFunctions` has its values in one finite extension. -/
theorem exists_finiteDimensional {U : Type*} [TopologicalSpace U] [CompactSpace U]
    (f : adicFunctions ℓ U) : ∃ E : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ),
      FiniteDimensional ℚ_[ℓ] E ∧ ∀ x, f.1 x ∈ E := by
  choose E hE h using f.2
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover (fun x ↦ {y | f.1 y ∈ E x}) fun x _ ↦ h x
  refine ⟨⨆ x ∈ t, E x, IntermediateField.finiteDimensional_iSup_of_finset, fun y ↦ ?_⟩
  obtain ⟨x, hx, hy⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ y))
  exact le_iSup₂ (f := fun x (_ : x ∈ t) ↦ E x) x hx hy

/-- The composition of the functions in `adicFunctions` with a continuous map. -/
noncomputable def adicFunctionsComp {U V : Type*} [TopologicalSpace U] [TopologicalSpace V]
    (g : C(U, V)) : ULift.{u} (adicFunctions ℓ V) →+* ULift.{u} (adicFunctions ℓ U) where
  toFun f := ⟨⟨f.down.1.comp g, comp_mem_adicFunctions f.down.2 g⟩⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The presheaf `adicFunctions` on the category of schemes. -/
def adicFunctionsSubfunctor : Subfunctor (continuousMapPresheaf.{0, u} (PadicAlgCl ℓ)) where
  obj U := (adicFunctions ℓ U.unop : Set C(U.unop, PadicAlgCl ℓ))
  map i _ hf := comp_mem_adicFunctions hf i.unop.base.hom

set_option backward.isDefEq.respectTransparency false in
/-- The functions in `adicFunctions` form a sheaf for the fpqc topology. -/
theorem isSheaf_adicFunctionsSubfunctor :
    Presieve.IsSheaf Scheme.fpqcTopology.{u} (adicFunctionsSubfunctor.{u} ℓ).toFunctor := by
  rw [Scheme.fpqcTopology_eq_propQCTopology, isSheaf_type_propQCTopology_iff]
  refine ⟨?_, fun {R S} f hf₁ hf₂ ↦ ?_⟩
  · rw [Subfunctor.isSheaf_iff]
    · intro U s hs x
      obtain ⟨𝒰, h⟩ := Scheme.mem_grothendieckTopology_iff.1 hs
      obtain ⟨y, hy⟩ := 𝒰.covers x
      obtain ⟨E, hE, hE'⟩ := h _ _ (Presieve.ofArrows.mk (𝒰.idx x)) y
      refine ⟨E, hE, ?_⟩
      rw [← hy, ← (𝒰.f (𝒰.idx x)).isOpenEmbedding.map_nhds_eq, Filter.eventually_map]
      exact hE'
    · exact (isSheaf_iff_isSheaf_of_type _ _).1 (isSheaf_zariskiTopology_continuousMapPresheaf _)
  · have h : Presieve.IsSheafFor (continuousMapPresheaf (PadicAlgCl ℓ)) (.singleton (Spec.map f)) :=
      ((isSheaf_type_propQCTopology_iff _).1 ((isSheaf_iff_isSheaf_of_type _ _).1
        (isSheaf_fpqcTopology_continuousMapPresheaf (PadicAlgCl ℓ)))).2 f hf₁ hf₂
    rw [Presieve.isSheafFor_singleton] at h ⊢
    intro (s : adicFunctions ℓ (Spec S)) hs
    obtain ⟨t, ht, ht'⟩ := h s.1 fun p₁ p₂ e ↦ congrArg Subtype.val (hs p₁ p₂ e)
    obtain ⟨E, hE, hs⟩ := exists_finiteDimensional ℓ s
    refine ⟨⟨t, fun x ↦ ⟨E, hE, .of_forall fun y ↦ ?_⟩⟩, Subtype.ext ht,
      fun t' h' ↦ Subtype.ext (ht' _ (congrArg Subtype.val h'))⟩
    obtain ⟨z, rfl⟩ := (Spec.map f).surjective y
    exact (congrArg (fun g : C(Spec S, PadicAlgCl ℓ) ↦ g z) ht) ▸ hs z

/-- The constant sheaf `ℚ̄_ℓ` on the pro-étale site of a scheme, as a presheaf of commutative rings:
its sections over `U` are the functions in `adicFunctions ℓ U`. -/
noncomputable def coefficientPresheaf (X : Scheme.{u}) : X.ProEtᵒᵖ ⥤ CommRingCat.{u + 1} where
  obj U := .of (ULift.{u + 1} (adicFunctions ℓ U.unop.left))
  map f := CommRingCat.ofHom (adicFunctionsComp ℓ f.unop.left.base.hom)

/-- The constant sheaf of rings `ℚ̄_ℓ` on the pro-étale site of a scheme. -/
noncomputable def coefficientSheaf (X : Scheme.{u}) :
    Sheaf (Scheme.ProEt.topology X) RingCat.{u + 1} where
  obj := coefficientPresheaf ℓ X ⋙ forget₂ CommRingCat RingCat
  property := by
    refine (Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget RingCat)).2 ?_
    rw [isSheaf_iff_isSheaf_of_type]
    exact (Presieve.isSheaf_comp_uliftFunctor_iff _).2
      ((Scheme.ProEt.forget X ⋙ Over.forget _).op_comp_isSheaf_of_isSheaf_type
        (Scheme.ProEt.topology X) (K := Scheme.proetaleTopology) (Presieve.isSheaf_of_le _
          Scheme.proetaleTopology_le_fpqcTopology (isSheaf_adicFunctionsSubfunctor ℓ)))

/-- The category of sheaves of `ℚ̄_ℓ`-modules on a scheme `X`: sheaves of modules over the constant
sheaf of rings `ℚ̄_ℓ` on the pro-étale site of `X`. -/
abbrev AdicSheaf (X : Scheme.{u}) := SheafOfModules.{u + 1} (coefficientSheaf ℓ X)

instance (X : Scheme.{u}) : IsGrothendieckAbelian.{u + 1} (AdicSheaf ℓ X) :=
  isGrothendieckAbelian_sheafOfModules _

variable {X Y : Scheme.{u}} (f : Y ⟶ X)

section BaseChange

set_option backward.isDefEq.respectTransparency false in
/-- The base change of weakly étale schemes over `X` along a morphism `Y ⟶ X`. -/
noncomputable def proEtBaseChange : X.ProEt ⥤ Y.ProEt :=
  MorphismProperty.Over.pullback @WeaklyEtale ⊤ f

set_option backward.isDefEq.respectTransparency false in
/-- The projection of a base change to the given scheme. -/
noncomputable def proEtBaseChangeFst (U : X.ProEt) :
    ((proEtBaseChange f).obj U).left ⟶ U.left :=
  pullback.fst U.hom f

set_option backward.isDefEq.respectTransparency false in
/-- The base change of a morphism forms a Cartesian square with the projections. -/
theorem isPullback_proEtBaseChangeFst {U V : X.ProEt} (g : U ⟶ V) :
    IsPullback ((proEtBaseChange f).map g).left (proEtBaseChangeFst f U)
      (proEtBaseChangeFst f V) g.left := by
  refine (IsPullback.of_bot ?_ ?_ (IsPullback.of_hasPullback V.hom f)).flip
  · have h₁ : ((proEtBaseChange f).map g).left ≫ pullback.snd V.hom f = pullback.snd U.hom f :=
      pullback.lift_snd _ _ _
    have h₂ : g.left ≫ V.hom = U.hom := Over.w g.hom
    rw [h₁, h₂]
    exact IsPullback.of_hasPullback U.hom f
  · exact (pullback.lift_fst _ _ _).symm

set_option backward.isDefEq.respectTransparency false in
instance : PreservesFiniteLimits (proEtBaseChange f) := by
  have : PreservesFiniteLimits (proEtBaseChange f ⋙ Scheme.ProEt.forget Y) :=
    preservesFiniteLimits_of_natIso (F := Scheme.ProEt.forget X ⋙ CategoryTheory.Over.pullback f)
      (MorphismProperty.Over.pullbackCompForgetIso f).symm
  exact preservesFiniteLimits_of_reflects_of_preserves _ (Scheme.ProEt.forget Y)

set_option backward.isDefEq.respectTransparency false in
instance : (Scheme.ProEt.precoverage X).IsStableUnderBaseChange := by
  unfold Scheme.ProEt.precoverage
  infer_instance

set_option backward.isDefEq.respectTransparency false in
instance : (proEtBaseChange f).IsContinuous (Scheme.ProEt.topology X)
    (Scheme.ProEt.topology Y) := by
  refine Functor.isContinuous_toGrothendieck_of_pullbacksPreservedBy _ _ _ fun U R hR ↦ ?_
  obtain ⟨ι, V, g, rfl⟩ := R.exists_eq_ofArrows
  unfold Scheme.ProEt.precoverage at hR ⊢
  simp only [Precoverage.mem_comap_iff, Presieve.map_ofArrows] at hR ⊢
  exact Precoverage.mem_coverings_of_isPullback _ hR (proEtBaseChangeFst f U) _
    (fun i ↦ proEtBaseChangeFst f (V i)) fun i ↦ isPullback_proEtBaseChangeFst f (g i)

/-- The morphism from the constant sheaf on `X` to the direct image of the constant sheaf on `Y`
that composes functions with the projection of the base change. -/
noncomputable def coefficientMap : coefficientSheaf ℓ X ⟶
    ((proEtBaseChange f).sheafPushforwardContinuous RingCat.{u + 1} (Scheme.ProEt.topology X)
      (Scheme.ProEt.topology Y)).obj (coefficientSheaf ℓ Y) where
  hom :=
    { app := fun U ↦ RingCat.ofHom (adicFunctionsComp ℓ (proEtBaseChangeFst f U.unop).base.hom)
      naturality := fun U V i ↦ by
        ext s
        refine ULift.down_injective (Subtype.ext (ContinuousMap.ext fun x ↦ ?_))
        exact congrArg s.down.1 (congrArg (fun h ↦ h.base.hom x)
          (isPullback_proEtBaseChangeFst f i.unop).w.symm) }

end BaseChange

/-- The direct image of sheaves of `ℚ̄_ℓ`-modules along a morphism of schemes: its sections over a
weakly étale scheme `U` over `X` are the sections of the given sheaf over the base change of `U`. -/
noncomputable def AdicSheaf.pushforward : AdicSheaf ℓ Y ⥤ AdicSheaf ℓ X :=
  SheafOfModules.pushforward (coefficientMap ℓ f)

instance : (AdicSheaf.pushforward ℓ f).Additive where
  map_add := rfl

/-- The inverse image of sheaves of `ℚ̄_ℓ`-modules along a morphism of schemes, the left adjoint of
the direct image. -/
noncomputable def AdicSheaf.pullback : AdicSheaf ℓ X ⥤ AdicSheaf ℓ Y :=
  SheafOfModules.pullback (coefficientMap ℓ f)

/-- The inverse image is left adjoint to the direct image. -/
noncomputable def AdicSheaf.pullbackPushforwardAdjunction :
    AdicSheaf.pullback ℓ f ⊣ AdicSheaf.pushforward ℓ f :=
  SheafOfModules.pullbackPushforwardAdjunction _

/-- The bounded below derived category of sheaves of `ℚ̄_ℓ`-modules on a scheme.

See more: Bhatt and Scholze, The pro-étale topology for schemes, 6.8
Convention: all sheaves of modules on the pro-étale site are admitted, constructible or not. -/
abbrev AdicComplex (X : Scheme.{u}) := DerivedCategory.Plus (AdicSheaf ℓ X)

/-- The constant sheaf `ℚ̄_ℓ` on a scheme, as a complex in degree zero.

See more: Bhatt and Scholze, The pro-étale topology for schemes, 6.8 -/
noncomputable def AdicComplex.constant (X : Scheme.{u}) : AdicComplex ℓ X :=
  (DerivedCategory.Plus.singleFunctor (AdicSheaf ℓ X) 0).obj (SheafOfModules.unit _)

/-- The derived direct image along a morphism of schemes.

See more: Bhatt and Scholze, The pro-étale topology for schemes, 6.7 -/
noncomputable def AdicComplex.pushforward : AdicComplex ℓ Y ⥤ AdicComplex ℓ X :=
  (AdicSheaf.pushforward ℓ f).rightDerivedFunctorPlus

end ComparisonTheorems.GeometricCanonicalBasis
