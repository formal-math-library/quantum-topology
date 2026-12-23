import Canon.Lemmas.ClassicalLanglands.DerivedTensor.InducedComplex
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.StalkTorAssociator
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedExchange
import Canon.Lemmas.ClassicalLanglands.SixOperations.DerivedExchange

/-!
# The derived projection formula along a closed embedding

Along a closed embedding, for a map of bimodules bijective on stalks over a map of rings bijective
on stalks, the exchange map `T ⊗^L f_* K ⟶ f_* (T' ⊗^L K)` is invertible on every complex bounded
above. The complex is replaced by its resolution by induced modules: their direct images have
projective stalks, so both augmentations are quasi-isomorphisms. No flatness of the bimodules is
needed.

## Main results

* `ClassicalLanglands.RelativeBimodule.quasiIso_augmentation_pushforward`
* `ClassicalLanglands.RelativeBimodule.isIso_derivedTensorExchange_app_of_isClosedEmbedding`
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite HomologicalComplex₂

universe w₁ w₂ w₃ w₄ u

namespace ModuleCat

/-- A semilinear bijection over an isomorphism of rings keeps projectivity. -/
theorem projective_of_semilinear {A B : Type u} [Ring A] [Ring B] (σ : A ≃+* B)
    {M : ModuleCat.{u} A} {N : ModuleCat.{u} B} (e : N ≃+ M)
    (he : ∀ (a : A) (n : N), e (σ a • n) = a • e n) [Projective M] : Projective N := by
  have : RingHomInvPair σ.toRingHom σ.symm.toRingHom := RingHomInvPair.of_ringEquiv σ
  have : RingHomInvPair σ.symm.toRingHom σ.toRingHom := RingHomInvPair.of_ringEquiv σ.symm
  have : Module.Projective A M := (IsProjective.iff_projective M).2 ‹_›
  let l : M ≃ₛₗ[σ.toRingHom] N :=
    { e.symm with
      map_smul' := fun a m => e.symm_apply_eq.2
        ((congrArg (a • ·) (e.apply_symm_apply m).symm).trans (he a (e.symm m)).symm) }
  exact (IsProjective.iff_projective N).1 (Module.Projective.of_equiv l)

end ModuleCat

namespace ClassicalLanglands

open DerivedTensor (ringStalk stalkObj moduleStalk)

variable {X : TopCat.{u}} {k : Type u} [Field k]
  {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  (α : constRing X k ⟶ R.obj)

/-- A sheaf associated to a presheaf with split action has projective stalks. -/
theorem projective_moduleStalk_sheafification {M : PresheafOfModules.{u} R.obj}
    (hM : IsSplitEpi ((inducedAction α).app M)) (x : X) :
    Projective ((moduleStalk R.obj x).obj
      ((PresheafOfModules.sheafification (𝟙 R.obj)).obj M).val) := by
  obtain ⟨⟨s⟩⟩ := hM
  have := DerivedTensor.projective_moduleStalk_induced α M (y := x)
  have h₁ : Projective ((moduleStalk R.obj x).obj M) :=
    Retract.projective ⟨(moduleStalk R.obj x).map s.section_,
      (moduleStalk R.obj x).map ((inducedAction α).app M), by
        refine ((moduleStalk R.obj x).map_comp _ _).symm.trans ?_
        exact (congrArg (moduleStalk R.obj x).map s.id).trans ((moduleStalk R.obj x).map_id M)⟩
  let η := (PresheafOfModules.sheafificationAdjunction.{u} (𝟙 R.obj)).unit.app M
  have hi : IsIso ((moduleStalk R.obj x).map η) := by
    have hb := (ConcreteCategory.isIso_iff_bijective
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
        (CategoryTheory.toSheafify (Opens.grothendieckTopology X) M.presheaf))).1
      (TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x AddCommGrpCat.{u} M.presheaf)
    exact (ConcreteCategory.isIso_iff_bijective _).2 hb
  exact Projective.of_iso (@asIso _ _ _ _ ((moduleStalk R.obj x).map η) hi) h₁

namespace RelativeBimodule

variable {X Y : TopCat.{u}} {k : Type u} [Field k] {f : X ⟶ Y}
  {R S : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
  {R' S' : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {φ : R ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat.{u}
    (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R'}
  {ψ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat.{u}
    (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj S'}
  {w : f ≫ 𝟙 Y = 𝟙 X ≫ f} {T : RelativeBimodule (𝟙 Y) S.obj R.obj}
  {T' : RelativeBimodule (𝟙 X) S'.obj R'.obj} (θ : SquareHom φ.hom ψ.hom w T T')
  (α : constRing Y k ⟶ R.obj) (α' : constRing X k ⟶ R'.obj)

local instance directImage_additive₆ : (SheafOfModules.pushforward.{u} φ).Additive where
  map_add := rfl

local instance directImage_additive₇ : (SheafOfModules.pushforward.{u} ψ).Additive where
  map_add := rfl

omit [Field k] in
/-- The direct image of a module with projective stalks has projective stalks. -/
theorem projective_moduleStalk_pushforward (hf : Topology.IsClosedEmbedding f)
    (hR : ∀ x, Function.Bijective (scalarStalk φ.hom x)) (N : SheafOfModules.{u} R')
    (hN : ∀ x, Projective ((moduleStalk R'.obj x).obj N.val)) (y : Y) :
    Projective ((moduleStalk R.obj ((𝟙 Y : Y ⟶ Y) y)).obj
      ((SheafOfModules.pushforward.{u} φ).obj N).val) := by
  let M₀ := (PresheafOfModules.pushforward φ.hom).obj N.val
  show Projective ((moduleStalk R.obj ((𝟙 Y : Y ⟶ Y) y)).obj M₀)
  by_cases hy : y ∈ Set.range f
  · obtain ⟨x, rfl⟩ := hy
    let σ := RingEquiv.ofBijective (scalarStalk φ.hom x) (hR x)
    let e := AddEquiv.ofBijective (pushStalk φ.hom N.val x)
      (bijective_pushStalk hf.isInducing N.val x)
    exact @ModuleCat.projective_of_semilinear _ _ _ _ σ.symm _ _ e (fun b n =>
      (pushStalk_smul N.val (σ.symm b) n).trans
        (congrArg (fun c => c • e n) (σ.apply_symm_apply b))) (hN x)
  · have hz := isZero_stalk_pushforward f N.isSheaf hf.isClosed_range hy
    exact ⟨fun g e _ => ⟨0, ModuleCat.hom_ext (LinearMap.ext fun n => by
      have hn : n = 0 := ConcreteCategory.congr_hom (hz.eq_of_src (𝟙 _) 0) n
      rw [hn, map_zero, map_zero])⟩⟩

/-- On the resolution of a complex bounded above the augmentation after direct image along a
closed embedding is a quasi-isomorphism. -/
theorem quasiIso_augmentation_pushforward (hf : Topology.IsClosedEmbedding f)
    (hR : ∀ x, Function.Bijective (scalarStalk φ.hom x))
    (K : CochainComplex (SheafOfModules.{u} R') ℤ) {b : ℤ} (hK : ∀ p, b < p → IsZero (K.X p)) :
    QuasiIso ((tensorComplexAugmentation α T).app
      ((complexDirectImage φ).obj ((sheafResolution α').obj K))) := by
  refine quasiIso_tensorComplexAugmentation_app α T _ (b := b)
    (fun p hp => (SheafOfModules.pushforward.{u} φ).map_isZero
      (isZero_sheafResolution_X α' K hK p hp)) fun p => ?_
  obtain ⟨M, hM, ⟨e⟩⟩ := exists_sheafResolution_X_iso α' K p
  refine quasiIso_augmentation_of_iso α T ((SheafOfModules.pushforward.{u} φ).mapIso e) ?_
  refine (quasiIso_tensorResolutionAugmentation_iff α T _).2 fun y => ?_
  exact @IsTorAcyclicAt.of_projective _ _ _ _ _ T _ _ (projective_moduleStalk_pushforward (φ := φ)
    hf hR _ (projective_moduleStalk_sheafification α' hM) y)

variable [HasDerivedCategory.{w₁} (SheafOfModules.{u} R)]
  [HasDerivedCategory.{w₂} (SheafOfModules.{u} R')]
  [HasDerivedCategory.{w₃} (SheafOfModules.{u} S)]
  [HasDerivedCategory.{w₄} (SheafOfModules.{u} S')]
  {RF : DerivedCategory (SheafOfModules.{u} R') ⥤ DerivedCategory (SheafOfModules.{u} R)}
  (η : complexDirectImage φ ⋙ DerivedCategory.Q ⟶ DerivedCategory.Q ⋙ RF)
  {RF' : DerivedCategory (SheafOfModules.{u} S') ⥤ DerivedCategory (SheafOfModules.{u} S)}
  (η' : (SheafOfModules.pushforward.{u} ψ).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
    DerivedCategory.Q ⟶ DerivedCategory.Q ⋙ RF')
  (hη : ∀ I : CochainComplex (SheafOfModules.{u} R') ℤ, I.IsKInjective → IsIso (η.app I))
  (hφ : ∀ (U : Opens Y) (c : k),
    (φ.hom.app (op U)).hom ((α.app (op U)).hom c) =
      (α'.app (op ((Opens.map f).obj U))).hom c)
  (hf : Topology.IsClosedEmbedding f) (hR : ∀ x, Function.Bijective (scalarStalk φ.hom x))
  (hT : ∀ x, Function.Bijective (θ.stalkMap x)) [∀ K, IsIso (η.app K)] [∀ K, IsIso (η'.app K)]

include hf hR hT

/-- **The derived projection formula along a closed embedding**, on complexes bounded above. -/
theorem isIso_derivedTensorExchange_app_of_isClosedEmbedding
    (K : CochainComplex (SheafOfModules.{u} R') ℤ) {b : ℤ} (hK : ∀ p, b < p → IsZero (K.X p)) :
    IsIso ((derivedTensorExchange θ hφ η η' hη).app (DerivedCategory.Q.obj K)) := by
  have h := isIso_derivedTensorExchange_app_of_augmentation θ hφ η η' hη
    ((sheafResolution α').obj K)
    (quasiIso_tensorComplexAugmentation_app_sheafResolution α' T' K hK)
    (quasiIso_augmentation_pushforward α α' hf hR K hK)
    fun p => isIso_sheafExchange_of_isClosedEmbedding θ (((sheafResolution α').obj K).X p).isSheaf
      hf (fun x => (hR x).2) hT
  have := quasiIso_sheafResolutionAugmentation_app α' K hK
  have : IsIso (DerivedCategory.Q.map ((sheafResolutionAugmentation α').app K)) := inferInstance
  exact (NatTrans.isIso_app_iff_of_iso (derivedTensorExchange θ hφ η η' hη)
    (asIso (DerivedCategory.Q.map ((sheafResolutionAugmentation α').app K)))).1 h

end RelativeBimodule

end ClassicalLanglands
