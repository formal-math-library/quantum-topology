import Canon.Lemmas.Algebra.Homology.TotalisationQuasiIso
import Canon.Lemmas.Algebra.Homology.TotalisationTermwise
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.Derived
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.StalkColimits
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.TensorHomSheaf
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.Grp.ZModuleEquivalence

/-!
# The derived tensor product with an exact tensor product

If `M ↦ T ⊗ M` is exact on sheaves of modules, its resolutions are quasi-isomorphisms on every
module, and their totalisations on every complex, with no bound: so the derived tensor product is
this exact functor on the whole derived category.

## Main results

* `ClassicalLanglands.RelativeBimodule.quasiIso_tensorResolutionAugmentation_app_of_exact`
* `ClassicalLanglands.RelativeBimodule.derivedTensorIsoOfExact`
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite

universe w w' u

namespace CategoryTheory.Abelian.LeftResolution

variable {A : Type*} [Category A] [Abelian A] (Λ : LeftResolution (𝟭 A))

/-- If the functor of a left resolution keeps monomorphisms, so do the terms of the resolution. -/
theorem mono_chainComplexMap_f (hF : Λ.F.PreservesMonomorphisms) {M N : A} (g : M ⟶ N) [Mono g]
    (n : ℕ) : Mono ((Λ.chainComplexMap g).f n) := by
  induction n with
  | zero =>
    rw [chainComplexMap_f_0]
    infer_instance
  | succ n ih =>
    obtain _ | n := n
    · rw [chainComplexMap_f_1]
      have : Mono (Λ.F.map g) := inferInstance
      infer_instance
    · rw [chainComplexMap_f_succ_succ]
      infer_instance

/-- If the functor of a left resolution keeps monomorphisms, so does the resolution followed by a
functor that keeps them. -/
theorem preservesMonomorphisms_extendedResolution (hF : Λ.F.PreservesMonomorphisms) {B : Type*}
    [Category B] [Abelian B] (H : A ⥤ B) [H.Additive] [H.PreservesMonomorphisms] :
    (Λ.extendedResolution H).PreservesMonomorphisms := by
  refine ⟨fun g _ => HomologicalComplex.mono_of_mono_f _ fun q => ?_⟩
  have : Mono ((HomologicalComplex.extendMap (Λ.chainComplexMap g)
      ComplexShape.embeddingDownNat).f q) := by
    by_cases hq : ∃ n, ComplexShape.embeddingDownNat.f n = q
    · obtain ⟨n, hn⟩ := hq
      have := Λ.mono_chainComplexMap_f hF g n
      rw [HomologicalComplex.extendMap_f _ _ hn]
      infer_instance
    · exact (HomologicalComplex.isZero_extend_X _ _ q fun n hn => hq ⟨n, hn⟩).mono _
  exact H.map_mono
    ((HomologicalComplex.extendMap (Λ.chainComplexMap g) ComplexShape.embeddingDownNat).f q)

/-- An exact functor applied to the augmented resolution gives a quasi-isomorphism. -/
theorem quasiIso_mapAugmentation_app {B : Type*} [Category B] [Abelian B] (H : A ⥤ B) [H.Additive]
    [H.PreservesHomology] (M : A) : QuasiIso ((Λ.mapAugmentation H).app M) := by
  have := Λ.quasiIso_extendAugmentation_app M
  rw [mapAugmentation, NatTrans.comp_app, Functor.whiskerRight_app]
  infer_instance

end CategoryTheory.Abelian.LeftResolution

namespace HomologicalComplex₂

open ComplexShape in
/-- The quasi-isomorphism of totalisations for preadditive structures equal to those of the abelian
structures. -/
theorem quasiIso_totalisationMap_app_of_preadditive_eq {A : Type*} [Category A]
    {pA : Preadditive A} {B : Type*} [Category B] {pB : Preadditive B} (aA : Abelian A)
    (aB : Abelian B) (hA : pA = aA.toPreadditive) (hB : pB = aB.toPreadditive)
    {R : Type w} [Ring R]
    [∀ L : HomologicalComplex₂ (ModuleCat.{w'} R) (up ℤ) (up ℤ), L.HasTotal (up ℤ)]
    [∀ L : HomologicalComplex₂ B (up ℤ) (up ℤ), L.HasTotal (up ℤ)] [CategoryWithHomology B]
    {σ : Type*} {G : σ → B ⥤ ModuleCat.{w'} R} [∀ i, (G i).Additive]
    [∀ i, PreservesFiniteLimits (G i)] [∀ i, PreservesFiniteColimits (G i)]
    [∀ (i : σ) (J : Type), PreservesColimitsOfShape (Discrete J) (G i)]
    (hG : JointlyReflectIsomorphisms G) {Ψ Ψ' : A ⥤ CochainComplex B ℤ}
    [Ψ.PreservesZeroMorphisms] [Ψ'.PreservesZeroMorphisms] [Ψ.PreservesMonomorphisms]
    [Ψ'.PreservesMonomorphisms] (τ : Ψ ⟶ Ψ') (h : ∀ M, QuasiIso (τ.app M))
    (K : CochainComplex A ℤ) : QuasiIso ((totalisationMap τ).app K) := by
  subst hA hB
  exact quasiIso_totalisationMap_app_of_jointlyReflect hG τ h K

open ComplexShape in
/-- The totalised transformation is a quasi-isomorphism on every complex. -/
def IsQuasiIsoTotalised {A : Type*} [Category A] {pA : Preadditive A} {B : Type*} [Category B]
    {pB : Preadditive B} [CategoryWithHomology B]
    [∀ L : HomologicalComplex₂ B (up ℤ) (up ℤ), L.HasTotal (up ℤ)]
    {Φ Φ' : A ⥤ CochainComplex B ℤ} [Φ.PreservesZeroMorphisms] [Φ'.PreservesZeroMorphisms]
    (τ : Φ ⟶ Φ') : Prop :=
  ∀ L, QuasiIso ((totalisationMap τ).app L)

open ComplexShape in
/-- A totalisation naturally quasi-isomorphic to a functor in degree zero is that functor applied
termwise, in the derived category. -/
def derivedTotalisationIsoOfIsQuasiIso {A : Type*} [Category A] [Abelian A] {B : Type*}
    [Category B] [Abelian B] [∀ L : HomologicalComplex₂ B (up ℤ) (up ℤ), L.HasTotal (up ℤ)]
    [HasDerivedCategory.{w} A] [HasDerivedCategory.{w'} B] {Φ : A ⥤ CochainComplex B ℤ} [Φ.Additive]
    (G : A ⥤ B) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (τ : Φ ⟶ G ⋙ HomologicalComplex.single B (up ℤ) 0) (hτ : IsQuasiIsoTotalised τ)
    (h : (HomologicalComplex.quasiIso A (up ℤ)).IsInvertedBy
      (totalisation Φ ⋙ DerivedCategory.Q)) :
    derivedTotalisation Φ h ≅ G.mapDerivedCategory :=
  derivedTotalisationIsoMap G τ hτ h

end HomologicalComplex₂

namespace ClassicalLanglands.RelativeBimodule

variable {X Y : TopCat.{u}} {k : Type u} [Field k] {f : X ⟶ Y}
  {S : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}} (α : constRing Y k ⟶ R.obj)
  (T : RelativeBimodule f S.obj R.obj)

instance : T.sheafTensorOnSheaves.IsLeftAdjoint := T.sheafTensorAdjunction.isLeftAdjoint

variable [PreservesFiniteLimits T.sheafTensorOnSheaves]

/-- Tensoring presheaves with `T` is exact if tensoring sheaves is. -/
theorem preservesHomology_sheafTensor_of_exact : T.sheafTensor.PreservesHomology := by
  have : PreservesFiniteColimits T.sheafTensorOnSheaves := inferInstance
  have := comp_preservesFiniteLimits (PresheafOfModules.sheafification.{u} (𝟙 R.obj))
    T.sheafTensorOnSheaves
  have := comp_preservesFiniteColimits (PresheafOfModules.sheafification.{u} (𝟙 R.obj))
    T.sheafTensorOnSheaves
  have e : PresheafOfModules.sheafification (𝟙 R.obj) ⋙ T.sheafTensorOnSheaves ≅ T.sheafTensor :=
    T.tensorSheafifyIso
  have : PreservesFiniteLimits T.sheafTensor := preservesFiniteLimits_of_natIso e
  have : PreservesFiniteColimits T.sheafTensor := preservesFiniteColimits_of_natIso e
  infer_instance

/-- The augmentation is a quasi-isomorphism on every module if tensoring is exact. -/
theorem quasiIso_tensorResolutionAugmentation_app_of_exact (M : SheafOfModules.{u} R) :
    QuasiIso ((tensorResolutionAugmentation α T).app M) :=
  have := T.preservesHomology_sheafTensor_of_exact
  (inducedResolution α).quasiIso_mapAugmentation_app T.sheafTensor ((SheafOfModules.forget R).obj M)

/-- The terms of the tensored resolution keep monomorphisms if tensoring is exact. -/
theorem preservesMonomorphisms_tensorResolution_of_exact :
    (tensorResolution α T).PreservesMonomorphisms := by
  have := T.preservesHomology_sheafTensor_of_exact
  have : (induced α).PreservesHomology :=
    DerivedTensor.preservesHomology_restrictScalars_tensor (scalarBimodule α) α
  have := (inducedResolution α).preservesMonomorphisms_extendedResolution
    (inferInstanceAs (induced α).PreservesMonomorphisms) T.sheafTensor
  exact Functor.preservesMonomorphisms_comp (SheafOfModules.forget R)
    ((inducedResolution α).extendedResolution T.sheafTensor)

instance additive_inv_forgetToAb : (forget₂ (ModuleCat.{u} ℤ) AddCommGrpCat.{u}).inv.Additive :=
  Functor.additive_of_preserves_binary_products _

/-- The stalk at a point, with values in `ℤ`-modules. -/
abbrev stalkModule (x : X) : SheafOfModules.{u} S ⥤ ModuleCat.{u} ℤ :=
  SheafOfModules.stalkAb S x ⋙ (forget₂ (ModuleCat.{u} ℤ) AddCommGrpCat.{u}).inv

theorem jointlyReflectIsomorphisms_stalkModule :
    JointlyReflectIsomorphisms (stalkModule (S := S)) where
  isIso {M N} g h := SheafOfModules.isIso_of_stalkAb g fun x => by
    have : IsIso ((forget₂ (ModuleCat.{u} ℤ) AddCommGrpCat.{u}).inv.map
      ((SheafOfModules.stalkAb S x).map g)) := h x
    exact isIso_of_reflects_iso _ (forget₂ (ModuleCat.{u} ℤ) AddCommGrpCat.{u}).inv

/-- The augmentation is a quasi-isomorphism on every complex if tensoring is exact. -/
theorem quasiIso_totalisationMap_tensorResolutionAugmentation_of_exact
    (K : CochainComplex (SheafOfModules.{u} R) ℤ) :
    QuasiIso ((HomologicalComplex₂.totalisationMap (tensorResolutionAugmentation α T)).app K) := by
  have := preservesMonomorphisms_tensorResolution_of_exact α T
  have (x : X) : PreservesColimitsOfSize.{0, 0} (stalkModule (S := S) x) :=
    have := SheafOfModules.preservesColimitsOfSize_stalkAb (R := S) x
    have := preservesColimitsOfSize_shrink.{0, u, 0, u} (SheafOfModules.stalkAb S x)
    inferInstance
  exact HomologicalComplex₂.quasiIso_totalisationMap_app_of_preadditive_eq
    (A := SheafOfModules.{u} R) (B := SheafOfModules.{u} S)
    (pA := @SheafOfModules.instPreadditive _ _ _ R)
    (pB := @SheafOfModules.instPreadditive _ _ _ S) inferInstance inferInstance rfl rfl
    jointlyReflectIsomorphisms_stalkModule _
    (quasiIso_tensorResolutionAugmentation_app_of_exact α T) K

/-- The totalised augmentation is a quasi-isomorphism if tensoring is exact. -/
theorem isQuasiIsoTotalised_of_exact :
    HomologicalComplex₂.IsQuasiIsoTotalised (tensorResolutionAugmentation α T) := fun L =>
  quasiIso_totalisationMap_tensorResolutionAugmentation_of_exact α T L

variable [HasDerivedCategory.{w'} (SheafOfModules.{u} R)]
  [HasDerivedCategory.{w} (SheafOfModules.{u} S)]

/-- **If tensoring with `T` is exact, the derived tensor product is the tensor product.** -/
def derivedTensorIsoOfExact :
    derivedTensor α T ≅ T.sheafTensorOnSheaves.mapDerivedCategory :=
  HomologicalComplex₂.derivedTotalisationIsoOfIsQuasiIso T.sheafTensorOnSheaves
    (tensorResolutionAugmentation α T) (isQuasiIsoTotalised_of_exact α T) _

end ClassicalLanglands.RelativeBimodule
