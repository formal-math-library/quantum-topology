import Canon.AlgebraicGeometry.EtaleCohomology.Hypercohomology
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Iso
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

universe w w' v v' u u'

open CategoryTheory Limits MonoidalCategory DerivedCategory Abelian

namespace HypercohomologySanity

section Plumbing

variable (C : Type u) [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C]

/-- The integral tensor powers of the unit object: `𝟙^{⊗i} = 𝟙`. -/
abbrev unitPowers : IntTensorPowers (𝟙_ C) where
  pow _ := 𝟙_ C
  powZero := Iso.refl _
  powSucc _ := (λ_ (𝟙_ C)).symm

end Plumbing

section Hyper

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C] [HasExt.{w'} C]

/-- `ℍ^n(O, A) = Ext^n(O, A)` for `A` in degree `0`, through Mathlib's additive bijection. -/
theorem hypercohomology_single_zero (O A : C) (n : ℕ) :
    ∃ e : Ext.{w'} O A n ≃+ Hypercohomology O ((singleFunctor C 0).obj A) n,
      ∀ x, (e x : ShiftedHom ((singleFunctor C 0).obj O) ((singleFunctor C 0).obj A) (n : ℤ)) =
        x.hom :=
  ⟨Ext.homAddEquiv, fun _ => rfl⟩

/-- Milne's `ℍ^r(G, P[1]) = H^{r-1}(G, P)`: for `P` in degree `1`, `ℍ^{n+1}(O, P) ≃ Ext^n(O, P)`. -/
theorem hypercohomology_single_one (O P : C) (n : ℕ) :
    Nonempty (Hypercohomology O ((singleFunctor C 1).obj P) ((n : ℤ) + 1) ≃ Ext.{w'} O P n) :=
  ⟨((Iso.refl _).homCongr
      ((shiftFunctor (DerivedCategory C) ((n : ℤ) + 1)).mapIso
        (((singleFunctors C).shiftIso (-1) 1 0 (by norm_num)).app P).symm ≪≫
        ((shiftFunctorAdd' (DerivedCategory C) (-1) ((n : ℤ) + 1) n (by omega)).app _).symm)).trans
    Ext.homEquiv.symm⟩

end Hyper

section HyperInt

attribute [local instance] HasDerivedCategory.standard

/-- Over `ℤ`: `ℍ⁰(ℤ, ℤ) = Hom(ℤ, ℤ) ≅ ℤ`. -/
theorem hypercohomology_int_int_zero :
    Nonempty (Hypercohomology (ModuleCat.of ℤ ℤ)
      ((singleFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ)) 0 ≃+ ℤ) := by
  have := hasExt_of_hasDerivedCategory (C := ModuleCat.{0} ℤ)
  exact ⟨(Ext.homAddEquiv (n := 0)).symm.trans (Ext.addEquiv₀.trans
    (ModuleCat.homAddEquiv.trans (LinearMap.ringLmapEquivSelf ℤ ℤ ℤ).toAddEquiv))⟩

end HyperInt

section Pairing

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [HasDerivedCategory.{w'} D]
  (J : C ⥤ D) [J.Additive] [PreservesFiniteLimits J] [PreservesFiniteColimits J] (O : D)

/-- Pairing with the identity class of `Ext⁰(F, F)` is the identity of `ℍ^s_c(U, F)`. -/
theorem hyperExtPairing_id {F : DerivedCategory C} {s : ℤ}
    (b : Hypercohomology O (J.mapDerivedCategory.obj F) s) :
    hyperExtPairing J O (zero_add s) (ShiftedHom.mk₀ 0 rfl (𝟙 F)) b = b := by
  simp only [hyperExtPairing, AddMonoidHom.coe_mk, ZeroHom.coe_mk, ShiftedHom.map_mk₀,
    CategoryTheory.Functor.map_id, ShiftedHom.comp_mk₀_id]

/-- The pairing is associative: `⟨c ∘ a, b⟩ = ⟨c, ⟨a, b⟩⟩` (Yoneda products of hyper-Ext
classes). -/
theorem hyperExtPairing_comp {F G H : DerivedCategory C} {r t s m n : ℤ} (a : ShiftedHom F G r)
    (c : ShiftedHom G H t) (b : Hypercohomology O (J.mapDerivedCategory.obj F) s)
    (h₁ : r + s = m) (h₂ : t + m = n) :
    hyperExtPairing J O (show t + r + s = n by omega) (a.comp c rfl) b =
      hyperExtPairing J O h₂ c (hyperExtPairing J O h₁ a b) := by
  simp only [hyperExtPairing, AddMonoidHom.coe_mk, ZeroHom.coe_mk, ShiftedHom.map_comp]
  exact (ShiftedHom.comp_assoc _ _ _ h₁ rfl (by omega)).symm

/-- `α⁰` of the identity class of `Ext⁰(F, F)` is the trace itself. -/
theorem hyperExtDualityMap_id {T : Type*} [AddCommGroup T] {F : DerivedCategory C} {s : ℤ}
    (tr : Hypercohomology O (J.mapDerivedCategory.obj F) s →+ T) :
    hyperExtDualityMap J O (zero_add s) tr (ShiftedHom.mk₀ 0 rfl (𝟙 F)) = tr :=
  AddMonoidHom.ext fun b => by
    simp only [hyperExtDualityMap, AddMonoidHom.compr₂_apply, hyperExtPairing_id]

/-- `α` is contravariant: `α(c ∘ a) = α(c) ∘ ⟨a, -⟩`. -/
theorem hyperExtDualityMap_comp {T : Type*} [AddCommGroup T] {F G H : DerivedCategory C}
    {r t s m n : ℤ} (a : ShiftedHom F G r) (c : ShiftedHom G H t) (h₁ : r + s = m)
    (h₂ : t + m = n) (tr : Hypercohomology O (J.mapDerivedCategory.obj H) n →+ T) :
    hyperExtDualityMap (F := F) J O (show t + r + s = n by omega) tr (a.comp c rfl) =
      (hyperExtDualityMap J O h₂ tr c).comp (hyperExtPairing J O h₁ a) :=
  AddMonoidHom.ext fun b => by
    simp only [hyperExtDualityMap, AddMonoidHom.compr₂_apply, AddMonoidHom.comp_apply,
      hyperExtPairing_comp J O a c b h₁ h₂]

end Pairing

section Model

/-- The fractional ideal `2^i ℤ ⊂ ℚ`, as a `ℤ`-module. -/
abbrev twoPow (i : ℤ) : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ℤ ∙ ((2 : ℚ) ^ i))

/-- `ℤ ≃ 2^i ℤ`, `n ↦ n 2^i`. -/
noncomputable def twoPowEquiv (i : ℤ) : ℤ ≃ₗ[ℤ] (ℤ ∙ ((2 : ℚ) ^ i)) :=
  LinearEquiv.toSpanNonzeroSingleton ℤ ℚ _ (zpow_ne_zero i two_ne_zero)

/-- The integral tensor powers `(2ℤ)^{⊗i} = 2^i ℤ ⊂ ℚ` of the ideal `I = 2ℤ` (as the fractional
ideal `2^1 ℤ`): `2^0 ℤ = ℤ`, and `2^{i+1} ℤ ≅ 2^i ℤ ⊗ 2ℤ` is inverse to multiplication
`x ⊗ y ↦ x y` (`twoPowers_powSucc_inv_tmul`), not a unitor. -/
noncomputable def twoPowers : IntTensorPowers (twoPow 1) where
  pow := twoPow
  powZero := (twoPowEquiv 0).symm.toModuleIso
  powSucc i := ((twoPowEquiv (i + 1)).symm ≪≫ₗ (TensorProduct.lid ℤ ℤ).symm ≪≫ₗ
    TensorProduct.congr (twoPowEquiv i) (twoPowEquiv 1)).toModuleIso

/-- The model's `I^{⊗i} ⊗ I ≅ I^{⊗(i+1)}` is multiplication of fractional ideals:
`x ⊗ y ↦ x y ∈ 2^{i+1} ℤ` for `x ∈ 2^i ℤ`, `y ∈ 2ℤ`. -/
theorem twoPowers_powSucc_inv_tmul (i : ℤ) (x : ℤ ∙ ((2 : ℚ) ^ i))
    (y : ℤ ∙ ((2 : ℚ) ^ (1 : ℤ))) :
    Subtype.val (p := (· ∈ ℤ ∙ ((2 : ℚ) ^ (i + 1))))
      ((twoPowers.powSucc i).inv.hom (x ⊗ₜ[ℤ] y)) = (x : ℚ) * (y : ℚ) := by
  obtain ⟨a, rfl⟩ := (twoPowEquiv i).surjective x
  obtain ⟨b, rfl⟩ := (twoPowEquiv 1).surjective y
  change ((twoPowEquiv (i + 1) (TensorProduct.lid ℤ ℤ
    ((TensorProduct.congr (twoPowEquiv i) (twoPowEquiv 1)).symm
      (twoPowEquiv i a ⊗ₜ[ℤ] twoPowEquiv 1 b))) : ℤ ∙ ((2 : ℚ) ^ (i + 1))) : ℚ) = _
  rw [TensorProduct.congr_symm_tmul, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply,
    TensorProduct.lid_tmul]
  simp only [twoPowEquiv, LinearEquiv.toSpanNonzeroSingleton_apply, smul_eq_mul, zsmul_eq_mul,
    zpow_add_one₀ (two_ne_zero' ℚ), zpow_one, Int.cast_mul]
  ring

/-- The unit object of `ℤ`-modules has integral tensor powers (the degenerate case: every power
is `𝟙` and `𝟙^{⊗(i+1)} ≅ 𝟙^{⊗i} ⊗ 𝟙` is the left unitor). -/
def unitPowersInt : IntTensorPowers (𝟙_ (ModuleCat.{0} ℤ)) :=
  unitPowers _

end Model

section Eta

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C]

/-- A zero object has no integral tensor powers unless `𝟙` is zero: `𝟙 ≅ I^{⊗-1} ⊗ 0 ≅ 0`. -/
theorem isEmpty_intTensorPowers_of_isZero (h1 : ¬ IsZero (𝟙_ C)) {Z : C} (hZ : IsZero Z) :
    IsEmpty (IntTensorPowers Z) := by
  refine ⟨fun P => h1 ?_⟩
  have hT : IsZero (P.pow (-1) ⊗ Z) := by
    rw [IsZero.iff_id_eq_zero, ← MonoidalCategory.whiskerLeft_id, hZ.eq_of_src (𝟙 Z) 0,
      MonoidalPreadditive.whiskerLeft_zero]
  exact hT.of_iso (P.powZero.symm ≪≫ eqToIso (congrArg P.pow (by norm_num : (0 : ℤ) = -1 + 1)) ≪≫
    P.powSucc (-1))

variable [HasPullbacks C] {I : C} (ι : I ⟶ 𝟙_ C) (P : IntTensorPowers I) (K : CochainComplex C ℤ)
  (hK : K.IsIdealTorsionFree ι) [∀ i, (tensorLeft (P.pow i)).PreservesMonomorphisms]

/-- The defining square of Definition 6.2: the differential of `η_I K` followed by the inclusion
`(η_I K)^{i+1} ⊆ I^{⊗(i+1)} ⊗ K^{i+1}` is `v ↦ v` through `I^{⊗i} ⊗ I ≅ I^{⊗(i+1)}`. -/
theorem etaIdeal_d_fst (i : ℤ) :
    (CochainComplex.etaIdeal ι P K hK).d i (i + 1) ≫
      pullback.fst (P.pow (i + 1) ◁ K.d (i + 1) (i + 1 + 1))
        (P.pow (i + 1) ◁ CochainComplex.idealMul ι K (i + 1 + 1)) =
      pullback.snd (P.pow i ◁ K.d i (i + 1)) (P.pow i ◁ CochainComplex.idealMul ι K (i + 1)) ≫
        (α_ _ _ _).inv ≫ (P.powSucc i).inv ▷ K.X (i + 1) := by
  simp only [CochainComplex.etaIdeal, CochainComplex.of_d, pullback.lift_fst]

/-- `(η_I K)^i` is a subobject of `I^{⊗i} ⊗ K^i`. -/
theorem etaIdeal_X_mono_fst (i : ℤ) :
    @Mono _ _ ((CochainComplex.etaIdeal ι P K hK).X i) (P.pow i ⊗ K.X i)
      (pullback.fst (P.pow i ◁ K.d i (i + 1)) (P.pow i ◁ CochainComplex.idealMul ι K (i + 1))) := by
  have := hK (i + 1)
  have : Mono (P.pow i ◁ CochainComplex.idealMul ι K (i + 1)) :=
    (tensorLeft (P.pow i)).map_mono _
  exact (inferInstance : Mono (pullback.fst (P.pow i ◁ K.d i (i + 1))
    (P.pow i ◁ CochainComplex.idealMul ι K (i + 1))))

/-- Where `d^i = 0` the condition `dx ∈ I·K^{i+1}` is vacuous: `(η_I K)^i = I^{⊗i} ⊗ K^i`. -/
theorem etaIdeal_X_isIso_fst_of_d_eq_zero (i : ℤ) (h : K.d i (i + 1) = 0) :
    @IsIso _ _ ((CochainComplex.etaIdeal ι P K hK).X i) (P.pow i ⊗ K.X i)
      (pullback.fst (P.pow i ◁ K.d i (i + 1)) (P.pow i ◁ CochainComplex.idealMul ι K (i + 1))) := by
  have := hK (i + 1)
  have : Mono (P.pow i ◁ CochainComplex.idealMul ι K (i + 1)) :=
    (tensorLeft (P.pow i)).map_mono _
  suffices H : IsIso (pullback.fst (P.pow i ◁ K.d i (i + 1))
      (P.pow i ◁ CochainComplex.idealMul ι K (i + 1))) from H
  have hs : pullback.snd (P.pow i ◁ K.d i (i + 1))
      (P.pow i ◁ CochainComplex.idealMul ι K (i + 1)) = 0 := by
    rw [← cancel_mono (P.pow i ◁ CochainComplex.idealMul ι K (i + 1)), zero_comp,
      ← pullback.condition]
    exact (congrArg (pullback.fst (P.pow i ◁ K.d i (i + 1))
      (P.pow i ◁ CochainComplex.idealMul ι K (i + 1)) ≫ ·)
        (by rw [h, MonoidalPreadditive.whiskerLeft_zero])).trans comp_zero
  let l : P.pow i ⊗ K.X i ⟶ pullback (P.pow i ◁ K.d i (i + 1))
      (P.pow i ◁ CochainComplex.idealMul ι K (i + 1)) :=
    pullback.lift (𝟙 _) 0 (by rw [h, MonoidalPreadditive.whiskerLeft_zero, comp_zero, zero_comp])
  refine ⟨⟨l, ?_, by rw [pullback.lift_fst]⟩⟩
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, Category.comp_id, Category.id_comp]
  · rw [hs, comp_zero, comp_zero]

/-- BMS 6.2: `η_I K` is again `I`-torsion-free, in a braided category (the twist `I^{⊗i} ⊗ -` is
on the left, and moving `I` past `I^{⊗i}` uses the braiding). -/
theorem etaIdeal_isIdealTorsionFree [BraidedCategory C] :
    (CochainComplex.etaIdeal ι P K hK).IsIdealTorsionFree ι := by
  intro i
  show Mono (ι ▷ _ ≫ (λ_ _).hom)
  have := hK i
  have := hK (i + 1)
  have : Mono (P.pow i ◁ CochainComplex.idealMul ι K (i + 1)) :=
    (tensorLeft (P.pow i)).map_mono _
  have : Mono (P.pow i ◁ CochainComplex.idealMul ι K i) := (tensorLeft (P.pow i)).map_mono _
  let f := pullback.fst (P.pow i ◁ K.d i (i + 1)) (P.pow i ◁ CochainComplex.idealMul ι K (i + 1))
  let e : P.pow (0 + 1) ≅ I := P.powSucc 0 ≪≫ whiskerRightIso P.powZero I ≪≫ λ_ I
  have : Mono (P.pow (0 + 1) ◁ f) := (tensorLeft (P.pow (0 + 1))).map_mono f
  have hIf : Mono (I ◁ f) := by
    have h : I ◁ f = e.inv ▷ _ ≫ P.pow (0 + 1) ◁ f ≫ e.hom ▷ _ := by
      rw [← whisker_exchange_assoc, ← comp_whiskerRight, e.inv_hom_id, id_whiskerRight,
        Category.comp_id]
    rw [h]
    infer_instance
  have hbr : ι ▷ (P.pow i ⊗ K.X i) ≫ (λ_ _).hom = (α_ _ _ _).inv ≫ (β_ I (P.pow i)).hom ▷ K.X i ≫
      (α_ _ _ _).hom ≫ P.pow i ◁ CochainComplex.idealMul ι K i := by
    rw [CochainComplex.idealMul, whiskerLeft_comp, ← associator_naturality_middle_assoc,
      ← comp_whiskerRight_assoc, ← BraidedCategory.braiding_naturality_left,
      comp_whiskerRight_assoc, ← associator_inv_naturality_left_assoc, braiding_tensorUnit_left]
    congr 1
    monoidal
  have hsq : (ι ▷ _ ≫ (λ_ _).hom) ≫ f = I ◁ f ≫ ι ▷ (P.pow i ⊗ K.X i) ≫ (λ_ _).hom := by
    rw [Category.assoc, ← leftUnitor_naturality, whisker_exchange_assoc]
  have : Mono ((ι ▷ _ ≫ (λ_ _).hom) ≫ f) := by
    rw [hsq, hbr]
    infer_instance
  exact @mono_of_mono _ _ _ _ _ _ f this

/-- For the unit ideal `𝟙 : 𝟙 ⟶ 𝟙` with powers `𝟙^{⊗i} = 𝟙`, `η_𝟙 K ≅ K` as complexes: the
components are `(η_𝟙 K)^i = 𝟙 ⊗ K^i ≅ K^i` (the condition `dx ∈ 𝟙·K^{i+1}` is vacuous), and
the differential `(w, v) ↦ (v, 0)` is carried to `d_K`. -/
theorem etaIdeal_unit_iso (K : CochainComplex C ℤ) (hK : K.IsIdealTorsionFree (𝟙 (𝟙_ C)))
    [∀ i, (tensorLeft ((unitPowers C).pow i)).PreservesMonomorphisms] :
    Nonempty (CochainComplex.etaIdeal (𝟙 (𝟙_ C)) (unitPowers C) K hK ≅ K) := by
  have hI : ∀ n, IsIso (CochainComplex.idealMul (𝟙 (𝟙_ C)) K n) := fun n => by
    rw [CochainComplex.idealMul, id_whiskerRight, Category.id_comp]
    infer_instance
  have hfst : ∀ i : ℤ, IsIso (pullback.fst ((unitPowers C).pow i ◁ K.d i (i + 1))
      ((unitPowers C).pow i ◁ CochainComplex.idealMul (𝟙 (𝟙_ C)) K (i + 1))) := fun i => by
    have := hI (i + 1)
    infer_instance
  refine ⟨HomologicalComplex.Hom.isoOfComponents (fun i =>
    @asIso _ _ _ _ (pullback.fst ((unitPowers C).pow i ◁ K.d i (i + 1))
      ((unitPowers C).pow i ◁ CochainComplex.idealMul (𝟙 (𝟙_ C)) K (i + 1))) (hfst i) ≪≫
      λ_ (K.X i)) ?_⟩
  rintro i _ rfl
  change (pullback.fst _ _ ≫ (λ_ (K.X i)).hom) ≫ K.d i (i + 1) =
    (CochainComplex.etaIdeal (𝟙 (𝟙_ C)) (unitPowers C) K hK).d i (i + 1) ≫
      (pullback.fst _ _ ≫ (λ_ (K.X (i + 1))).hom)
  simp only [Category.assoc]
  have hd : (CochainComplex.etaIdeal (𝟙 (𝟙_ C)) (unitPowers C) K hK).d i (i + 1) ≫
      pullback.fst ((unitPowers C).pow (i + 1) ◁ K.d (i + 1) (i + 1 + 1))
        ((unitPowers C).pow (i + 1) ◁ CochainComplex.idealMul (𝟙 (𝟙_ C)) K (i + 1 + 1)) =
      pullback.snd ((unitPowers C).pow i ◁ K.d i (i + 1))
          ((unitPowers C).pow i ◁ CochainComplex.idealMul (𝟙 (𝟙_ C)) K (i + 1)) ≫
        (α_ _ _ _).inv ≫ ((unitPowers C).powSucc i).inv ▷ K.X (i + 1) := by
    simp only [CochainComplex.etaIdeal, CochainComplex.of_d, pullback.lift_fst]
  refine Eq.trans ?_ ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ (λ_ (K.X (i + 1))).hom) hd)).symm
  rw [← leftUnitor_naturality, reassoc_of% pullback.condition]
  simp only [CochainComplex.idealMul, id_whiskerRight, Category.id_comp, Iso.symm_inv,
    leftUnitor_naturality, leftUnitor_tensor_hom, Category.assoc]
  exact ((Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _))).symm

end Eta

end HypercohomologySanity
