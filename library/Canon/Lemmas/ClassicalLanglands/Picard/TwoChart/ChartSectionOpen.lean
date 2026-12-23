import Canon.Lemmas.ClassicalLanglands.Picard.NearPrime
import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.ChartSectionBaseChange
import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.Euler
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Having a chart section is an open condition

If the pullback of a bundle to a field has a chart section, so has its pullback to every algebra
in which a suitable element, non-zero in the field, is invertible.
-/

open Polynomial
open scoped TensorProduct

universe u

namespace ClassicalLanglands.Picard

/-- A quotient of the functions on a chart over `R` in which the multiples of the coordinate vanish
is finite over `R`. -/
theorem finite_quotient_of_coord_mem {k : Type u} [Field k] {A : Type u} [CommRing A] [IsDomain A]
    [Algebra k A] {t : A} (hfin : (aeval t : k[X] →ₐ[k] A).toRingHom.Finite)
    (ht : Transcendental k t) {R : Type u} [CommRing R] [Algebra k R]
    (N : Submodule R (R ⊗[k] A)) (hN : ∀ a, a * ((1 : R) ⊗ₜ[k] t) ∈ N) :
    Module.Finite R ((R ⊗[k] A) ⧸ N) := by
  let := (aeval (R := R) ((1 : R) ⊗ₜ[k] t)).toRingHom.toAlgebra
  obtain ⟨n, ⟨basis⟩⟩ := exists_basis_aeval_tensor hfin ht R
  refine Module.finite_def.2 ⟨(Set.finite_range (N.mkQ ∘ basis)).toFinset,
    eq_top_iff.2 fun q _ ↦ ?_⟩
  rw [Set.Finite.coe_toFinset]
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
  rw [← basis.sum_repr x, map_sum]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  obtain ⟨g, hg⟩ : X ∣ basis.repr x i - Polynomial.C ((basis.repr x i).coeff 0) := by
    simp [X_dvd_iff]
  have h : basis.repr x i • basis i - (basis.repr x i).coeff 0 • basis i ∈ N := by
    have h0 : (basis.repr x i).coeff 0 • basis i =
        Polynomial.C ((basis.repr x i).coeff 0) • basis i := by
      rw [Algebra.smul_def, Algebra.smul_def]
      congr 1
      exact (aeval_C ((1 : R) ⊗ₜ[k] t) _).symm
    rw [h0, ← sub_smul, hg, Algebra.smul_def,
      show algebraMap R[X] (R ⊗[k] A) (X * g) = aeval ((1 : R) ⊗ₜ[k] t) (X * g) from rfl,
      map_mul, aeval_X, mul_assoc, mul_comm]
    exact hN _
  rw [(Submodule.Quotient.eq N).2 h |> fun e ↦ show N.mkQ _ = N.mkQ _ from e, _root_.map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

namespace TwoChartCurve.Bundle

attribute [local instance] chartAlgebra smulCommClass_chart

variable {k : Type u} [Field k] {C : TwoChartCurve k} {ι : Type u} [Fintype ι] {b : ι → C.A}

/-- Near the point of the field `K` over `R`, pullbacks of `L` have chart sections. -/
def HasChartSectionNear {R : Type u} [CommRing R] [Algebra k R] (L : C.Bundle R)
    (K : Type u) [Field K] [Algebra R K] (b : ι → C.A) : Prop :=
  ∃ r, algebraMap R K r ≠ 0 ∧ ∀ (S : Type u) [CommRing S] [Algebra k S] [Algebra R S]
    [IsScalarTower k R S], IsUnit (algebraMap R S r) →
      ∃ c, (L.baseChange S).IsChartSection c b

variable {K : Type u} [Field K] [Algebra k K]
  {R : Type u} [CommRing R] [Algebra k R] [Algebra R K] [IsScalarTower k R K]
  {L : C.Bundle R}

/-- It suffices to find chart sections after inverting an element that is non-zero in the field. -/
theorem hasChartSectionNear_of_away {r₁ : R} (h₁ : algebraMap R K r₁ ≠ 0)
    (hfield : ∃ c, (L.baseChange K).IsChartSection c b)
    (h : ∀ [Algebra (Localization.Away r₁) K] [IsScalarTower R (Localization.Away r₁) K]
      [IsScalarTower k (Localization.Away r₁) K],
      (∃ c, ((L.baseChange (Localization.Away r₁)).baseChange K).IsChartSection c b) →
      HasChartSectionNear (L.baseChange (Localization.Away r₁)) K b) :
    HasChartSectionNear L K b := by
  let R₁ := Localization.Away r₁
  let : Algebra R₁ K :=
    (IsLocalization.Away.lift r₁ (isUnit_iff_ne_zero.2 h₁) : R₁ →+* K).toAlgebra
  have : IsScalarTower R R₁ K :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (IsLocalization.Away.lift_eq r₁ _ x).symm
  have : IsScalarTower k R₁ K := IsScalarTower.of_algebraMap_eq fun x ↦ by
    rw [IsScalarTower.algebraMap_apply k R K, IsScalarTower.algebraMap_apply k R R₁,
      ← IsScalarTower.algebraMap_apply R R₁ K]
  obtain ⟨c, hc⟩ := hfield
  obtain ⟨r₂, hr₂, hS⟩ := h ⟨_, hc.map (L.baseChangeBaseChange R₁ K).symm⟩
  obtain ⟨⟨a, _, n, rfl⟩, ha⟩ := IsLocalization.surj (Submonoid.powers r₁) r₂
  have haK : algebraMap R K a = algebraMap R₁ K r₂ * algebraMap R K r₁ ^ n := by
    rw [IsScalarTower.algebraMap_apply R R₁ K, IsScalarTower.algebraMap_apply R R₁ K r₁, ← ha,
      map_mul, map_pow, map_pow]
  refine ⟨r₁ * a, by rw [map_mul, haK]; exact mul_ne_zero h₁ (mul_ne_zero hr₂ (pow_ne_zero _ h₁)),
    fun S _ _ _ _ hu ↦ ?_⟩
  rw [map_mul, IsUnit.mul_iff] at hu
  let : Algebra R₁ S := (IsLocalization.Away.lift r₁ hu.1 : R₁ →+* S).toAlgebra
  have : IsScalarTower R R₁ S :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (IsLocalization.Away.lift_eq r₁ _ x).symm
  have : IsScalarTower k R₁ S := IsScalarTower.of_algebraMap_eq fun x ↦ by
    rw [IsScalarTower.algebraMap_apply k R S, IsScalarTower.algebraMap_apply k R R₁,
      ← IsScalarTower.algebraMap_apply R R₁ S]
  have hu₂ : IsUnit (algebraMap R₁ S r₂) := by
    have h2 : algebraMap R S a = algebraMap R₁ S r₂ * algebraMap R S r₁ ^ n := by
      rw [IsScalarTower.algebraMap_apply R R₁ S, IsScalarTower.algebraMap_apply R R₁ S r₁, ← ha,
        map_mul, map_pow, map_pow]
    exact ((IsUnit.mul_iff).1 (h2 ▸ hu.2)).1
  obtain ⟨c', hc'⟩ := hS S hu₂
  exact ⟨_, hc'.map (L.baseChangeBaseChange R₁ S)⟩

variable [IsAlgClosed k] [DecidableEq ι]

/-- Last step: where the combination is onto, it becomes bijective nearby. -/
theorem hasChartSectionNear_of_surjective (hfield : ∃ c, (L.baseChange K).IsChartSection c b)
    {c : L.M₀ × L.M₁} (hc : L.IsGeneratingSection c) (h₀ : Function.Surjective
      (evalMap (k := k) (R := R) c.1 C.t)) (h₁ : Function.Surjective
      (evalMap (k := k) (R := R) c.2 C.s))
    (hΦ : Function.Surjective (combinationEval (k := k) (R := R) b (L.ι₀ c.1))) :
    HasChartSectionNear L K b := by
  classical
  obtain ⟨cK, hK⟩ := hfield
  have hK' := hK.of_isGeneratingSection (hc.baseChange K)
  have hbij := (bijective_combinationEval_baseChange_iff K b _).1
    (baseChange_ι₀_section L K c ▸ hK'.bijective)
  set Φ := combinationEval (k := k) (R := R) b (L.ι₀ c.1)
  let I := LinearMap.range (L.evalCosection c hc.cech_eq_zero).map
  have hav : (L.evalCosection c hc.cech_eq_zero).AvoidsBoundary :=
    ⟨(surjective_evalMap_iff _ _).1 h₀, by
      rw [← (surjective_evalMap_iff _ _).1 h₁]
      congr 1
      exact (congrArg LinearMap.range (map_neg _ c.2)).trans (LinearMap.range_neg _)⟩
  have : Module.Finite R ((R ⊗[k] C.A) ⧸ I) := hav.finite_quotient
  have := C.finiteType
  have : Algebra.FinitePresentation k C.A := (Algebra.FinitePresentation.of_finiteType).1 ‹_›
  have hIfg : (I : Ideal (R ⊗[k] C.A)).FG :=
    Module.Finite.iff_fg.1 (Module.Finite.range (L.evalCosection c hc.cech_eq_zero).map)
  have : Algebra.FinitePresentation R ((R ⊗[k] C.A) ⧸ I) :=
    Algebra.FinitePresentation.quotient hIfg
  have : Module.FinitePresentation R ((R ⊗[k] C.A) ⧸ I) :=
    Module.FinitePresentation.of_finite_of_finitePresentation R _
  have hcomb : Function.Surjective (combination b I) := fun x ↦ by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨⟨a, f⟩, rfl⟩ := hΦ x
    refine ⟨a, ?_⟩
    rw [combination_apply, combinationEval_apply, map_add]
    exact (add_eq_left.2 (Ideal.Quotient.eq_zero_iff_mem.2
      (LinearMap.mem_range_self (L.evalCosection c hc.cech_eq_zero).map f))).symm
  obtain ⟨s, hs⟩ := Module.FinitePresentation.fg_ker (combination b I) hcomb
  have : Module.Projective (R ⊗[k] C.A) (Module.Dual (R ⊗[k] C.A) L.M) := inferInstance
  have : Module.Projective R (Module.Dual (R ⊗[k] C.A) L.M) :=
    projective_trans (B := R ⊗[k] C.A)
  have hkill : ∀ a : s, ∃ r, algebraMap R K r ≠ 0 ∧ r • (a : ι → R) = 0 := fun a ↦ by
    have ha : combination b I a = 0 :=
      LinearMap.mem_ker.1 (hs ▸ Submodule.subset_span a.2)
    rw [combination_apply, Ideal.Quotient.eq_zero_iff_mem] at ha
    obtain ⟨(f : Module.Dual (R ⊗[k] C.A) L.M), hf⟩ := ha
    obtain ⟨r, hr, hr0⟩ := exists_ne_zero_smul_eq_zero_of_injective K hΦ hbij.1
      (x := ((a : ι → R), -f)) (by
        rw [combinationEval_apply, LinearMap.neg_apply, show f (L.ι₀ c.1) = _ from hf,
          add_neg_cancel])
    exact ⟨r, hr, congrArg Prod.fst hr0⟩
  choose r hr hr0 using hkill
  refine ⟨∏ a, r a, by rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun a _ ↦ hr a,
    fun S _ _ _ _ hu ↦ ⟨L.baseChangeSection S c, ?_⟩⟩
  have hzero : ∀ a ∈ LinearMap.ker (combination b I), (∏ a, r a) • a = 0 := fun a hmem ↦ by
    have hmem' : a ∈ Submodule.span R (s : Set (ι → R)) := hs ▸ hmem
    clear hmem
    induction hmem' using Submodule.span_induction with
    | mem a ha =>
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ (⟨a, ha⟩ : s)), mul_smul,
        hr0 ⟨a, ha⟩, smul_zero]
    | zero => exact smul_zero _
    | add x y _ _ hx hy => rw [smul_add, hx, hy, add_zero]
    | smul t x _ hx => rw [smul_comm, hx, smul_zero]
  have hG := hc.baseChange S
  have hs₀ : Function.Surjective (evalMap (k := k) (R := S) (L.baseChangeSection S c).1 C.t) := by
    rw [baseChangeSection_fst]
    exact (surjective_evalMap_baseChange_iff S _ _).2 (LinearMap.lTensor_surjective S h₀)
  have hs₁ : Function.Surjective (evalMap (k := k) (R := S) (L.baseChangeSection S c).2 C.s) := by
    rw [baseChangeSection_snd]
    exact (surjective_evalMap_baseChange_iff S _ _).2 (LinearMap.lTensor_surjective S h₁)
  let Φ' := combinationEval (k := k) (R := S) b
    ((L.baseChange S).ι₀ (L.baseChangeSection S c).1)
  have hΦ' : ∀ z, Φ' (combinationEquiv S z) = chartRingEquiv S (Φ.baseChange S z) := fun z ↦ by
    simp only [Φ', baseChange_ι₀_section]
    exact combinationEval_baseChange S b _ z
  have hsurj : Function.Surjective Φ' := fun x ↦ by
    obtain ⟨z, hz⟩ := LinearMap.lTensor_surjective S hΦ ((chartRingEquiv S).symm x)
    exact ⟨combinationEquiv S z, by
      rw [hΦ', show Φ.baseChange S z = _ from hz, LinearEquiv.apply_symm_apply]⟩
  have hfst : ∀ z, Φ' z = 0 → z.1 = 0 := fun z hz ↦ by
    obtain ⟨z, rfl⟩ := (combinationEquiv (k := k) S).surjective z
    rw [hΦ', LinearEquiv.map_eq_zero_iff] at hz
    obtain ⟨w, rfl⟩ := (DetCohomology.Lattice.baseChange_ker (R := R) hΦ S).2.ge hz
    clear hz
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add w w' hw hw' =>
      rw [map_add, map_add, Prod.fst_add, hw, hw', add_zero]
    | tmul t p =>
      funext j
      rw [LinearMap.baseChange_tmul, combinationEquiv_tmul_fst, Submodule.subtype_apply,
        Pi.zero_apply]
      have hp : combination b I p.1.1 = 0 := by
        rw [combination_apply, Ideal.Quotient.eq_zero_iff_mem,
          eq_neg_of_add_eq_zero_left ((combinationEval_apply b _ p.1.1 p.1.2).symm.trans p.2)]
        exact neg_mem (LinearMap.mem_range_self (L.evalCosection c hc.cech_eq_zero).map p.1.2)
      have h := congrArg (algebraMap R S) (congrFun (hzero _ (LinearMap.mem_ker.2 hp)) j)
      rw [Pi.smul_apply, smul_eq_mul, map_mul, Pi.zero_apply, map_zero, hu.mul_right_eq_zero] at h
      rw [h, mul_zero]
  let I' := LinearMap.range ((L.baseChange S).evalCosection (L.baseChangeSection S c)
    hG.cech_eq_zero).map
  have hbij' : Function.Bijective (combination b I') := by
    constructor
    · intro a a' ha
      rw [combination_apply, combination_apply, Ideal.Quotient.mk_eq_mk_iff_sub_mem] at ha
      obtain ⟨(f : Module.Dual (S ⊗[k] C.A) (L.baseChange S).M), hf⟩ := ha
      have h := hfst (a - a', -f) (by
        rw [combinationEval_apply, LinearMap.neg_apply,
          show f ((L.baseChange S).ι₀ (L.baseChangeSection S c).1) = _ from hf]
        simp [TensorProduct.sub_tmul])
      exact sub_eq_zero.1 h
    · intro x
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨⟨a, f⟩, rfl⟩ := hsurj x
      refine ⟨a, ?_⟩
      rw [combination_apply, combinationEval_apply, map_add]
      exact (add_eq_left.2 (Ideal.Quotient.eq_zero_iff_mem.2 (LinearMap.mem_range_self
        ((L.baseChange S).evalCosection (L.baseChangeSection S c) hG.cech_eq_zero).map f))).symm
  let φ : CoordTable (k := k) b S := (FreeQuotient.tableEquiv b).symm ⟨I', hbij'⟩
  have hφ : φ.ideal = I' :=
    congrArg Subtype.val ((FreeQuotient.tableEquiv b).apply_symm_apply ⟨I', hbij'⟩)
  have : Module.Invertible (S ⊗[k] C.A) φ.ideal := φ.invertible_ideal C.not_finite
  let ψ : Module.Dual (S ⊗[k] C.A) (L.baseChange S).M →ₗ[S ⊗[k] C.A] φ.ideal :=
    LinearMap.codRestrict φ.ideal
      ((L.baseChange S).evalCosection (L.baseChangeSection S c) hG.cech_eq_zero).map
      fun f ↦ hφ ▸ LinearMap.mem_range_self _ f
  have hψ : Function.Injective ψ := (Module.Invertible.bijective_of_surjective fun y ↦ by
    obtain ⟨f, hf⟩ := (hφ ▸ y.2 : (y : S ⊗[k] C.A) ∈ I')
    exact ⟨f, Subtype.ext hf⟩).1
  exact ⟨hG, (surjective_evalMap_iff _ _).1 hs₀, (surjective_evalMap_iff _ _).1 hs₁,
    (injective_iff_map_eq_zero _).2 (fun ⟨a, f⟩ hz ↦ by
      obtain rfl : a = 0 := hfst _ hz
      have hf : f ((L.baseChange S).ι₀ (L.baseChangeSection S c).1) = 0 := by
        simpa [combinationEval_apply] using hz
      rw [hψ (a₁ := f) (a₂ := 0) (Subtype.ext (by rw [map_zero]; exact hf))]
      rfl), hsurj⟩

omit [IsAlgClosed k] [DecidableEq ι] [Algebra k K] [IsScalarTower k R K] in
/-- For a section avoiding the boundary the cokernel of the combination map is finite. -/
theorem finite_quotient_combinationEval {c : L.M₀ × L.M₁} (hc : L.cech c = 0)
    (h₀ : Function.Surjective (evalMap (k := k) (R := R) c.1 C.t))
    (h₁ : Function.Surjective (evalMap (k := k) (R := R) c.2 C.s)) :
    Module.Finite R
      ((R ⊗[k] C.A) ⧸ LinearMap.range (combinationEval (k := k) (R := R) b (L.ι₀ c.1))) := by
  set Φ := combinationEval (k := k) (R := R) b (L.ι₀ c.1)
  let I := LinearMap.range (L.evalCosection c hc).map
  have hav : (L.evalCosection c hc).AvoidsBoundary :=
    ⟨(surjective_evalMap_iff _ _).1 h₀, by
      rw [← (surjective_evalMap_iff _ _).1 h₁]
      congr 1
      exact (congrArg LinearMap.range (map_neg _ c.2)).trans (LinearMap.range_neg _)⟩
  have : Module.Finite R ((R ⊗[k] C.A) ⧸ I) := hav.finite_quotient
  let q : ((R ⊗[k] C.A) ⧸ I) →ₗ[R] ((R ⊗[k] C.A) ⧸ LinearMap.range Φ) :=
    (Submodule.liftQ (I.restrictScalars R) (LinearMap.range Φ).mkQ
      fun x ⟨(f : Module.Dual (R ⊗[k] C.A) L.M), hf⟩ ↦ by
      rw [LinearMap.mem_ker, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact ⟨(0, f), by
        rw [combinationEval_apply]; simpa using (show f (L.ι₀ c.1) = x from hf)⟩).comp
      (Submodule.Quotient.restrictScalarsEquiv R I).symm.toLinearMap
  exact Module.Finite.of_surjective q fun y ↦ by
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ y
    exact ⟨Submodule.Quotient.mk x, rfl⟩

/-- Third step: near the point the combination is onto. -/
theorem hasChartSectionNear_of_sup (hfield : ∃ c, (L.baseChange K).IsChartSection c b)
    {c : L.M₀ × L.M₁} (hc : L.IsGeneratingSection c) (h₀ : Function.Surjective
      (evalMap (k := k) (R := R) c.1 C.t)) (h₁ : Function.Surjective
      (evalMap (k := k) (R := R) c.2 C.s)) :
    HasChartSectionNear L K b := by
  obtain ⟨cK, hK⟩ := hfield
  have hK' := hK.of_isGeneratingSection (hc.baseChange K)
  have hbij := (bijective_combinationEval_baseChange_iff K b _).1
    (baseChange_ι₀_section L K c ▸ hK'.bijective)
  set Φ := combinationEval (k := k) (R := R) b (L.ι₀ c.1)
  have := finite_quotient_combinationEval (b := b) hc.cech_eq_zero h₀ h₁
  obtain ⟨r, hr, hrange⟩ := exists_ne_zero_smul_mem_range K Φ hbij.2
  refine hasChartSectionNear_of_away hr ⟨cK, hK⟩ fun hfield' ↦ ?_
  let R₁ := Localization.Away r
  refine hasChartSectionNear_of_surjective hfield' (hc.baseChange R₁) ?_ ?_ ?_
  · rw [baseChangeSection_fst]
    exact (surjective_evalMap_baseChange_iff R₁ _ _).2 (LinearMap.lTensor_surjective R₁ h₀)
  · rw [baseChangeSection_snd]
    exact (surjective_evalMap_baseChange_iff R₁ _ _).2 (LinearMap.lTensor_surjective R₁ h₁)
  · rw [baseChange_ι₀_section]
    intro x
    obtain ⟨z, hz⟩ := surjective_baseChange_of_smul_mem_range hrange
      (IsLocalization.Away.algebraMap_isUnit r) ((chartRingEquiv R₁).symm x)
    refine ⟨combinationEquiv R₁ z, (combinationEval_baseChange R₁ b _ z).trans ?_⟩
    rw [hz, LinearEquiv.apply_symm_apply]

omit [IsAlgClosed k] [DecidableEq ι] in
/-- When the Čech complex is surjective the sections form a finite projective module. -/
theorem finite_projective_ker_cech (hsurj : Function.Surjective L.cech) :
    Module.Finite R (LinearMap.ker L.cech) ∧ Module.Projective R (LinearMap.ker L.cech) := by
  obtain ⟨hfin, hproj⟩ := L.finite_projective_ker (0 : (Fin 0 → R) →ₗ[R] L.M)
    (fun m ↦ (hsurj m).imp' (fun p ↦ (p, 0)) fun p hp ↦ by simp [hp])
  let e : LinearMap.ker (L.cech.coprod (0 : (Fin 0 → R) →ₗ[R] L.M)) ≃ₗ[R]
      LinearMap.ker L.cech :=
    { toFun := fun p ↦ ⟨p.1.1, by
        have h := LinearMap.mem_ker.1 p.2
        rw [LinearMap.coprod_apply, LinearMap.zero_apply, add_zero] at h
        exact h⟩
      invFun := fun p ↦ ⟨(p.1, 0), by simp⟩
      map_add' := fun p q ↦ rfl
      map_smul' := fun r p ↦ rfl
      left_inv := fun p ↦ Subtype.ext (Prod.ext rfl (Subsingleton.elim _ _))
      right_inv := fun p ↦ rfl }
  exact ⟨Module.Finite.equiv e, Module.Projective.of_equiv e⟩

omit [IsAlgClosed k] [DecidableEq ι] [Algebra k K] [IsScalarTower k R K] in
/-- A section spanning the sections up to a unit, on which some form is a unit, generates. -/
theorem isGeneratingSection_baseChange_of_isUnit {S : Type u} [CommRing S] [Algebra k S]
    [Algebra R S] [IsScalarTower k R S] (hsurj : Function.Surjective L.cech) {c : L.M₀ × L.M₁}
    (hc : L.cech c = 0) {r₁ : R} (hu₁ : IsUnit (algebraMap R S r₁))
    (hrange : ∀ p, r₁ • p ∈ LinearMap.range
      (LinearMap.toSpanSingleton R (LinearMap.ker L.cech) ⟨c, hc⟩))
    (φ : LinearMap.ker L.cech →ₗ[R] R) (hu₀ : IsUnit (algebraMap R S (φ ⟨c, hc⟩))) :
    (L.baseChange S).IsGeneratingSection (L.baseChangeSection S c) := by
  obtain ⟨e, he⟩ := exists_ker_baseChange S hsurj
  have hc₁ : ∀ x : S, x • L.baseChangeSection S c = (e (x ⊗ₜ ⟨c, hc⟩)).1 := fun x ↦ by
    rw [he, baseChangeSection]
    exact ((L.baseChangeProd S).map_smul x _).symm.trans
      (congrArg _ (by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]))
  refine ⟨?_, surjective_cech_baseChange S hsurj, fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · have h := (e ((1 : S) ⊗ₜ ⟨c, hc⟩)).2
    rwa [← hc₁, one_smul] at h
  · rw [hc₁] at hx
    have h0 : x ⊗ₜ[R] (⟨c, hc⟩ : LinearMap.ker L.cech) = 0 :=
      e.map_eq_zero_iff.1 (Subtype.ext hx)
    have h := congrArg
      (fun z ↦ TensorProduct.AlgebraTensorModule.rid R S S (φ.baseChange S z)) h0
    simp only [LinearMap.baseChange_tmul, map_zero, TensorProduct.AlgebraTensorModule.rid_tmul,
      Algebra.smul_def] at h
    exact hu₀.mul_right_eq_zero.1 h
  · obtain ⟨z, hz⟩ := e.surjective ⟨y, hy⟩
    obtain ⟨w, rfl⟩ := surjective_baseChange_of_smul_mem_range hrange hu₁ z
    refine Submodule.mem_span_singleton.2
      ⟨TensorProduct.AlgebraTensorModule.rid R S S w, (hc₁ _).trans ?_⟩
    have hw : (LinearMap.toSpanSingleton R (LinearMap.ker L.cech) ⟨c, hc⟩).baseChange S w =
        TensorProduct.AlgebraTensorModule.rid R S S w ⊗ₜ ⟨c, hc⟩ := by
      clear hz
      induction w using TensorProduct.induction_on with
      | zero => simp
      | add a a' ha ha' => rw [map_add, map_add, ha, ha', TensorProduct.add_tmul]
      | tmul s a => simp [TensorProduct.smul_tmul]
    rw [← hw]
    exact congrArg Subtype.val hz

omit [IsAlgClosed k] [DecidableEq ι] [Algebra k K] [IsScalarTower k R K] [Algebra k R] in
/-- An element of a finite projective module that is non-zero over a field has a form not vanishing
on it there. -/
theorem exists_dual_algebraMap_ne_zero {P : Type*} [AddCommGroup P] [Module R P]
    [Module.Finite R P] [Module.Projective R P] {x : P} (hx : (1 : K) ⊗ₜ[R] x ≠ 0) :
    ∃ φ : P →ₗ[R] R, algebraMap R K (φ x) ≠ 0 := by
  by_contra! hall
  obtain ⟨n, π, σ, -, -, hπσ⟩ := Module.Finite.exists_comp_eq_id_of_projective R P
  refine hx ?_
  rw [← LinearMap.id_apply (R := R) x, ← hπσ, LinearMap.comp_apply, pi_eq_sum_univ (σ x), map_sum,
    TensorProduct.tmul_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [_root_.map_smul, ← TensorProduct.smul_tmul, Algebra.smul_def,
    show σ x i = (LinearMap.proj i).comp σ x from rfl, hall, zero_mul, TensorProduct.zero_tmul]

set_option maxHeartbeats 300000 in
/-- Second step: near the point some generating section avoids the boundary. -/
theorem hasChartSectionNear_of_surjective_cech
    (hfield : ∃ c, (L.baseChange K).IsChartSection c b) (hsurj : Function.Surjective L.cech) :
    HasChartSectionNear L K b := by
  obtain ⟨c₀, hc₀⟩ := hfield
  obtain ⟨e, he⟩ := exists_ker_baseChange K hsurj
  obtain ⟨c, hc, hcK⟩ : ∃ c, L.cech c = 0 ∧ L.baseChangeSection K c ≠ 0 := by
    by_contra! hall
    have hz : ∀ z, (e z).1 = 0 := fun z ↦ by
      induction z using TensorProduct.induction_on with
      | zero => rw [map_zero]; rfl
      | add z z' hz hz' => rw [map_add, Submodule.coe_add, hz, hz', add_zero]
      | tmul s c =>
        rw [he, ← mul_one s, ← smul_eq_mul, ← TensorProduct.smul_tmul', _root_.map_smul,
          ← baseChangeSection, hall c.1 c.2, smul_zero]
    obtain ⟨z, hz'⟩ := e.surjective ⟨c₀, hc₀.cech_eq_zero⟩
    exact one_ne_zero (hc₀.injective 1 (by
      rw [one_smul, show c₀ = (e z).1 from (congrArg Subtype.val hz').symm, hz]))
  have hmem : L.baseChangeSection K c ∈ LinearMap.ker (L.baseChange K).cech := by
    have h := (e ((1 : K) ⊗ₜ ⟨c, hc⟩)).2
    rwa [he] at h
  obtain ⟨u, hu⟩ := Submodule.mem_span_singleton.1 (hc₀.ker_le hmem)
  have hu0 : u ≠ 0 := fun h ↦ hcK (by rw [← hu, h, zero_smul])
  have hgen : (L.baseChange K).IsGeneratingSection (L.baseChangeSection K c) :=
    ⟨hmem, hc₀.surjective, fun r hr ↦ by
      rw [← hu, smul_smul] at hr
      exact (mul_eq_zero.1 (hc₀.injective _ hr)).resolve_right hu0,
    fun y hy ↦ by
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (hc₀.ker_le hy)
      exact Submodule.mem_span_singleton.2 ⟨r / u, by
        rw [← hu, smul_smul, div_mul_cancel₀ r hu0, hr]⟩⟩
  have hK := hc₀.of_isGeneratingSection hgen
  obtain ⟨_, _⟩ := finite_projective_ker_cech hsurj
  -- the sections are spanned by `c` near the point
  let g := LinearMap.toSpanSingleton R (LinearMap.ker L.cech) ⟨c, hc⟩
  have hg : Function.Surjective (g.baseChange K) := fun z ↦ by
    obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 (hgen.ker_le (e z).2)
    refine ⟨s ⊗ₜ 1, e.injective (Subtype.ext ?_)⟩
    rw [← hs, LinearMap.baseChange_tmul, he]
    simp [g, baseChangeSection, ← _root_.map_smul, TensorProduct.smul_tmul']
  obtain ⟨r₁, hr₁, hrange⟩ := exists_ne_zero_smul_mem_range K g hg
  -- a form not vanishing on `c` at the point
  obtain ⟨φ, hφ⟩ := exists_dual_algebraMap_ne_zero (K := K) (x := (⟨c, hc⟩ : LinearMap.ker L.cech))
    fun h0 ↦ hcK (by
      have h := congrArg Subtype.val (congrArg e h0)
      rwa [map_zero, he] at h)
  have hfinA₀ := finite_quotient_of_coord_mem C.finite₀ C.transcendental₀
    (LinearMap.range (evalMap (k := k) (R := R) c.1 C.t))
    fun a ↦ ⟨(0, a), by simp [evalMap]⟩
  have hfinA₁ := finite_quotient_of_coord_mem C.finite₁ C.transcendental₁
    (LinearMap.range (evalMap (k := k) (R := R) c.2 C.s))
    fun a ↦ ⟨(0, a), by simp [evalMap]⟩
  obtain ⟨r₂, hr₂, hrange₀⟩ := exists_ne_zero_smul_mem_range K
    (evalMap (k := k) (R := R) c.1 C.t) ((surjective_evalMap_baseChange_iff K _ _).1
      ((surjective_evalMap_iff _ _).2 (baseChangeSection_fst L K c ▸ hK.sup₀)))
  obtain ⟨r₃, hr₃, hrange₁⟩ := exists_ne_zero_smul_mem_range K
    (evalMap (k := k) (R := R) c.2 C.s) ((surjective_evalMap_baseChange_iff K _ _).1
      ((surjective_evalMap_iff _ _).2 (baseChangeSection_snd L K c ▸ hK.sup₁)))
  refine hasChartSectionNear_of_away (r₁ := φ ⟨c, hc⟩ * r₁ * (r₂ * r₃))
    (by simp [map_mul, hφ, hr₁, hr₂, hr₃]) ⟨c₀, hc₀⟩ fun hfield' ↦ ?_
  let R₁ := Localization.Away (φ ⟨c, hc⟩ * r₁ * (r₂ * r₃))
  have hu := IsLocalization.Away.algebraMap_isUnit (S := R₁) (φ ⟨c, hc⟩ * r₁ * (r₂ * r₃))
  rw [map_mul, map_mul, map_mul, IsUnit.mul_iff, IsUnit.mul_iff, IsUnit.mul_iff] at hu
  obtain ⟨⟨hu₀, hu₁⟩, hu₂, hu₃⟩ := hu
  refine hasChartSectionNear_of_sup hfield' (c := L.baseChangeSection R₁ c)
    (isGeneratingSection_baseChange_of_isUnit hsurj hc hu₁ hrange φ hu₀) ?_ ?_
  · rw [baseChangeSection_fst]
    exact (surjective_evalMap_baseChange_iff R₁ _ _).2
      (surjective_baseChange_of_smul_mem_range hrange₀ hu₂)
  · rw [baseChangeSection_snd]
    exact (surjective_evalMap_baseChange_iff R₁ _ _).2
      (surjective_baseChange_of_smul_mem_range hrange₁ hu₃)

/-- **Openness**: a bundle with a chart section over a field has one near that point. -/
theorem hasChartSectionNear (hfield : ∃ c, (L.baseChange K).IsChartSection c b) :
    HasChartSectionNear L K b := by
  obtain ⟨c₀, hc₀⟩ := hfield
  have := L.finite_coker
  obtain ⟨r, hr, hrange⟩ := exists_ne_zero_smul_mem_range K L.cech
    ((L.surjective_cech_baseChange_iff K).1 hc₀.surjective)
  refine hasChartSectionNear_of_away hr ⟨c₀, hc₀⟩ fun hfield' ↦
    hasChartSectionNear_of_surjective_cech hfield' ?_
  exact (L.surjective_cech_baseChange_iff _).2
    (surjective_baseChange_of_smul_mem_range hrange (IsLocalization.Away.algebraMap_isUnit r))

end TwoChartCurve.Bundle

end ClassicalLanglands.Picard
