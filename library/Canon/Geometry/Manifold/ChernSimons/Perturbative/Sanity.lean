import Canon.Geometry.Manifold.ChernSimons.Perturbative
import Canon.Models.SUTwoGaugeTrace
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Canon.Models.CrossProductRealisation
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.Tactic.FinCases

open MeasureTheory Set Complex ContinuousLinearMap
open scoped Manifold ContDiff Real Matrix ENNReal

noncomputable section

attribute [local instance] LieRing.ofAssociativeRing

namespace ChernSimons.PerturbativeSanity

open ChernSimons

def zetaTerm (ev : ℕ → ℝ) (n : ℕ) (s : ℂ) : ℂ :=
  if ev n = 0 then 0 else ((|ev n| : ℝ) : ℂ) ^ (-s)

theorem zetaTerm_analyticAt (ev : ℕ → ℝ) (n : ℕ) (s : ℂ) : AnalyticAt ℂ (zetaTerm ev n) s := by
  by_cases h0 : ev n = 0
  · have e : zetaTerm ev n = fun _ ↦ 0 := funext fun s ↦ by simp [zetaTerm, h0]
    rw [e]; exact analyticAt_const
  · have e : zetaTerm ev n = fun s ↦ ((|ev n| : ℝ) : ℂ) ^ (-s) :=
      funext fun s ↦ by simp [zetaTerm, h0]
    rw [e]
    exact analyticAt_const.cpow analyticAt_id.neg (ofReal_mem_slitPlane.2 (abs_pos.2 h0))

theorem hasDerivAt_zetaTerm (ev : ℕ → ℝ) (n : ℕ) :
    HasDerivAt (zetaTerm ev n) (if ev n = 0 then 0 else -(Real.log |ev n| : ℂ)) 0 := by
  by_cases h0 : ev n = 0
  · have e : zetaTerm ev n = fun _ ↦ 0 := funext fun s ↦ by simp [zetaTerm, h0]
    rw [e, if_pos h0]; exact hasDerivAt_const _ _
  · have hpos : (0 : ℝ) < |ev n| := abs_pos.2 h0
    have e : zetaTerm ev n = fun s ↦ ((|ev n| : ℝ) : ℂ) ^ (-s) :=
      funext fun s ↦ by simp [zetaTerm, h0]
    rw [e, if_neg h0]
    convert (hasDerivAt_neg' (0 : ℂ)).const_cpow (c := ((|ev n| : ℝ) : ℂ))
      (Or.inl (ofReal_ne_zero.2 hpos.ne')) using 1
    simp only [neg_zero, cpow_zero, one_mul, ofReal_log hpos.le, mul_neg, mul_one]

theorem zetaRegularizedDet_of_finite (ev : ℕ → ℝ) (N : ℕ) (h : ∀ n, N ≤ n → ev n = 0) :
    zetaRegularizedDet ev = ∏ n ∈ Finset.range N, if ev n = 0 then 1 else |ev n| := by
  set Z : ℂ → ℂ := fun s ↦ ∑ n ∈ Finset.range N, zetaTerm ev n s with hZ
  have hZa : AnalyticOnNhd ℂ Z univ := fun s _ ↦
    Finset.analyticAt_fun_sum _ fun n _ ↦ zetaTerm_analyticAt ev n s
  have hZs (s : ℂ) :
      HasSum (fun n ↦ if ev n = 0 then 0 else ((|ev n| : ℝ) : ℂ) ^ (-s)) (Z s) :=
    hasSum_sum_of_ne_finset_zero fun n hn ↦ by
      simp only [h n (by simpa using hn), if_true]
  have hex : ∃ (ζ : ℂ → ℂ) (U : Set ℂ) (s₀ : ℝ), IsOpen U ∧ IsPreconnected U ∧ (0 : ℂ) ∈ U ∧
      AnalyticOnNhd ℂ ζ U ∧ {s : ℂ | s₀ < s.re} ⊆ U ∧ ∀ s : ℂ, s₀ < s.re →
        HasSum (fun n ↦ if ev n = 0 then 0 else ((|ev n| : ℝ) : ℂ) ^ (-s)) (ζ s) :=
    ⟨Z, univ, 0, isOpen_univ, isPreconnected_univ, mem_univ _, hZa, subset_univ _,
      fun s _ ↦ hZs s⟩
  rw [zetaRegularizedDet, dif_pos hex]
  obtain ⟨U, s₀, hUo, hUc, h0U, hζa, hHU, hζs⟩ := hex.choose_spec
  have hmem : ((s₀ + 1 : ℝ) : ℂ) ∈ {s : ℂ | s₀ < s.re} := by simp
  have heq : EqOn hex.choose Z U := by
    refine hζa.eqOn_of_preconnected_of_eventuallyEq (fun z _ ↦ hZa z (mem_univ z)) hUc
      (hHU hmem) ?_
    have ho : IsOpen {s : ℂ | s₀ < s.re} := isOpen_lt continuous_const continuous_re
    filter_upwards [ho.mem_nhds hmem] with s hs
    exact (hζs s hs).unique (hZs s)
  have hd : deriv hex.choose 0 = deriv Z 0 :=
    Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_of_mem (hUo.mem_nhds h0U) heq)
  have hZd : HasDerivAt Z
      (∑ n ∈ Finset.range N, if ev n = 0 then 0 else -(Real.log |ev n| : ℂ)) 0 :=
    HasDerivAt.fun_sum fun n _ ↦ hasDerivAt_zetaTerm ev n
  rw [hd, hZd.deriv, re_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_congr rfl fun n _ ↦ ?_
  by_cases h0 : ev n = 0
  · simp [h0]
  · rw [if_neg h0, if_neg h0, neg_re, ofReal_re, neg_neg, Real.exp_log (abs_pos.2 h0)]

theorem zetaRegularizedDet_zero : zetaRegularizedDet 0 = 1 := by
  simpa using zetaRegularizedDet_of_finite 0 0 fun _ _ ↦ rfl

theorem rayTorsion_zero : rayTorsion 0 0 = 1 := by
  simp [rayTorsion, zetaRegularizedDet_zero]

theorem rayTorsion_single :
    rayTorsion (fun n ↦ if n = 0 then 4 else 0) (fun n ↦ if n = 0 then -1 else 0) = 16 := by
  have hΔ := zetaRegularizedDet_of_finite (fun n : ℕ ↦ if n = 0 then (4 : ℝ) else 0) 1
    fun n hn ↦ by simp [Nat.one_le_iff_ne_zero.1 hn]
  have hL := zetaRegularizedDet_of_finite (fun n : ℕ ↦ if n = 0 then (-1 : ℝ) else 0) 1
    fun n hn ↦ by simp [Nat.one_le_iff_ne_zero.1 hn]
  rw [rayTorsion, hΔ, hL]
  norm_num [Finset.prod_range_one]

theorem rayTorsion_four :
    rayTorsion (fun n ↦ if n = 0 then 4 else 0) (fun n ↦ if n = 0 then 4 else 0) = 4 := by
  have h := zetaRegularizedDet_of_finite (fun n : ℕ ↦ if n = 0 then (4 : ℝ) else 0) 1
    fun n hn ↦ by simp [Nat.one_le_iff_ne_zero.1 hn]
  rw [rayTorsion, h]
  norm_num [Finset.prod_range_one]

theorem zetaRegularizedDet_nonneg (ev : ℕ → ℝ) : 0 ≤ zetaRegularizedDet ev := by
  unfold zetaRegularizedDet
  split_ifs
  · exact (Real.exp_pos _).le
  · exact le_rfl

theorem sqrt_rayTorsion (specΔ specL : ℕ → ℝ) :
    √(rayTorsion specΔ specL) = zetaRegularizedDet specΔ / √|zetaRegularizedDet specL| := by
  rw [rayTorsion, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (zetaRegularizedDet_nonneg specΔ)]

open Filter Topology in
theorem zetaRegularizedDet_succ : zetaRegularizedDet (fun n ↦ (n + 1 : ℝ)) = √(2 * π) := by
  have hterm (s : ℂ) (n : ℕ) :
      (if (n + 1 : ℝ) = 0 then 0 else ((|(n + 1 : ℝ)| : ℝ) : ℂ) ^ (-s)) =
        1 / ((n : ℂ) + 1) ^ s := by
    rw [if_neg (by positivity), abs_of_pos (by positivity), cpow_neg, one_div]
    push_cast; rfl
  have hsum (s : ℂ) (hs : (1 : ℝ) < s.re) :
      HasSum (fun n : ℕ ↦ if (n + 1 : ℝ) = 0 then 0 else ((|(n + 1 : ℝ)| : ℝ) : ℂ) ^ (-s))
        (riemannZeta s) := by
    simp_rw [hterm, zeta_eq_tsum_one_div_nat_add_one_cpow hs]
    refine Summable.hasSum ?_
    have := (summable_nat_add_iff 1).2 (Complex.summable_one_div_nat_cpow.2 hs)
    simpa using this
  have hex : ∃ (ζ : ℂ → ℂ) (U : Set ℂ) (s₀ : ℝ), IsOpen U ∧ IsPreconnected U ∧ (0 : ℂ) ∈ U ∧
      AnalyticOnNhd ℂ ζ U ∧ {s : ℂ | s₀ < s.re} ⊆ U ∧ ∀ s : ℂ, s₀ < s.re →
        HasSum (fun n : ℕ ↦ if (n + 1 : ℝ) = 0 then 0 else ((|(n + 1 : ℝ)| : ℝ) : ℂ) ^ (-s))
          (ζ s) :=
    ⟨riemannZeta, {1}ᶜ, 1, isOpen_compl_singleton,
      (isConnected_compl_singleton_of_one_lt_rank (by simp) 1).isPreconnected, by simp,
      analyticOn_riemannZeta, fun s hs h ↦ by simp_all, hsum⟩
  rw [zetaRegularizedDet, dif_pos hex]
  obtain ⟨U, s₀, hUo, hUc, h0U, hζa, hHU, hζs⟩ := hex.choose_spec
  set G : ℂ → ℂ := Function.update (fun s ↦ (s - 1) * riemannZeta s) 1 1 with hG
  have hGe {z : ℂ} (hz : z ≠ 1) : G =ᶠ[𝓝 z] fun s ↦ (s - 1) * riemannZeta s :=
    (eventually_ne_nhds hz).mono fun s hs ↦ Function.update_of_ne hs _ _
  have hGa (z : ℂ) : AnalyticAt ℂ G z := by
    rcases eq_or_ne z 1 with rfl | hz
    · refine Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_
        (continuousAt_update_same.2 riemannZeta_residue_one)
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact ((differentiableAt_id.sub_const 1).mul
        (differentiableAt_riemannZeta hw)).congr_of_eventuallyEq (hGe hw)
    · exact ((analyticAt_id.sub analyticAt_const).mul
        (analyticOn_riemannZeta z hz)).congr (hGe hz).symm
  have hp : (((max s₀ 1 + 1 : ℝ)) : ℂ) ∈ {s : ℂ | max s₀ 1 < s.re} := by
    simp only [mem_ofPred_eq, ofReal_re]; linarith
  have hpU : (((max s₀ 1 + 1 : ℝ)) : ℂ) ∈ U :=
    hHU (show s₀ < _ by simp only [ofReal_re]; linarith [le_max_left s₀ 1])
  have ho : IsOpen {s : ℂ | max s₀ 1 < s.re} := isOpen_lt continuous_const continuous_re
  have heq : EqOn (fun s ↦ (s - 1) * hex.choose s) G U := by
    refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      (fun z hz ↦ (analyticAt_id.sub analyticAt_const).mul (hζa z hz)) (fun z _ ↦ hGa z) hUc
      hpU ?_
    filter_upwards [ho.mem_nhds hp] with s hs
    have hs₀ : s₀ < s.re := lt_of_le_of_lt (le_max_left _ _) hs
    have hs1 : s ≠ 1 := by rintro rfl; simp at hs
    rw [(hζs s hs₀).unique (hsum s (lt_of_le_of_lt (le_max_right _ _) hs)),
      hG, Function.update_of_ne hs1]
  have hloc : hex.choose =ᶠ[𝓝 0] riemannZeta := by
    filter_upwards [hUo.mem_nhds h0U, eventually_ne_nhds (zero_ne_one' ℂ)] with s hsU hs1
    have h := heq hsU
    simp only [hG, Function.update_of_ne hs1] at h
    exact mul_left_cancel₀ (sub_ne_zero.2 hs1) h
  rw [hloc.deriv_eq, deriv_riemannZeta_zero, Real.sqrt_eq_rpow,
    Real.rpow_def_of_pos (by positivity)]
  have : Complex.log (2 * π) = ((Real.log (2 * π) : ℝ) : ℂ) := by
    rw [ofReal_log (by positivity)]; push_cast; rfl
  rw [this]
  congr 1
  simp [div_eq_mul_inv]

theorem isotropyGroup_one {Γ G : Type*} [Group Γ] [Group G] :
    isotropyGroup (1 : Γ →* G) = ⊤ := by
  rw [eq_top_iff]
  intro g _
  rw [isotropyGroup, Subgroup.mem_centralizer_iff]
  rintro _ ⟨γ, rfl⟩
  simp

local notation "SU₂" => Matrix.specialUnitaryGroup (Fin 2) ℂ

def dSU : SU₂ :=
  ⟨!![I, 0; 0, -I], by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff, Matrix.det_fin_two_of]
    refine ⟨?_, by simp⟩
    rw [Matrix.star_eq_conjTranspose]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

def wSU : SU₂ :=
  ⟨!![0, 1; -1, 0], by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff, Matrix.det_fin_two_of]
    refine ⟨?_, by simp⟩
    rw [Matrix.star_eq_conjTranspose]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

theorem wSU_not_mem_isotropyGroup : wSU ∉ isotropyGroup (zpowersHom SU₂ dSU) := by
  intro h
  rw [isotropyGroup, Subgroup.mem_centralizer_iff] at h
  have h1 := congrArg (fun g : SU₂ ↦ (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1)
    (h dSU ⟨Multiplicative.ofAdd 1, by simp⟩)
  simp [dSU, wSU] at h1
  have h2 := congrArg Complex.im h1
  norm_num at h2

theorem isotropyGroup_zpowersHom_dSU :
    isotropyGroup (zpowersHom SU₂ dSU) = Subgroup.centralizer {dSU} := by
  ext g
  rw [isotropyGroup, Subgroup.mem_centralizer_iff, Subgroup.mem_centralizer_iff]
  constructor
  · rintro h _ rfl
    exact h dSU ⟨Multiplicative.ofAdd 1, by simp⟩
  · rintro h _ ⟨n, rfl⟩
    have hc : Commute dSU g := h dSU rfl
    exact (hc.zpow_left n.toAdd).eq

theorem mem_isotropyGroup_zpowersHom_dSU_iff (g : SU₂) :
    g ∈ isotropyGroup (zpowersHom SU₂ dSU) ↔
      (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 ∧ (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := by
  rw [isotropyGroup_zpowersHom_dSU, Subgroup.mem_centralizer_iff]
  simp only [Set.mem_singleton_iff, forall_eq]
  rw [← Subtype.coe_inj, Submonoid.coe_mul, Submonoid.coe_mul]
  constructor
  · intro h
    have h01 := congrFun (congrFun h 0) 1
    have h10 := congrFun (congrFun h 1) 0
    simp [dSU, Matrix.mul_apply, Fin.sum_univ_two] at h01 h10
    constructor
    · have : (2 * I) * (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 := by linear_combination h01
      simpa [I_ne_zero] using this
    · have : (2 * I) * (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := by linear_combination -h10
      simpa [I_ne_zero] using this
  · rintro ⟨h01, h10⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [dSU, Matrix.mul_apply, Fin.sum_univ_two, h01, h10,
      mul_comm]

def Cross3 : Type := Fin 3 → ℝ

instance : AddCommGroup Cross3 := inferInstanceAs (AddCommGroup (Fin 3 → ℝ))
instance : Module ℝ Cross3 := inferInstanceAs (Module ℝ (Fin 3 → ℝ))
instance : LieRing Cross3 := Cross.lieRing
instance : LieAlgebra ℝ Cross3 :=
  { (inferInstance : Module ℝ Cross3) with
    lie_smul := fun t x y ↦ (crossProduct (R := ℝ) x).map_smul t y }

theorem cross3_lie (x y : Cross3) :
    ⁅x, y⁆ = (crossProduct (x : Fin 3 → ℝ) y : Fin 3 → ℝ) := rfl

/-- The matrix realisation `CrossProductRealisation.crossMatrix` of `Cross3`. -/
def crossRep : Cross3 →ₗ⁅ℝ⁆ Matrix (Fin 4) (Fin 4) ℂ where
  toFun u := CrossProductRealisation.crossMatrix u
  map_add' u v := CrossProductRealisation.crossMatrix_add u v
  map_smul' r u := CrossProductRealisation.crossMatrix_smul r u
  map_lie' {u v} := CrossProductRealisation.crossMatrix_cross u v

def crossTrace : GaugeTrace Cross3 (Fin 3) where
  form := -LinearMap.mk₂ ℝ (fun x y : Cross3 ↦ (x : Fin 3 → ℝ) ⬝ᵥ y) add_dotProduct
    smul_dotProduct dotProduct_add dotProduct_smul
  basis := Pi.basisFun ℝ (Fin 3)
  exists_realisation := by
    refine ⟨4, crossRep, ?_, fun x y ↦ CrossProductRealisation.trace_crossMatrix_mul x y⟩
    have h : (fun a ↦ crossRep (Pi.basisFun ℝ (Fin 3) a)) =
        fun a ↦ CrossProductRealisation.crossMatrix (Pi.single a 1) :=
      funext fun a ↦ congrArg CrossProductRealisation.crossMatrix (Pi.basisFun_apply ℝ (Fin 3) a)
    exact h ▸ CrossProductRealisation.linearIndependent_crossMatrix
  isOrthonormal := by
    have h : ∀ a b : Fin 3, (Pi.single a (1 : ℝ) : Fin 3 → ℝ) ⬝ᵥ Pi.single b 1 =
        if a = b then 1 else 0 := fun a b ↦ by simp [Pi.single_apply, eq_comm]
    refine ⟨fun a ↦ Or.inr ?_, fun a b hab ↦ ?_⟩
    · show -((Pi.basisFun ℝ (Fin 3) a : Fin 3 → ℝ) ⬝ᵥ Pi.basisFun ℝ (Fin 3) a) = -1
      rw [Pi.basisFun_apply, h, if_pos rfl]
    · show -((Pi.basisFun ℝ (Fin 3) a : Fin 3 → ℝ) ⬝ᵥ Pi.basisFun ℝ (Fin 3) b) = 0
      rw [Pi.basisFun_apply, Pi.basisFun_apply, h, if_neg hab, neg_zero]

theorem crossTrace_basis (a : Fin 3) : crossTrace.basis a = (Pi.single a 1 : Fin 3 → ℝ) :=
  Pi.basisFun_apply ℝ (Fin 3) a

theorem crossTrace_repr (y : Cross3) (c : Fin 3) :
    crossTrace.basis.repr y c = (y : Fin 3 → ℝ) c :=
  Pi.basisFun_repr (R := ℝ) (η := Fin 3) y c

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

variable {ι : Type*} [Fintype ι]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]

omit [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] in
theorem dForm_eq_fderiv (β : ∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] (ι → ℝ)) (x : M)
    (f' : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] (ι → ℝ))
    (hf : HasFDerivAt (fun y ↦ β ((extChartAt (𝓡 3) x).symm y) ∘L
      mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) x).symm y) f' (extChartAt (𝓡 3) x x))
    (v z : EuclideanSpace ℝ (Fin 3)) : dForm β x v z = f' v z - f' z v := by
  have hω : HasFDerivAt (fun y ↦ ContinuousAlternatingMap.ofSubsingleton ℝ
      (EuclideanSpace ℝ (Fin 3)) (ι → ℝ) (0 : Fin 1) (β ((extChartAt (𝓡 3) x).symm y) ∘L
        mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) x).symm y))
      ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 3))
        (F := ι → ℝ) (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap ∘L f')
      (extChartAt (𝓡 3) x x) :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 3))
        (F := ι → ℝ) (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp
      _ hf
  have happ (w : Fin 1 → EuclideanSpace ℝ (Fin 3)) :
      fderiv ℝ (fun y ↦ ContinuousAlternatingMap.ofSubsingleton ℝ
        (EuclideanSpace ℝ (Fin 3)) (ι → ℝ) (0 : Fin 1) (β ((extChartAt (𝓡 3) x).symm y) ∘L
          mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) x).symm y) w) (extChartAt (𝓡 3) x x) =
        f'.flip (w 0) := by
    have h := hf.clm_apply (hasFDerivAt_const (w 0) (extChartAt (𝓡 3) x x))
    simp only [ContinuousAlternatingMap.ofSubsingleton_apply_apply]
    rw [h.fderiv]
    ext d; simp only [extChartAt, OpenPartialHomeomorph.extend, modelWithCornersSelf_partialEquiv,
      PartialEquiv.coe_trans, PartialEquiv.refl_coe, PartialHomeomorph.toFun_eq_coe,
      OpenPartialHomeomorph.coe_toPartialHomeomorph, Function.comp_apply, id_eq,
      PartialEquiv.coe_trans_symm, PartialHomeomorph.coe_toPartialEquiv_symm,
      OpenPartialHomeomorph.coe_toPartialHomeomorph_symm, PartialEquiv.refl_symm, Function.comp_id,
      ContinuousLinearMap.comp_zero, Fin.isValue, zero_add, ContinuousLinearMap.flip_apply]
  unfold dForm
  rw [extDeriv_apply hω.differentiableAt, Fin.sum_univ_two, happ, happ]
  simp only [Int.reduceNeg, Nat.reduceAdd, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod,
    pow_zero, Fin.removeNth_zero, Fin.tail_vecCons, Matrix.cons_val_fin_one, Matrix.cons_val_zero,
    ContinuousLinearMap.flip_apply, one_smul, Nat.mod_succ, pow_one, Matrix.cons_val_one, neg_smul,
    sub_eq_add_neg, add_right_inj, neg_inj]; rfl

theorem dForm_modelSpace {ι : Type*} [Fintype ι]
    (β : ∀ x : 𝔼, TangentSpace (𝓡 3) x →L[ℝ] (ι → ℝ)) (x : 𝔼)
    (f' : 𝔼 →L[ℝ] 𝔼 →L[ℝ] (ι → ℝ)) (hf : HasFDerivAt (fun y ↦ (β y : 𝔼 →L[ℝ] (ι → ℝ))) f' x)
    (v z : 𝔼) : dForm β x v z = f' v z - f' z v := by
  refine dForm_eq_fderiv β x f' ?_ v z
  have h : (fun y ↦ β ((extChartAt (𝓡 3) x).symm y) ∘L
      mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) x).symm y) = fun y ↦ (β y : 𝔼 →L[ℝ] (ι → ℝ)) := by
    funext y
    rw [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe, mfderiv_id]
    rfl
  have hx : extChartAt (𝓡 3) x x = x := by
    rw [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq]
  rw [hx]
  exact hf.congr_of_eventuallyEq (.of_forall fun y ↦ congrFun h y)

theorem dForm_const {ι : Type*} [Fintype ι] (β : ∀ x : 𝔼, TangentSpace (𝓡 3) x →L[ℝ] (ι → ℝ))
    (c : 𝔼 →L[ℝ] (ι → ℝ)) (hβ : ∀ y, (β y : 𝔼 →L[ℝ] (ι → ℝ)) = c) (x v z : 𝔼) :
    dForm β x v z = 0 := by
  rw [dForm_modelSpace β x 0 (by simp only [hβ]; exact hasFDerivAt_const _ _)]
  simp only [zero_apply, sub_self]

def frameField : GaugeField (Fin 3) 𝔼 :=
  ⟨fun _ ↦ ContinuousLinearMap.pi fun a ↦ EuclideanSpace.proj a, 0⟩

theorem isFlat_zero : (⟨0, 0⟩ : GaugeField (Fin 3) 𝔼).IsFlat crossTrace := by
  refine ⟨⟨contMDiff_const, contMDiff_const⟩, fun x u v c ↦ ?_⟩
  have h1 : dForm (⟨0, 0⟩ : GaugeField (Fin 3) 𝔼).re x u v c = 0 :=
    congrFun (dForm_const _ 0 (fun _ ↦ rfl) x u v) c
  rw [h1]
  simp only [GaugeField.coeff, Pi.zero_apply, zero_apply, ofReal_zero, mul_zero, add_zero,
    zero_mul, Finset.sum_const_zero]

theorem crossTrace_lie_012 :
    crossTrace.basis.repr ⁅crossTrace.basis 0, crossTrace.basis 1⁆ 2 = 1 := by
  rw [crossTrace_repr]
  show crossProduct (crossTrace.basis 0 : Fin 3 → ℝ) (crossTrace.basis 1) 2 = 1
  rw [crossTrace_basis, crossTrace_basis, cross_apply]
  simp

theorem frameField_not_isFlat : ¬ frameField.IsFlat crossTrace := by
  intro h
  have h1 := h.2 0 (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) 2
  have h2 : dForm frameField.re 0 (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) 2 = 0 :=
    congrFun (dForm_const _ (ContinuousLinearMap.pi fun a ↦ EuclideanSpace.proj a) (fun _ ↦ rfl) 0
      (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)) 2
  have h3 : dForm frameField.im 0 (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) 2 = 0 :=
    congrFun (dForm_const _ 0 (fun _ ↦ rfl) 0 (EuclideanSpace.single 0 1)
      (EuclideanSpace.single 1 1)) 2
  have hc (w a : Fin 3) :
      frameField.coeff 0 (EuclideanSpace.single w 1) a = if a = w then 1 else 0 := by
    show ((EuclideanSpace.proj a (EuclideanSpace.single w (1 : ℝ)) : ℝ) : ℂ) +
      I * ((0 : ℝ) : ℂ) = _
    split_ifs with ha
    · subst ha; simp
    · simp [ha]
  rw [h2, h3] at h1
  simp only [Fin.sum_univ_three, hc, crossTrace_lie_012] at h1
  norm_num [show ¬((2 : Fin 3) = 1) from by decide, show ¬((2 : Fin 3) = 0) from by decide] at h1

def stepField : GaugeField (Fin 3) 𝔼 :=
  ⟨fun y ↦ if 0 ≤ y 1 then (EuclideanSpace.proj 0).smulRight (Pi.single 0 1) else 0, 0⟩

theorem stepField_not_isSmooth : ¬ stepField.IsSmooth := by
  intro h
  let p : ℝ → TangentBundle (𝓡 3) 𝔼 := fun t ↦
    (tangentBundleModelSpaceHomeomorph (𝓡 3)).symm (t • EuclideanSpace.single 1 1,
      EuclideanSpace.single 0 1)
  have hp : Continuous p := (tangentBundleModelSpaceHomeomorph (𝓡 3)).symm.continuous.comp
    ((continuous_id.smul continuous_const).prodMk continuous_const)
  let g : ℝ → ℝ := fun t ↦
    stepField.re (t • EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1) 0
  have hg : Continuous g := (continuous_apply 0).comp (h.contMDiff_re.continuous.comp hp)
  have hg0 (t : ℝ) (ht : 0 ≤ t) : g t = 1 := by
    simp only [g, stepField, PiLp.smul_apply, PiLp.single_apply, if_true, smul_eq_mul, mul_one,
      ht]
    exact (by simp : EuclideanSpace.proj (0 : Fin 3) (EuclideanSpace.single 0 (1 : ℝ)) *
      (Pi.single 0 1 : Fin 3 → ℝ) 0 = 1)
  have hgn (t : ℝ) (ht : t < 0) : g t = 0 := by
    simp only [g, stepField, PiLp.smul_apply, PiLp.single_apply, if_true, smul_eq_mul, mul_one,
      not_le.2 ht]
    rfl
  have h1 : Filter.Tendsto g (nhdsWithin 0 (Iio 0)) (nhds 1) :=
    hg0 0 le_rfl ▸ (hg.tendsto 0).mono_left nhdsWithin_le_nhds
  have h2 : Filter.Tendsto g (nhdsWithin 0 (Iio 0)) (nhds 0) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t ht ↦ (hgn t ht).symm)
  exact one_ne_zero (tendsto_nhds_unique h1 h2)

theorem stepField_not_isFlat : ¬ stepField.IsFlat crossTrace :=
  fun h ↦ stepField_not_isSmooth h.1

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] {o : HQFT.ManifoldOrientation (𝓡 3) M}
  (tr : GaugeTrace 𝔤 ι) (V : OrientedVolume M o)

theorem chernSimonsAction_zero (k : ℤ) (s : ℂ) :
    chernSimonsAction tr V k s (⟨0, 0⟩ : GaugeField ι M) = 0 := by
  have hc (x : M) (u : TangentSpace (𝓡 3) x) (a : ι) :
      GaugeField.coeff (⟨0, 0⟩ : GaugeField ι M) x u a = 0 := by
    simp only [GaugeField.coeff, Pi.zero_apply, zero_apply, ofReal_zero, mul_zero, add_zero]
  have h0 : csForm tr (⟨0, 0⟩ : GaugeField ι M) = fun _ _ _ _ ↦ 0 := by
    funext x u v z
    simp only [csForm, hc, zero_mul, sub_self, add_zero, mul_zero, Finset.sum_const_zero]
  have h1 : (⟨(⟨0, 0⟩ : GaugeField ι M).re, -(⟨0, 0⟩ : GaugeField ι M).im⟩ : GaugeField ι M) =
      ⟨0, 0⟩ := by
    rw [neg_zero]
  rw [chernSimonsAction, h1, h0]
  simp only [OrientedVolume.integral, OrientedVolumeN.integral, smul_zero, integral_zero,
    mul_zero, add_zero]

variable {R : Type*} [NormedAddCommGroup R] [NormedSpace ℂ R]

theorem epsilon_transport_zero :
    (Classical.epsilon fun U : ℝ → R →L[ℂ] R ↦ U 0 = 1 ∧ ∀ t, HasDerivAt U 0 t) 1 = 1 := by
  have hex : ∃ U : ℝ → R →L[ℂ] R, U 0 = 1 ∧ ∀ t, HasDerivAt U 0 t :=
    ⟨fun _ ↦ 1, rfl, fun t ↦ hasDerivAt_const t 1⟩
  obtain ⟨h0, hd⟩ := Classical.epsilon_spec hex
  exact (is_const_of_deriv_eq_zero (fun t ↦ (hd t).differentiableAt) (fun t ↦ (hd t).deriv) 1
    0).trans h0

omit [MeasurableSpace M] in
theorem holonomy_trivial (A : GaugeField ι M) (γ : SmoothLoop M) :
    holonomy tr A γ (0 : 𝔤 →ₗ⁅ℝ⁆ (R →L[ℂ] R)) = 1 := by
  simp only [holonomy, LieHom.coe_zero, Pi.zero_apply, smul_zero, Finset.sum_const_zero,
    mul_zero, epsilon_transport_zero]

omit [MeasurableSpace M] in
theorem wilsonLine_eq_trace_holonomy [FiniteDimensional ℂ R] (A : GaugeField ι M)
    (γ : SmoothLoop M) (ρ : 𝔤 →ₗ⁅ℝ⁆ (R →L[ℂ] R)) :
    wilsonLine tr.basis A γ ρ = LinearMap.trace ℂ R (holonomy tr A γ ρ) :=
  rfl

omit [MeasurableSpace M] in
theorem wilsonLine_trivial_fin (A : GaugeField ι M) (γ : SmoothLoop M) (N : ℕ) :
    wilsonLine tr.basis A γ (0 : 𝔤 →ₗ⁅ℝ⁆ ((Fin N → ℂ) →L[ℂ] (Fin N → ℂ))) = N := by
  rw [wilsonLine_eq_trace_holonomy, holonomy_trivial]
  simp only [ContinuousLinearMap.toLinearMap_one, LinearMap.trace_one, Module.finrank_fin_fun]

theorem wilsonLoopExpectation_trivial
    [MeasurableSpace (∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] (ι → ℝ))]
    (DA : Measure (∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] (ι → ℝ))) (k : ℤ) (K : Link M 1) (N : ℕ)
    (hZ : ∫ w, exp (I * chernSimonsAction tr V k 0 ⟨w, 0⟩) ∂DA ≠ 0) :
    wilsonLoopExpectation tr V DA k K (0 : 𝔤 →ₗ⁅ℝ⁆ ((Fin N → ℂ) →L[ℂ] (Fin N → ℂ))) = N := by
  simp only [wilsonLoopExpectation, wilsonLine_trivial_fin, integral_mul_const]
  exact mul_div_cancel_left₀ _ hZ

theorem wilsonLoopExpectation_smul_measure
    [MeasurableSpace (∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] (ι → ℝ))]
    (DA : Measure (∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] (ι → ℝ))) (c : ℝ≥0∞) (hc0 : c ≠ 0)
    (hc : c ≠ ⊤) (k : ℤ) (K : Link M 1) {N : ℕ}
    (ρ : 𝔤 →ₗ⁅ℝ⁆ ((Fin N → ℂ) →L[ℂ] (Fin N → ℂ))) :
    wilsonLoopExpectation tr V (c • DA) k K ρ = wilsonLoopExpectation tr V DA k K ρ := by
  simp only [wilsonLoopExpectation, integral_smul_measure, Complex.real_smul]
  exact mul_div_mul_left _ _ (ofReal_ne_zero.2 (ENNReal.toReal_ne_zero.2 ⟨hc0, hc⟩))

theorem neumannZagier_pullback_line (c x : ℂ) (v : Fin 1 → ℂ) :
    Symplectic.pullbackOneForm 𝓘(ℝ, ℂ) neumannZagierForm (fun u : ℂ ↦ (u, c)) x v =
      c * v 0 / (2 * π) := by
  have hι : HasFDerivAt (fun u : ℂ ↦ (u, c)) ((ContinuousLinearMap.id ℝ ℂ).prod 0) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const c x)
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  simp only [Symplectic.pullbackOneForm, mfderiv_eq_fderiv, hι.fderiv, neumannZagierForm,
    ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.ofSubsingleton_apply_apply, Function.comp_apply]
  change (1 / (4 * π) : ℂ) * (c * v 0 - x * 0 + (x * 0 + c * v 0)) = c * v 0 / (2 * π)
  field_simp
  ring

theorem isNeumannZagierPotential_line (c : ℂ) :
    IsNeumannZagierPotential 𝓘(ℝ, ℂ) (fun u : ℂ ↦ (u, c)) (fun u ↦ c / (2 * π) * u) := by
  have hF (x : ℂ) : HasFDerivAt (fun u : ℂ ↦ c / (2 * π) * u)
      ((c / (2 * π)) • ContinuousLinearMap.id ℝ ℂ) x :=
    (hasFDerivAt_id x).const_smul (c / (2 * π))
  unfold IsNeumannZagierPotential Symplectic.IsActionIntegral
  refine ⟨mdifferentiable_iff_differentiable.2 fun x ↦ (hF x).differentiableAt, ?_⟩
  funext x
  ext v
  rw [neumannZagier_pullback_line, Symplectic.dFun, mfderiv_eq_fderiv, (hF x).fderiv]
  change (c / (2 * π)) * v 0 = c * v 0 / (2 * π)
  ring

theorem not_isNeumannZagierPotential_zero :
    ¬ IsNeumannZagierPotential 𝓘(ℝ, ℂ) (fun u : ℂ ↦ (u, (1 : ℂ))) (fun _ ↦ (0 : ℂ)) := by
  unfold IsNeumannZagierPotential Symplectic.IsActionIntegral
  rintro ⟨-, h⟩
  have h1 := congrArg (fun α ↦ α 0 ![1]) h
  simp only [neumannZagier_pullback_line, Symplectic.dFun, mfderiv_const] at h1
  change (0 : ℂ) = _ at h1
  simp [Real.pi_ne_zero] at h1

theorem torusKnotLagrangian_aPolynomial (r s : ℤ) (w : ℂ × ℂ)
    (hw : w ∈ torusKnotLagrangian r s) : exp w.1 * exp w.2 ^ (r * s) + 1 = 0 := by
  obtain ⟨h1, h2⟩ := hw
  have hsum : w.1 + ((r * s : ℤ) : ℂ) * w.2 = π * I := by
    apply Complex.ext <;> simp <;> linarith
  rw [← exp_int_mul, ← exp_add, hsum, exp_pi_mul_I]
  ring

theorem pi_I_mem_torusKnotLagrangian (r s : ℤ) :
    ((π * I : ℂ), (0 : ℂ)) ∈ torusKnotLagrangian r s := by
  simp [torusKnotLagrangian]

theorem zero_not_mem_torusKnotLagrangian (r s : ℤ) : (0 : ℂ × ℂ) ∉ torusKnotLagrangian r s := by
  simp [torusKnotLagrangian, Real.pi_ne_zero]

theorem canonicalOneForm_darboux (k : ℤ) (w δ : ℂ × ℂ) :
    canonicalOneForm k 0 w ![δ] = (k / π : ℂ) *
      Symplectic.liouvilleForm 2 (torusKnotDarboux w) ![torusKnotDarboux δ] := by
  simp [canonicalOneForm, thetaK, sigma, Symplectic.liouvilleForm, torusKnotDarboux,
    Fin.sum_univ_two]

theorem torusKnotCommutator_re_v_re_u (k : ℤ) :
    torusKnotCommutator k (reCLM ∘L snd ℝ ℂ ℂ) (reCLM ∘L fst ℝ ℂ ℂ) = 2 * π * I / k := by
  simp [torusKnotCommutator]

theorem torusKnotCommutator_im_u_im_v (k : ℤ) :
    torusKnotCommutator k (imCLM ∘L fst ℝ ℂ ℂ) (imCLM ∘L snd ℝ ℂ ℂ) = 2 * π * I / k := by
  simp [torusKnotCommutator]

theorem torusKnotCommutator_re_u_im_v (k : ℤ) :
    torusKnotCommutator k (reCLM ∘L fst ℝ ℂ ℂ) (imCLM ∘L snd ℝ ℂ ℂ) = 0 := by
  simp [torusKnotCommutator]

/-- The source's rule of quantisation `{f, g} → i [f, g]` (§3.1) for linear functions: `i` times the
commutator is the Poisson bracket of Chern–Simons theory at level `k` and `σ = 0`. -/
theorem I_mul_torusKnotCommutator (k : ℤ) (f g : ℂ × ℂ →L[ℝ] ℝ) (w : ℂ × ℂ) :
    I * torusKnotCommutator k f g =
      poissonBracket k 0 (fun y ↦ (f y : ℂ)) (fun y ↦ (g y : ℂ)) w := by
  have hd (h : ℂ × ℂ →L[ℝ] ℝ) (z : ℂ × ℂ) : fderiv ℝ (fun y ↦ (h y : ℂ)) w z = h z :=
    congrArg (fun L : ℂ × ℂ →L[ℝ] ℂ ↦ L z) (ofRealCLM ∘L h).hasFDerivAt.fderiv
  simp only [poissonBracket, torusKnotCommutator, hd, sigma, mul_zero, add_zero, sub_zero]
  ring_nf
  simp only [I_sq]
  ring

/-- The bracket `{Re v, Re u} = -2π/k` of (3.6) at `σ = 0`: together with the rule above it gives the
commutator `[Re v, Re u] = 2πi/k` of (B.3). -/
theorem poissonBracket_re_v_re_u (k : ℤ) (w : ℂ × ℂ) :
    poissonBracket k 0 (fun y ↦ (y.2.re : ℂ)) (fun y ↦ (y.1.re : ℂ)) w = -(2 * π / k) := by
  refine (I_mul_torusKnotCommutator k (reCLM ∘L snd ℝ ℂ ℂ) (reCLM ∘L fst ℝ ℂ ℂ) w).symm.trans ?_
  rw [torusKnotCommutator_re_v_re_u, mul_div_assoc', mul_left_comm, I_mul_I]
  ring

def axisCLM (c : ℝ) : 𝔼 →L[ℝ] (Fin 3 → ℝ) :=
  (c • EuclideanSpace.proj (0 : Fin 3)).smulRight (Pi.single 0 1)

def axisField (c : ℝ) : GaugeField (Fin 3) 𝔼 :=
  ⟨fun _ ↦ axisCLM c, 0⟩

theorem axisField_isSmooth (c : ℝ) : (axisField c).IsSmooth :=
  ⟨(axisCLM c).contMDiff.comp (contMDiff_snd_tangentBundle_modelSpace 𝔼 (𝓡 3)),
    by
      have h : (fun v : TangentBundle (𝓡 3) 𝔼 ↦ (axisField c).im v.1 v.2) =
          fun _ ↦ (0 : Fin 3 → ℝ) := by
        funext v
        rfl
      rw [h]
      exact contMDiff_const⟩

theorem axisField_coeff (c : ℝ) (x : 𝔼) (w : TangentSpace (𝓡 3) x) (a : Fin 3) :
    (axisField c).coeff x w a =
      if a = 0 then ((c * EuclideanSpace.proj (0 : Fin 3) w : ℝ) : ℂ) else 0 := by
  show (((c * EuclideanSpace.proj (0 : Fin 3) w) * (Pi.single (0 : Fin 3) (1 : ℝ) : Fin 3 → ℝ) a :
    ℝ) : ℂ) + I * ((0 : ℝ) : ℂ) = _
  split_ifs with ha
  · subst ha; simp
  · simp [ha]

theorem dForm_axisField_re (c : ℝ) (x : 𝔼) (u v : TangentSpace (𝓡 3) x) :
    dForm (axisField c).re x u v = 0 :=
  dForm_const _ (axisCLM c) (fun _ ↦ rfl) x u v

theorem dForm_axisField_im (c : ℝ) (x : 𝔼) (u v : TangentSpace (𝓡 3) x) :
    dForm (axisField c).im x u v = 0 :=
  dForm_const _ 0 (fun _ ↦ rfl) x u v

theorem crossTrace_repr_zero (d : Fin 3) : crossTrace.basis.repr 0 d = 0 :=
  (congrArg (fun f : Fin 3 →₀ ℝ ↦ f d) (LinearEquiv.map_zero crossTrace.basis.repr)).trans
    Finsupp.zero_apply

theorem crossTrace_form_zero (d : Fin 3) : crossTrace.form 0 (crossTrace.basis d) = 0 :=
  (congrArg (fun f : Cross3 →ₗ[ℝ] ℝ ↦ f (crossTrace.basis d))
    (LinearMap.map_zero crossTrace.form)).trans (LinearMap.zero_apply _)

theorem isFlat_axisField (c : ℝ) : (axisField c).IsFlat crossTrace := by
  refine ⟨axisField_isSmooth c, fun x u v d ↦ ?_⟩
  rw [dForm_axisField_re, dForm_axisField_im]
  simp [axisField_coeff]
  exact Or.inr (crossTrace_repr_zero d)

theorem axisField_one_ne_neg_one : axisField 1 ≠ axisField (-1) := by
  intro h
  have hp : (axisField 1).re 0 (EuclideanSpace.single 0 1) 0 = 1 := by
    show (1 * EuclideanSpace.proj (0 : Fin 3) (EuclideanSpace.single 0 (1 : ℝ))) *
      (Pi.single (0 : Fin 3) (1 : ℝ) : Fin 3 → ℝ) 0 = 1
    simp
  have hm : (axisField (-1)).re 0 (EuclideanSpace.single 0 1) 0 = -1 := by
    show (-1 * EuclideanSpace.proj (0 : Fin 3) (EuclideanSpace.single 0 (1 : ℝ))) *
      (Pi.single (0 : Fin 3) (1 : ℝ) : Fin 3 → ℝ) 0 = -1
    simp
  rw [h, hm] at hp
  norm_num at hp

theorem csForm_axisField (c : ℝ) : csForm crossTrace (axisField c) = fun _ _ _ _ ↦ 0 := by
  funext x u v z
  simp [csForm, dForm_axisField_re, dForm_axisField_im, axisField_coeff]
  exact Or.inl (Or.inl (Or.inl (crossTrace_form_zero 0)))

theorem chernSimonsAction_axisField {o : HQFT.ManifoldOrientation (𝓡 3) 𝔼}
    (V : OrientedVolume 𝔼 o) (c : ℝ) (k : ℤ) (s : ℂ) :
    chernSimonsAction crossTrace V k s (axisField c) = 0 := by
  have h1 : (⟨(axisField c).re, -(axisField c).im⟩ : GaugeField (Fin 3) 𝔼) = axisField c := by
    simp [axisField]
  rw [chernSimonsAction, h1, csForm_axisField]
  simp only [OrientedVolume.integral, OrientedVolumeN.integral, smul_zero, integral_zero,
    mul_zero, add_zero]

theorem rayTorsion_succ_single :
    rayTorsion (fun n ↦ (n + 1 : ℝ)) (fun n ↦ if n = 0 then 1 else 0) = 2 * π := by
  have hL := zetaRegularizedDet_of_finite (fun n : ℕ ↦ if n = 0 then (1 : ℝ) else 0) 1
    fun n hn ↦ by simp [Nat.one_le_iff_ne_zero.1 hn]
  rw [rayTorsion, zetaRegularizedDet_succ, hL, Real.sq_sqrt (mul_nonneg zero_le_two Real.pi_pos.le)]
  simp

def imAxisField (c : ℝ) : GaugeField (Fin 3) 𝔼 :=
  ⟨0, fun _ ↦ axisCLM c⟩

theorem imAxisField_isSmooth (c : ℝ) : (imAxisField c).IsSmooth :=
  ⟨by
      have h : (fun v : TangentBundle (𝓡 3) 𝔼 ↦ (imAxisField c).re v.1 v.2) =
          fun _ ↦ (0 : Fin 3 → ℝ) := by
        funext v
        rfl
      rw [h]
      exact contMDiff_const,
    (axisCLM c).contMDiff.comp (contMDiff_snd_tangentBundle_modelSpace 𝔼 (𝓡 3))⟩

theorem imAxisField_coeff (c : ℝ) (x : 𝔼) (w : TangentSpace (𝓡 3) x) (a : Fin 3) :
    (imAxisField c).coeff x w a =
      if a = 0 then I * ((c * EuclideanSpace.proj (0 : Fin 3) w : ℝ) : ℂ) else 0 := by
  show ((0 : ℝ) : ℂ) + I * (((c * EuclideanSpace.proj (0 : Fin 3) w) *
    (Pi.single (0 : Fin 3) (1 : ℝ) : Fin 3 → ℝ) a : ℝ) : ℂ) = _
  split_ifs with ha
  · subst ha; simp
  · simp [ha]

theorem isFlat_imAxisField (c : ℝ) : (imAxisField c).IsFlat crossTrace := by
  refine ⟨imAxisField_isSmooth c, fun x u v d ↦ ?_⟩
  rw [show dForm (imAxisField c).re x u v = 0 from dForm_const _ 0 (fun _ ↦ rfl) x u v,
    show dForm (imAxisField c).im x u v = 0 from dForm_const _ (axisCLM c) (fun _ ↦ rfl) x u v]
  simp [imAxisField_coeff]
  exact Or.inr (crossTrace_repr_zero d)

end ChernSimons.PerturbativeSanity
