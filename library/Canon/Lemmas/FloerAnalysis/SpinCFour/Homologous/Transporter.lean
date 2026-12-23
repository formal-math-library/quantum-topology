/-
Quaternions that carry one imaginary unit to another, extended over a thin set.
-/
import Canon.Lemmas.Topology.LogPieces
import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.Topology.ExtendFrom
import Mathlib.Topology.PartitionOfUnity

/-!
# Carrying one field of imaginary units to another

Let `u` and `v` be two continuous fields of quaternions with square `-1` on a space `Y`.  The
quaternions `q` with `q u = v q` form a complex line at each point.  A field of unit quaternions in
these lines that is given off a closed set `K` extends over `K` after a change near `K`, if around
each point the complement of `K` is connected and functions without zeros there have logarithms.

## Main results

* `FloerAnalysis.exists_tendsto_log`: a logarithm of a function with a limit has a limit.
* `FloerAnalysis.exists_tendsto_sub_finsum`: limits and partitions of unity.
* `FloerAnalysis.exists_transporter`: the extension.
-/

open scoped Topology Quaternion
open Set Filter

noncomputable section

namespace FloerAnalysis

/-- **Limits of logarithms.** If the exponential of `l` has a limit that is not zero and the set is
connected around the point, then `l` has a limit. -/
theorem exists_tendsto_log {Y : Type*} [TopologicalSpace Y] {A U : Set Y} {y : Y}
    (hA : ∀ U ∈ 𝓝 y, ∃ V ∈ 𝓝 y, V ⊆ U ∧ IsPreconnected (V ∩ A)) (hU : U ∈ 𝓝 y) {l : Y → ℂ}
    (hl : ContinuousOn l (U ∩ A)) {w : ℂ} (hw0 : w ≠ 0)
    (hw : Tendsto (fun x => Complex.exp (l x)) (𝓝[A] y) (𝓝 w)) : ∃ a, Tendsto l (𝓝[A] y) (𝓝 a) := by
  have h1 : Tendsto (fun x => Complex.exp (l x) / w) (𝓝[A] y) (𝓝 1) := by
    simpa [div_self hw0] using hw.div_const w
  have hs := h1.eventually (Complex.isOpen_slitPlane.mem_nhds Complex.one_mem_slitPlane)
  obtain ⟨V, hV, hVU, hVA⟩ := hA _ (inter_mem hU (eventually_nhdsWithin_iff.1 hs))
  rcases (V ∩ A).eq_empty_or_nonempty with he | ⟨a, ha⟩
  · refine ⟨0, ?_⟩
    have : 𝓝[A] y = ⊥ := by
      rw [← empty_mem_iff_bot, ← he]
      exact inter_mem (mem_nhdsWithin_of_mem_nhds hV) self_mem_nhdsWithin
    rw [this]
    exact tendsto_bot
  have hslit : ∀ x ∈ V ∩ A, Complex.exp (l x) / w ∈ Complex.slitPlane := fun x hx =>
    (hVU hx.1).2 hx.2
  have hlV : ContinuousOn l (V ∩ A) := hl.mono fun x hx => ⟨(hVU hx.1).1, hx.2⟩
  have h2 : ContinuousOn (fun x => Complex.log (Complex.exp (l x) / w) + Complex.log w) (V ∩ A) :=
    ((hlV.cexp.div_const w).clog hslit).add continuousOn_const
  have h3 : ∀ x ∈ V ∩ A, l x = Complex.log (Complex.exp (l x) / w) + Complex.log w +
      (l a - (Complex.log (Complex.exp (l a) / w) + Complex.log w)) := fun x hx => by
    have := Complex.log_sub_log_eq_of_isPreconnected hVA hlV h2 (fun z hz => by
      rw [Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero (hslit z hz)),
        Complex.exp_log hw0, div_mul_cancel₀ _ hw0]) ha hx
    linear_combination this
  refine ⟨Complex.log 1 + Complex.log w +
    (l a - (Complex.log (Complex.exp (l a) / w) + Complex.log w)), Tendsto.congr' ?_
    (((h1.clog Complex.one_mem_slitPlane).add_const _).add_const _)⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds hV, self_mem_nhdsWithin] with x hx hxA
  exact (h3 x ⟨hx, hxA⟩).symm

/-- **Sums with the weights of a partition of unity.** If the differences of `f` and the functions
`g i` have limits then so has the difference of `f` and the sum of the `g i`. -/
theorem exists_tendsto_sub_finsum {ι Y E : Type*} [TopologicalSpace Y] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (ρ : PartitionOfUnity ι Y) {y : Y} {F : Filter Y} (hF : F ≤ 𝓝 y) {f : Y → E}
    {g : ι → Y → E} (h : ∀ i ∈ ρ.fintsupport y, ∃ a, Tendsto (fun x => f x - g i x) F (𝓝 a)) :
    ∃ a, Tendsto (fun x => f x - ∑ᶠ i, ρ i x • g i x) F (𝓝 a) := by
  choose! a ha using h
  refine ⟨_, Tendsto.congr' ?_ (tendsto_finsetSum _ fun i hi =>
    ((ρ i).continuous.continuousAt.tendsto.mono_left hF).smul (ha i hi))⟩
  filter_upwards [hF (ρ.eventually_finsupport_subset y)] with x hx
  rw [finsum_eq_sum_of_support_subset _ fun i hi => hx ((ρ.mem_finsupport x).2 fun h0 => hi
    (by simp only [h0, zero_smul]))]
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
  rw [ρ.sum_finsupport' (mem_univ x) hx, one_smul]

/-! ### Imaginary units -/

variable {u v : ℍ[ℝ]}

/-- A quaternion with square `-1` has no real part. -/
theorem re_eq_zero_of_mul_self (hu : u * u = -1) : u.re = 0 := by
  have h0 := congrArg QuaternionAlgebra.re hu
  have h1 := congrArg QuaternionAlgebra.imI hu
  have h2 := congrArg QuaternionAlgebra.imJ hu
  have h3 := congrArg QuaternionAlgebra.imK hu
  simp at h0 h1 h2 h3
  by_contra h
  have e1 : u.imI = 0 := by
    have : u.re * u.imI = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left h
  have e2 : u.imJ = 0 := by
    have : u.re * u.imJ = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left h
  have e3 : u.imK = 0 := by
    have : u.re * u.imK = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left h
  rw [e1, e2, e3] at h0
  nlinarith [mul_self_nonneg u.re]

/-- The quaternions that commute with an imaginary unit are its complex numbers. -/
theorem eq_liftAux_of_commute (hu : u * u = -1) {c : ℍ[ℝ]} (hc : c * u = u * c) :
    c = Complex.liftAux u hu ⟨c.re, -(c * u).re⟩ := by
  have hr := re_eq_zero_of_mul_self hu
  have h0 := congrArg QuaternionAlgebra.re hu
  have h1 := congrArg QuaternionAlgebra.imI hc
  have h2 := congrArg QuaternionAlgebra.imJ hc
  have h3 := congrArg QuaternionAlgebra.imK hc
  simp [hr] at h0 h1 h2 h3
  rw [Complex.liftAux_apply]
  ext
  · simp [hr]
  · simp [hr]
    linear_combination c.imI * h0 + u.imJ / 2 * h3 - u.imK / 2 * h2
  · simp [hr]
    linear_combination c.imJ * h0 - u.imI / 2 * h3 + u.imK / 2 * h1
  · simp [hr]
    linear_combination c.imK * h0 + u.imI / 2 * h2 - u.imJ / 2 * h1

/-- The coordinates of a complex number seen as a quaternion. -/
theorem eq_mk_liftAux (hu : u * u = -1) (z : ℂ) :
    z = ⟨(Complex.liftAux u hu z).re, -(Complex.liftAux u hu z * u).re⟩ := by
  have hr := re_eq_zero_of_mul_self hu
  refine Complex.ext ?_ ?_
  · simp [Complex.liftAux_apply, hr]
  · simp [Complex.liftAux_apply, add_mul, hu, hr]

/-- The complex numbers of an imaginary unit commute with it. -/
theorem liftAux_mul_comm (hu : u * u = -1) (z : ℂ) :
    Complex.liftAux u hu z * u = u * Complex.liftAux u hu z := by
  have h := congrArg (Complex.liftAux u hu) (mul_comm z Complex.I)
  rwa [map_mul, map_mul, Complex.liftAux_apply_I] at h

/-- No imaginary unit is carried by zero alone. -/
theorem exists_sub_mul_mul_ne_zero (hu : u * u = -1) (v : ℍ[ℝ]) :
    ∃ a : ℍ[ℝ], a - v * a * u ≠ 0 := by
  by_contra! h
  have h1 : v = -u := by
    have := congrArg (· * u) (sub_eq_zero.1 (h 1))
    simp only [mul_one, one_mul, mul_assoc, hu] at this
    rw [this]
    simp
  have h2 : ∀ a, a * u = u * a := fun a => by
    have := congrArg (· * u) (sub_eq_zero.1 (h a))
    simp only [mul_assoc, hu, h1] at this
    rw [this]
    simp
  have hJ : ∀ a : ℍ[ℝ], a.imK * u.imI - a.imI * u.imK = 0 := fun a => by
    have := congrArg QuaternionAlgebra.imJ (h2 a)
    simp at this
    linarith
  have hK : ∀ a : ℍ[ℝ], a.imI * u.imJ - a.imJ * u.imI = 0 := fun a => by
    have := congrArg QuaternionAlgebra.imK (h2 a)
    simp at this
    linarith
  have h0 := congrArg QuaternionAlgebra.re hu
  have e1 : u.imI = 0 := by simpa using hJ ⟨0, 0, 0, 1⟩
  have e2 : u.imJ = 0 := by simpa using hK ⟨0, 1, 0, 0⟩
  have e3 : u.imK = 0 := by simpa using hJ ⟨0, 1, 0, 0⟩
  simp [re_eq_zero_of_mul_self hu, e1, e2, e3] at h0

/-! ### The extension -/

variable {Y : Type*} [TopologicalSpace Y] {K O : Set Y} {u v f : Y → ℍ[ℝ]}

/-- Around each point the given quaternions are a continuous field of quaternions without zeros
times complex numbers with a logarithm. -/
private theorem exists_local (hu : Continuous u) (hv : Continuous v) (hu2 : ∀ y, u y * u y = -1)
    (hv2 : ∀ y, v y * v y = -1) (hf : ContinuousOn f Kᶜ) (hf0 : ∀ y ∉ K, f y ≠ 0)
    (hfu : ∀ y ∉ K, f y * u y = v y * f y) {y : Y}
    (hV : ∀ U ∈ 𝓝 y, ∃ V ⊆ U, IsOpen V ∧ y ∈ V ∧ IsConnected (V \ K) ∧
      ∀ z : Y → ℂ, ContinuousOn z (V \ K) → (∀ x ∈ V \ K, z x ≠ 0) →
        ∃ l : Y → ℂ, ContinuousOn l (V \ K) ∧ ∀ x ∈ V \ K, Complex.exp (l x) = z x) :
    ∃ V, IsOpen V ∧ y ∈ V ∧ ∃ (q : Y → ℍ[ℝ]) (l : Y → ℂ), Continuous q ∧ (∀ x ∈ V, q x ≠ 0) ∧
      (∀ x, q x * u x = v x * q x) ∧ ContinuousOn l (V \ K) ∧
        ∀ x ∈ V \ K, f x = q x * Complex.liftAux (u x) (hu2 x) (Complex.exp (l x)) := by
  obtain ⟨a, ha⟩ := exists_sub_mul_mul_ne_zero (hu2 y) (v y)
  set q : Y → ℍ[ℝ] := fun x => a - v x * a * u x with hq
  have hqc : Continuous q := by fun_prop
  have hqu : ∀ x, q x * u x = v x * q x := fun x => by
    simp only [hq, sub_mul, mul_sub, mul_assoc, hu2]
    rw [← mul_assoc (v x) (v x), hv2]
    simp [sub_eq_add_neg, add_comm]
  obtain ⟨V, hVq, hVo, hyV, -, hlog⟩ := hV _ ((isOpen_ne.preimage hqc).mem_nhds ha)
  set c : Y → ℍ[ℝ] := fun x => (q x)⁻¹ * f x with hc
  have hcc : ContinuousOn c (V \ K) := (hqc.continuousOn.inv₀ fun x hx => hVq hx.1).mul
    (hf.mono fun x hx => hx.2)
  have hcu : ∀ x ∈ V \ K, c x * u x = u x * c x := fun x hx => by
    have h1 : (q x)⁻¹ * v x = u x * (q x)⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq₀ (hVq hx.1), mul_assoc, ← hqu, ← mul_assoc,
        inv_mul_cancel₀ (hVq hx.1), one_mul]
    simp only [hc]
    rw [mul_assoc, hfu x hx.2, ← mul_assoc, h1, mul_assoc]
  have hce : ∀ x ∈ V \ K, c x = Complex.liftAux (u x) (hu2 x) ⟨(c x).re, -(c x * u x).re⟩ :=
    fun x hx => eq_liftAux_of_commute (hu2 x) (hcu x hx)
  obtain ⟨l, hl, hle⟩ := hlog (fun x => ⟨(c x).re, -(c x * u x).re⟩)
      (Complex.equivRealProdCLM.symm.continuous.comp_continuousOn
        ((Quaternion.continuous_re.comp_continuousOn hcc).prodMk
          (Quaternion.continuous_re.comp_continuousOn (hcc.mul hu.continuousOn)).neg))
      fun x hx h0 => by
        have := hce x hx
        rw [h0, map_zero] at this
        exact mul_ne_zero (inv_ne_zero (hVq hx.1)) (hf0 x hx.2) this
  refine ⟨V, hVo, hyV, q, l, hqc, hVq, hqu, hl, fun x hx => ?_⟩
  rw [hle x hx, ← hce x hx, ← mul_assoc, mul_inv_cancel₀ (hVq hx.1), one_mul]

omit [TopologicalSpace Y] in
/-- Complex numbers as quaternions depend continuously on the imaginary unit. -/
private theorem tendsto_liftAux {F : Filter Y} (hu2 : ∀ y, u y * u y = -1) {z : Y → ℂ} {a : ℂ}
    {c : ℍ[ℝ]} (hc2 : c * c = -1) (hu : Tendsto u F (𝓝 c)) (hz : Tendsto z F (𝓝 a)) :
    Tendsto (fun y => Complex.liftAux (u y) (hu2 y) (z y)) F (𝓝 (Complex.liftAux c hc2 a)) := by
  simp only [Complex.liftAux_apply]
  exact ((continuous_algebraMap ℝ ℍ[ℝ]).continuousAt.tendsto.comp
    (Complex.continuous_re.continuousAt.tendsto.comp hz)).add
      ((Complex.continuous_im.continuousAt.tendsto.comp hz).smul hu)

/-- **Carrying one field of imaginary units to another.** Quaternions that do so off a closed set,
around whose complement functions without zeros have logarithms, extend over it after a change near
it. -/
theorem exists_transporter [NormalSpace Y] [ParacompactSpace Y] (hK : IsClosed K)
    (hO : IsOpen O) (hKO : K ⊆ O)
    (hV : ∀ y, ∀ U ∈ 𝓝 y, ∃ V ⊆ U, IsOpen V ∧ y ∈ V ∧ IsConnected (V \ K) ∧
      ∀ z : Y → ℂ, ContinuousOn z (V \ K) → (∀ x ∈ V \ K, z x ≠ 0) →
        ∃ l : Y → ℂ, ContinuousOn l (V \ K) ∧ ∀ x ∈ V \ K, Complex.exp (l x) = z x)
    (hu : Continuous u) (hv : Continuous v) (hu2 : ∀ y, u y * u y = -1)
    (hv2 : ∀ y, v y * v y = -1) (hf : ContinuousOn f Kᶜ) (hf0 : ∀ y ∉ K, f y ≠ 0)
    (hfu : ∀ y ∉ K, f y * u y = v y * f y) :
    ∃ g : Y → ℍ[ℝ], Continuous g ∧ (∀ y, g y ≠ 0) ∧ (∀ y, g y * u y = v y * g y) ∧
      ∀ y ∉ O, g y = f y := by
  have hd : Dense Kᶜ := fun y => mem_closure_iff_nhds.2 fun U hU => by
    obtain ⟨V, hVU, -, -, hVK, -⟩ := hV y U hU
    exact hVK.nonempty.mono (inter_subset_inter_left _ hVU)
  choose V hVo hyV q l hq hq0 hqu hl hfl using fun y =>
    exists_local (K := K) hu hv hu2 hv2 hf hf0 hfu (hV y)
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ V hVo
    fun y _ => mem_iUnion.2 ⟨y, hyV y⟩
  set b : Y → ℂ := fun x => ∑ᶠ i, ρ i x • l i x with hb
  obtain ⟨O', hO', hKO', hO'O⟩ := normal_exists_closure_subset hK hO hKO
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_continuous_zero_one_of_isClosed hO.isClosed_compl
    isClosed_closure (disjoint_compl_left_iff_subset.2 hO'O)
  set F : Y → ℍ[ℝ] := fun x => f x * Complex.liftAux (u x) (hu2 x) (Complex.exp (-(χ x • b x)))
    with hF
  have hE0 : ∀ x (z : ℂ), Complex.liftAux (u x) (hu2 x) (Complex.exp z) ≠ 0 := fun x z h => by
    have := eq_mk_liftAux (hu2 x) (Complex.exp z)
    rw [h] at this
    exact Complex.exp_ne_zero z (this.trans (by simp; rfl))
  have hbI : ∀ y, ∀ᶠ x in 𝓝 y, b x = ∑ i ∈ ρ.fintsupport y, ρ i x • l i x := fun y => by
    filter_upwards [ρ.eventually_finsupport_subset y] with x hx
    refine finsum_eq_sum_of_support_subset _ fun i hi => hx ?_
    exact (ρ.mem_finsupport x).2 fun h0 => hi (by simp only [h0, zero_smul])
  have hFc : ∀ y ∉ K, Tendsto F (𝓝[Kᶜ] y) (𝓝 (F y)) := fun y hy => by
    have hbc : ContinuousWithinAt b Kᶜ y := by
      refine ContinuousWithinAt.congr_of_eventuallyEq ?_ (nhdsWithin_le_nhds (hbI y))
        (hbI y).self_of_nhds
      refine tendsto_finsetSum _ fun i hi => ?_
      have hyi : y ∈ V i := hρ i ((ρ.mem_fintsupport_iff y i).1 hi)
      exact (ρ i).continuous.continuousWithinAt.smul ((hl i y ⟨hyi, hy⟩).mono_of_mem_nhdsWithin
        (inter_mem (mem_nhdsWithin_of_mem_nhds ((hVo i).mem_nhds hyi)) self_mem_nhdsWithin))
    exact (hf y hy).tendsto.mul (tendsto_liftAux hu2 (hu2 y)
      ((hu.tendsto y).mono_left nhdsWithin_le_nhds)
      (χ.continuous.continuousWithinAt.smul hbc).neg.cexp)
  have hlim : ∀ y, ∃ c, c ≠ 0 ∧ Tendsto F (𝓝[Kᶜ] y) (𝓝 c) := fun y => by
    by_cases hy : y ∈ K
    · obtain ⟨a, h2⟩ : ∃ a, Tendsto (fun x => l y x - b x) (𝓝[Kᶜ] y) (𝓝 a) := by
        refine exists_tendsto_sub_finsum ρ nhdsWithin_le_nhds fun i hi => ?_
        have hyi : y ∈ V i := hρ i ((ρ.mem_fintsupport_iff y i).1 hi)
        set c : Y → ℍ[ℝ] := fun x => (q y x)⁻¹ * q i x with hc
        have hcc : ContinuousAt c y :=
          ((hq y).continuousAt.inv₀ (hq0 y y (hyV y))).mul (hq i).continuousAt
        have hcu : c y * u y = u y * c y := by
          have h1 : (q y y)⁻¹ * v y = u y * (q y y)⁻¹ := by
            rw [eq_mul_inv_iff_mul_eq₀ (hq0 y y (hyV y)), mul_assoc, ← hqu, ← mul_assoc,
              inv_mul_cancel₀ (hq0 y y (hyV y)), one_mul]
          simp only [hc]
          rw [mul_assoc, hqu i, ← mul_assoc, h1, mul_assoc]
        have hw : Tendsto (fun x => Complex.exp (l y x - l i x)) (𝓝[Kᶜ] y)
            (𝓝 ⟨(c y).re, -(c y * u y).re⟩) := by
          refine Tendsto.congr' ?_ ((Complex.equivRealProdCLM.symm.continuous.continuousAt.comp
            ((Quaternion.continuous_re.continuousAt.comp hcc).prodMk
              (Quaternion.continuous_re.continuousAt.comp
                (hcc.mul hu.continuousAt)).neg)).tendsto.mono_left nhdsWithin_le_nhds)
          filter_upwards [self_mem_nhdsWithin,
            mem_nhdsWithin_of_mem_nhds ((hVo y).mem_nhds (hyV y)),
            mem_nhdsWithin_of_mem_nhds ((hVo i).mem_nhds hyi)] with x hx hxy hxi
          have h1 : c x = Complex.liftAux (u x) (hu2 x) (Complex.exp (l y x - l i x)) := by
            have h2 := hfl y x ⟨hxy, hx⟩
            rw [hfl i x ⟨hxi, hx⟩] at h2
            have h3 : q i x = q y x * Complex.liftAux (u x) (hu2 x)
                (Complex.exp (l y x - l i x)) := by
              refine mul_right_cancel₀ (hE0 x (l i x)) ?_
              rw [h2, mul_assoc, ← map_mul, ← Complex.exp_add, sub_add_cancel]
            simp only [hc]
            rw [h3, ← mul_assoc, inv_mul_cancel₀ (hq0 y x hxy), one_mul]
          rw [eq_mk_liftAux (hu2 x) (Complex.exp (l y x - l i x)), ← h1]
          rfl
        have hw0 : (⟨(c y).re, -(c y * u y).re⟩ : ℂ) ≠ 0 := fun h0 => by
          have := eq_liftAux_of_commute (hu2 y) hcu
          rw [h0, map_zero] at this
          exact mul_ne_zero (inv_ne_zero (hq0 y y (hyV y))) (hq0 i y hyi) this
        exact exists_tendsto_log (fun U hU => by
          obtain ⟨W, hWU, hWo, hyW, hW, -⟩ := hV y U hU
          exact ⟨W, hWo.mem_nhds hyW, hWU, hW.isPreconnected⟩)
          (inter_mem ((hVo y).mem_nhds (hyV y)) ((hVo i).mem_nhds hyi))
          (((hl y).mono fun x hx => ⟨hx.1.1, hx.2⟩).sub
            ((hl i).mono fun x hx => ⟨hx.1.2, hx.2⟩)) hw0 hw
      refine ⟨_, mul_ne_zero (hq0 y y (hyV y)) (hE0 y _), Tendsto.congr' ?_
        (((hq y).continuousWithinAt (s := Kᶜ) (x := y)).tendsto.mul
          (tendsto_liftAux hu2 (hu2 y) ((hu.tendsto y).mono_left nhdsWithin_le_nhds) h2.cexp))⟩
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds ((hVo y).mem_nhds (hyV y)),
        mem_nhdsWithin_of_mem_nhds (hO'.mem_nhds (hKO' hy))] with x hx hxV hxO
      simp only [hF]
      rw [hfl y x ⟨hxV, hx⟩, hχ1 (subset_closure hxO), mul_assoc, ← map_mul, ← Complex.exp_add]
      simp [sub_eq_add_neg]
    · exact ⟨F y, mul_ne_zero (hf0 y hy) (hE0 _ _), hFc y hy⟩
  have hFK : ∀ x ∉ K, extendFrom Kᶜ F x = F x := fun x hx => extendFrom_eq (hd x) (hFc x hx)
  have hcont : Continuous (extendFrom Kᶜ F) := continuousOn_univ.1 <|
    continuousOn_extendFrom (by simp [hd.closure_eq]) fun x _ => (hlim x).imp fun c hc => hc.2
  refine ⟨extendFrom Kᶜ F, hcont, fun y => ?_, fun y => congrFun (Continuous.ext_on hd
    (hcont.mul hu) (hv.mul hcont) fun x hx => ?_) y, fun y hy => ?_⟩
  · obtain ⟨c, hc0, hc⟩ := hlim y
    rwa [extendFrom_eq (hd y) hc]
  · rw [Pi.mul_apply, Pi.mul_apply, hFK x hx]
    simp only [hF]
    rw [mul_assoc, liftAux_mul_comm, ← mul_assoc, hfu x hx, mul_assoc]
  · rw [hFK y fun h => hy (hKO h)]
    simp [hF, hχ0 hy]

end FloerAnalysis
