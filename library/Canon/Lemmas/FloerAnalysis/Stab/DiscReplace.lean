/-
Quartic sections changed inside a coordinate disc.
-/
import Canon.Lemmas.FloerAnalysis.IND.RegionRepair
import Canon.Lemmas.FloerAnalysis.Stab.DiscShrink
import Canon.Lemmas.FloerAnalysis.Stab.QuarticTransport

/-!
# Quartic sections changed inside a coordinate disc

A section of the fourth power of the tangent bundle can be given any component in the disc of a
coordinate that agrees with its own near the boundary of the disc.  In this way its simple zeros
leave a smaller disc, with their signs, without leaving the disc.

## Main definitions

* `FloerAnalysis.Stab.discReplace`: the changed section.

## Main results

* `FloerAnalysis.Stab.exists_hasFDerivAt_change`: the sign of a simple zero in another chart.
* `FloerAnalysis.Stab.exists_section_off_disc`: the zeros moved out of the smaller disc.
-/

noncomputable section

open Set Filter Metric HeegaardFloer.ModelDisk
open scoped Manifold ContDiff Topology

namespace FloerAnalysis.Stab

open IND

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

open Classical in
/-- The section with component `h` in the coordinate `e`, and `σ` outside its domain. -/
def discReplace (e : OpenPartialHomeomorph S ℂ) (h : ℂ → ℂ) (σ : S → ℂ) (x : S) : ℂ :=
  if x ∈ e.source then deriv (chartAt ℂ x ∘ e.symm) (e x) ^ 4 * h (e x) else σ x

/-- Outside the domain of the coordinate the section is unchanged. -/
theorem discReplace_of_notMem {e : OpenPartialHomeomorph S ℂ} (h : ℂ → ℂ) (σ : S → ℂ) {x : S}
    (hx : x ∉ e.source) : discReplace e h σ x = σ x := if_neg hx

variable [RiemannSurface S] {e φ χ : OpenPartialHomeomorph S ℂ} {σ : S → ℂ}

/-- A simple zero of a section keeps its sign from one chart to another. -/
theorem exists_hasFDerivAt_change (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    (hχ : χ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) {x : S} (hxφ : x ∈ φ.source) (hxχ : x ∈ χ.source)
    (h0 : quarticComponent σ φ x = 0) {s : ℝ} {L : ℂ →L[ℝ] ℂ}
    (hL : HasFDerivAt (fun z => quarticComponent σ φ (φ.symm z)) L (φ x)) (hs : 0 < s * L.det) :
    ∃ L' : ℂ →L[ℝ] ℂ,
      HasFDerivAt (fun z => quarticComponent σ χ (χ.symm z)) L' (χ x) ∧ 0 < s * L'.det := by
  set T := φ ∘ χ.symm
  set k := deriv T (χ x) with hk
  have hT : HasStrictDerivAt T k (χ x) := ChartChange.hasStrictDerivAt hχ hφ hxχ hxφ
  set D : ℂ →L[ℝ] ℂ := k • ContinuousLinearMap.id ℝ ℂ with hD
  have hTD : HasFDerivAt T D (χ x) := by
    refine hT.hasDerivAt.hasFDerivAt.restrictScalars ℝ |>.congr_fderiv ?_
    ext v
    simp [hD, mul_comm]
  have hTx : T (χ x) = φ x := by simp [T, χ.left_inv hxχ]
  set M : ℂ → ℂ := fun z => deriv (χ ∘ φ.symm) (T z) ^ 4 with hM
  have hcM : ContinuousAt M (χ x) := by
    have h1 := ((ChartChange.continuousOn_deriv hφ hχ).continuousAt
      ((φ.open_source.inter χ.open_source).mem_nhds ⟨hxφ, hxχ⟩)).comp_of_eq
        (χ.continuousAt_symm (χ.map_source hxχ)) (χ.left_inv hxχ)
    exact h1.pow 4
  have hG := (hTx ▸ hL : HasFDerivAt (fun z => quarticComponent σ φ (φ.symm z)) L (T (χ x))).comp
    (χ x) hTD
  have hG0 : quarticComponent σ φ (φ.symm (T (χ x))) = 0 := by
    rw [hTx, φ.left_inv hxφ]; exact h0
  refine ⟨M (χ x) • L.comp D,
    (RegionIndex.hasFDerivAt_mul_of_eq_zero hcM hG hG0).congr_of_eventuallyEq ?_, ?_⟩
  · filter_upwards [(χ.continuousAt_symm (χ.map_source hxχ)).preimage_mem_nhds
        (φ.open_source.mem_nhds (by rwa [χ.left_inv hxχ])),
      χ.open_target.mem_nhds (χ.map_source hxχ)] with z hz hzt
    rw [quarticComponent_change hφ hχ σ hz (χ.map_target hzt), chartSlope_self]
    simp [hM, T, φ.left_inv hz]
  · have hk0 : k ≠ 0 := ChartChange.deriv_ne_zero hχ hφ hxχ hxφ
    have hM0 : M (χ x) ≠ 0 := pow_ne_zero _ (hTx ▸ ChartChange.deriv_ne_zero hφ hχ hxφ hxχ)
    have hdD : D.det = Complex.normSq k := by
      rw [hD, clm_det_smul]
      simp [ContinuousLinearMap.det]
    have hdc : (L.comp D).det = L.det * D.det :=
      LinearMap.det_comp (L : ℂ →ₗ[ℝ] ℂ) (D : ℂ →ₗ[ℝ] ℂ)
    rw [clm_det_smul, hdc, hdD]
    have h1 := Complex.normSq_pos.2 hM0
    have h2 := Complex.normSq_pos.2 hk0
    calc (0 : ℝ) < Complex.normSq (M (χ x)) * Complex.normSq k * (s * L.det) := by positivity
      _ = _ := by ring

variable (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) {h : ℂ → ℂ}
include he

/-- The components of the changed section in the domain of the coordinate. -/
theorem quarticComponent_discReplace (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) {x : S}
    (hxe : x ∈ e.source) (hxφ : x ∈ φ.source) :
    quarticComponent (discReplace e h σ) φ x = deriv (φ ∘ e.symm) (e x) ^ 4 * h (e x) := by
  rw [quarticComponent, discReplace, if_pos hxe, ← mul_assoc, ← mul_pow,
    ChartChange.deriv_mul_deriv he (IsManifold.chart_mem_maximalAtlas x) hφ hxe
      (mem_chart_source ℂ x) hxφ]

/-- In the coordinate the component of the changed section is `h`. -/
theorem quarticComponent_discReplace_self {x : S} (hxe : x ∈ e.source) :
    quarticComponent (discReplace e h σ) e x = h (e x) := by
  rw [quarticComponent_discReplace he he hxe hxe, ChartChange.deriv_self hxe, one_pow, one_mul]

/-- In the domain the changed section vanishes where `h` does. -/
theorem discReplace_eq_zero_iff {x : S} (hxe : x ∈ e.source) :
    discReplace e h σ x = 0 ↔ h (e x) = 0 := by
  rw [discReplace, if_pos hxe, mul_eq_zero,
    or_iff_right (pow_ne_zero 4 (ChartChange.deriv_ne_zero he
      (IsManifold.chart_mem_maximalAtlas x) hxe (mem_chart_source ℂ x)))]

/-- Where `h` is the component of the section the section is unchanged. -/
theorem discReplace_eq {x : S}
    (hx : x ∈ e.source) (hxh : h (e x) = quarticComponent σ e x) :
    discReplace e h σ x = σ x := by
  rw [discReplace, if_pos hx, hxh, quarticComponent, ← mul_assoc, ← mul_pow,
    ChartChange.deriv_mul_deriv (IsManifold.chart_mem_maximalAtlas x) he
      (IsManifold.chart_mem_maximalAtlas x) (mem_chart_source ℂ x) hx (mem_chart_source ℂ x),
    ChartChange.deriv_self (mem_chart_source ℂ x), one_pow, one_mul]

variable (ht : e.target = ball 0 4) {r : ℝ} (hr : r < 4)
  (hh : ∀ x ∈ e.source, r < ‖e x‖ → h (e x) = quarticComponent σ e x)
include ht hr hh

/-- Outside a smaller closed disc the section is unchanged, near every point. -/
theorem eventually_discReplace_eq {x : S} (hx : x ∈ e.source → r < ‖e x‖) :
    discReplace e h σ =ᶠ[𝓝 x] σ := by
  have hsub : closedBall (0 : ℂ) r ⊆ e.target := ht ▸ closedBall_subset_ball hr
  have hK : IsCompact (e.symm '' closedBall 0 r) :=
    (isCompact_closedBall _ _).image_of_continuousOn (e.continuousOn_symm.mono hsub)

  have hxK : x ∉ e.symm '' closedBall 0 r := by
    rintro ⟨z, hz, rfl⟩
    have := hx (e.map_target (hsub hz))
    rw [e.right_inv (hsub hz)] at this
    exact absurd (mem_closedBall_zero_iff.1 hz) (not_le.2 this)
  filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hxK] with y hy
  by_cases hye : y ∈ e.source
  · have hyr : r < ‖e y‖ := by
      by_contra hle
      exact hy ⟨e y, mem_closedBall_zero_iff.2 (not_lt.1 hle), e.left_inv hye⟩
    exact discReplace_eq he hye (hh y hye hyr)
  · exact discReplace_of_notMem h σ hye

/-- The changed section is continuous. -/
theorem continuousOn_discReplace (hc : ContinuousOn h (ball 0 4))
    (hσ : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ContinuousOn (quarticComponent σ φ) φ.source)
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) :
    ContinuousOn (quarticComponent (discReplace e h σ) φ) φ.source := by
  intro x hx
  by_cases hxe : x ∈ e.source
  · refine ContinuousAt.continuousWithinAt ?_
    have hev : quarticComponent (discReplace e h σ) φ =ᶠ[𝓝 x]
        fun y => deriv (φ ∘ e.symm) (e y) ^ 4 * h (e y) := by
      filter_upwards [(e.open_source.inter φ.open_source).mem_nhds ⟨hxe, hx⟩] with y hy
      exact quarticComponent_discReplace he hφ hy.1 hy.2
    refine ContinuousAt.congr ?_ hev.symm
    have h1 : ContinuousAt (fun y => deriv (φ ∘ e.symm) (e y)) x :=
      (ChartChange.continuousOn_deriv he hφ).continuousAt
        ((e.open_source.inter φ.open_source).mem_nhds ⟨hxe, hx⟩)
    exact (h1.pow 4).mul ((hc.continuousAt (isOpen_ball.mem_nhds (ht ▸ e.map_source hxe))).comp
      (e.continuousAt hxe))
  · exact (hσ φ hφ x hx).congr_of_eventuallyEq ((quarticComponent_eventuallyEq
      (eventually_discReplace_eq he ht hr hh fun h => absurd h hxe)).filter_mono
        nhdsWithin_le_nhds) (quarticComponent_eventuallyEq
      (eventually_discReplace_eq he ht hr hh fun h => absurd h hxe)).self_of_nhds

omit hr hh
/-- **Moving the zeros out of a smaller disc.**  The signed sum over the zeros of a function that
is constant on the disc does not change. -/
theorem exists_section_off_disc
    (hσ : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ContinuousOn (quarticComponent σ φ) φ.source)
    {Z : Finset S} {sgn : S → ℤ} (hzero : ∀ p, σ p = 0 ↔ p ∈ Z)
    (hsgn : ∀ q ∈ Z, (sgn q = 1 ∨ sgn q = -1) ∧ ∃ L : ℂ →L[ℝ] ℂ,
      HasFDerivAt (fun z => quarticComponent σ (chartAt ℂ q) ((chartAt ℂ q).symm z)) L
        (chartAt ℂ q q) ∧ 0 < sgn q * L.det) :
    ∃ (σ' : S → ℂ) (Z' : Finset S) (sgn' : S → ℤ),
      (∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ContinuousOn (quarticComponent σ' φ) φ.source) ∧
      (∀ p, σ' p = 0 ↔ p ∈ Z') ∧
      (∀ q ∈ Z', (sgn' q = 1 ∨ sgn' q = -1) ∧ ∃ L : ℂ →L[ℝ] ℂ,
        HasFDerivAt (fun z => quarticComponent σ' (chartAt ℂ q) ((chartAt ℂ q).symm z)) L
          (chartAt ℂ q q) ∧ 0 < sgn' q * L.det) ∧
      (∀ x ∉ e.source, σ' x = σ x) ∧ (∀ q ∈ Z', q ∈ e.source → 16 / 5 < ‖e q‖) ∧
      ∀ (f : S → ℤ) (n : ℤ), (∀ x ∈ e.source, f x = n) →
        ∑ q ∈ Z', sgn' q * f q = ∑ q ∈ Z, sgn q * f q := by
  classical
  set F : Set ℂ := e '' {q | q ∈ Z ∧ q ∈ e.source} with hF
  obtain ⟨ρ, hρc, hρi, hρm, hρs, hρid, hρF, hρd⟩ := exists_shrink
    ((Z.finite_toSet.subset fun q hq => hq.1).image e : F.Finite)
  set g : ℂ → ℂ := fun z => quarticComponent σ e (e.symm z) with hg
  have hρt : ∀ x ∈ e.source, ρ (e x) ∈ e.target := fun x hx => ht ▸ hρm (ht ▸ e.map_source hx)
  set π : S → S := fun x => if x ∈ e.source then e.symm (ρ (e x)) else x with hπ
  have hπe : ∀ x, π x ∈ e.source ↔ x ∈ e.source := fun x => by
    by_cases hx : x ∈ e.source
    · simp [hπ, hx, e.map_target (hρt x hx)]
    · simp [hπ, hx]
  have hπb : Function.Bijective π := by
    constructor
    · intro x x' hxx
      have hiff : x ∈ e.source ↔ x' ∈ e.source := by rw [← hπe x, hxx, hπe x']
      by_cases hx : x ∈ e.source
      · have hx' := hiff.1 hx
        simp only [hπ, hx, hx', if_true] at hxx
        exact e.injOn hx hx' (hρi (e.symm.injOn (hρt x hx) (hρt x' hx') hxx))
      · have hx' : x' ∉ e.source := fun h => hx (hiff.2 h)
        simpa [hπ, hx, hx'] using hxx
    · intro y
      by_cases hy : y ∈ e.source
      · obtain ⟨z, hz, hzy⟩ := hρs (ht ▸ e.map_source hy : e y ∈ ball (0 : ℂ) 4)
        rw [← ht] at hz
        exact ⟨e.symm z, by simp [hπ, e.map_target hz, e.right_inv hz, hzy, e.left_inv hy]⟩
      · exact ⟨y, by simp [hπ, hy]⟩
  have hzero' : ∀ x, discReplace e (fun z => g (ρ z)) σ x = 0 ↔
      x ∈ Z.preimage π hπb.1.injOn := fun x => by
    rw [Finset.mem_preimage, ← hzero]
    by_cases hx : x ∈ e.source
    · rw [discReplace_eq_zero_iff he hx]
      have hy := e.map_target (hρt x hx)
      simp only [hπ, hx, if_true, hg, quarticComponent, mul_eq_zero, pow_eq_zero_iff,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true]
      exact or_iff_right (ChartChange.deriv_ne_zero (IsManifold.chart_mem_maximalAtlas _) he
        (mem_chart_source ℂ _) hy)
    · simp [discReplace_of_notMem _ σ hx, hπ, hx]
  have hfar : ∀ x ∈ e.source, 39 / 10 < ‖e x‖ → g (ρ (e x)) = quarticComponent σ e x :=
    fun x hx h => by simp [hg, hρid _ h.le, e.left_inv hx]
  refine ⟨discReplace e (fun z => g (ρ z)) σ, Z.preimage π hπb.1.injOn, fun x => sgn (π x),
    fun φ hφ => continuousOn_discReplace he ht (by norm_num) hfar ?_ hσ hφ, hzero', ?_,
    fun x hx => discReplace_of_notMem _ _ hx, ?_, fun f n hf => ?_⟩
  · refine ((hσ e he).comp e.continuousOn_symm fun z hz => e.map_target hz).comp
      hρc.continuousOn fun z hz => ?_
    rw [ht]
    exact hρm hz
  · intro x hx
    rw [Finset.mem_preimage] at hx
    obtain ⟨hs, L, hL, hdet⟩ := hsgn _ hx
    refine ⟨hs, ?_⟩
    by_cases hxe : x ∈ e.source
    · have hy : π x = e.symm (ρ (e x)) := if_pos hxe
      have hye := (hπe x).2 hxe
      obtain ⟨L₁, hL₁, hd₁⟩ := exists_hasFDerivAt_change (IsManifold.chart_mem_maximalAtlas _) he
        (mem_chart_source ℂ (π x)) hye (by simp [quarticComponent, (hzero _).2 hx]) hL hdet
      have hey : e (π x) = ρ (e x) := by rw [hy, e.right_inv (hρt x hxe)]
      obtain ⟨L₂, hL₂, hd₂⟩ := hρd (e x) ⟨π x, ⟨hx, hye⟩, hey⟩
      rw [hey] at hL₁
      have hcomp := hL₁.comp (e x) hL₂
      refine exists_hasFDerivAt_change he (IsManifold.chart_mem_maximalAtlas x) hxe
        (mem_chart_source ℂ x) ?_ (L := L₁.comp L₂) ?_ ?_
      · rw [quarticComponent_discReplace_self he hxe]
        simp [hg, ← hy, quarticComponent, (hzero _).2 hx]
      · refine hcomp.congr_of_eventuallyEq ?_
        filter_upwards [e.open_target.mem_nhds (e.map_source hxe)] with z hz
        rw [quarticComponent_discReplace_self he (e.map_target hz), e.right_inv hz]
        rfl
      · rw [show (L₁.comp L₂).det = L₁.det * L₂.det from
          LinearMap.det_comp (L₁ : ℂ →ₗ[ℝ] ℂ) (L₂ : ℂ →ₗ[ℝ] ℂ), ← mul_assoc]
        exact mul_pos hd₁ hd₂
    · have hy : π x = x := if_neg hxe
      simp only [hy] at hx hdet hL ⊢
      refine ⟨L, hL.congr_of_eventuallyEq ?_, hdet⟩
      have hev := quarticComponent_eventuallyEq (χ := chartAt ℂ x)
        (eventually_discReplace_eq he (h := fun z => g (ρ z)) ht (r := 39 / 10) (by norm_num) hfar
          (fun h => absurd h hxe))
      exact ((chartAt ℂ x).continuousAt_symm ((chartAt ℂ x).map_source (mem_chart_source ℂ x)))
        |>.eventually (by rwa [(chartAt ℂ x).left_inv (mem_chart_source ℂ x)])
  · intro q hq hqe
    rw [Finset.mem_preimage] at hq
    by_contra h
    refine hρF (e q) (not_lt.1 h) ⟨π q, ⟨hq, (hπe q).2 hqe⟩, ?_⟩
    simp [hπ, hqe, e.right_inv (hρt q hqe)]
  · rw [← Finset.sum_preimage π Z hπb.1.injOn (fun q => sgn q * f q)
      fun q _ hq => absurd (hπb.2 q) hq]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hq : q ∈ e.source
    · rw [hf q hq, hf _ ((hπe q).2 hq)]
    · simp [hπ, hq]

end FloerAnalysis.Stab
