/-
Removing the zeros of a section of the fourth power of the tangent bundle of a surface.
-/
import Canon.Lemmas.FloerAnalysis.IND.Chart
import Canon.Lemmas.FloerAnalysis.IND.Sections
import Canon.Lemmas.HeegaardFloer.Degree
import Mathlib.Topology.UrysohnsLemma

/-!
# Sections of the fourth power of the tangent bundle with simple zeros

A section of the fourth power of the tangent bundle of a compact Riemann surface is given by its
component in the preferred chart at every point.  Let it have finitely many zeros, each with an
invertible real derivative.  Near a zero the ratio of its linear model, a complex multiple of the
coordinate or of the conjugate of the coordinate, to the section has positive real part, so a
convex combination of it with the constant one, cut off near the zero, changes the section into
one that is the model near the zero and is unchanged elsewhere.  Divided by the models, that
section has no zeros.

## Main definitions

* `FloerAnalysis.IND.quarticComponent σ φ p`: the component of a section in a chart.
* `FloerAnalysis.IND.signedFactor e`: the identity for `e = 1`, the conjugation otherwise.
* `FloerAnalysis.IND.zeroFactor Z sgn φ p`: the product of the models of the zeros.

## Main results

* `FloerAnalysis.IND.exists_zeroFree`: a section without zeros that agrees with the quotient by
  the models on a closed set away from the zeros.
-/

noncomputable section

namespace FloerAnalysis

namespace IND

open Set Filter HeegaardFloer.ModelDisk
open scoped Manifold ContDiff Topology ComplexConjugate

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- The component in the chart `φ` of the section of the fourth power of the tangent bundle with
component `σ p` in the chart at `p`. -/
def quarticComponent (σ : S → ℂ) (φ : OpenPartialHomeomorph S ℂ) (p : S) : ℂ :=
  deriv (φ ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) ^ 4 * σ p

/-- The identity for the sign one, the conjugation otherwise. -/
def signedFactor (e : ℤ) : ℂ →+* ℂ :=
  if e = 1 then RingHom.id ℂ else starRingEnd ℂ

/-- The product of the models of the zeros: the differences of coordinates, conjugated at the
zeros of negative sign. -/
def zeroFactor (Z : Finset S) (sgn : S → ℤ) (φ : OpenPartialHomeomorph S ℂ) (p : S) : ℂ :=
  ∏ q ∈ Z, signedFactor (sgn q) (φ q - φ p)

/-- The identity and the conjugation are continuous. -/
theorem continuous_signedFactor (e : ℤ) : Continuous (signedFactor e) := by
  unfold signedFactor
  split_ifs
  · exact continuous_id
  · exact Complex.continuous_conj

omit [ChartedSpace ℂ S] in
/-- A product of differences of coordinates vanishes only at the zeros. -/
theorem zeroFactor_ne_zero {Z : Finset S} (sgn : S → ℤ) {φ : OpenPartialHomeomorph S ℂ}
    (hZ : (Z : Set S) ⊆ φ.source) {p : S} (hp : p ∈ φ.source) (hpZ : p ∉ Z) :
    zeroFactor Z sgn φ p ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ hq => (map_ne_zero _).2
    (sub_ne_zero.2 fun h => hpZ (φ.injOn (hZ hq) hp h ▸ hq))

omit [ChartedSpace ℂ S] in
/-- The product of the models is continuous on the domain of the chart. -/
theorem continuousOn_zeroFactor (Z : Finset S) (sgn : S → ℤ) (φ : OpenPartialHomeomorph S ℂ) :
    ContinuousOn (zeroFactor Z sgn φ) φ.source :=
  continuousOn_finsetProd _ fun _ _ => (continuous_signedFactor _).comp_continuousOn
    (continuousOn_const.sub φ.continuousOn)

omit [ChartedSpace ℂ S] in
/-- The products of the models in two charts differ by the slopes. -/
theorem zeroFactor_change {Z : Finset S} (sgn : S → ℤ) {φ ψ : OpenPartialHomeomorph S ℂ}
    (hZ : (Z : Set S) ⊆ φ.source) {p : S} (hp : p ∈ φ.source) :
    zeroFactor Z sgn ψ p =
      (∏ q ∈ Z, signedFactor (sgn q) (chartSlope φ ψ p q)) * zeroFactor Z sgn φ p := by
  simp only [zeroFactor, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun q hq => ?_
  rw [← map_mul, sub_eq_chartSlope_mul hp (hZ hq)]

variable [RiemannSurface S]

/-- The components in two charts differ by the fourth power of the derivative. -/
theorem quarticComponent_change {φ ψ : OpenPartialHomeomorph S ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    (σ : S → ℂ) {p : S} (hpφ : p ∈ φ.source) (hpψ : p ∈ ψ.source) :
    quarticComponent σ ψ p = chartSlope φ ψ p p ^ 4 * quarticComponent σ φ p := by
  rw [chartSlope_self, quarticComponent, quarticComponent, ← mul_assoc, ← mul_pow,
    ChartChange.deriv_mul_deriv (IsManifold.chart_mem_maximalAtlas p) hφ hψ (mem_chart_source ℂ p)
      hpφ hpψ]

omit [RiemannSurface S] in
/-- Two functions continuous at a point of a surface that agree near it off the point agree
there. -/
theorem eq_of_eventuallyEq_punctured {f g : S → ℂ} {p : S} (hf : ContinuousAt f p)
    (hg : ContinuousAt g p) (h : f =ᶠ[𝓝[≠] p] g) : f p = g p := by
  have : NeBot (𝓝[≠] p) := by
    refine neBot_iff.2 fun hbot => ?_
    have ho := (chartAt ℂ p).isOpen_image_of_subset_source
      (isOpen_singleton_iff_punctured_nhds p |>.2 hbot)
      (singleton_subset_iff.2 (mem_chart_source ℂ p))
    rw [image_singleton] at ho
    exact not_isOpen_singleton _ ho
  exact tendsto_nhds_unique ((hf.tendsto.mono_left nhdsWithin_le_nhds).congr' h)
    (hg.tendsto.mono_left nhdsWithin_le_nhds)

variable {σ : S → ℂ} {Z : Finset S} {sgn : S → ℤ}
  (hσ : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ContinuousOn (quarticComponent σ φ) φ.source)
  (hzero : ∀ p, σ p = 0 ↔ p ∈ Z)
  (hsgn : ∀ q ∈ Z, (sgn q = 1 ∨ sgn q = -1) ∧ ∃ L : ℂ →L[ℝ] ℂ,
    HasFDerivAt (fun z => quarticComponent σ (chartAt ℂ q) ((chartAt ℂ q).symm z)) L
      (chartAt ℂ q q) ∧ 0 < sgn q * L.det)

include hσ hzero hsgn in
/-- Near a zero the ratio of the model to the section has positive real part. -/
theorem exists_ratio {q : S} (hq : q ∈ Z) {N : Set S} (hN : N ∈ 𝓝 q) :
    ∃ (U : Set S) (K : ℂ) (ρ : S → ℂ), IsOpen U ∧ q ∈ U ∧ U ⊆ (chartAt ℂ q).source ∩ N ∧ K ≠ 0 ∧
      ContinuousOn ρ (U \ {q}) ∧ ∀ p ∈ U \ {q}, 0 < (ρ p).re ∧
        quarticComponent σ (chartAt ℂ q) p * ρ p =
          K * signedFactor (sgn q) (chartAt ℂ q q - chartAt ℂ q p) := by
  set c := chartAt ℂ q with hc
  have hqs : q ∈ c.source := mem_chart_source ℂ q
  obtain ⟨he, L, hL, hdet⟩ := hsgn q hq
  rw [← hc] at hL
  rw [clm_det, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hdet
  obtain ⟨K, K', hKK, hLK⟩ : ∃ K K' : ℂ, ‖K'‖ < ‖K‖ ∧ ∀ v : ℂ,
      L v = K * signedFactor (sgn q) (-v) + K' * conj (signedFactor (sgn q) (-v)) := by
    rcases he with h | h <;> rw [h] at hdet <;> push_cast at hdet
    · refine ⟨-clmHol L, -clmAnti L, ?_, fun v => ?_⟩
      · rw [norm_neg, norm_neg]
        exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by linarith)
      · simp [signedFactor, h, clm_apply L v]
    · refine ⟨-clmAnti L, -clmHol L, ?_, fun v => ?_⟩
      · rw [norm_neg, norm_neg]
        exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by linarith)
      · simp [signedFactor, h, clm_apply L v, add_comm]
  have hK0 : K ≠ 0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt hKK)
  have h0 : quarticComponent σ c q = 0 := by
    simp [quarticComponent, (hzero q).2 hq]
  have hsmall := hL.isLittleO.def (half_pos (sub_pos.2 hKK))
  have hev : ∀ᶠ p in 𝓝 q, p ∈ c.source ∧ p ∈ N ∧
      ‖quarticComponent σ c p - L (c p - c q)‖ ≤ (‖K‖ - ‖K'‖) / 2 * ‖c p - c q‖ := by
    filter_upwards [c.open_source.mem_nhds hqs, hN,
      (c.continuousAt hqs).eventually hsmall] with p hp hpN hps
    exact ⟨hp, hpN, by simpa [c.left_inv hp, c.left_inv hqs, h0] using hps⟩
  obtain ⟨U, hUsub, hUo, hqU⟩ := _root_.mem_nhds_iff.1 hev
  set h : S → ℂ := fun p => signedFactor (sgn q) (c q - c p) with hh
  have hne : ∀ p ∈ U \ {q}, h p ≠ 0 := fun p hp => (map_ne_zero _).2
    (sub_ne_zero.2 fun e => hp.2 (c.injOn hqs (hUsub hp.1).1 e).symm)
  have hnorm : ∀ p, ‖h p‖ = ‖c p - c q‖ := fun p => by
    rw [hh, norm_sub_rev (c p) (c q)]
    rcases he with e | e <;> simp [signedFactor, e, -map_sub]
  have hbound : ∀ p ∈ U \ {q}, ‖quarticComponent σ c p / (K * h p) - 1‖ < 1 := fun p hp => by
    have hKh : K * h p ≠ 0 := mul_ne_zero hK0 (hne p hp)
    rw [div_sub_one hKh, norm_div, div_lt_one (norm_pos_iff.2 hKh), norm_mul, hnorm]
    have hL' : L (c p - c q) = K * h p + K' * conj (h p) := by
      rw [hLK, hh, neg_sub]
    have heq : quarticComponent σ c p - K * h p =
        K' * conj (h p) + (quarticComponent σ c p - L (c p - c q)) := by rw [hL']; ring
    rw [heq]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_mul, RCLike.norm_conj, hnorm]
    have hpos : 0 < ‖c p - c q‖ := by rw [← hnorm]; exact norm_pos_iff.2 (hne p hp)
    nlinarith [(hUsub hp.1).2.2, mul_pos (sub_pos.2 hKK) hpos]
  have hqc : ∀ p ∈ U \ {q}, quarticComponent σ c p ≠ 0 := fun p hp e => by
    have := hbound p hp
    simp [e] at this
  refine ⟨U, K, fun p => K * h p / quarticComponent σ c p, hUo, hqU,
    fun p hp => ⟨(hUsub hp).1, (hUsub hp).2.1⟩, hK0, ?_, fun p hp => ⟨?_, ?_⟩⟩
  · refine ContinuousOn.div ?_ ((hσ c (IsManifold.chart_mem_maximalAtlas q)).mono
      fun p hp => (hUsub hp.1).1) hqc
    exact continuousOn_const.mul ((continuous_signedFactor _).comp_continuousOn
      (continuousOn_const.sub (c.continuousOn.mono fun p hp => (hUsub hp.1).1)))
  · have h1 := (Complex.abs_re_le_norm _).trans_lt (hbound p hp)
    rw [Complex.sub_re, Complex.one_re] at h1
    show 0 < (K * h p / quarticComponent σ c p).re
    rw [← inv_div, Complex.inv_re]
    exact div_pos (by linarith [(abs_lt.1 h1).1])
      (Complex.normSq_pos.2 (div_ne_zero (hqc p hp) (mul_ne_zero hK0 (hne p hp))))
  · exact mul_div_cancel₀ _ (hqc p hp)

include hσ hzero hsgn in
/-- A function without zeros off `Z`, one on a closed set away from `Z`, turns the section into
its models near the zeros. -/
theorem exists_correction {C : Set S} (hC : IsClosed C) (hCZ : ∀ q ∈ Z, q ∉ C) :
    ∃ (m : S → ℂ) (K : S → ℂ), EqOn m 1 C ∧ ContinuousOn m (Z : Set S)ᶜ ∧
      (∀ p ∉ Z, m p ≠ 0) ∧ ∀ q ∈ Z, K q ≠ 0 ∧ ∀ᶠ p in 𝓝[≠] q,
        quarticComponent σ (chartAt ℂ q) p * m p =
          K q * signedFactor (sgn q) (chartAt ℂ q q - chartAt ℂ q p) := by
  classical
  obtain ⟨W, hW, hdisj⟩ := Z.finite_toSet.t2_separation
  choose! U K ρ hUo hqU hUsub hK hρc hρ using fun q (hq : q ∈ Z) =>
    exists_ratio hσ hzero hsgn hq (N := W q ∩ Cᶜ)
      (inter_mem ((hW q).2.mem_nhds (hW q).1) (hC.isOpen_compl.mem_nhds (hCZ q hq)))
  have hcut : ∀ q ∈ Z, ∃ (A : Set S) (χ : S → ℝ), IsClosed A ∧ A ⊆ U q ∧ Continuous χ ∧
      (∀ p, χ p ∈ Icc (0 : ℝ) 1) ∧ (∀ p ∉ A, χ p = 0) ∧ ∀ᶠ p in 𝓝 q, χ p = 1 := by
    intro q hq
    have : LocallyCompactSpace S := ChartedSpace.locallyCompactSpace ℂ S
    obtain ⟨A, hA, hAU, hAc⟩ := local_compact_nhds ((hUo q hq).mem_nhds (hqU q hq))
    obtain ⟨B, hB, hBA, hBc⟩ := local_compact_nhds (interior_mem_nhds.2 hA)
    obtain ⟨χ, h1, h0, -, hI⟩ := exists_continuous_one_zero_of_isCompact hBc
      (isOpen_interior.isClosed_compl (s := interior A)) (disjoint_compl_right.mono_left hBA)
    exact ⟨A, χ, hAc.isClosed, hAU, χ.continuous, hI,
      fun p hp => h0 fun h => hp (interior_subset h), mem_of_superset hB fun p hp => h1 hp⟩
  choose! A χ hAc hAU hχc hχI hχ0 hχ1 using hcut
  set f : S → S → ℂ := fun q p => if p ∈ A q then 1 + (χ q p : ℂ) * (ρ q p - 1) else 1 with hf
  have hfU : ∀ q ∈ Z, ∀ p ∈ U q, f q p = 1 + (χ q p : ℂ) * (ρ q p - 1) := fun q hq p _ => by
    simp only [hf]
    split_ifs with h
    · rfl
    · simp [hχ0 q hq p h]
  have hfc : ∀ q ∈ Z, ContinuousOn (f q) {q}ᶜ := fun q hq p hp => by
    refine ContinuousAt.continuousWithinAt ?_
    by_cases hpA : p ∈ A q
    · have ho : U q \ {q} ∈ 𝓝 p :=
        ((hUo q hq).sdiff isClosed_singleton).mem_nhds ⟨hAU q hq hpA, hp⟩
      have hca : ContinuousAt (fun r => (1 : ℂ) + (χ q r : ℂ) * (ρ q r - 1)) p :=
        continuousAt_const.add ((Complex.continuous_ofReal.comp (hχc q hq)).continuousAt.mul
          (((hρc q hq).continuousAt ho).sub continuousAt_const))
      refine hca.congr ?_
      filter_upwards [ho] with r hr
      exact (hfU q hq r hr.1).symm
    · refine (continuousAt_const (y := (1 : ℂ))).congr ?_
      filter_upwards [(hAc q hq).isOpen_compl.mem_nhds hpA] with r hr
      simp [hf, show r ∉ A q from hr]
  refine ⟨fun p => ∏ q ∈ Z, f q p, K, fun p hp => Finset.prod_eq_one fun q hq => ?_,
    continuousOn_finsetProd _ fun q hq => (hfc q hq).mono fun p hp e => hp (by rwa [e]),
    fun p hp => Finset.prod_ne_zero_iff.2 fun q hq => ?_, fun q hq => ⟨hK q hq, ?_⟩⟩
  · simp [hf, show p ∉ A q from fun h => (hUsub q hq (hAU q hq h)).2.2 hp]
  · by_cases hpA : p ∈ A q
    · have hre := (hρ q hq p ⟨hAU q hq hpA, fun e => hp (e ▸ hq)⟩).1
      intro h
      rw [hfU q hq p (hAU q hq hpA)] at h
      have := congrArg Complex.re h
      simp at this
      rcases (hχI q hq p).1.eq_or_lt with e | e
      · simp [← e] at this
      · nlinarith [mul_pos e hre, (hχI q hq p).2]
    · simp [hf, hpA]
  · filter_upwards [nhdsWithin_le_nhds (hχ1 q hq),
      nhdsWithin_le_nhds ((hUo q hq).mem_nhds (hqU q hq)), self_mem_nhdsWithin] with p hp hpU hpq
    rw [← (hρ q hq p ⟨hpU, hpq⟩).2]
    congr 1
    rw [Finset.prod_eq_single q]
    · simp [hfU q hq p hpU, hp]
    · intro r hr hrq
      simp [hf, show p ∉ A r from fun h => Set.disjoint_left.1 (hdisj hr hq hrq)
        (hUsub r hr (hAU r hr h)).2.1 (hUsub q hq hpU).2.1]
    · exact fun h => absurd hq h

include hσ hzero hsgn in
/-- **A section without zeros.**  There are local functions without zeros, that change as the
quotient of the section by the models of its zeros and equal it on a closed set away from
them. -/
theorem exists_zeroFree {C : Set S} (hC : IsClosed C) (hCZ : ∀ q ∈ Z, q ∉ C) :
    ∃ G : OpenPartialHomeomorph S ℂ → S → ℂ,
      (∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, (Z : Set S) ⊆ φ.source →
        ContinuousOn (G φ) φ.source ∧ (∀ p ∈ φ.source, G φ p ≠ 0) ∧
        ∀ p ∈ φ.source, p ∈ C → G φ p * zeroFactor Z sgn φ p = quarticComponent σ φ p) ∧
      ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ∀ ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S,
        (Z : Set S) ⊆ φ.source → (Z : Set S) ⊆ ψ.source → ∀ p ∈ φ.source, p ∈ ψ.source →
          G ψ p * ∏ q ∈ Z, signedFactor (sgn q) (chartSlope φ ψ p q) =
            chartSlope φ ψ p p ^ 4 * G φ p := by
  classical
  obtain ⟨m, K, hm1, hmc, hm0, hmK⟩ := exists_correction hσ hzero hsgn hC hCZ
  set lim : OpenPartialHomeomorph S ℂ → S → S → ℂ := fun φ q p =>
    chartSlope (chartAt ℂ q) φ p p ^ 4 * K q /
      (signedFactor (sgn q) (chartSlope (chartAt ℂ q) φ p q) *
        ∏ r ∈ Z.erase q, signedFactor (sgn r) (φ r - φ p)) with hlim
  set G : OpenPartialHomeomorph S ℂ → S → ℂ := fun φ p =>
    if p ∈ Z then lim φ p p else quarticComponent σ φ p * m p / zeroFactor Z sgn φ p with hG
  -- the models have no zero off their points
  have hden : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, (Z : Set S) ⊆ φ.source → ∀ q ∈ Z,
      signedFactor (sgn q) (chartSlope (chartAt ℂ q) φ q q) *
        ∏ r ∈ Z.erase q, signedFactor (sgn r) (φ r - φ q) ≠ 0 := fun φ hφ hZφ q hq =>
    mul_ne_zero ((map_ne_zero _).2 (chartSlope_ne_zero (IsManifold.chart_mem_maximalAtlas q) hφ
      (mem_chart_source ℂ q) (hZφ hq) (mem_chart_source ℂ q) (hZφ hq)))
      (Finset.prod_ne_zero_iff.2 fun r hr => (map_ne_zero _).2 (sub_ne_zero.2 fun e =>
        Finset.ne_of_mem_erase hr (φ.injOn (hZφ (Finset.mem_of_mem_erase hr)) (hZφ hq) e)))
  have hcont : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, (Z : Set S) ⊆ φ.source →
      ContinuousOn (G φ) φ.source := by
    intro φ hφ hZφ p hp
    refine ContinuousAt.continuousWithinAt ?_
    by_cases hpZ : p ∈ Z
    · set c := chartAt ℂ p
      have hcm := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) p
      have hV : c.source ∩ φ.source ∈ 𝓝 p :=
        (c.open_source.inter φ.open_source).mem_nhds ⟨mem_chart_source ℂ p, hp⟩
      have hpair := (continuousOn_chartSlope hcm hφ).continuousAt
        (x := (p, p)) (prod_mem_nhds hV hV)
      have hl : ContinuousAt (lim φ p) p := by
        refine (((hpair.comp (f := fun r : S => (r, r)) (continuousAt_id.prodMk continuousAt_id)).pow 4).mul
          continuousAt_const).div ((((continuous_signedFactor _).continuousAt.comp
            (hpair.comp (f := fun r : S => (r, p)) (continuousAt_id.prodMk continuousAt_const))).mul
          (tendsto_finsetProd _ fun r _ => (continuous_signedFactor _).continuousAt.comp
            (continuousAt_const.sub (φ.continuousAt hp))))) (hden φ hφ hZφ p hpZ)
      refine hl.congr ?_
      have hev : ∀ᶠ r in 𝓝[≠] p, lim φ p r = G φ r := by
        filter_upwards [(hmK p hpZ).2, nhdsWithin_le_nhds hV, self_mem_nhdsWithin,
          nhdsNE_le_cofinite _ (Z.finite_toSet.compl_mem_cofinite)] with r hr hrV hrp hrZ
        simp only [hG, if_neg (show r ∉ Z from hrZ)]
        have hh : signedFactor (sgn p) (c p - c r) ≠ 0 := (map_ne_zero _).2
          (sub_ne_zero.2 fun e => hrp (c.injOn (mem_chart_source ℂ p) hrV.1 e).symm)
        rw [quarticComponent_change hcm hφ σ hrV.1 hrV.2, mul_assoc, hr, zeroFactor,
          ← Finset.mul_prod_erase _ _ hpZ, sub_eq_chartSlope_mul (φ := c) (ψ := φ) hrV.1 (mem_chart_source ℂ p),
          map_mul]
        simp only [hlim, c] at hh ⊢
        field_simp
      rw [← nhdsNE_sup_pure p, EventuallyEq, eventually_sup]
      exact ⟨hev, by simp [hG, hpZ]⟩
    · have hoff : φ.source \ (Z : Set S) ∈ 𝓝 p :=
        (φ.open_source.sdiff Z.finite_toSet.isClosed).mem_nhds ⟨hp, hpZ⟩
      refine ((((hσ φ hφ).continuousAt (φ.open_source.mem_nhds hp)).mul
        (hmc.continuousAt (Z.finite_toSet.isClosed.isOpen_compl.mem_nhds hpZ))).div
          ((continuousOn_zeroFactor Z sgn φ).continuousAt (φ.open_source.mem_nhds hp))
          (zeroFactor_ne_zero sgn hZφ hp hpZ)).congr ?_
      filter_upwards [hoff] with r hr
      simp [hG, show r ∉ Z from hr.2]
  refine ⟨G, fun φ hφ hZφ => ⟨hcont φ hφ hZφ, fun p hp => ?_, fun p hp hpC => ?_⟩,
    fun φ hφ ψ hψ hZφ hZψ p hpφ hpψ => ?_⟩
  · by_cases hpZ : p ∈ Z
    · simp only [hG, if_pos hpZ, hlim]
      exact div_ne_zero (mul_ne_zero (pow_ne_zero _ (chartSlope_ne_zero
        (IsManifold.chart_mem_maximalAtlas p) hφ (mem_chart_source ℂ p) hp
        (mem_chart_source ℂ p) hp)) (hmK p hpZ).1) (hden φ hφ hZφ p hpZ)
    · simp only [hG, if_neg hpZ]
      refine div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (ChartChange.deriv_ne_zero
        (IsManifold.chart_mem_maximalAtlas p) hφ (mem_chart_source ℂ p) hp))
        fun e => hpZ ((hzero p).1 e)) (hm0 p hpZ)) (zeroFactor_ne_zero sgn hZφ hp hpZ)
  · have hpZ : p ∉ Z := fun h => hCZ p h hpC
    simp only [hG, if_neg hpZ, hm1 hpC, Pi.one_apply, mul_one]
    exact div_mul_cancel₀ _ (zeroFactor_ne_zero sgn hZφ hp hpZ)
  · have hV : φ.source ∩ ψ.source ∈ 𝓝 p :=
      (φ.open_source.inter ψ.open_source).mem_nhds ⟨hpφ, hpψ⟩
    refine eq_of_eventuallyEq_punctured
      (f := fun r => G ψ r * ∏ q ∈ Z, signedFactor (sgn q) (chartSlope φ ψ r q))
      (g := fun r => chartSlope φ ψ r r ^ 4 * G φ r)
      (((hcont ψ hψ hZψ).continuousAt (ψ.open_source.mem_nhds hpψ)).mul
        (tendsto_finsetProd _ fun q hq => (continuous_signedFactor _).continuousAt.comp
          (((continuousOn_chartSlope hφ hψ).continuousAt (x := (p, q)) (prod_mem_nhds hV
            ((φ.open_source.inter ψ.open_source).mem_nhds ⟨hZφ hq, hZψ hq⟩))).comp
              (f := fun r : S => (r, q)) (continuousAt_id.prodMk continuousAt_const))))
      ((((continuousOn_chartSlope hφ hψ).continuousAt (x := (p, p))
        (prod_mem_nhds hV hV)).comp (f := fun r : S => (r, r))
          (continuousAt_id.prodMk continuousAt_id)).pow 4 |>.mul
        ((hcont φ hφ hZφ).continuousAt (φ.open_source.mem_nhds hpφ))) ?_
    filter_upwards [nhdsWithin_le_nhds hV,
      nhdsNE_le_cofinite _ (Z.finite_toSet.compl_mem_cofinite)] with r hr hrZ
    have h1 := zeroFactor_ne_zero sgn hZφ hr.1 hrZ
    have h2 : (∏ q ∈ Z, signedFactor (sgn q) (chartSlope φ ψ r q)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun q hq => (map_ne_zero _).2
        (chartSlope_ne_zero hφ hψ hr.1 hr.2 (hZφ hq) (hZψ hq))
    simp only [hG, if_neg (show r ∉ Z from hrZ), quarticComponent_change hφ hψ σ hr.1 hr.2,
      zeroFactor_change (ψ := ψ) sgn hZφ hr.1]
    field_simp

end IND

end FloerAnalysis
