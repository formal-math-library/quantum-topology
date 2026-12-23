/-
Coverings of punctured neighbourhoods by half-planes.
-/
import Canon.Lemmas.EmbeddedContact.Adjunction.GraphEnd
import Canon.Lemmas.EmbeddedContact.Adjunction.TubeSign

/-!
# Coverings of punctured neighbourhoods

Near a puncture a holomorphic curve is a graph over a cover of the cylinder over a closed orbit.  So
height and angle on this cylinder are the coordinates of a half-plane that covers a punctured
neighbourhood of the puncture.

## Main definitions

* `EmbeddedContact.IsEndCover p a x₀ R`: the covering `R` of a neighbourhood of `p`.

## Main results

* `EmbeddedContact.exists_isEndCover_disc`: the universal cover of a punctured disc.
* `EmbeddedContact.IsEndCover.comp_symm`: a cover in other coordinates of the half-plane.
* `EmbeddedContact.IsGraphEnd.exists_isEndCover`: the cover given by an end of a curve.
-/

open Complex Filter Manifold3 Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

/-- The map `R` of a half-plane is a covering of a punctured neighbourhood of `p` with the period
`a i`. -/
structure IsEndCover {D : Type*} [TopologicalSpace D] [ChartedSpace ℂ D] (p : D) (a : ℕ) (x₀ : ℝ)
    (R : ℂ → D) : Prop where
  pos : 0 < a
  eq_iff {b b' : ℂ} : x₀ < b.re → x₀ < b'.re → (R b = R b' ↔ ∃ n : ℤ, b' = b + n * (a * I))
  ne {b : ℂ} : x₀ < b.re → R b ≠ p
  continuousAt {b : ℂ} : x₀ < b.re → ContinuousAt R b
  tendsto : Tendsto R (comap re atTop) (𝓝 p)
  mem_nhds {x : ℝ} : x₀ ≤ x → insert p (R '' {b | x < b.re}) ∈ 𝓝 p
  exists_inverse {b : ℂ} : x₀ < b.re → ∃ (β : D → ℂ) (P : ℂ →L[ℝ] ℂ), β (R b) = b ∧
    (∀ᶠ z in 𝓝 (R b), ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ β z) ∧
      HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) β (R b) P ∧ 0 < P.det ∧ ∀ᶠ z in 𝓝 (R b), R (β z) = z

variable {D : Type*} [TopologicalSpace D] [ChartedSpace ℂ D] {p : D} {a : ℕ} {R E : ℂ → D}
  {x₀ x₁ s₀ : ℝ}

/-- The image of a smaller half-plane is open. -/
theorem IsEndCover.isOpen_image (hR : IsEndCover p a x₀ R) (hx : x₀ ≤ x₁) :
    IsOpen (R '' {b | x₁ < b.re}) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨b, hb, rfl⟩
  obtain ⟨β, -, hβ, hs, -, -, he⟩ := hR.exists_inverse (hx.trans_lt hb)
  have h1 := hs.self_of_nhds.continuousAt.eventually
    ((isOpen_lt continuous_const continuous_re).mem_nhds (hβ.symm ▸ hb : x₁ < (β (R b)).re))
  filter_upwards [he, h1] with z hz hz1
  exact ⟨β z, hz1, hz⟩

/-- Far out a cover gives small punctured neighbourhoods. -/
theorem IsEndCover.eventually_exists_isOpen (hR : IsEndCover p a x₀ R) {N : Set D} (hN : N ∈ 𝓝 p) :
    ∀ᶠ x in atTop, ∃ U ⊆ N, IsOpen U ∧ p ∈ U ∧ U \ {p} = R '' {b | x < b.re} := by
  filter_upwards [eventually_ge_atTop x₀, eventually_forall_ge_atTop.2 (eventually_comap.1
    (hR.tendsto.eventually_mem hN))] with x hx h
  refine ⟨insert p (R '' {b | x < b.re}), insert_subset (mem_of_mem_nhds hN)
    (image_subset_iff.2 fun b hb => h _ (le_of_lt hb) b rfl), isOpen_iff_mem_nhds.2 ?_,
    mem_insert _ _, insert_sdiff_self_of_notMem fun ⟨b, hb, h⟩ => hR.ne (hx.trans_lt hb) h⟩
  rintro _ (rfl | h)
  · exact hR.mem_nhds hx
  · exact mem_of_superset ((hR.isOpen_image hx).mem_nhds h) (subset_insert _ _)

theorem IsEndCover.mono (hR : IsEndCover p a x₀ R) (hx : x₀ ≤ x₁) : IsEndCover p a x₁ R where
  pos := hR.pos
  eq_iff hb hb' := hR.eq_iff (hx.trans_lt hb) (hx.trans_lt hb')
  ne hb := hR.ne (hx.trans_lt hb)
  continuousAt hb := hR.continuousAt (hx.trans_lt hb)
  tendsto := hR.tendsto
  mem_nhds hx' := hR.mem_nhds (hx.trans hx')
  exists_inverse hb := hR.exists_inverse (hx.trans_lt hb)

theorem det_smul_id_pos {c : ℂ} (hc : c ≠ 0) : 0 < (c • ContinuousLinearMap.id ℝ ℂ).det := by
  rw [Manifold.det_eq_complexCross, Manifold.complexCross]
  simpa [normSq_apply] using normSq_pos.2 hc

/-- **The universal cover of a punctured disc.** -/
theorem exists_isEndCover_disc [IsManifold 𝓘(ℂ) ω D] (p : D) : ∃ s₀, IsEndCover p 1 s₀ fun ζ =>
    (chartAt ℂ p).symm (chartAt ℂ p p + exp (-(2 * Real.pi * ζ))) := by
  obtain ⟨r, hr, hr0⟩ := ((eventually_isPuncturedDisc p).and self_mem_nhdsWithin).exists
  replace hr0 : 0 < r := hr0
  have hr1 : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr0.ne'
  have hπ : (2 * Real.pi : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  let φ := chartAt ℂ p
  let E (ζ : ℂ) : D := φ.symm (φ p + exp (-(2 * Real.pi * ζ)))
  have hre (ζ : ℂ) : (-(2 * Real.pi * ζ)).re = -(2 * Real.pi * ζ.re) := by simp
  have hlt {ζ : ℂ} (hζ : -Real.log r / (2 * Real.pi) < ζ.re) : ‖exp (-(2 * Real.pi * ζ))‖ < r := by
    rw [norm_exp, hre, ← Real.lt_log_iff_exp_lt hr0]
    rw [div_lt_iff₀ Real.two_pi_pos] at hζ
    linarith
  have hE {ζ : ℂ} (hζ : -Real.log r / (2 * Real.pi) < ζ.re) : E ζ ∈ puncturedDisc p r ∧
      φ (E ζ) = φ p + exp (-(2 * Real.pi * ζ)) := by
    obtain ⟨z, hz, h1⟩ := hr.bijOn.surjOn (show exp (-(2 * Real.pi * ζ)) / r ∈ _ from
      ⟨div_ne_zero (exp_ne_zero _) hr1, by
        rw [norm_div, norm_real, Real.norm_of_nonneg hr0.le, div_lt_one hr0]
        exact hlt hζ⟩)
    have h2 : φ z = φ p + exp (-(2 * Real.pi * ζ)) := by
      rw [discCoordinate, div_left_inj' hr1] at h1
      exact sub_eq_iff_eq_add'.1 h1
    have h3 : E ζ = z := by
      simp only [E]
      rw [← h2, φ.left_inv hz.1]
    exact h3 ▸ ⟨hz, h2⟩
  refine ⟨-Real.log r / (2 * Real.pi), one_pos, fun {ζ ζ'} hζ hζ' => ?_,
    fun {ζ} hζ => (hE hζ).1.2.1, fun {ζ} hζ => ?_, ?_, fun {x} hx => ?_, fun {ζ} hζ => ?_⟩
  · constructor
    · intro h
      have h1 : φ (E ζ) = φ (E ζ') := congrArg φ h
      rw [(hE hζ).2, (hE hζ').2, add_right_inj, exp_eq_exp_iff_exists_int] at h1
      obtain ⟨n, hn⟩ := h1
      refine ⟨n, mul_left_cancel₀ hπ ?_⟩
      push_cast
      linear_combination hn
    · rintro ⟨n, rfl⟩
      have h1 : -(2 * Real.pi * (ζ + n * ((1 : ℕ) * I))) =
          -(2 * Real.pi * ζ) - n * (2 * Real.pi * I) := by
        push_cast
        ring
      rw [h1, exp_sub, exp_int_mul_two_pi_mul_I, div_one]
  · exact (φ.continuousAt_symm ((hE hζ).2 ▸ φ.map_source (hE hζ).1.1)).comp
      (f := fun ζ : ℂ => φ p + exp (-(2 * Real.pi * ζ))) (by fun_prop)
  · have h1 : Tendsto (fun ζ : ℂ => -(2 * Real.pi * ζ)) (comap re atTop) (comap re atBot) := by
      refine tendsto_comap_iff.2 ((tendsto_neg_atTop_atBot.comp
        (tendsto_comap.const_mul_atTop Real.two_pi_pos)).congr fun ζ => (hre ζ).symm)
    have h2 : ContinuousAt φ.symm (φ p + 0) := by
      rw [add_zero]
      exact φ.continuousAt_symm (φ.map_source (mem_chart_source ℂ p))
    have h3 := h2.tendsto.comp ((tendsto_exp_comap_re_atBot.comp h1).const_add (φ p))
    rwa [add_zero, φ.left_inv (mem_chart_source ℂ p)] at h3
  · have h1 : ContinuousAt (fun z => ‖φ z - φ p‖) p :=
      ((φ.continuousAt (mem_chart_source ℂ p)).sub continuousAt_const).norm
    filter_upwards [φ.open_source.mem_nhds (mem_chart_source ℂ p), h1.eventually_lt
      continuousAt_const (by simpa using Real.exp_pos (-(2 * Real.pi * x)))] with z hz hzx
    refine or_iff_not_imp_left.2 fun hzp => ?_
    have h2 : φ z - φ p ≠ 0 := sub_ne_zero.2 fun h => hzp (φ.injOn hz (mem_chart_source ℂ p) h)
    refine ⟨-log (φ z - φ p) / (2 * Real.pi), ?_, ?_⟩
    · have h3 : (2 * Real.pi : ℂ) = (2 * Real.pi : ℝ) := by push_cast; rfl
      rw [mem_ofPred_eq, h3, div_ofReal_re, neg_re, log_re, lt_div_iff₀ Real.two_pi_pos, lt_neg,
        Real.log_lt_iff_lt_exp (norm_pos_iff.2 h2), mul_comm]
      exact hzx
    · beta_reduce
      rw [mul_div_cancel₀ _ hπ, neg_neg, exp_log h2, add_sub_cancel]
      exact φ.left_inv hz
  · obtain ⟨hU, h1⟩ := hE hζ
    let d := discCoordinate p r
    have hd (z : D) : φ z - φ p = r * d z := by
      simp only [d, discCoordinate]
      rw [mul_div_cancel₀ _ hr1]
    have hd0 : d (E ζ) ≠ 0 := (hr.bijOn.mapsTo hU).1
    obtain ⟨c, hc, h2⟩ := hr.exists_hasMFDerivAt hU
    let L (x : ℂ) : ℂ := ζ - log (x / d (E ζ)) / (2 * Real.pi)
    have h3 : HasDerivAt L (-((d (E ζ))⁻¹ / (2 * Real.pi))) (d (E ζ)) := by
      have h4 := ((hasDerivAt_id (d (E ζ))).div_const (d (E ζ))).clog (by simp [div_self hd0])
      simpa [L, div_self hd0] using (h4.div_const (2 * Real.pi : ℂ)).const_sub ζ
    have h4 : ∀ᶠ z in 𝓝 (E ζ), z ∈ puncturedDisc p r ∧ d z / d (E ζ) ∈ slitPlane := by
      have h5 := (hr.contMDiffOn.continuousOn.continuousAt (hr.isOpen.mem_nhds hU)).div_const
        (d (E ζ))
      exact (hr.isOpen.eventually_mem hU).and (h5.eventually (isOpen_slitPlane.mem_nhds (by
        simp [d, div_self hd0])))
    refine ⟨fun z => L (d z), (-((d (E ζ))⁻¹ / (2 * Real.pi)) * c) • ContinuousLinearMap.id ℝ ℂ,
      ?_, ?_, ?_, det_smul_id_pos ?_, ?_⟩
    · have h5 : L (d (E ζ)) = ζ := by simp [L, div_self hd0]
      exact h5
    · filter_upwards [h4] with z hz
      have h5 : ContDiffAt ℝ ∞ L (d z) := contDiffAt_const.sub
        ((((contDiffAt_log hz.2).restrict_scalars ℝ).comp (d z)
          (contDiffAt_id.div_const _)).div_const _)
      exact h5.contMDiffAt.comp z (hr.contMDiffOn.contMDiffAt (hr.isOpen.mem_nhds hz.1))
    · refine (h3.complexToReal_fderiv.hasMFDerivAt.comp (E ζ) h2).congr_mfderiv
        (ContinuousLinearMap.ext fun x => ?_)
      exact (mul_assoc (-((d (E ζ))⁻¹ / (2 * Real.pi))) c x).symm
    · exact mul_ne_zero (neg_ne_zero.2 (div_ne_zero (inv_ne_zero hd0) hπ)) hc
    · filter_upwards [h4] with z hz
      have h5 : -(2 * Real.pi * L (d z)) = -(2 * Real.pi * ζ) + log (d z / d (E ζ)) := by
        simp only [L]
        field_simp
        ring
      have h6 : exp (-(2 * Real.pi * ζ)) = r * d (E ζ) := by
        rw [← hd, h1, add_sub_cancel_left]
      rw [h5, exp_add, exp_log (slitPlane_ne_zero hz.2), h6, mul_assoc, mul_div_cancel₀ _ hd0, ← hd,
        add_sub_cancel]
      exact φ.left_inv hz.1.1

/-- **A cover in other coordinates** `e` of the half-plane. -/
theorem IsEndCover.comp_symm (hE : IsEndCover p 1 s₀ E) (e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ))
    {s Y : ℝ} (hs : e.source = {z | s < z.1}) (hs₀ : s₀ ≤ s)
    (hY : ∀ y : ℝ × ℝ, Y < y.1 → y ∈ e.target)
    (he : ∀ z : ℝ × ℝ, s < z.1 → ContDiffAt ℝ ∞ e z ∧ 0 < (fderiv ℝ e z).det)
    (hp : ∀ x t, s < x → e (x, t + 1) = e (x, t) + (0, 1))
    (h1 : Tendsto (fun z => (e z).1) (comap Prod.fst atTop) atTop)
    (h2 : Tendsto (fun y => (e.symm y).1) (comap Prod.fst atTop) atTop) (ha : 0 < a) (t₀ : ℝ) :
    IsEndCover p a (a * Y) fun b => E ((e.symm (b.re / a, b.im / a)).1 +
      ((e.symm (b.re / a, b.im / a)).2 + t₀) * I) := by
  have ha0 : (0 : ℝ) < a := Nat.cast_pos.2 ha
  -- the point with the base coordinate `b`
  let y (b : ℂ) : ℝ × ℝ := (b.re / a, b.im / a)
  have hy {b : ℂ} (hb : a * Y < b.re) : y b ∈ e.target := hY _ (by
    simp only [y]
    rwa [lt_div_iff₀' ha0])
  have hχ {b : ℂ} (hb : a * Y < b.re) : s < (e.symm (y b)).1 := by
    have h1 := e.map_target (hy hb)
    rwa [hs] at h1
  have hr {b : ℂ} (hb : a * Y < b.re) : e (e.symm (y b)) = y b := e.right_inv (hy hb)
  have hl {z : ℝ × ℝ} (hz : s < z.1) : e.symm (e z) = z := e.left_inv (by rwa [hs])
  have hre (z : ℝ × ℝ) : (z.1 + (z.2 + t₀) * I : ℂ).re = z.1 := by simp
  have hlt {b : ℂ} (hb : a * Y < b.re) :
      s₀ < ((e.symm (y b)).1 + ((e.symm (y b)).2 + t₀) * I : ℂ).re := by
    rw [hre]
    exact hs₀.trans_lt (hχ hb)
  change IsEndCover p a (a * Y) fun b => E ((e.symm (y b)).1 + ((e.symm (y b)).2 + t₀) * I)
  refine ⟨ha, fun {b b'} hb hb' => ?_, fun {b} hb => hE.ne (hlt hb), fun {b} hb => ?_, ?_,
    fun {x} hx => ?_, fun {b} hb => ?_⟩
  · have hpn (n : ℤ) {z : ℝ × ℝ} (h : s < z.1) : e (z.1, z.2 + n) = e z + (0, (n : ℝ)) := by
      have h1 : Function.Periodic (fun t => e (z.1, t) - (0, t)) 1 := fun t => by
        beta_reduce
        rw [hp _ _ h]
        ext <;> simp
      have h2 := h1.int_mul n z.2
      rw [mul_one] at h2
      have h3 := sub_eq_iff_eq_add.1 h2
      rw [h3]
      exact Prod.ext (by simp) (by simp; ring)
    rw [hE.eq_iff (hlt hb) (hlt hb')]
    constructor
    · rintro ⟨n, hn⟩
      have h1 : e.symm (y b') = ((e.symm (y b)).1, (e.symm (y b)).2 + n) := by
        have h2 := congrArg re hn
        have h3 := congrArg im hn
        simp at h2 h3
        exact Prod.ext h2 (by dsimp only; linarith)
      have h2 := hr hb'
      rw [h1, hpn n (hχ hb), hr hb] at h2
      have h3 : b.re / a + 0 = b'.re / a := congrArg Prod.fst h2
      have h4 : b.im / a + n = b'.im / a := congrArg Prod.snd h2
      rw [add_zero, div_left_inj' ha0.ne'] at h3
      rw [div_add' _ _ _ ha0.ne', div_left_inj' ha0.ne'] at h4
      exact ⟨n, Complex.ext (by simp [h3]) (by simp [h4])⟩
    · rintro ⟨n, rfl⟩
      refine ⟨n, ?_⟩
      have h1 := hpn n (hχ hb)
      have h2 : y (b + n * (a * I)) = y b + (0, (n : ℝ)) := by
        refine Prod.ext (by simp [y]) ?_
        simp [y]
        field_simp
      rw [hr hb, ← h2] at h1
      have h3 : e.symm (y (b + n * (a * I))) = ((e.symm (y b)).1, (e.symm (y b)).2 + n) := by
        rw [← h1]
        exact hl (hχ hb)
      rw [h3]
      push_cast
      ring
  · have h1 : ContinuousAt (fun b => e.symm (y b)) b :=
      (e.continuousAt_symm (hy hb)).comp (f := y) (by fun_prop)
    exact ContinuousAt.comp (g := E) (hE.continuousAt (hlt hb)) (by fun_prop)
  · have h3 : Tendsto y (comap re atTop) (comap Prod.fst atTop) :=
      tendsto_comap_iff.2 (tendsto_comap.atTop_div_const ha0)
    exact hE.tendsto.comp (tendsto_comap_iff.2 ((h2.comp h3).congr fun b => (hre _).symm))
  · obtain ⟨X, hX⟩ := Ends.eventually_comap_fst.1 ((h1.eventually_gt_atTop (x / a)).and
      (Ends.eventually_lt_fst s))
    filter_upwards [hE.mem_nhds (le_max_right X s₀)] with w hw
    refine hw.imp_right ?_
    rintro ⟨ζ, hζ, rfl⟩
    obtain ⟨h4, h5⟩ := hX (ζ.re, ζ.im - t₀) ((le_max_left X s₀).trans_lt hζ)
    have h6 : y ⟨a * (e (ζ.re, ζ.im - t₀)).1, a * (e (ζ.re, ζ.im - t₀)).2⟩ = e (ζ.re, ζ.im - t₀) :=
      Prod.ext (mul_div_cancel_left₀ _ ha0.ne') (mul_div_cancel_left₀ _ ha0.ne')
    refine ⟨⟨a * (e (ζ.re, ζ.im - t₀)).1, a * (e (ζ.re, ζ.im - t₀)).2⟩, ?_, ?_⟩
    · rwa [div_lt_iff₀' ha0] at h4
    · beta_reduce
      rw [h6, hl h5]
      simp
  · obtain ⟨β, P, h3, h4, h5, h6, h7⟩ := hE.exists_inverse (hlt hb)
    let C := equivRealProdCLM
    have hC (z : ℝ × ℝ) : C (z.1 + (z.2 + t₀) * I - t₀ * I) = z := by
      refine Prod.ext ?_ ?_ <;> simp [C]
    let ψ (ζ : ℂ) : ℂ := a * C.symm (e (C (ζ - t₀ * I)))
    have hψ (ζ : ℂ) : y (ψ ζ) = e (C (ζ - t₀ * I)) := by
      refine Prod.ext ?_ ?_ <;> simp [y, ψ, C, ha0.ne']
    have hψd : HasFDerivAt ψ ((((a : ℂ) • ContinuousLinearMap.id ℝ ℂ)).comp
        ((C.symm : ℝ × ℝ →L[ℝ] ℂ).comp ((fderiv ℝ e (e.symm (y b))).comp (C : ℂ →L[ℝ] ℝ × ℝ))))
          ((e.symm (y b)).1 + ((e.symm (y b)).2 + t₀) * I) := by
      have h8 : HasFDerivAt e (fderiv ℝ e (e.symm (y b)))
          (C ((e.symm (y b)).1 + ((e.symm (y b)).2 + t₀) * I - t₀ * I)) := by
        rw [hC]
        exact ((he _ (hχ hb)).1.differentiableAt (by simp)).hasFDerivAt
      have h9 : HasFDerivAt (fun ζ => C (ζ - t₀ * I)) (C : ℂ →L[ℝ] ℝ × ℝ)
          ((e.symm (y b)).1 + ((e.symm (y b)).2 + t₀) * I) := by
        simpa only [map_sub] using C.hasFDerivAt.sub_const (C (t₀ * I))
      exact (C.symm.hasFDerivAt.comp _ (HasFDerivAt.comp (f := fun ζ => C (ζ - t₀ * I)) _ h8
        h9)).const_mul (a : ℂ)
    have hev : ∀ᶠ w in 𝓝 (E ((e.symm (y b)).1 + ((e.symm (y b)).2 + t₀) * I)), s < (β w).re := by
      refine h4.self_of_nhds.continuousAt.eventually
        ((isOpen_lt continuous_const continuous_re).mem_nhds ?_)
      rw [h3, mem_ofPred_eq, hre]
      exact hχ hb
    refine ⟨fun w => ψ (β w), _, ?_, ?_,
      HasMFDerivAt.comp (g := ψ) (f := β) _ (by rw [h3]; exact hψd.hasMFDerivAt) h5, ?_, ?_⟩
    · beta_reduce
      rw [h3]
      simp only [ψ]
      rw [hC, hr hb]
      apply Complex.ext <;> simp [C, y, mul_div_cancel₀ _ ha0.ne']
    · filter_upwards [h4, hev] with w hw hw1
      have h8 : ContDiffAt ℝ ∞ e (C (β w - t₀ * I)) := (he _ (by simpa [C] using hw1)).1
      have h9 : ContDiffAt ℝ ∞ ψ (β w) := contDiffAt_const.mul (C.symm.contDiff.contDiffAt.comp _
        (ContDiffAt.comp (f := fun ζ => C (ζ - t₀ * I)) _ h8 (by fun_prop)))
      exact h9.contMDiffAt.comp w hw
    · have h8 (A B : ℂ →L[ℝ] ℂ) : (A.comp B).det = A.det * B.det := LinearMap.det_comp _ _
      refine lt_of_lt_of_eq (mul_pos (mul_pos (det_smul_id_pos (Nat.cast_ne_zero.2 ha.ne'))
        (he _ (hχ hb)).2) h6) (Eq.trans ?_ (h8 _ _).symm)
      rw [h8]
      exact congrArg (fun x => _ * x * _) (LinearMap.det_conj _ C.symm.toLinearEquiv).symm
    · filter_upwards [h7, hev] with w hw hw1
      rw [hψ, hl (by simpa [C] using hw1)]
      refine Eq.trans (congrArg E ?_) hw
      apply Complex.ext <;> simp [C]

/-- **A cover in other coordinates** that differ from the standard ones by a translation and a
function that decays exponentially. -/
theorem IsEndCover.exists_of_hasDecay (hE : IsEndCover p 1 s₀ E) {φ : ℝ × ℝ → ℝ × ℝ} {δ a₀ : ℝ}
    (hδ : 0 < δ) (hφ : Ends.HasDecay δ fun z => φ z - (z + (a₀, 0))) {s₁ : ℝ}
    (hp : ∀ s t, s₁ < s → φ (s, t + 1) = φ (s, t) + (0, 1)) (ha : 0 < a) (t₀ : ℝ) :
    ∃ (x₀ : ℝ) (χ : ℂ → ℝ × ℝ), (∀ b : ℂ, x₀ < b.re → s₁ < (χ b).1 ∧
      φ (χ b) = (b.re / a, b.im / a)) ∧
        IsEndCover p a x₀ fun b => E ((χ b).1 + ((χ b).2 + t₀) * I) := by
  have hdet : ∀ᶠ z in comap Prod.fst atTop, 0 < (fderiv ℝ φ z).det := by
    have h1 : Tendsto (fderiv ℝ φ) (comap Prod.fst atTop) (𝓝 1) := by
      simpa using (hφ.fderiv_sub_one.tendsto hδ).add_const 1
    have h2 : (1 : ℝ × ℝ →L[ℝ] ℝ × ℝ).det = 1 := LinearMap.det_id
    exact ((ContinuousLinearMap.continuous_det.tendsto _).comp h1).eventually_const_lt
      (h2 ▸ one_pos)
  obtain ⟨s₂, hs₂⟩ := Ends.eventually_comap_fst.1 (hφ.eventually_contDiffAt_add.and hdet)
  obtain ⟨e, he, ⟨s₃, hs₃, hs⟩, ht, hde⟩ := hφ.exists_openPartialHomeomorph hδ (max s₂ (max s₀ s₁))
  obtain ⟨Y, hY⟩ := Ends.eventually_comap_fst.1 ht
  obtain ⟨h2, h0, h1⟩ := (max_le_iff.1 hs₃).imp_right max_le_iff.1
  have ha0 : (0 : ℝ) < a := Nat.cast_pos.2 ha
  refine ⟨a * Y, _, fun b hb => ?_, hE.comp_symm e hs h0 hY
    (fun z hz => he ▸ hs₂ z (h2.trans_lt hz)) (fun x t hx => he ▸ hp x t (h1.trans_lt hx))
    ?_ ?_ ha t₀⟩
  · have h3 : ((b.re / a, b.im / a) : ℝ × ℝ) ∈ e.target := hY _ (by rwa [lt_div_iff₀' ha0])
    have h4 := e.map_target h3
    rw [hs] at h4
    exact ⟨h1.trans_lt h4, he ▸ e.right_inv h3⟩
  · have h3 := (continuous_fst.tendsto _).comp (hφ.tendsto hδ)
    rw [he]
    exact (tendsto_comap.atTop_add (h3.add_const a₀)).congr fun z => by
      simp
      ring
  · have h3 := (continuous_fst.tendsto _).comp (hde.tendsto hδ)
    exact (tendsto_comap.atTop_add (h3.sub_const a₀)).congr fun q => by
      simp
      ring

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {ψ : (x : M) → TangentSpace (𝓡 3) x} {γ : ℝ → M} {T : ℝ}
  {Ψ : ℝ × ℂ → M} {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ}
  {u : Parametrisation M} {q : u.Domain} {σ : ℤˣ} {h : ℝ × ℝ → ℂ}

/-- **An end of a curve** is the graph of a function over a cover of the cylinder over an orbit. -/
theorem IsGraphEnd.exists_isEndCover [T2Space M] [IsManifold 𝓘(ℂ) ω u.Domain]
    (hα : IsContactForm o α) (hn : IsNondegenerateReeb α) (hΨ : IsFramedTube α J ψ γ T Ψ K)
    (hu : IsGraphEnd T Ψ K u q σ a h) : ∃ (x₀ : ℝ) (R : ℂ → u.Domain), IsEndCover q a x₀ R ∧
      ∀ b : ℂ, x₀ < b.re → u.map (R b) = tubePoint T Ψ σ (b, h (b.re / a, b.im / a)) := by
  obtain ⟨ha, -, s₀, t₀, w, hw, hh, hmap⟩ := hu
  have hK := Ends.isTubeStructure_pulledBack (Ends.isTubeStructure_pulledBack
    hΨ.isTube.isTubeStructure σ.ne_zero) (Nat.cast_ne_zero.2 ha.ne' : (a : ℤ) ≠ 0)
  have hi := hΨ.injective_loopOperator hα hn σ ha hK
  rw [← Ends.pulledBack_pulledBack] at hw
  obtain ⟨δ, hδ, a₀, hd⟩ := hw.exists_hasDecay hK hi
  have hφ : Ends.HasDecay δ fun z => ((w z).1, (w z).2.1) - (z + (a₀, 0)) :=
    (hd.clm ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℂ)).prod
      ((ContinuousLinearMap.fst ℝ ℝ ℂ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℂ))))).congr
      (.of_forall fun z => by ext <;> simp)
  obtain ⟨s₁, hs₁⟩ := Ends.eventually_comap_fst.1 (hh.eventually_eq.and (Ends.eventually_lt_fst s₀))
  obtain ⟨S, hS⟩ := exists_isEndCover_disc q
  obtain ⟨x₀, χ, hχ, hR⟩ := hS.exists_of_hasDecay hδ hφ (s₁ := s₁) (fun s t hs => by
    rw [hw.map_add_one s t (hs₁ (s, t) hs).2]
    ext <;> simp) ha t₀
  refine ⟨x₀, _, hR, fun b hb => ?_⟩
  obtain ⟨h1, h2⟩ := hχ b hb
  obtain ⟨h3, h4⟩ := hs₁ _ h1
  have h5 : (chartAt ℂ q).symm (chartAt ℂ q q + exp (-(2 * Real.pi *
      ((χ b).1 + ((χ b).2 + t₀) * I)))) =
        u.endPoint q 1 (Real.exp (-(2 * Real.pi * (χ b).1)), (χ b).2 + t₀) := by
    refine congrArg (fun x => (chartAt ℂ q).symm (_ + x)) ?_
    rw [ofReal_exp, ← exp_add]
    congr 1
    push_cast
    ring
  have h6 : (w (χ b)).1 = b.re / a := congrArg Prod.fst h2
  have h7 : (w (χ b)).2.1 = b.im / a := congrArg Prod.snd h2
  have ha0 : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.2 ha.ne'
  rw [h5, hmap _ h4, h3, h6, h7, mul_div_cancel₀ _ ha0, mul_comm (a : ℝ), mul_assoc,
    mul_div_cancel₀ _ ha0]
  rfl

end EmbeddedContact
