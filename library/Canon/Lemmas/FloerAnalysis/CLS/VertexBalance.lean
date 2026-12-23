/-
At every point of the curves the jumps of a locally constant function balance.
-/
import Canon.Lemmas.FloerAnalysis.CLS.Sides
import Canon.Lemmas.FloerAnalysis.CLS.StepSums
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The jumps balance at a point of the curves

Regular closed curves through a point `p` leave a small coordinate circle round `p` exactly once
and transversally on either side, and meet no other curve there.  A function that is locally
constant off the curves is then a step function on the circle; its steps are the jumps across the
outgoing halves and the negatives of those across the incoming halves, and they add up to zero.

## Main results

* `FloerAnalysis.exists_radialWindow`: near `p` the distance from `p` is monotone along a curve.
* `FloerAnalysis.sum_jumps_eq_zero`: the balance at a point.
-/

open Set Filter Function Metric HeegaardFloer HeegaardFloer.CurveFamily
open scoped Manifold Topology ComplexConjugate Real

noncomputable section

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- A regular closed curve leaves its point `c (e^{iθ})` radially in the chart there: for angles
near `θ` the velocity has a positive component along the outgoing ray after `θ` and a negative
one before. -/
theorem eventually_radial {c : Circle → S}
    (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => c (Circle.exp θ))
    (hv : ∀ s, velocity c s ≠ 0) {p : S} {θ : ℝ} (hp : c (Circle.exp θ) = p) :
    ∀ᶠ a in 𝓝[≠] θ, c (Circle.exp a) ∈ (chartAt ℂ p).source ∧
      0 < (a - θ) * (conj (coordVelocity c p (Circle.exp a)) *
        (chartAt ℂ p (c (Circle.exp a)) - chartAt ℂ p p)).re := by
  set φ := chartAt ℂ p
  have hs : c (Circle.exp θ) ∈ φ.source := hp ▸ mem_chart_source ℂ _
  have hd := hasDerivAt_coordVelocity hc hs
  set v := coordVelocity c p (Circle.exp θ)
  have hv0 : v ≠ 0 := coordVelocity_ne_zero (hv _) hs
  have hslope : Tendsto (fun a => slope (fun φ' : ℝ => φ (c (Circle.exp φ'))) θ a) (𝓝[≠] θ)
      (𝓝 v) := hasDerivAt_iff_tendsto_slope.1 hd
  have hcv : Tendsto (fun a => coordVelocity c p (Circle.exp a)) (𝓝[≠] θ) (𝓝 v) :=
    ((continuousAt_coordVelocity hc hs).comp (f := fun a : ℝ => Circle.exp a)
      Circle.exp.continuous.continuousAt).mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun a => (conj (coordVelocity c p (Circle.exp a)) *
      slope (fun φ' : ℝ => φ (c (Circle.exp φ'))) θ a).re) (𝓝[≠] θ) (𝓝 (conj v * v).re) :=
    (Complex.continuous_re.tendsto _).comp
      (((Complex.continuous_conj.tendsto _).comp hcv).mul hslope)
  have hpos : 0 < (conj v * v).re := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
    exact Complex.normSq_pos.2 hv0
  filter_upwards [hlim.eventually (eventually_gt_nhds hpos),
    (hc.continuous.continuousAt.eventually_mem (φ.open_source.mem_nhds hs)).filter_mono
      nhdsWithin_le_nhds, self_mem_nhdsWithin] with a ha has hne
  have hne' : a - θ ≠ 0 := sub_ne_zero.2 hne
  refine ⟨has, ?_⟩
  rw [slope_def_module, mul_smul_comm, Complex.smul_re, hp] at ha
  rw [smul_eq_mul] at ha
  set r := (conj (coordVelocity c p (Circle.exp a)) * (φ (c (Circle.exp a)) - φ p)).re
  have : (a - θ) * r = (a - θ)⁻¹ * r * ((a - θ) * (a - θ)) := by field_simp
  rw [this]
  exact mul_pos ha (mul_self_pos.2 hne')

/-- Near a point of a regular closed curve the distance from it in its chart increases after it
and decreases before it. -/
theorem exists_radialWindow {c : Circle → S}
    (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => c (Circle.exp θ))
    (hv : ∀ s, velocity c s ≠ 0) {p : S} {θ : ℝ} (hp : c (Circle.exp θ) = p) :
    ∃ η₀ > (0 : ℝ), ∀ η, 0 < η → η ≤ η₀ →
      (∀ a ∈ Icc (θ - η) (θ + η), c (Circle.exp a) ∈ (chartAt ℂ p).source ∧ (a ≠ θ →
        0 < (a - θ) * (conj (coordVelocity c p (Circle.exp a)) *
          (chartAt ℂ p (c (Circle.exp a)) - chartAt ℂ p p)).re)) ∧
      ∀ r, 0 < r → r < ‖chartAt ℂ p (c (Circle.exp (θ + η))) - chartAt ℂ p p‖ →
        r < ‖chartAt ℂ p (c (Circle.exp (θ - η))) - chartAt ℂ p p‖ →
        ∃ a ∈ Ioo θ (θ + η), ∃ b ∈ Ioo (θ - η) θ, ∀ x ∈ Icc (θ - η) (θ + η),
          ‖chartAt ℂ p (c (Circle.exp x)) - chartAt ℂ p p‖ = r ↔ x = a ∨ x = b := by
  obtain ⟨ε, hε, hev⟩ := Metric.eventually_nhds_iff.1
    (eventually_nhdsWithin_iff.1 (eventually_radial hc hv hp))
  refine ⟨ε / 2, half_pos hε, fun η hη hη₀ => ?_⟩
  set φ := chartAt ℂ p
  have hwin : ∀ a ∈ Icc (θ - η) (θ + η), c (Circle.exp a) ∈ φ.source ∧ (a ≠ θ →
      0 < (a - θ) * (conj (coordVelocity c p (Circle.exp a)) *
        (φ (c (Circle.exp a)) - φ p)).re) := fun a ha => by
    have hd : dist a θ < ε := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [ha.1, ha.2]
    by_cases h : a = θ
    · subst h
      exact ⟨hp ▸ mem_chart_source ℂ _, fun h => absurd rfl h⟩
    · exact ⟨(hev hd h).1, fun _ => (hev hd h).2⟩
  refine ⟨hwin, fun r hr hr₁ hr₂ => ?_⟩
  set N : ℝ → ℝ := fun x => ‖φ (c (Circle.exp x)) - φ p‖ with hN
  set N₂ : ℝ → ℝ := fun x => ‖φ (c (Circle.exp x)) - φ p‖ ^ 2 with hN₂
  have hd : ∀ x ∈ Icc (θ - η) (θ + η), HasDerivAt N₂
      (2 * (conj (coordVelocity c p (Circle.exp x)) * (φ (c (Circle.exp x)) - φ p)).re) x :=
    fun x hx => by
    have h := ((hasDerivAt_coordVelocity hc (hwin x hx).1).sub_const (φ p)).norm_sq
    refine h.congr_deriv ?_
    rw [Complex.inner]
    simp only [φ, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im]
    ring
  have hcont : ContinuousOn N (Icc (θ - η) (θ + η)) := fun x hx =>
    (((hasDerivAt_coordVelocity hc (hwin x hx).1).continuousAt.sub continuousAt_const).norm
      ).continuousWithinAt
  have hc₂ : ContinuousOn N₂ (Icc (θ - η) (θ + η)) := hcont.pow 2
  have hsub₁ : Icc θ (θ + η) ⊆ Icc (θ - η) (θ + η) := Icc_subset_Icc (by linarith) le_rfl
  have hsub₂ : Icc (θ - η) θ ⊆ Icc (θ - η) (θ + η) := Icc_subset_Icc le_rfl (by linarith)
  have hmono : StrictMonoOn N₂ (Icc θ (θ + η)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (hc₂.mono hsub₁) fun x hx => ?_
    rw [interior_Icc] at hx
    have hx' := hsub₁ (Ioo_subset_Icc_self hx)
    rw [(hd x hx').deriv]
    have := (hwin x hx').2 hx.1.ne'
    have h0 := pos_of_mul_pos_right this (by linarith [hx.1])
    linarith
  have hanti : StrictAntiOn N₂ (Icc (θ - η) θ) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (hc₂.mono hsub₂) fun x hx => ?_
    rw [interior_Icc] at hx
    have hx' := hsub₂ (Ioo_subset_Icc_self hx)
    rw [(hd x hx').deriv]
    have := (hwin x hx').2 hx.2.ne
    nlinarith [hx.2]
  have h0 : N θ = 0 := by simp [hN, hp]
  obtain ⟨a, ha, haN⟩ := intermediate_value_Ioo (by linarith : θ ≤ θ + η) (hcont.mono hsub₁)
    (show r ∈ Ioo (N θ) (N (θ + η)) from ⟨by rw [h0]; exact hr, hr₁⟩)
  obtain ⟨b, hb, hbN⟩ := intermediate_value_Ioo' (by linarith : θ - η ≤ θ) (hcont.mono hsub₂)
    (show r ∈ Ioo (N θ) (N (θ - η)) from ⟨by rw [h0]; exact hr, hr₂⟩)
  refine ⟨a, ha, b, hb, fun x hx => ⟨fun hxr => ?_, ?_⟩⟩
  · rcases le_total θ x with h | h
    · exact Or.inl (hmono.injOn ⟨h, hx.2⟩ (Ioo_subset_Icc_self ha)
        (by simp only [hN₂]; rw [hxr]; exact congrArg (· ^ 2) haN.symm))
    · exact Or.inr (hanti.injOn ⟨hx.1, h⟩ (Ioo_subset_Icc_self hb)
        (by simp only [hN₂]; rw [hxr]; exact congrArg (· ^ 2) hbN.symm))
  · rintro (rfl | rfl)
    exacts [haN, hbN]

/-- **The jumps balance at a point.**  Finitely many simple regular closed curves pass through
`p` at the angles `θ i`, the others miss it, and near `p` there is no other point on two of them.
The jumps of a function that is locally constant off the curves have equal sums just after and
just before the angles `θ i`. -/
theorem sum_jumps_eq_zero {ι : Type*} [Fintype ι] {g : ι → Circle → S}
    (hinj : ∀ i, Injective (g i))
    (hc : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => g i (Circle.exp θ))
    (hv : ∀ i s, velocity (g i) s ≠ 0) {p : S} {f : S → ℤ}
    (hf : ∀ y ∉ ⋃ i, range (g i), ∀ᶠ z in 𝓝 y, f z = f y)
    (hsep : ∀ᶠ y in 𝓝 p, y ≠ p → ∀ i j, y ∈ range (g i) → y ∈ range (g j) → i = j)
    (s : Finset ι) (hs : ∀ i, i ∈ s ↔ p ∈ range (g i)) (θ : ι → ℝ)
    (hθ : ∀ i ∈ s, g i (Circle.exp (θ i)) = p) (npos nneg : ι → ℤ)
    (hpos : ∀ i ∈ s, ∀ᶠ a in 𝓝[>] θ i, HasJump f (g i) a (npos i))
    (hneg : ∀ i ∈ s, ∀ᶠ a in 𝓝[<] θ i, HasJump f (g i) a (nneg i)) :
    ∑ i ∈ s, (npos i - nneg i) = 0 := by
  classical
  set φ := chartAt ℂ p with hφ
  have hgc : ∀ i, Continuous (g i) := fun i => isQuotientMap_exp.continuous_iff.2 (hc i).continuous
  -- the windows
  have hη : ∀ i : s, ∃ η > (0 : ℝ), η < π ∧
      (∀ a ∈ Ioo (θ i) (θ i + η), HasJump f (g i) a (npos i)) ∧
      (∀ a ∈ Ioo (θ i - η) (θ i), HasJump f (g i) a (nneg i)) ∧
      (∀ a ∈ Icc (θ i - η) (θ i + η), g i (Circle.exp a) ∈ φ.source ∧ (a ≠ θ i →
        0 < (a - θ i) * (conj (coordVelocity (g i) p (Circle.exp a)) *
          (φ (g i (Circle.exp a)) - φ p)).re)) ∧
      ∀ r, 0 < r → r < ‖φ (g i (Circle.exp (θ i + η))) - φ p‖ →
        r < ‖φ (g i (Circle.exp (θ i - η))) - φ p‖ →
        ∃ a ∈ Ioo (θ i) (θ i + η), ∃ b ∈ Ioo (θ i - η) (θ i),
          ∀ x ∈ Icc (θ i - η) (θ i + η),
          ‖φ (g i (Circle.exp x)) - φ p‖ = r ↔ x = a ∨ x = b := fun i => by
    obtain ⟨η₀, hη₀, hwin⟩ := exists_radialWindow (hc i) (hv i) (hθ i i.2)
    obtain ⟨u, hu, hu'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hpos i i.2)
    obtain ⟨l, hl, hl'⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 (hneg i i.2)
    rw [mem_Ioi] at hu
    rw [mem_Iio] at hl
    set η := min (min η₀ 1) (min (u - θ i) (θ i - l)) with hη
    have hpos' : 0 < η := lt_min (lt_min hη₀ (by norm_num)) (lt_min (by linarith) (by linarith))
    refine ⟨η, hpos', ?_, fun a ha => hu' ⟨ha.1, ?_⟩, fun a ha => hl' ⟨?_, ha.2⟩,
      hwin η hpos' ((min_le_left _ _).trans (min_le_left _ _))⟩
    · calc η ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
        _ < π := lt_of_lt_of_le one_lt_two Real.two_le_pi
    · linarith [ha.2, (min_le_right _ _).trans (min_le_left _ _) |> le_trans (le_refl η)]
    · linarith [ha.1, (min_le_right _ _).trans (min_le_right _ _) |> le_trans (le_refl η)]
  choose η hη0 hηπ hJp hJn hwin hcross using hη
  -- a small disc
  set K : Set S := (⋃ i ∈ {i | i ∉ s}, range (g i)) ∪
    ⋃ i : s, g i '' (Circle.exp '' Ioo (θ i - η i) (θ i + η i))ᶜ with hK
  have hKc : IsClosed K := by
    refine IsClosed.union ((Set.toFinite _).isClosed_biUnion fun i _ =>
      (isCompact_range (hgc i)).isClosed) (isClosed_iUnion_of_finite fun i => ?_)
    exact ((Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap _
      isOpen_Ioo).isClosed_compl.isCompact.image (hgc i)).isClosed
  have hpK : p ∉ K := by
    rintro (h | h)
    · obtain ⟨i, hi, hp⟩ := mem_iUnion₂.1 h
      exact hi ((hs i).2 hp)
    · obtain ⟨i, z, hz, hzp⟩ := mem_iUnion.1 h
      refine hz ⟨θ i, ⟨by linarith [hη0 i], by linarith [hη0 i]⟩, hinj i ?_⟩
      rw [hzp, hθ i i.2]
  obtain ⟨O, hO, hOo, hpO⟩ := eventually_nhds_iff.1 (hsep.and (hKc.isOpen_compl.eventually_mem hpK))
  have hsymm : ContinuousAt φ.symm (φ p) := φ.continuousAt_symm (mem_chart_target ℂ p)
  have hnhds : φ.target ∩ φ.symm ⁻¹' O ∈ 𝓝 (φ p) := inter_mem
    (φ.open_target.mem_nhds (mem_chart_target ℂ p))
    (hsymm.preimage_mem_nhds ((φ.left_inv (mem_chart_source ℂ p)).symm ▸ hOo.mem_nhds hpO))
  obtain ⟨R, hR, hRsub⟩ := nhds_basis_closedBall.mem_iff.1 hnhds
  have hfar : ∀ i : s, ∀ x ∈ ({θ i + η i, θ i - η i} : Set ℝ),
      0 < ‖φ (g i (Circle.exp x)) - φ p‖ := fun i x hx => by
    refine norm_pos_iff.2 (sub_ne_zero.2 fun h => ?_)
    have hx' : x ∈ Icc (θ i - η i) (θ i + η i) := by
      rcases hx with rfl | rfl <;> constructor <;> linarith [hη0 i]
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1
      (hinj i ((φ.injOn (hwin i x hx').1 (mem_chart_source ℂ p) h).trans (hθ i i.2).symm))
    have : |x - θ i| = η i := by
      rcases hx with rfl | rfl <;> simp [abs_of_pos (hη0 i)]
    rw [hk, add_sub_cancel_left, abs_mul, abs_of_pos Real.two_pi_pos] at this
    rcases eq_or_ne k 0 with rfl | hk0
    · simp at this
      linarith [hη0 i]
    · have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by
        rw [← Int.cast_abs]
        exact_mod_cast Int.one_le_abs hk0
      nlinarith [hηπ i, Real.pi_pos]
  obtain ⟨r, hr, hrR, hrfar⟩ : ∃ r > (0 : ℝ), r ≤ R ∧ ∀ i : s,
      r < ‖φ (g i (Circle.exp (θ i + η i))) - φ p‖ ∧
        r < ‖φ (g i (Circle.exp (θ i - η i))) - φ p‖ := by
    have h : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i : s,
        r < ‖φ (g i (Circle.exp (θ i + η i))) - φ p‖ ∧
          r < ‖φ (g i (Circle.exp (θ i - η i))) - φ p‖ := eventually_all.2 fun i =>
      ((gt_mem_nhds (hfar i _ (Or.inl rfl))).and (gt_mem_nhds (hfar i _ (Or.inr rfl)))).filter_mono
        nhdsWithin_le_nhds
    obtain ⟨r, ⟨h1, h2⟩, h3⟩ :=
      ((h.and (self_mem_nhdsWithin : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r)).and
        ((gt_mem_nhds hR).filter_mono nhdsWithin_le_nhds)).exists
    exact ⟨r, h2, h3.le, h1⟩
  choose A hA B hB hAB using fun i : s => hcross i r hr (hrfar i).1 (hrfar i).2
  -- the circle
  set σ : ℝ → S := fun α => φ.symm (φ p + r * Complex.exp (α * Complex.I)) with hσ
  have hmem : ∀ α : ℝ, φ p + r * Complex.exp (α * Complex.I) ∈ φ.target ∧ σ α ∈ O := fun α =>
    hRsub (mem_closedBall_iff_norm.2 (by
      rw [add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hr]
      exact hrR))
  have hφσ : ∀ α, φ (σ α) = φ p + r * Complex.exp (α * Complex.I) := fun α =>
    φ.right_inv (hmem α).1
  have hσp : ∀ α, σ α ≠ p := fun α h => by
    have := hφσ α
    rw [h, eq_comm, add_eq_left] at this
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (Complex.exp_ne_zero _) this
  have hσc : Continuous σ :=
    φ.continuousOn_symm.comp_continuous (by fun_prop) fun α => (hmem α).1
  have hσper : ∀ α, σ (α + 2 * π) = σ α := fun α => by
    simp only [hσ]
    congr 3
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  -- where the circle meets the curves
  set C : s × Bool → ℝ := fun z => if z.2 then A z.1 else B z.1 with hC
  have hCwin : ∀ z, C z ∈ Icc (θ z.1 - η z.1) (θ z.1 + η z.1) ∧ C z ≠ θ z.1 := fun z => by
    by_cases hz : z.2
    · simp only [hC, if_pos hz]
      exact ⟨⟨by linarith [(hA z.1).1, hη0 z.1], (hA z.1).2.le⟩, (hA z.1).1.ne'⟩
    · simp only [hC, hz, Bool.false_eq_true, if_false]
      exact ⟨⟨(hB z.1).1.le, by linarith [(hB z.1).2, hη0 z.1]⟩, (hB z.1).2.ne⟩
  have hCr : ∀ z, ‖φ (g z.1 (Circle.exp (C z))) - φ p‖ = r := fun z => by
    refine (hAB z.1 _ (hCwin z).1).2 ?_
    by_cases hz : z.2
    · exact Or.inl (by simp [hC, hz])
    · exact Or.inr (by simp [hC, hz])
  set e : s × Bool → ℝ := fun z => toIcoMod Real.two_pi_pos 0
    (Complex.arg (φ (g z.1 (Circle.exp (C z))) - φ p)) with he
  have hσe : ∀ z, σ (e z) = g z.1 (Circle.exp (C z)) := fun z => by
    have hexp : ∀ x : ℝ, Complex.exp ((toIcoMod Real.two_pi_pos 0 x : ℝ) * Complex.I) =
        Complex.exp (x * Complex.I) := fun x => by
      have h := Circle.periodic_exp.sub_zsmul_eq (x := x) (toIcoDiv Real.two_pi_pos 0 x)
      rw [self_sub_toIcoDiv_zsmul] at h
      simpa only [Circle.coe_exp] using congrArg Subtype.val h
    simp only [hσ, he, hexp]
    rw [← hCr z, Complex.norm_mul_exp_arg_mul_I, add_sub_cancel]
    exact φ.left_inv (hwin z.1 _ (hCwin z).1).1
  have honly : ∀ α i, σ α ∈ range (g i) → ∃ z : s × Bool, (z.1 : ι) = i ∧ σ α = σ (e z) := by
    intro α i hi
    obtain ⟨hOα, hKα⟩ := hO _ (hmem α).2
    have his : i ∈ s := by
      by_contra h
      exact hKα (Or.inl (mem_iUnion₂.2 ⟨i, h, hi⟩))
    obtain ⟨w, hw⟩ := hi
    have hw' : w ∈ Circle.exp '' Ioo (θ i - η ⟨i, his⟩) (θ i + η ⟨i, his⟩) := by
      by_contra h
      exact hKα (Or.inr (mem_iUnion.2 ⟨⟨i, his⟩, w, h, hw⟩))
    obtain ⟨x, hx, rfl⟩ := hw'
    have hxr : ‖φ (g i (Circle.exp x)) - φ p‖ = r := by
      rw [hw, hφσ, add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    rcases (hAB ⟨i, his⟩ x (Ioo_subset_Icc_self hx)).1 hxr with rfl | rfl
    · exact ⟨(⟨i, his⟩, true), rfl, by rw [hσe, ← hw]; rfl⟩
    · exact ⟨(⟨i, his⟩, false), rfl, by rw [hσe, ← hw]; rfl⟩
  have honce : ∀ z z', σ (e z) = σ (e z') → z = z' := fun z z' h => by
    obtain ⟨hOz, -⟩ := hO _ (hmem (e z)).2
    have hi : (z.1 : ι) = z'.1 :=
      hOz (hσp _) _ _ ⟨_, (hσe z).symm⟩ ⟨_, ((hσe z').symm.trans h.symm)⟩
    obtain ⟨i, bz⟩ := z
    obtain ⟨i', bz'⟩ := z'
    obtain rfl : i = i' := Subtype.ext hi
    rw [hσe, hσe] at h
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (hinj i h)
    have h1 := (hCwin (i, bz)).1
    have h2 := (hCwin (i, bz')).1
    obtain rfl : k = 0 := by
      have hlt : |(k : ℝ) * (2 * π)| < 2 * π := by
        rw [abs_lt]
        constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, hηπ i]
      rw [abs_mul, abs_of_pos Real.two_pi_pos, mul_lt_iff_lt_one_left Real.two_pi_pos] at hlt
      rw [← Int.cast_abs] at hlt
      have : |k| < 1 := by exact_mod_cast hlt
      simpa using this
    rw [Int.cast_zero, zero_mul, add_zero] at hk
    cases bz <;> cases bz' <;> simp only [hC, if_true, Bool.false_eq_true, if_false] at hk
    · rfl
    · linarith [(hA i).1, (hB i).2]
    · linarith [(hA i).1, (hB i).2]
    · rfl
  -- the step function
  set F : ℝ → ℤ := fun α => f (σ α) with hF
  set T : Finset ℝ := insert 0 (Finset.univ.image e) with hT
  have hTI : ∀ v ∈ T, v ∈ Ico 0 (2 * π) := fun v hv => by
    rcases Finset.mem_insert.1 hv with rfl | hv
    · exact ⟨le_rfl, Real.two_pi_pos⟩
    · obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hv
      simpa using toIcoMod_mem_Ico Real.two_pi_pos 0 _
  have hσmod : ∀ α (k : ℤ), σ (α + k * (2 * π)) = σ α := fun α k => by
    simpa [zsmul_eq_mul] using (Function.Periodic.zsmul (f := σ) hσper k) α
  have hloc : ∀ α, σ α ∉ ⋃ i, range (g i) → ∀ᶠ x in 𝓝 α, F x = F α := fun α h =>
    hσc.continuousAt.eventually (hf _ h)
  have hfree : ∀ α, IsFree (Finset.univ.image e) α α → σ α ∉ ⋃ i, range (g i) :=
    fun α hα hmem' => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hmem'
    obtain ⟨z, -, hz⟩ := honly α i hi
    have hex : Circle.exp α = Circle.exp (e z) := Subtype.ext (by
      have := congrArg φ hz
      rw [hφσ, hφσ, add_right_inj, mul_right_inj' (Complex.ofReal_ne_zero.2 hr.ne')] at this
      simpa only [Circle.coe_exp] using this)
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 hex
    exact hα (e z) (Finset.mem_image_of_mem e (Finset.mem_univ z)) k ⟨hk.le, hk.ge⟩
  have hstep' : ∀ a b, a ≤ b → IsFree (Finset.univ.image e) a b → F a = F b :=
    fun a b hab hfr => eq_of_isFree (fun x hx => hloc x (hfree x hx)) hab hfr
  have hstep : ∀ a b, a ≤ b → IsFree T a b → F a = F b := fun a b hab hfr =>
    hstep' a b hab fun v hv => hfr v (Finset.mem_insert_of_mem hv)
  obtain ⟨δ, hsepT⟩ := (eventually_isSeparated hTI).exists
  have h0T : (0 : ℝ) ∈ T := Finset.mem_insert_self _ _
  have hsum := sum_stepJumps hsepT h0T hstep
  rw [show F (2 * π - δ) = F (-δ) by
    simp only [hF]; rw [show 2 * π - δ = -δ + 2 * π by ring, hσper], sub_self] at hsum
  -- the steps
  have hat : ∀ z, F (e z + δ) - F (e z - δ) = if z.2 then npos z.1 else -nneg z.1 := fun z => by
    set i : ι := (z.1 : ι)
    obtain ⟨hOz, -⟩ := hO _ (hmem (e z)).2
    have hex : g i (Circle.exp (C z)) ∈ φ.source := (hwin z.1 _ (hCwin z).1).1
    have hev : ∀ᶠ y in 𝓝 (g i (Circle.exp (C z))), y ∉ range (g i) →
        ∀ᶠ x in 𝓝 y, f x = f y := by
      have hcl : IsClosed (⋃ j ∈ {j | j ≠ i}, range (g j)) :=
        (Set.toFinite _).isClosed_biUnion fun j _ => (isCompact_range (hgc j)).isClosed
      have hout : g i (Circle.exp (C z)) ∉ ⋃ j ∈ {j | j ≠ i}, range (g j) := fun h => by
        obtain ⟨j, hj, hm⟩ := mem_iUnion₂.1 h
        exact hj (hOz (hσp _) j i (by rwa [hσe]) ⟨_, (hσe z).symm⟩)
      filter_upwards [hcl.isOpen_compl.eventually_mem hout] with y hy hyi
      refine hf y fun h => ?_
      obtain ⟨j, hj⟩ := mem_iUnion.1 h
      by_cases hji : j = i
      · exact hyi (hji ▸ hj)
      · exact hy (mem_iUnion₂.2 ⟨j, hji, hj⟩)
    obtain ⟨n, -, hn⟩ := exists_eventually_hasJump (hinj i) (hc i) (hv i) hex hev
    obtain ⟨hn₁, hn₂⟩ := hn.self_of_nhds
    set w : ℂ := Complex.I * (φ (g i (Circle.exp (C z))) - φ p) with hw
    have hd : HasDerivAt (fun ε => φ (σ (e z + ε))) w 0 := by
      simp only [hφσ]
      have h1 : HasDerivAt (fun ε : ℝ => ((e z + ε : ℝ) : ℂ) * Complex.I) Complex.I 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).const_add (e z)).ofReal_comp.mul_const Complex.I)
      have h2 := ((h1.cexp.const_mul (r : ℂ)).const_add (φ p))
      refine h2.congr_deriv ?_
      rw [hw, ← hσe z, hφσ, add_sub_cancel_left, add_zero]
      ring
    obtain ⟨hσp', hσn'⟩ := hn₂ (fun ε => σ (e z + ε)) (by simpa using hσe z)
      (hσc.comp (continuous_const.add continuous_id)).continuousAt w hd
    have him : (conj (coordVelocity (g i) p (Circle.exp (C z))) * w).im =
        (conj (coordVelocity (g i) p (Circle.exp (C z))) *
          (φ (g i (Circle.exp (C z))) - φ p)).re := by
      rw [hw, mul_left_comm, Complex.I_mul_im]
    have hrad := (hwin z.1 _ (hCwin z).1).2 (hCwin z).2
    have hval : ∀ m : ℤ,
        (∀ᶠ ε in 𝓝[>] (0 : ℝ), f (σ (e z + ε)) - f (σ (e z + -ε)) = m) →
        F (e z + δ) - F (e z - δ) = m := fun m hm => by
      have hev' : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε < δ :=
        Ioo_mem_nhdsGT hsepT.1
      obtain ⟨ε, hε, hε0, hεδ⟩ := (hm.and hev').exists
      have hzT : e z ∈ T := Finset.mem_insert_of_mem (Finset.mem_image_of_mem e (Finset.mem_univ z))
      rw [← hstep (e z + ε) (e z + δ) (by linarith)
          (hsepT.isFree_right hzT (by linarith) (by linarith [hsepT.1])),
        hstep (e z - δ) (e z - ε) (by linarith)
          (hsepT.isFree_left hzT (by linarith [hsepT.1]) (by linarith))]
      simpa [hF, sub_eq_add_neg] using hε
    by_cases hz : z.2
    · rw [if_pos hz]
      have hCA : C z = A z.1 := by simp [hC, hz]
      rw [hCA] at hn₁ hrad him hσp'
      obtain rfl : n = npos i := hn₁.unique (hJp z.1 _ (hA z.1))
      refine hval _ (hσp' ?_)
      rw [him]
      exact pos_of_mul_pos_right hrad (by linarith [(hA z.1).1])
    · rw [if_neg hz]
      have hCB : C z = B z.1 := by simp [hC, hz]
      rw [hCB] at hn₁ hrad him hσn'
      obtain rfl : n = nneg i := hn₁.unique (hJn z.1 _ (hB z.1))
      refine hval _ (hσn' ?_)
      rw [him]
      nlinarith [(hB z.1).2]
  have h0 : (0 : ℝ) ∉ Finset.univ.image e → F (0 + δ) - F (0 - δ) = 0 := fun h => by
    have hfr : IsFree (Finset.univ.image e) (0 - δ) (0 + δ) := fun v hv m hm => by
      have hvI := hTI v (Finset.mem_insert_of_mem hv)
      by_cases hvm : v + m * (2 * π) = 0
      · obtain rfl : m = 0 := by
          have h1 : (m : ℝ) * (2 * π) ≤ 0 := by linarith [hvI.1]
          have h3 : (m : ℝ) ≤ 0 := nonpos_of_mul_nonpos_left h1 Real.two_pi_pos
          have h4 : (-1 : ℝ) < m := by nlinarith [Real.pi_pos, hvI.2]
          have h3' : m ≤ 0 := by exact_mod_cast h3
          have h4' : -1 < m := by exact_mod_cast h4
          omega
        simp only [Int.cast_zero, zero_mul, add_zero] at hvm
        exact h (hvm ▸ hv)
      · have := hsepT.2.2.2 v (Finset.mem_insert_of_mem hv) 0 h0T m hvm
        rw [sub_zero] at this
        rcases lt_or_gt_of_ne hvm with hneg' | hpos'
        · rw [abs_of_neg hneg'] at this
          linarith [hm.1, hsepT.1]
        · rw [abs_of_pos hpos'] at this
          linarith [hm.2, hsepT.1]
    rw [hstep' _ _ (by linarith [hsepT.1]) hfr, sub_self]
  rw [hT, Finset.sum_insert_of_eq_zero_if_notMem h0,
    Finset.sum_image fun z _ z' _ h => honce z z' (congrArg σ h),
    Finset.sum_congr rfl fun z _ => hat z, Fintype.sum_prod_type] at hsum
  simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false] at hsum
  rw [← hsum, ← Finset.sum_coe_sort s fun i => npos i - nneg i]
  exact Finset.sum_congr rfl fun i _ => sub_eq_add_neg _ _

end FloerAnalysis
