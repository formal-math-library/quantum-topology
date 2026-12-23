/-
Lemmas only: surfaces near a curve with a node, with given power series and tails.
-/
import Canon.Lemmas.BareCurves.Node.Normal
import Canon.Lemmas.BareCurves.Node.RealSeries
import Canon.Lemmas.BareCurves.Node.Shear
import Canon.Lemmas.BareCurves.Node.SheetCurves

/-!
# Surfaces with given power series and tails

A surface whose sheets over a ring are made of power series and tails is changed over the disc: the
tails are cut off, and the power series are continued to the centre.  The new surface is near a
curve with a node if the old one is near it off the node, and the power series are near those of the
node and the tails are small.

## Main results

* `BareCurves.HasSheets.exists_surface`: surfaces with given sheets.
* `BareCurves.HasSheets.exists_isTailed`: surfaces with tails.
-/

open Filter Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

open Series

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {M : Type} {J' : ℝ → EndoField E X} {i : M → X} {t₀ : ℝ} {u : S → X} {φ : ℝ → X → Fin 3 → ℂ}
  {U : Set (ℝ × X)} {n : ℕ} {Ω : Set ℂ} {κ : Fin n → ℂ → S}

/-- A surface is smooth at a point of a sheet if its flat coordinates are. -/
theorem HasSheets.contMDiffAt_of_flat (h : HasSheets J' i t₀ u φ U Ω κ)
    (hE : Module.finrank ℝ E = 6) (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u) (k : Fin n) {a : ℂ}
    (ha : a ∈ Ω) {t : ℝ} {w : S → X} {N : Set ℂ} (hN : N ∈ 𝓝 a)
    (hw : ∀ b ∈ N, b ∈ Ω → (t, w (κ k b)) ∈ U)
    (hH : ContDiffOn ℝ ∞ (fun b => φ t (w (κ k b))) (Ω ∩ N)) :
    ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, E) ∞ w (κ k a) := by
  have h1 : ContMDiffOn 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, E) ∞ (fun q : ℝ × ℂ => w (κ k q.2))
      (univ ×ˢ N ∩ univ ×ˢ Ω) :=
    h.isFlatChart.contMDiffOn_of_eq hE (t := fun _ => t) contDiffOn_const
      (H := fun q => φ t (w (κ k q.2)))
      (hH.comp contDiffOn_snd fun q hq => ⟨hq.2.2, hq.1.2⟩) fun q hq => ⟨hw _ hq.1.2 hq.2.2, rfl⟩
  exact (h.contMDiffAt_of_eq hu k ha (r := 0) (path := fun _ => w) (prod_mem_nhds univ_mem hN) h1
    fun q _ _ => rfl).comp (κ k a) (contMDiffAt_const.prodMk contMDiffAt_id)

/-- **Surfaces with given sheets** over a smaller disc. -/
theorem HasSheets.exists_surface [T2Space S] (h : HasSheets J' i t₀ u φ U Ω κ)
    (hE : Module.finrank ℝ E = 6) (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u) {t : ℝ} {w₁ : S → X}
    (hw₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ w₁) {s R : ℝ} (hsR : s < R) (hs : s < 2)
    {G : Fin n → ℂ → Fin 3 → ℂ} (hG : ∀ k, ContDiffOn ℝ ∞ (G k) (Ω ∩ ball 0 R))
    (hGU : ∀ k, ∀ a ∈ Ω, ‖a‖ < R → ∃ x, (t, x) ∈ U ∧ φ t x = G k a)
    (hG₁ : ∀ k, ∀ a ∈ Ω, s < ‖a‖ → ‖a‖ < R → (t, w₁ (κ k a)) ∈ U ∧ φ t (w₁ (κ k a)) = G k a) :
    ∃ w : S → X, ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ w ∧
      (∀ k, ∀ a ∈ Ω, ‖a‖ < R → (t, w (κ k a)) ∈ U ∧ φ t (w (κ k a)) = G k a) ∧
        ∀ p, (∀ k, ∀ a ∈ Ω, ‖a‖ ≤ s → p ≠ κ k a) → w p = w₁ p := by
  classical
  have h1 (k : Fin n) (a : ℂ) : ∃ x, a ∈ Ω → ‖a‖ < R → (t, x) ∈ U ∧ φ t x = G k a := by
    by_cases ha : a ∈ Ω ∧ ‖a‖ < R
    · obtain ⟨x, hx⟩ := hGU k a ha.1 ha.2
      exact ⟨x, fun _ _ => hx⟩
    · exact ⟨w₁ (κ k a), fun h2 h3 => absurd ⟨h2, h3⟩ ha⟩
  choose F hF using h1
  let w (p : S) : X := if hp : ∃ q : Fin n × ℂ, q.2 ∈ Ω ∧ ‖q.2‖ ≤ s ∧ κ q.1 q.2 = p then
    F hp.choose.1 hp.choose.2 else w₁ p
  have hw (k : Fin n) (a : ℂ) (ha : a ∈ Ω) (haR : ‖a‖ < R) :
      (t, w (κ k a)) ∈ U ∧ φ t (w (κ k a)) = G k a := by
    by_cases hp : ∃ q : Fin n × ℂ, q.2 ∈ Ω ∧ ‖q.2‖ ≤ s ∧ κ q.1 q.2 = κ k a
    · obtain ⟨h1, h2⟩ := h.eq_and_eq hp.choose_spec.1 ha hp.choose_spec.2.2
      simp only [w, dif_pos hp, h1, h2]
      exact hF k a ha haR
    · simp only [w, dif_neg hp]
      exact hG₁ k a ha (not_le.1 fun has => hp ⟨(k, a), ha, has, rfl⟩) haR
  have hw' (p : S) (hp : ∀ k, ∀ a ∈ Ω, ‖a‖ ≤ s → p ≠ κ k a) : w p = w₁ p :=
    dif_neg fun ⟨q, h1, h2, h3⟩ => hp q.1 q.2 h1 h2 h3.symm
  refine ⟨w, fun p => ?_, hw, hw'⟩
  by_cases hp : ∃ q : Fin n × ℂ, q.2 ∈ Ω ∧ ‖q.2‖ ≤ s ∧ κ q.1 q.2 = p
  · obtain ⟨⟨k, a⟩, ha, has, rfl⟩ := hp
    refine h.contMDiffAt_of_flat hE hu k ha (t := t) (isOpen_ball.mem_nhds
      (mem_ball_zero_iff.2 (has.trans_lt hsR))) (fun b hb hb' => (hw k b hb'
        (mem_ball_zero_iff.1 hb)).1) ((hG k).congr fun b hb =>
          (hw k b hb.1 (mem_ball_zero_iff.1 hb.2)).2)
  · refine hw₁.contMDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [(h.isOpen_off hs).mem_nhds fun k a ha has he => hp ⟨(k, a), ha, has, he.symm⟩]
      with p' hp' using hw' p' hp'

/-- Bounded holomorphic maps have bounded derivatives on a smaller disc. -/
theorem norm_fderiv_le_of_norm_le {D : ℂ → Fin 3 → ℂ} {δ : ℝ}
    (hD : DifferentiableOn ℂ D (ball 0 1)) (hδ : ∀ s ∈ ball (0 : ℂ) 1, ‖D s‖ ≤ δ) {a : ℂ}
    (ha : ‖a‖ ≤ 3 / 4) : ‖fderiv ℝ D a‖ ≤ 8 * δ := by
  have h1 : closedBall a (1 / 8) ⊆ ball 0 1 := fun z hz => by
    have h2 := norm_sub_norm_le z a
    rw [mem_closedBall_iff_norm] at hz
    rw [mem_ball_zero_iff]
    linarith
  have h2 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0 : ℝ) < 1 / 8)
    ((hD.mono h1).diffContOnCl_ball (by simp)) fun z hz => hδ z (h1 (sphere_subset_closedBall hz))
  rw [(hD.differentiableAt (isOpen_ball.mem_nhds (h1 (mem_closedBall_self
    (by norm_num))))).fderiv_restrictScalars ℝ, ContinuousLinearMap.norm_restrictScalars,
    ← norm_deriv_eq_norm_fderiv]
  linarith

/-- Small tails are small, with their derivatives. -/
theorem eventually_norm_cutTail_le (ε : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ T : Series × Series in 𝓝 0, ∀ a : ℂ, 3 / 4 ≤ ‖a‖ → ‖a‖ ≤ 7 / 4 →
      ‖cutTail ε T a‖ ≤ δ ∧ ‖fderiv ℝ (cutTail ε T) a‖ ≤ δ := by
  have hK : IsCompact {a : ℂ | 3 / 4 ≤ ‖a‖ ∧ ‖a‖ ≤ 7 / 4} :=
    (isCompact_closedBall (0 : ℂ) (7 / 4)).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)) fun a ha => by simpa using ha.2
  have h1 := hK.eventually_forall_of_forall_eventually (x₀ := (0 : Series × Series))
    (P := fun T a => ‖cutTail ε T a‖ ≤ δ ∧ ‖fderiv ℝ (cutTail ε T) a‖ ≤ δ) fun a ha => by
      have ha' : 1 / 2 < ‖a‖ := by linarith [ha.1]
      have h2 := (contDiffAt_cutTail ε 0 ha').continuousAt.norm.eventually_lt_const (u := δ)
        (by simpa [cutTail_zero] using hδ)
      have h3 := (contDiffAt_fderiv_cutTail ε (q := (0, a))
        ha').continuousAt.norm.eventually_lt_const (u := δ)
          (by simpa [fderiv_cutTail_zero] using hδ)
      exact (h2.and h3).mono fun q hq => ⟨hq.1.le, hq.2.le⟩
  exact h1.mono fun T hT a ha ha' => hT a ⟨ha, ha'⟩

/-- **The sheets without their tails**: a function that over a ring is made of power series and
tails is continued to the disc when the tails are cut off. -/
theorem exists_sheetFunction {F Q : ℂ → Fin 3 → ℂ} {ε : ℂ} (hε : ‖ε‖ ≤ 1) (hΩ : UniqueDiffOn ℝ Ω)
    {x y T x₀ y₀ : Series × Series} (hF : ContDiffOn ℝ ∞ F (Ω ∩ ball 0 (15 / 8)))
    (hFs : ∀ a ∈ Ω, 1 / 2 ≤ ‖a‖ → ‖a‖ ≤ 1 → F a =
      ![a, x.1.inner a + ε * (y.1.inner a + T.1.outer a),
        x.2.inner a + ε * (y.2.inner a + T.2.outer a)])
    (hQ : ∀ a ∈ Ω, ‖a‖ ≤ 1 → Q a = ![a, x₀.1.inner a + ε * y₀.1.inner a,
      x₀.2.inner a + ε * y₀.2.inner a]) {δ : ℝ}
    (hFQ : ∀ a ∈ Ω, ‖a‖ ≤ 7 / 4 → ‖F a - Q a‖ ≤ δ ∧
      ‖fderivWithin ℝ F Ω a - fderivWithin ℝ Q Ω a‖ ≤ δ) (hx : 16 * ‖x - x₀‖ ≤ δ)
    (hy : 16 * ‖y - y₀‖ ≤ δ) (hT : ∀ a : ℂ, 3 / 4 ≤ ‖a‖ → ‖a‖ ≤ 7 / 4 →
      ‖cutTail ε T a‖ ≤ δ ∧ ‖fderiv ℝ (cutTail ε T) a‖ ≤ δ) :
    ∃ G : ℂ → Fin 3 → ℂ, ContDiffOn ℝ ∞ G (Ω ∩ ball 0 (15 / 8)) ∧
      (∀ a ∈ Ω, ‖a‖ ≤ 1 → G a = ![a, x.1.inner a + ε * y.1.inner a,
        x.2.inner a + ε * y.2.inner a]) ∧
      (∀ a ∈ Ω, 1 / 2 ≤ ‖a‖ → G a + cutTail ε T a = F a) ∧
      ∀ a ∈ Ω, ‖a‖ ≤ 7 / 4 → ‖G a - Q a‖ ≤ 2 * δ ∧
        ‖fderivWithin ℝ G Ω a - fderivWithin ℝ Q Ω a‖ ≤ 2 * δ := by
  classical
  let P (x y : Series × Series) (a : ℂ) : Fin 3 → ℂ :=
    ![a, x.1.inner a + ε * y.1.inner a, x.2.inner a + ε * y.2.inner a]
  let G (a : ℂ) : Fin 3 → ℂ := if ‖a‖ < 3 / 4 then P x y a else F a - cutTail ε T a
  have hPd (x y : Series × Series) : DifferentiableOn ℂ (P x y) (ball 0 1) := by
    refine differentiableOn_pi.2 fun j => ?_
    fin_cases j
    · exact differentiableOn_id
    · exact x.1.differentiableOn_inner.fun_add (y.1.differentiableOn_inner.const_mul ε)
    · exact x.2.differentiableOn_inner.fun_add (y.2.differentiableOn_inner.const_mul ε)
  -- the two formulas agree
  have hFP (a : ℂ) (ha : a ∈ Ω) (h1 : 1 / 2 ≤ ‖a‖) (h2 : ‖a‖ ≤ 1) :
      F a - cutTail ε T a = P x y a := by
    rw [hFs a ha h1 h2, cutTail, Real.smoothTransition.one_of_one_le (by nlinarith [norm_nonneg a]),
      one_smul]
    ext j
    fin_cases j <;> simp [P] <;> ring
  have hG1 (a : ℂ) (ha : a ∈ Ω) (h1 : ‖a‖ ≤ 1) : G a = P x y a := by
    by_cases h2 : ‖a‖ < 3 / 4
    · exact if_pos h2
    · exact (if_neg h2).trans (hFP a ha (by linarith) h1)
  have hG2 (a : ℂ) (ha : a ∈ Ω) (h1 : 1 / 2 ≤ ‖a‖) : G a = F a - cutTail ε T a := by
    by_cases h2 : ‖a‖ < 3 / 4
    · exact (if_pos h2).trans (hFP a ha h1 (by linarith)).symm
    · exact if_neg h2
  have h1 {a : ℂ} (ha : ‖a‖ < 1) : G =ᶠ[𝓝[Ω] a] P x y := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds
      (mem_ball_zero_iff.2 ha))] with b hb hb' using hG1 b hb (mem_ball_zero_iff.1 hb').le
  have h2 {a : ℂ} (ha : 1 / 2 < ‖a‖) : G =ᶠ[𝓝[Ω] a] fun a => F a - cutTail ε T a := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      ((isOpen_lt continuous_const continuous_norm).mem_nhds ha)] with b hb hb' using
        hG2 b hb (le_of_lt hb')
  have hT' {a : ℂ} (ha : 1 / 2 < ‖a‖) : ContDiffAt ℝ ∞ (cutTail ε T) a :=
    (contDiffAt_cutTail ε T ha).comp a (contDiffAt_const.prodMk contDiffAt_id)
  have hPa (x y : Series × Series) {a : ℂ} (ha : ‖a‖ < 1) : DifferentiableAt ℂ (P x y) a :=
    (hPd x y).differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 ha))
  refine ⟨G, fun a ha => ?_, hG1, fun a ha h => by rw [hG2 a ha h, sub_add_cancel],
    fun a ha ha' => ?_⟩
  · by_cases h3 : ‖a‖ < 1
    · have h4 : ContDiffAt ℝ ∞ (P x y) a := (((hPd x y).contDiffOn isOpen_ball).contDiffAt
        (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 h3))).restrict_scalars ℝ
      exact h4.contDiffWithinAt.congr_of_eventuallyEq ((h1 h3).filter_mono
        (nhdsWithin_mono _ inter_subset_left)) (hG1 a ha.1 h3.le)
    · have h4 : 1 / 2 < ‖a‖ := by linarith
      exact ((hF a ha).sub (hT' h4).contDiffWithinAt).congr_of_eventuallyEq ((h2 h4).filter_mono
        (nhdsWithin_mono _ inter_subset_left)) (hG2 a ha.1 h4.le)
  by_cases h3 : ‖a‖ ≤ 3 / 4
  · have h4 : ‖a‖ < 1 := by linarith
    have h5 : Q =ᶠ[𝓝[Ω] a] P x₀ y₀ := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds
        (mem_ball_zero_iff.2 h4))] with b hb hb' using hQ b hb (mem_ball_zero_iff.1 hb').le
    have hD (s : ℂ) (hs : s ∈ ball (0 : ℂ) 1) : ‖P x y s - P x₀ y₀ s‖ ≤ δ / 8 := by
      have hs := (mem_ball_zero_iff.1 hs).le
      have h6 (a b : Series) : a.inner s - b.inner s = (a - b).inner s := by
        rw [inner_eq_sum hs (a - b), map_sub, ← inner_eq_sum hs, ← inner_eq_sum hs]
      have h7 (a a₀ b b₀ : Series) (ha : ‖a - a₀‖ ≤ ‖x - x₀‖) (hb : ‖b - b₀‖ ≤ ‖y - y₀‖) :
          ‖a.inner s + ε * b.inner s - (a₀.inner s + ε * b₀.inner s)‖ ≤ δ / 8 := by
        rw [add_sub_add_comm, ← mul_sub, h6, h6]
        have h8 := norm_add_le ((a - a₀).inner s) (ε * (b - b₀).inner s)
        rw [norm_mul] at h8
        have h9 := mul_le_mul hε (norm_inner_le hs (b - b₀)) (norm_nonneg _) zero_le_one
        linarith [norm_inner_le hs (a - a₀)]
      refine (pi_norm_le_iff_of_nonneg (by linarith [norm_nonneg (x - x₀)])).2 fun j => ?_
      fin_cases j
      · change ‖s - s‖ ≤ δ / 8
        rw [sub_self, norm_zero]
        linarith [norm_nonneg (x - x₀)]
      · exact h7 _ _ _ _ (norm_fst_le (x - x₀)) (norm_fst_le (y - y₀))
      · exact h7 _ _ _ _ (norm_snd_le (x - x₀)) (norm_snd_le (y - y₀))
    have h6 := norm_fderiv_le_of_norm_le ((hPd x y).fun_sub (hPd x₀ y₀)) hD h3
    rw [fderiv_fun_sub ((hPa x y h4).restrictScalars ℝ) ((hPa x₀ y₀ h4).restrictScalars ℝ)] at h6
    have h7 := hD a (mem_ball_zero_iff.2 h4)
    have h8 := (norm_nonneg _).trans h7
    rw [(h1 h4).fderivWithin_eq (hG1 a ha h4.le), h5.fderivWithin_eq (hQ a ha h4.le),
      fderivWithin_eq_fderiv (hΩ a ha) ((hPa x y h4).restrictScalars ℝ),
      fderivWithin_eq_fderiv (hΩ a ha) ((hPa x₀ y₀ h4).restrictScalars ℝ), hG1 a ha h4.le,
      hQ a ha h4.le]
    exact ⟨by linarith, by linarith⟩
  · have h4 : 1 / 2 < ‖a‖ := by linarith
    have h5 := (hT' h4).differentiableAt (by simp)
    have h6 : DifferentiableWithinAt ℝ F Ω a :=
      (differentiableWithinAt_inter (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (by linarith)))).1
        ((hF a ⟨ha, mem_ball_zero_iff.2 (by linarith)⟩).differentiableWithinAt (by simp))
    obtain ⟨h7, h8⟩ := hT a (by linarith) ha'
    obtain ⟨h9, h10⟩ := hFQ a ha ha'
    rw [(h2 h4).fderivWithin_eq (hG2 a ha h4.le), hG2 a ha h4.le,
      fderivWithin_fun_sub (hΩ a ha) h6 h5.differentiableWithinAt,
      fderivWithin_eq_fderiv (hΩ a ha) h5, sub_right_comm, sub_right_comm (fderivWithin ℝ F Ω a)]
    exact ⟨(norm_sub_le _ _).trans (by linarith), (norm_sub_le _ _).trans (by linarith)⟩

variable {ε : Fin n → ℂ}

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
theorem HasComplexPlaneAt.congr_of_eventuallyEq {J : EndoField E X} {w w' : S → X} {p : S}
    (h : HasComplexPlaneAt J w p) (h' : w' =ᶠ[𝓝 p] w) : HasComplexPlaneAt J w' p := by
  have h1 : curveDeriv (E := E) w' p = curveDeriv w p := h'.mfderiv_eq
  rw [HasComplexPlaneAt, h1, h'.self_of_nhds]
  exact h

/-- **Surfaces with tails** near a curve: a surface whose sheets are made of power series and tails
becomes a surface near the curve when the tails are cut off. -/
theorem HasSheets.exists_isTailed [IsManifold (𝓡∂ 2) ∞ S] [T2Space S]
    (h : HasSheets J' i t₀ u φ U Ω κ) (hE : Module.finrank ℝ E = 6)
    (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u) (hε : IsNodeKind Ω ε) {x₀ y₀ : Series × Series}
    (hxy : HasSheetSeries φ Ω κ ε t₀ u x₀ y₀) {𝒰 : Set (S → X)} (h𝒰 : 𝒰 ∈ nearTangent E u) :
    ∃ η > 0, ∀ᶠ q in 𝓝 t₀ ×ˢ nearTangent E u, ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ q.2 →
      MapsTo q.2 ((𝓡∂ 2).boundary S) (range i) →
      (∀ p, (∀ k, ∀ a ∈ Ω, ‖a‖ ≤ 7 / 4 → p ≠ κ k a) → HasComplexPlaneAt (J' q.1) q.2 p) →
      (∀ k, ∀ a ∈ Ω, ‖a‖ < 15 / 8 → φ q.1 (q.2 (κ k a)) 0 = a) →
      (∀ k, DifferentiableOn ℂ (fun a => φ q.1 (q.2 (κ k a)))
        (interior Ω ∩ {a | 1 / 2 < ‖a‖ ∧ ‖a‖ < 15 / 8})) →
      ∀ x y T : Series × Series, ‖x - x₀‖ ≤ η → ‖y - y₀‖ ≤ η → ‖T‖ ≤ η →
        (∀ k, ∀ a ∈ Ω, 1 / 2 ≤ ‖a‖ → ‖a‖ ≤ 1 → φ q.1 (q.2 (κ k a)) =
          ![a, x.1.inner a + ε k * (y.1.inner a + T.1.outer a),
            x.2.inner a + ε k * (y.2.inner a + T.2.outer a)]) →
        ∃ w ∈ 𝒰, IsTailed J' i φ U Ω κ ε (q.1, T) w ∧ HasSheetSeries φ Ω κ ε q.1 w x y ∧
          (∀ k, ∀ a ∈ Ω, 1 / 2 ≤ ‖a‖ → ‖a‖ < 15 / 8 →
            φ q.1 (w (κ k a)) + cutTail (ε k) T a = φ q.1 (q.2 (κ k a))) ∧
          ∀ p, (∀ k, ∀ a ∈ Ω, ‖a‖ ≤ 7 / 4 → p ≠ κ k a) → w p = q.2 p := by
  obtain ⟨ε₀, hε₀, hmem⟩ := h.exists_forall_mem hE hu (by norm_num : (7 / 4 : ℝ) < 2) h𝒰
  obtain ⟨Z, ψ, -, -, hψ, -, hZ⟩ := h.exists_inverse hE
  obtain ⟨δ, hδ, hδ0, hδ3⟩ : ∃ δ > 0, 2 * δ ≤ ε₀ ∧
      ∀ k, ∀ a ∈ Ω, ‖a‖ ≤ 7 / 4 → ‖φ t₀ (u (κ k a))‖ + 2 * δ ≤ 3 := by
    have h1 (k : Fin n) : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ a ∈ Ω, ‖a‖ ≤ 7 / 4 →
        ‖φ t₀ (u (κ k a))‖ + 2 * δ ≤ 3 := by
      have h2 := (h.contDiffOn hu k (Ω' := Ω) subset_rfl fun a ha => (h.mem k a ha).1).continuousOn
      obtain ⟨c, hc, hc'⟩ : ∃ c < 3, ∀ a ∈ Ω, ‖a‖ ≤ 7 / 4 → ‖φ t₀ (u (κ k a))‖ ≤ c := by
        rcases ({a ∈ Ω | ‖a‖ ≤ 7 / 4}).eq_empty_or_nonempty with h3 | h3
        · exact ⟨0, by norm_num, fun a ha ha' => absurd (show a ∈ {a ∈ Ω | ‖a‖ ≤ 7 / 4} from
            ⟨ha, ha'⟩) (h3 ▸ notMem_empty a)⟩
        · obtain ⟨b, hb, hm⟩ := (h.isCompact (by norm_num : (7 / 4 : ℝ) < 2)).exists_isMaxOn h3
            (h2.norm.mono fun a ha => ha.1)
          exact ⟨_, (h.mem k b hb.1).2, fun a ha ha' => hm ⟨ha, ha'⟩⟩
      filter_upwards [Ioc_mem_nhdsGT (by linarith : 0 < (3 - c) / 2)] with δ hδ a ha ha'
      linarith [hc' a ha ha', hδ.2]
    obtain ⟨δ, h2, h3⟩ := ((eventually_all.2 h1).and (Ioc_mem_nhdsGT (half_pos hε₀))).exists
    exact ⟨δ, h3.1, by linarith [h3.2], h2⟩
  obtain ⟨η, hη, hηT⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 (eventually_all.2
    fun k => eventually_norm_cutTail_le (ε k) hδ)
  refine ⟨min η (δ / 16), lt_min hη (by positivity), ?_⟩
  filter_upwards [hmem, h.eventually_norm_sub_le hu (by norm_num : (15 / 8 : ℝ) < 2) hδ,
    tendsto_fst.eventually hZ] with q h1 h2 h3 hw hwb hwc hw0 hwd x y T hx hy hT hxyT
  replace h2 := h2 hw
  have hT' := hηT (mem_closedBall_zero_iff.2 (hT.trans (min_le_left _ _)))
  have hF (k : Fin n) : ContDiffOn ℝ ∞ (fun a => φ q.1 (q.2 (κ k a))) (Ω ∩ ball 0 (15 / 8)) :=
    h.contDiffOn hw k inter_subset_left fun a ha =>
      (h2 k a ha.1 (mem_ball_zero_iff.1 ha.2).le).1
  choose G hG hG1 hG2 hG3 using fun k => exists_sheetFunction (hε.norm_eq_one k).1.le h.uniqueDiffOn
    (hF k) (hxyT k) (hxy k) (fun a ha ha' => (h2 k a ha (ha'.trans (by norm_num))).2)
      (by linarith [hx.trans (min_le_right _ _)]) (by linarith [hy.trans (min_le_right _ _)])
        (hT' k)
  have hcut (k : Fin n) {a : ℂ} (ha : 7 / 4 < ‖a‖) : cutTail (ε k) T a = 0 :=
    cutTail_eq_zero _ _ (by nlinarith)
  have hG₁ (k : Fin n) (a : ℂ) (ha : a ∈ Ω) (ha' : 7 / 4 < ‖a‖) (ha'' : ‖a‖ < 15 / 8) :
      (q.1, q.2 (κ k a)) ∈ U ∧ φ q.1 (q.2 (κ k a)) = G k a := by
    have h4 := hG2 k a ha (by linarith)
    rw [hcut k ha', add_zero] at h4
    exact ⟨(h2 k a ha ha''.le).1, h4.symm⟩
  have hGU (k : Fin n) (a : ℂ) (ha : a ∈ Ω) (ha' : ‖a‖ < 15 / 8) :
      ∃ x, (q.1, x) ∈ U ∧ φ q.1 x = G k a := by
    by_cases h4 : ‖a‖ ≤ 7 / 4
    · have h5 := norm_sub_norm_le (G k a) (φ t₀ (u (κ k a)))
      exact ⟨_, hψ (q.1, G k a) (h3 _ (by linarith [(hG3 k a ha h4).1, hδ3 k a ha h4]))⟩
    · exact ⟨_, hG₁ k a ha (not_le.1 h4) ha'⟩
  obtain ⟨w, hws, hwG, hw'⟩ := h.exists_surface hE hu hw (by norm_num : (7 / 4 : ℝ) < 15 / 8)
    (by norm_num) hG hGU hG₁
  have hwF (k : Fin n) (a : ℂ) (ha : a ∈ Ω) (h4 : 1 / 2 ≤ ‖a‖) (h5 : ‖a‖ < 15 / 8) :
      φ q.1 (w (κ k a)) + cutTail (ε k) T a = φ q.1 (q.2 (κ k a)) := by
    rw [(hwG k a ha h5).2]
    exact hG2 k a ha h4
  have hwS : HasSheetSeries φ Ω κ ε q.1 w x y := fun k a ha ha' =>
    (hwG k a ha (ha'.trans_lt (by norm_num))).2.trans (hG1 k a ha ha')
  have hwq (p : S) (hp : ∀ k, ∀ a ∈ Ω, ‖a‖ ≤ 7 / 4 → p ≠ κ k a) : w =ᶠ[𝓝 p] q.2 := by
    filter_upwards [(h.isOpen_off (by norm_num : (7 / 4 : ℝ) < 2)).mem_nhds hp] with p' hp'
      using hw' p' hp'
  refine ⟨w, h1 w hwq fun k a ha ha' => ?_, ⟨hws, ?_, fun p hp => ?_, fun k a ha ha' =>
    (hwG k a ha ha').1, fun k a ha ha' => ?_, fun k => ?_, fun k => ?_⟩, hwS, hwF, hw'⟩
  · have h4 : ‖a‖ < 15 / 8 := ha'.trans_lt (by norm_num)
    have h5 : (fun a => φ q.1 (w (κ k a))) =ᶠ[𝓝[Ω] a] G k := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds
        (mem_ball_zero_iff.2 h4))] with b hb hb' using (hwG k b hb (mem_ball_zero_iff.1 hb')).2
    rw [h5.fderivWithin_eq (hwG k a ha h4).2, (hwG k a ha h4).2]
    exact ⟨hws.mdifferentiable (by simp) _, (hwG k a ha h4).1, (hG3 k a ha ha').1.trans hδ0,
      (hG3 k a ha ha').2.trans hδ0⟩
  · intro p hp
    by_cases h4 : ∀ k, ∀ a ∈ Ω, ‖a‖ ≤ 7 / 4 → p ≠ κ k a
    · exact hw' p h4 ▸ hwb hp
    push Not at h4
    obtain ⟨k, a, ha, ha', rfl⟩ := h4
    have h5 : ‖a‖ < 15 / 8 := ha'.trans_lt (by norm_num)
    obtain ⟨hΩ, him⟩ := (h.mem_boundary_iff_im_eq_zero ha).1 hp
    refine (h.isFlatChart.mem_range_iff _ (hwG k a ha h5).1).2 fun j => ?_
    by_cases h6 : ‖a‖ ≤ 1
    · have h7 (x y : Series) : (x.inner a + ε k * y.inner a).im = 0 := by
        rw [Complex.add_im, Complex.mul_im, im_inner x him, im_inner y him, (hε.norm_eq_one k).2 hΩ]
        ring
      rw [hwS k a ha h6]
      fin_cases j
      exacts [him, h7 _ _, h7 _ _]
    · have h7 := congrFun (hwF k a ha (by linarith) h5) j
      rw [Pi.add_apply, ← eq_sub_iff_add_eq] at h7
      rw [h7, Complex.sub_im, im_cutTail ((hε.norm_eq_one k).2 hΩ) T him, sub_zero]
      exact (h.isFlatChart.mem_range_iff _ (h2 k a ha h5.le).1).1 (hwb hp) j
  · exact (hwc p hp).congr_of_eventuallyEq (hwq p hp)
  · by_cases h4 : ‖a‖ ≤ 1
    · rw [hwS k a ha h4]
      rfl
    · have h5 := congrFun (hwF k a ha (by linarith) ha') 0
      rwa [Pi.add_apply, cutTail_apply_zero, add_zero, hw0 k a ha ha'] at h5
  · intro a ha
    have h4 : interior Ω ∈ 𝓝 a := isOpen_interior.mem_nhds ha.1
    refine DifferentiableAt.differentiableWithinAt ?_
    by_cases h5 : ‖a‖ < 1
    · have h6 : a ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 h5
      have h7 (x y : Series) : DifferentiableAt ℂ (fun a => x.inner a + ε k * y.inner a) a :=
        (x.differentiableOn_inner.fun_add
          (y.differentiableOn_inner.const_mul (ε k))).differentiableAt (isOpen_ball.mem_nhds h6)
      have h8 : DifferentiableAt ℂ (fun a => ![a, x.1.inner a + ε k * y.1.inner a,
          x.2.inner a + ε k * y.2.inner a]) a := differentiableAt_pi.2 fun j => by
        fin_cases j
        exacts [differentiableAt_id, h7 _ _, h7 _ _]
      refine h8.congr_of_eventuallyEq ?_
      filter_upwards [h4, isOpen_ball.mem_nhds h6] with b hb hb' using
        hwS k b (interior_subset hb) (mem_ball_zero_iff.1 hb').le
    · have h6 : 1 / 2 < ‖a‖ := by linarith
      have ha2 : ‖a‖ ^ 2 < 2 := ha.2
      have h7 : ‖a‖ < 15 / 8 := by nlinarith
      have h8 (T : Series) : DifferentiableAt ℂ (fun a => ε k * T.outer a) a :=
        ((contDiffOn_inner_outer.2.2 T).2.differentiableAt
          (isClosed_closedBall.isOpen_compl.mem_nhds (by simpa using h6))).const_mul (ε k)
      have h9 : DifferentiableAt ℂ (fun a => ![0, ε k * T.1.outer a, ε k * T.2.outer a]) a :=
        differentiableAt_pi.2 fun j => by
          fin_cases j
          exacts [differentiableAt_const _, h8 _, h8 _]
      have h10 : {a : ℂ | 1 / 2 < ‖a‖ ∧ ‖a‖ < 15 / 8} ∈ 𝓝 a :=
        ((isOpen_lt continuous_const continuous_norm).inter
          (isOpen_lt continuous_norm continuous_const)).mem_nhds ⟨h6, h7⟩
      refine (((hwd k).differentiableAt (inter_mem h4 h10)).fun_sub h9).congr_of_eventuallyEq ?_
      filter_upwards [h4, h10, (isOpen_lt (continuous_norm.pow 2) continuous_const).mem_nhds ha2]
        with b hb hb' hb2
      have hb2 : ‖b‖ ^ 2 < 2 := hb2
      rw [← hwF k b (interior_subset hb) hb'.1.le hb'.2, cutTail,
        Real.smoothTransition.one_of_one_le (by linarith), one_smul, add_sub_cancel_right]
  · exact (hwd k).congr fun a ha => hwF k a (interior_subset ha.1) ha.2.1.le ha.2.2

end BareCurves
