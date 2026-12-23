/-
Lemmas only: smoothings of a node as surfaces.
-/
import Canon.Lemmas.BareCurves.Node.ChartInverse
import Canon.Lemmas.BareCurves.Node.SheetSurfaces
import Canon.Lemmas.BareCurves.Node.Stretch
import Canon.Lemmas.BareCurves.Node.TailedSheets

/-!
# Smoothings of a node as surfaces

A smoothing of a node is given in the coordinates of its neck near the node, by the sheets of a
surface with tails further away, and is this surface off the sheets.

## Main results

* `BareCurves.HasSheets.isCurveOn`: the smoothing is a holomorphic curve.
* `BareCurves.HasSheets.contMDiffOn_smoothing`: a smooth family of smoothings.
-/

open Filter Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {M : Type} {J' : ℝ → EndoField E X} {i : M → X} {t₀ : ℝ} {u : S → X} {φ : ℝ → X → Fin 3 → ℂ}
  {U : Set (ℝ × X)} {n : ℕ} {Ω : Set ℂ} {κ : Fin n → ℂ → S}

/-- Maps with smooth flat coordinates are smooth. -/
theorem IsFlatChart.contMDiffOn_of_eq [IsManifold 𝓘(ℝ, E) ∞ X] (h : IsFlatChart J' i φ U)
    (hE : Module.finrank ℝ E = 6) {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {D : Set P}
    {t : P → ℝ} {F : P → X} {H : P → Fin 3 → ℂ} (ht : ContDiffOn ℝ ∞ t D) (hH : ContDiffOn ℝ ∞ H D)
    (hF : ∀ q ∈ D, (t q, F q) ∈ U ∧ φ (t q) (F q) = H q) :
    ContMDiffOn 𝓘(ℝ, P) 𝓘(ℝ, E) ∞ F D := fun q₀ hq₀ => by
  have : Nonempty X := ⟨F q₀⟩
  obtain ⟨Z, ψ, -, hψ, -, h1⟩ := h.exists_inverse hE
  have h2 (q : P) (hq : q ∈ D) : (t q, H q) ∈ Z ∧ ψ (t q) (H q) = F q :=
    (hF q hq).2 ▸ h1 _ (hF q hq).1
  exact (hψ.comp (f := fun q => (t q, H q)) (ht.prodMk hH).contMDiffOn fun q hq =>
    (h2 q hq).1).congr (fun q hq => (h2 q hq).2.symm) q₀ hq₀

namespace HasSheets

/-- A surface over a sheet with holomorphic coordinates. -/
private theorem isCurveAt_of_eq (h : HasSheets J' i t₀ u φ U Ω κ)
    (hus : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u) (hu : ∀ p, HasComplexPlaneAt (J' t₀) u p) (k : Fin n)
    {a : ℂ} (ha : a ∈ Ω) {J'' : ℝ → EndoField E X} {φ' : ℝ → X → Fin 3 → ℂ} {U' : Set (ℝ × X)}
    (h' : IsFlatChart J'' i φ' U') {r : ℝ} {f : S → X} {V : Set S} (hV : V ∈ 𝓝 (κ k a))
    (hf : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, E) ∞ f V) {τ : ℂ → ℂ} (hτ : ∀ᶠ b in 𝓝 a, ContDiffAt ℝ ∞ τ b)
    (hd : 0 < (fderiv ℝ τ a).det) (him : ∀ᶠ b in 𝓝 a, ∃ c > 0, (τ b).im = c * b.im) {D : Set ℂ}
    (hτD : ∀ᶠ b in 𝓝[Ω] a, τ b ∈ D) (hD : ∀ᶠ s in 𝓝 (τ a), 0 < s.im → D ∈ 𝓝 s)
    {H : ℂ → Fin 3 → ℂ} (hH : ∀ s ∈ D, ∃ c : Fin 3 → ℂ, c ≠ 0 ∧ HasFDerivWithinAt H
      ((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ) D s)
    (he : ∀ᶠ b in 𝓝[Ω] a, (r, f (κ k b)) ∈ U' ∧ φ' r (f (κ k b)) = H (τ b))
    (hr : κ k a ∈ (𝓡∂ 2).boundary S → ∀ j, (H (τ a) j).im = 0) :
    HasComplexPlaneAt (J'' r) f (κ k a) ∧ (κ k a ∈ (𝓡∂ 2).boundary S → f (κ k a) ∈ range i ∧
      ∃ δ θ, IsPatch (J'' r) f ((𝓡∂ 2).boundary S) 0 δ θ ∧ θ 0 = κ k a ∧
        MapsTo θ (halfBall 0 δ) V ∧ ContMDiffOn 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ θ (halfBall 0 δ) ∧
        Function.Injective (mfderivWithin 𝓘(ℝ, ℂ) (𝓡∂ 2) θ (halfBall 0 δ) 0)) := by
  obtain ⟨h1, h2⟩ := he.self_of_nhdsWithin ha
  obtain ⟨c, hc, hc'⟩ := hH (τ a) (hτD.self_of_nhdsWithin ha)
  refine ⟨h.hasComplexPlaneAt_of_eq hus k ha (hu _) h' ((hf.contMDiffAt hV).mdifferentiableAt
    (by simp)) h1 (hτ.self_of_nhds.differentiableAt (by simp)) hd hτD hc hc' (he.mono fun b hb =>
      hb.2), fun hb => ⟨(h'.mem_range_iff (r, _) h1).2 (h2 ▸ hr hb),
        h.exists_isPatch_of_eq hus k ha hb h' hV hf hτ hd.ne' him he (hD.mono fun s hs h0 => ?_)⟩⟩
  obtain ⟨c, hc, hc'⟩ := hH s (mem_of_mem_nhds (hs h0))
  exact ⟨c, hc, hasFDerivAt_of_restrictScalars ℝ (hc'.hasFDerivAt (hs h0)) rfl⟩

/-- The boundary points of the sheets are the points over the real line, at a hyperbolic node. -/
theorem mem_boundary_iff_im_eq_zero (h : HasSheets J' i t₀ u φ U Ω κ) {k : Fin n} {a : ℂ}
    (ha : a ∈ Ω) : κ k a ∈ (𝓡∂ 2).boundary S ↔ Ω = halfDisc 2 ∧ a.im = 0 := by
  rw [h.mem_boundary_iff k a ha]
  constructor
  · intro hb
    rcases h.domain with rfl | rfl
    · rw [Series.interior_halfDisc] at hb
      exact ⟨rfl, le_antisymm (not_lt.1 fun h1 => hb ⟨h1, mem_ball_zero_iff.2 ha.2⟩) ha.1⟩
    · rw [isOpen_ball.interior_eq] at hb
      exact absurd ha hb
  · rintro ⟨rfl, ha'⟩ hb
    rw [Series.interior_halfDisc] at hb
    exact hb.1.ne' ha'

theorem mem_nhds (h : HasSheets J' i t₀ u φ U Ω κ) {s : ℂ} (hs : ‖s‖ < 2) (h0 : 0 < s.im) :
    Ω ∈ 𝓝 s := by
  rcases h.domain with rfl | rfl
  · refine mem_interior_iff_mem_nhds.1 ?_
    rw [Series.interior_halfDisc]
    exact ⟨h0, mem_ball_zero_iff.2 hs⟩
  · exact isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hs)

/-- The coordinate `warp` respects the disc. -/
theorem warp_bounds (h : HasSheets J' i t₀ u φ U Ω κ) {m r ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ : ρ ≤ 1 / 40) (hr : |r| < ρ ^ 2) (hσ : ∀ a ∈ closedBall (0 : ℂ) 2 \ ball 0 (2 / 5),
      ‖warp m r a - a‖ ≤ 1 / 40 ∧ ‖fderiv ℝ (warp m r) a - .id ℝ ℂ‖ ≤ 1 / 4) {a : ℂ}
    (ha : 2 / 5 ≤ ‖a‖) (ha' : ‖a‖ ≤ 9 / 5) : |r| < ‖a‖ ^ 2 ∧ ‖a‖ - 1 / 40 ≤ ‖warp m r a‖ ∧
      ‖warp m r a‖ ≤ ‖a‖ + 1 / 40 ∧ (warp m r a ∈ Ω ↔ a ∈ Ω) := by
  have h1 : |r| < ‖a‖ ^ 2 := hr.trans (by nlinarith)
  have h2 := (hσ a ⟨mem_closedBall_zero_iff.2 (by linarith), fun h0 => by
    linarith [mem_ball_zero_iff.1 h0]⟩).1
  have h3 := norm_sub_norm_le (warp m r a) a
  have h4 := norm_sub_norm_le a (warp m r a)
  rw [norm_sub_rev] at h4
  refine ⟨h1, by linarith, by linarith, ?_⟩
  rcases h.domain with rfl | rfl
  · obtain ⟨c, hc, h5⟩ := exists_im_warp (m := m) h1
    simp only [halfDisc, mem_ofPred_eq, h5, mul_nonneg_iff_of_pos_left hc,
      show ‖a‖ < 2 by linarith, show ‖warp m r a‖ < 2 by linarith, and_true]
  · simp [show ‖a‖ < 2 by linarith, show ‖warp m r a‖ < 2 by linarith]

variable [T2Space S] {ε : Fin n → ℂ} {r ρ : ℝ}

/-- The surface without small discs. -/
theorem isOpen_offNode (h : HasSheets J' i t₀ u φ U Ω κ) (hρ : 0 < ρ) (hr : |r| < 2 * ρ) :
    IsOpen {p | ∀ k, ∀ a ∈ Ω, p = κ k a → |r| < ρ * ‖a‖} := by
  convert h.isOpen_off (R := |r| / ρ) ((div_lt_iff₀ hρ).2 hr) using 1
  ext p
  simp only [mem_ofPred_eq, le_div_iff₀ hρ, ne_eq]
  exact forall₃_congr fun k a _ => by rw [mul_comm, ← not_le, imp_not_comm]

/-- **Smoothings of a node are holomorphic curves.** -/
theorem isCurveOn (h : HasSheets J' i t₀ u φ U Ω κ) (hus : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u)
    (hu : ∀ p, HasComplexPlaneAt (J' t₀) u p)
    (hε : ∀ k, ε k ≠ 0 ∧ (Ω = halfDisc 2 → (ε k).im = 0)) {e : ℝ × Series × Series} {w : S → X}
    (hT : IsTailed J' i φ U Ω κ ε e w)
    (hb : ∀ p ∈ (𝓡∂ 2).boundary S, (∀ k, ∀ a ∈ Ω, ‖a‖ ≤ 7 / 4 → p ≠ κ k a) → ∃ δ ψ,
      IsPatch (J' e.1) w ((𝓡∂ 2).boundary S) 0 δ ψ ∧ ψ 0 = p ∧
        ContMDiffOn 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ ψ (halfBall 0 δ) ∧
          Function.Injective (mfderivWithin 𝓘(ℝ, ℂ) (𝓡∂ 2) ψ (halfBall 0 δ) 0))
    {m : ℝ} (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 40) (hr : |r| < ρ ^ 2)
    (hσ : ∀ a ∈ closedBall (0 : ℂ) 2 \ ball 0 (2 / 5),
      ‖warp m r a - a‖ ≤ 1 / 40 ∧ ‖fderiv ℝ (warp m r) a - .id ℝ ℂ‖ ≤ 1 / 4)
    {J'' : ℝ → EndoField E X} {φ' : ℝ → X → Fin 3 → ℂ} {U' : Set (ℝ × X)}
    (h' : IsFlatChart J'' i φ' U') (hJ : J'' r = J' e.1) {f : S → X}
    (hf : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, E) ∞ f {p | ∀ k, ∀ a ∈ Ω, p = κ k a → |r| < ρ * ‖a‖})
    (h1 : ∀ k, ∀ a ∈ Ω, ‖a‖ ≤ 4 / 5 → |r| ≤ ρ * ‖a‖ → (r, f (κ k a)) ∈ U' ∧
      φ' r (f (κ k a)) = ![a - r / a, ε k * (a + r / a), 0])
    (h2 : ∀ k, ∀ a ∈ Ω, 2 / 5 ≤ ‖a‖ → ‖a‖ ≤ 9 / 5 → 1 / 2 ≤ ‖warp m r a‖ →
      (e.1, f (κ k a)) ∈ U ∧ φ e.1 (f (κ k a)) =
        φ e.1 (w (κ k (warp m r a))) + cutTail (ε k) e.2 (warp m r a))
    (h3 : ∀ p, (∀ k, ∀ a ∈ Ω, ‖a‖ ≤ 7 / 4 → p ≠ κ k a) → f p = w p) :
    IsCurveOn (J' e.1) (range i) f {p | ∀ k, ∀ a ∈ Ω, p = κ k a → |r| < ρ * ‖a‖} := by
  have hV := h.isOpen_offNode hρ0 (hr.trans (by nlinarith))
  set V := {p | ∀ k, ∀ a ∈ Ω, p = κ k a → |r| < ρ * ‖a‖}
  suffices key : ∀ x ∈ V, HasComplexPlaneAt (J' e.1) f x ∧ (x ∈ (𝓡∂ 2).boundary S →
      f x ∈ range i ∧ ∃ δ θ, IsPatch (J' e.1) f ((𝓡∂ 2).boundary S) 0 δ θ ∧ θ 0 = x ∧
        MapsTo θ (halfBall 0 δ) V ∧ ContMDiffOn 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ θ (halfBall 0 δ) ∧
        Function.Injective (mfderivWithin 𝓘(ℝ, ℂ) (𝓡∂ 2) θ (halfBall 0 δ) 0)) from
    ⟨hf, fun x hx => (key x hx).1, fun x hx hb => ((key x hx).2 hb).1,
      fun x hx hb => ((key x hx).2 hb).2⟩
  intro x hx
  by_cases hx' : ∀ k, ∀ a ∈ Ω, ‖a‖ ≤ 7 / 4 → x ≠ κ k a
  · have hV' := (h.isOpen_off (R := 7 / 4) (by norm_num)).mem_nhds hx'
    have h4 : curveDeriv (E := E) f x = curveDeriv w x := EventuallyEq.mfderiv_eq
      (eventually_of_mem hV' h3)
    rw [HasComplexPlaneAt, h4, h3 x hx']
    refine ⟨hT.hasComplexPlaneAt x hx', fun hbx => ⟨hT.mapsTo hbx, ?_⟩⟩
    obtain ⟨δ, ψ, hψ, rfl, hψs, hψi⟩ := hb x hbx hx'
    obtain ⟨δ', h5, h6, h7, h8⟩ := hψ.exists_restrict (inter_mem (hV.mem_nhds hx) hV')
      fun p hp => h3 p hp.2
    exact ⟨δ', ψ, h8, rfl, fun ζ hζ => (h7 hζ).1, hψs.mono h5, by rwa [mfderivWithin_congr_set h6]⟩
  push Not at hx'
  obtain ⟨k, a, ha, ha1, rfl⟩ := hx'
  have hra : |r| < ρ * ‖a‖ := hx k a ha rfl
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [norm_zero, mul_zero] at hra
    exact (abs_nonneg r).not_gt hra
  have hV' := hV.mem_nhds hx
  rcases lt_or_ge ‖a‖ (4 / 5) with ha2 | ha2
  · -- inside
    rw [← hJ]
    refine h.isCurveAt_of_eq hus hu k ha h' hV' hf (τ := id) (.of_forall fun b => contDiffAt_id)
      (by simp [ContinuousLinearMap.det]) (.of_forall fun b => ⟨1, one_pos, (one_mul _).symm⟩)
      (D := {0}ᶜ) (H := fun b => ![b - r / b, ε k * (b + r / b), 0])
      (mem_nhdsWithin_of_mem_nhds (isOpen_compl_singleton.mem_nhds ha0))
      (.of_forall fun s hs => isOpen_compl_singleton.mem_nhds fun h0 => hs.ne' (h0 ▸ rfl))
      (fun s hs => ?_) ?_ fun hb => ?_
    · have h4 : HasDerivAt (fun b : ℂ => r / b) (r * -(s ^ 2)⁻¹) s := by
        simpa only [div_eq_mul_inv] using (hasDerivAt_inv hs).const_mul (r : ℂ)
      set d := r * -(s ^ 2)⁻¹
      refine ⟨![1 - d, ε k * (1 + d), 0], fun h0 => ?_,
        ((hasDerivAt_pi.2 fun j => ?_).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt⟩
      · have h5 : 1 - d = 0 := congrFun h0 0
        have h6 : ε k * (1 + d) = 0 := congrFun h0 1
        rw [mul_eq_zero, or_iff_right (hε k).1, ← sub_eq_zero.1 h5] at h6
        norm_num at h6
      · fin_cases j
        · exact (hasDerivAt_id s).sub h4
        · exact ((hasDerivAt_id s).add h4).const_mul _
        · exact hasDerivAt_const _ _
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        ((continuous_norm.tendsto a).eventually_lt_const ha2), mem_nhdsWithin_of_mem_nhds
          (((continuous_norm.tendsto a).const_mul ρ).eventually_const_lt hra)] with b hb hb1 hb2
        using h1 k b hb hb1.le hb2.le
    · obtain ⟨hΩ, ha'⟩ := (h.mem_boundary_iff_im_eq_zero ha).1 hb
      obtain ⟨x, rfl⟩ : ∃ x : ℝ, a = x := ⟨a.re, Complex.ext rfl ha'⟩
      obtain ⟨y, hy⟩ : ∃ y : ℝ, ε k = y := ⟨(ε k).re, Complex.ext rfl ((hε k).2 hΩ)⟩
      intro j
      fin_cases j <;> simp [hy, ← Complex.ofReal_div, ← Complex.ofReal_add]
  · -- outside
    have h4 (b : ℂ) (hb1 : 3 / 4 < ‖b‖) (hb2 : ‖b‖ < 9 / 5) : |r| < ‖b‖ ^ 2 ∧
        (1 / 2 < ‖warp m r b‖ ∧ ‖warp m r b‖ < 15 / 8) ∧ (b ∈ Ω → warp m r b ∈ Ω) := by
      have h5 := h.warp_bounds hρ0 hρ hr hσ (a := b) (by linarith) hb2.le
      exact ⟨h5.1, ⟨by linarith, by linarith⟩, h5.2.2.2.2⟩
    have h5 : ∀ᶠ b in 𝓝 a, 3 / 4 < ‖b‖ ∧ ‖b‖ < 9 / 5 :=
      ((continuous_norm.tendsto a).eventually_const_lt (by linarith)).and
        ((continuous_norm.tendsto a).eventually_lt_const (by linarith))
    refine h.isCurveAt_of_eq hus hu k ha h.isFlatChart hV' hf (τ := warp m r) ?_ ?_
      (h5.mono fun b hb => exists_im_warp (h4 b hb.1 hb.2).1)
      (D := Ω ∩ {s | 1 / 2 < ‖s‖ ∧ ‖s‖ < 15 / 8})
      (H := fun s => φ e.1 (w (κ k s)) + cutTail (ε k) e.2 s) ?_ ?_
      (fun s hs => h.exists_hasFDerivWithinAt hT k hs) ?_ fun hb => ?_
    · filter_upwards [isOpen_compl_singleton.mem_nhds ha0] with b hb
      exact (contDiffAt_warp hb).comp b (f := fun b : ℂ => ((m, r), b))
        (contDiff_const.prodMk contDiff_id).contDiffAt
    · exact det_pos_of_norm_sub_id_le (hσ a ⟨mem_closedBall_zero_iff.2 (by linarith), fun h0 => by
        linarith [mem_ball_zero_iff.1 h0]⟩).2
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds h5] with b hb hb'
      exact ⟨(h4 b hb'.1 hb'.2).2.2 hb, (h4 b hb'.1 hb'.2).2.1⟩
    · have h6 := (h4 a (by linarith) (by linarith)).2.1
      filter_upwards [(((continuous_norm.tendsto (warp m r a)).eventually_const_lt h6.1).and
        ((continuous_norm.tendsto (warp m r a)).eventually_lt_const h6.2)).eventually_nhds]
        with s hs h0
      exact inter_mem (h.mem_nhds (hs.self_of_nhds.2.trans (by norm_num)) h0) hs
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds h5] with b hb hb'
      exact h2 k b hb (by linarith) hb'.2.le (h4 b hb'.1 hb'.2).2.1.1.le
    · obtain ⟨h6, h7, h8⟩ := h4 a (by linarith) (by linarith)
      obtain ⟨hΩ, ha'⟩ := (h.mem_boundary_iff_im_eq_zero ha).1 hb
      obtain ⟨c, -, hc⟩ := exists_im_warp (m := m) h6
      rw [ha', mul_zero] at hc
      intro j
      rw [Pi.add_apply, Complex.add_im, im_cutTail ((hε k).2 hΩ) _ hc, add_zero]
      exact (h.isFlatChart.mem_range_iff (e.1, _) (hT.mem k _ (h8 ha) h7.2)).1
        (hT.mapsTo ((h.mem_boundary_iff_im_eq_zero (h8 ha)).2 ⟨hΩ, hc⟩)) j

/-- **Smoothings of a node are a smooth family.** -/
theorem contMDiffOn_smoothing [IsManifold 𝓘(ℝ, E) ∞ X] (h : HasSheets J' i t₀ u φ U Ω κ)
    (hus : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u) (hE : Module.finrank ℝ E = 6)
    {O : Set (ℝ × Series × Series)} {w : ℝ × Series × Series → S → X}
    (hw : ContMDiffOn (𝓘(ℝ, ℝ × Series × Series).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞
      (fun q : (ℝ × Series × Series) × S => w q.1 q.2) (O ×ˢ univ))
    (hT : ∀ e ∈ O, IsTailed J' i φ U Ω κ ε e (w e)) {e : ℝ → ℝ × Series × Series} {m : ℝ → ℝ}
    (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 40) (he : ContDiffOn ℝ ∞ (fun r => (e r, m r)) (ball 0 (ρ ^ 2)))
    (heO : ∀ r ∈ ball 0 (ρ ^ 2), e r ∈ O)
    (hσ : ∀ r ∈ ball 0 (ρ ^ 2), ∀ a ∈ closedBall (0 : ℂ) 2 \ ball 0 (2 / 5),
      ‖warp (m r) r a - a‖ ≤ 1 / 40 ∧ ‖fderiv ℝ (warp (m r) r) a - .id ℝ ℂ‖ ≤ 1 / 4)
    {J'' : ℝ → EndoField E X} {φ' : ℝ → X → Fin 3 → ℂ} {U' : Set (ℝ × X)}
    (h' : IsFlatChart J'' i φ' U') {path : ℝ → S → X}
    (h1 : ∀ r ∈ ball 0 (ρ ^ 2), ∀ k, ∀ a ∈ Ω, ‖a‖ ≤ 4 / 5 → |r| ≤ ρ * ‖a‖ →
      (r, path r (κ k a)) ∈ U' ∧ φ' r (path r (κ k a)) = ![a - r / a, ε k * (a + r / a), 0])
    (h2 : ∀ r ∈ ball 0 (ρ ^ 2), ∀ k, ∀ a ∈ Ω, 2 / 5 ≤ ‖a‖ → ‖a‖ ≤ 9 / 5 →
      1 / 2 ≤ ‖warp (m r) r a‖ → ((e r).1, path r (κ k a)) ∈ U ∧ φ (e r).1 (path r (κ k a)) =
        φ (e r).1 (w (e r) (κ k (warp (m r) r a))) + cutTail (ε k) (e r).2 (warp (m r) r a))
    (h3 : ∀ r ∈ ball 0 (ρ ^ 2), ∀ p, (∀ k, ∀ a ∈ Ω, ‖a‖ ≤ 7 / 4 → p ≠ κ k a) →
      path r p = w (e r) p) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞ (fun q : ℝ × S => path q.1 q.2)
      {q | q.1 ∈ ball 0 (ρ ^ 2) ∧ ∀ k, ∀ a ∈ Ω, q.2 = κ k a → a ≠ 0 ∧ |q.1| < ρ * ‖a‖} := by
  rintro ⟨r, x⟩ ⟨hr, hx⟩
  refine ContMDiffAt.contMDiffWithinAt ?_
  by_cases hx' : ∀ k, ∀ a ∈ Ω, ‖a‖ ≤ 7 / 4 → x ≠ κ k a
  · have hV : IsOpen (ball (0 : ℝ) (ρ ^ 2) ×ˢ {p | ∀ k, ∀ a ∈ Ω, ‖a‖ ≤ 7 / 4 → p ≠ κ k a}) :=
      isOpen_ball.prod (h.isOpen_off (by norm_num))
    have h4 := hw.comp (f := fun q : ℝ × S => (e q.1, q.2))
      ((he.fst.contMDiffOn.comp contMDiffOn_fst fun q (hq : q.1 ∈ ball 0 (ρ ^ 2)) => hq).prodMk
        contMDiffOn_snd) fun q hq => ⟨heO _ hq, mem_univ _⟩
    exact ((h4.mono fun q hq => hq.1).congr fun q hq => h3 q.1 hq.1 q.2 hq.2).contMDiffAt
      (hV.mem_nhds ⟨hr, hx'⟩)
  push Not at hx'
  obtain ⟨k, a, ha, ha1, rfl⟩ := hx'
  obtain ⟨ha0, hra⟩ := hx k a ha rfl
  rcases lt_or_ge ‖a‖ (4 / 5) with ha2 | ha2
  · -- inside
    have hN : IsOpen {q : ℝ × ℂ | q.1 ∈ ball 0 (ρ ^ 2) ∧ |q.1| < ρ * ‖q.2‖ ∧ ‖q.2‖ < 4 / 5} := by
      refine (isOpen_ball.preimage continuous_fst).and ((isOpen_lt ?_ ?_).and (isOpen_lt ?_ ?_)) <;>
        fun_prop
    refine h.contMDiffAt_of_eq hus k ha (F := fun q => path q.1 (κ k q.2))
      (hN.mem_nhds ⟨hr, hra, ha2⟩) (h'.contMDiffOn_of_eq hE contDiff_fst.contDiffOn
        (H := fun q => ![q.2 - q.1 / q.2, ε k * (q.2 + q.1 / q.2), 0]) ?_
          fun q hq => h1 q.1 hq.1.1 k q.2 hq.2.2 hq.1.2.2.le hq.1.2.1.le) fun _ _ _ => rfl
    have h4 : ContDiffOn ℝ ∞ (fun q : ℝ × ℂ => (q.1 : ℂ) / q.2)
        ({q | q.1 ∈ ball 0 (ρ ^ 2) ∧ |q.1| < ρ * ‖q.2‖ ∧ ‖q.2‖ < 4 / 5} ∩ univ ×ˢ Ω) := by
      refine ((Complex.ofRealCLM.contDiff.comp contDiff_fst).contDiffOn.mul
        (contDiff_snd.contDiffOn.inv fun q hq h0 => ?_)).congr fun q _ => div_eq_mul_inv _ _
      have h5 := hq.1.2.1
      rw [h0, norm_zero, mul_zero] at h5
      exact (abs_nonneg _).not_gt h5
    refine contDiffOn_pi.2 fun j => ?_
    fin_cases j
    · exact contDiff_snd.contDiffOn.sub h4
    · exact contDiffOn_const.mul (contDiff_snd.contDiffOn.add h4)
    · exact contDiffOn_const
  · -- outside
    have hN : IsOpen {q : ℝ × ℂ | q.1 ∈ ball 0 (ρ ^ 2) ∧ 3 / 4 < ‖q.2‖ ∧ ‖q.2‖ < 9 / 5} := by
      refine (isOpen_ball.preimage continuous_fst).and ((isOpen_lt ?_ ?_).and (isOpen_lt ?_ ?_)) <;>
        fun_prop
    have h4 (q : ℝ × ℂ)
        (hq : q ∈ {q : ℝ × ℂ | q.1 ∈ ball 0 (ρ ^ 2) ∧ 3 / 4 < ‖q.2‖ ∧ ‖q.2‖ < 9 / 5}) :=
      h.warp_bounds hρ0 hρ (mem_ball_zero_iff.1 hq.1) (hσ q.1 hq.1) (a := q.2)
        (by linarith [hq.2.1]) hq.2.2.le
    refine h.contMDiffAt_of_eq hus k ha (F := fun q => path q.1 (κ k q.2))
      (hN.mem_nhds ⟨hr, by linarith, by linarith⟩) (h.isFlatChart.contMDiffOn_of_eq hE
        (he.fst.fst.comp contDiff_fst.contDiffOn fun q hq => hq.1.1) (((h.contDiffOn_add_cutTail
          hw hT k).comp (f := fun q : ℝ × ℂ => (e q.1, warp (m q.1) q.1 q.2)) ?_ fun q hq => ?_))
            fun q hq => h2 q.1 hq.1.1 k q.2 hq.2.2 (by linarith [hq.1.2.1]) hq.1.2.2.le
              (by linarith [h4 q hq.1, hq.1.2.1])) fun _ _ _ => rfl
    · refine (he.fst.comp contDiff_fst.contDiffOn fun q hq => hq.1.1).prodMk fun q hq => ?_
      have h0 : q.2 ≠ 0 := norm_pos_iff.1 (by linarith [hq.1.2.1])
      exact (contDiffAt_warp h0).comp_contDiffWithinAt q
        (f := fun q : ℝ × ℂ => ((m q.1, q.1), q.2))
          ((((he.snd.comp contDiff_fst.contDiffOn fun q hq => hq.1.1) q hq).prodMk
            contDiffWithinAt_fst).prodMk contDiffWithinAt_snd)
    · have h5 := h4 q hq.1
      exact ⟨heO q.1 hq.1.1, h5.2.2.2.2 hq.2.2, by linarith [hq.1.2.1], by linarith [hq.1.2.2]⟩

end HasSheets

end BareCurves
