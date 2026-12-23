/-
Limits of surface curves in a coordinate of the source.
-/
import Canon.Lemmas.BorderedFloer.CurveBootstrap.OrientedChart
import Canon.Lemmas.BorderedFloer.CurveBootstrap.LimitTransfer
import Canon.Lemmas.BorderedFloer.CurveBootstrap.ChartLimit
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Limits of curves are curves, with all derivatives

In a coordinate `z` of the source, in a half plane at the boundary, let maps `U n` to a surface be
smooth up to the edge and follow paths of positive structures `P n` at `Re (W n z)`, the strip
coordinates `W n` being holomorphic across the edge.  If the paths, the coordinates and the maps
converge, the maps near a point uniformly, then near this point the limit is smooth up to the
edge, follows the limit path and is the limit with all derivatives in any chart in which the
edge goes to the real line.

## Main results

* `BorderedFloer.CurveBootstrap.exists_tendsto_derivs_halfPlane`.
-/

open Set Metric Filter FloerAnalysis HeegaardFloer
open scoped Manifold ContDiff Topology

noncomputable section

namespace BorderedFloer.CurveBootstrap

/-- The coordinate `(s, t) ↦ b (s + t i)` of the plane. -/
theorem exists_scaling {b : ℂ} (hb : b ≠ 0) :
    ∃ Γ : (ℝ × ℝ) ≃L[ℝ] ℂ, ∀ q, Γ q = b * (q.1 + q.2 * Complex.I) :=
  ⟨Complex.equivRealProdCLM.symm.trans
    ((ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 b hb)).restrictScalars ℝ), fun q => by
      simp [Complex.equivRealProdCLM_symm_apply, mul_comm b]⟩

/-- The real parts of bounded holomorphic functions, read in an affine coordinate on a rectangle,
have bounds for all derivatives. -/
theorem hasUniformDerivBounds_re_comp {ι : Type*} {W : ι → ℂ → ℂ} {c : ℂ} {r ρ M : ℝ}
    (hr : 0 < r) (hρ : 0 < ρ) (hW : ∀ i, DifferentiableOn ℂ (W i) (ball c (r + 2 * ρ)))
    (hM : ∀ i, ∀ z ∈ closedBall c (r + ρ), ‖W i z‖ ≤ M) (Γ : (ℝ × ℝ) ≃L[ℝ] ℂ) (a : ℂ)
    {B : Set (ℝ × ℝ)} (hB : UniqueDiffOn ℝ B)
    (hmaps : MapsTo (fun q => a + Γ q) B (closedBall c r)) :
    HasUniformDerivBounds ⊤ (fun i q => (W i (a + Γ q)).re) B :=
  ((hasUniformDerivBounds_holomorphic hr hρ hW hM).comp_affine
    (uniqueDiffOn_convex (convex_closedBall _ _)
      ⟨c, ball_subset_interior_closedBall (mem_ball_self hr)⟩)
    hB (fun _ => (Γ : ℝ × ℝ →L[ℝ] ℂ)) (fun _ => a) (fun _ => le_rfl)
    fun _ => hmaps).clm_comp Complex.reCLM hB

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [IsManifold 𝓘(ℝ, ℂ) ∞ S]

omit [RiemannSurface S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] in
/-- The derivative of a map in the coordinate `(s, t) ↦ a + ε i (s + t i)`. -/
theorem mfderiv_comp_coordinate {U : ℂ → S} {Γ : (ℝ × ℝ) ≃L[ℝ] ℂ} {a : ℂ} {ε : ℝ}
    (hΓ : ∀ q, Γ q = (ε : ℂ) * Complex.I * (q.1 + q.2 * Complex.I)) {q : ℝ × ℝ}
    (hU : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) U (a + Γ q)) :
    let D : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) U (a + Γ q)
    let D' : ℝ × ℝ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (fun p => U (a + Γ p)) q
    D' (1, 0) = ε • D Complex.I ∧ D' (0, 1) = -(ε • D 1) := by
  intro D D'
  have hd : HasFDerivAt (fun p => a + Γ p) (Γ : ℝ × ℝ →L[ℝ] ℂ) q :=
    Γ.hasFDerivAt.const_add _
  have hD : D' = D.comp (Γ : ℝ × ℝ →L[ℝ] ℂ) := by
    show mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (U ∘ fun p => a + Γ p) q = _
    rw [mfderiv_comp q hU hd.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, hd.fderiv]
    rfl
  have h1 : Γ (1, 0) = ε • Complex.I := by simp [hΓ, Complex.real_smul]
  have h2 : Γ (0, 1) = -(ε • (1 : ℂ)) := by
    apply Complex.ext <;> simp [hΓ]
  rw [hD]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, h1, h2, map_neg,
    map_smul, and_self]

/-- The equation in the coordinate `(s, t)` and in the coordinate of the source are equivalent. -/
theorem equation_iff_coordinate {J : ℂ →L[ℝ] ℂ} (hJ : ∀ v, J (J v) = -v) {D : ℂ →L[ℝ] ℂ} {ε : ℝ}
    (hε : ε ≠ 0) : -(ε • D 1) = J (ε • D Complex.I) ↔ D Complex.I = J (D 1) := by
  rw [map_smul, ← smul_neg, (smul_right_injective ℂ hε).eq_iff]
  constructor <;> intro h
  · have h' := congrArg J h
    rw [map_neg, hJ] at h'
    exact (neg_injective h').symm
  · rw [h, hJ]

variable {P : ℕ → EndomorphismPath 𝓘(ℝ, ℂ) S} {P₀ : EndomorphismPath 𝓘(ℝ, ℂ) S} {O : Set ℂ}
  {W : ℕ → ℂ → ℂ} {W₀ : ℂ → ℂ} {U : ℕ → ℂ → S} {U₀ : ℂ → S} {z₀ : ℂ}
  {φ : OpenPartialHomeomorph S ℂ}

/-- **Limits of curves.**  See the description of the file. -/
theorem exists_tendsto_derivs_halfPlane (hP : Tendsto P atTop (𝓝 P₀))
    (hac : ∀ n, IsAlmostComplexPath 𝓘(ℝ, ℂ) (P n)) (hac₀ : IsAlmostComplexPath 𝓘(ℝ, ℂ) P₀)
    (hpos : ∀ n, ∀ t ∈ Icc (0 : ℝ) 1, ∀ (a : S) (v : ℂ), 0 ≤ area v (P n t a v))
    (hO : IsOpen O) (hW : ∀ n, DifferentiableOn ℂ (W n) O)
    (hWlim : TendstoLocallyUniformlyOn W W₀ atTop O)
    (hW01 : ∀ n, ∀ z ∈ O, 0 ≤ z.im → (W n z).re ∈ Icc (0 : ℝ) 1)
    (hU : ∀ n, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (U n) (O ∩ {z | 0 ≤ z.im}))
    (heq : ∀ n, ∀ z ∈ O, 0 < z.im → mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (U n) z Complex.I =
      P n (W n z).re (U n z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (U n) z (1 : ℂ)))
    (hlim : ∀ z ∈ O, 0 ≤ z.im → Tendsto (U · z) atTop (𝓝 (U₀ z)))
    (hz₀ : z₀ ∈ O) (hz₀' : 0 ≤ z₀.im)
    (hloc : Tendsto (fun x : ℕ × ℂ => U x.1 x.2) (atTop ×ˢ 𝓝[{z | 0 ≤ z.im}] z₀) (𝓝 (U₀ z₀)))
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ S) (hφ0 : U₀ z₀ ∈ φ.source)
    (hedge : z₀.im = 0 →
      ∀ᶠ n in atTop, ∀ z ∈ O, z.im = 0 → U n z ∈ φ.source → (φ (U n z)).im = 0) :
    ∃ ρ > 0, ball z₀ ρ ⊆ O ∧ MapsTo U₀ (ball z₀ ρ ∩ {z | 0 ≤ z.im}) φ.source ∧
      ContDiffOn ℝ ∞ (φ ∘ U₀) (ball z₀ ρ ∩ {z | 0 ≤ z.im}) ∧
      (∀ z ∈ ball z₀ ρ, 0 < z.im → mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) U₀ z Complex.I =
        P₀ (W₀ z).re (U₀ z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) U₀ z (1 : ℂ))) ∧
      (∀ᶠ n in atTop, MapsTo (U n) (ball z₀ ρ ∩ {z | 0 ≤ z.im}) φ.source) ∧
      ∀ k : ℕ, TendstoLocallyUniformlyOn
        (fun n => iteratedFDerivWithin ℝ k (φ ∘ U n) {z | 0 ≤ z.im})
        (iteratedFDerivWithin ℝ k (φ ∘ U₀) {z | 0 ≤ z.im}) atTop
        (ball z₀ ρ ∩ {z | 0 ≤ z.im}) := by
  set H : Set ℂ := {z | 0 ≤ z.im} with hH
  set p := U₀ z₀ with hp
  obtain ⟨L, φ', R, hR, hφ', hsrc, hφv, hLim, hsub, hdet⟩ := exists_orientedChart hφ hφ0
  -- near the point the maps stay in the chart
  set V : Set S := φ'.symm '' closedBall 0 (R / 2) with hV
  have hsub2 : closedBall (0 : ℂ) (R / 2) ⊆ φ'.target :=
    (closedBall_subset_closedBall (by linarith)).trans hsub
  have hVmem : ∀ a ∈ V, a ∈ φ'.source ∧ ‖φ' a‖ ≤ R / 2 := by
    rintro a ⟨y, hy, rfl⟩
    exact ⟨φ'.map_target (hsub2 hy),
      by rw [φ'.right_inv (hsub2 hy)]; exact mem_closedBall_zero_iff.1 hy⟩
  have hVn : V ∈ 𝓝 p := by
    have h0 : φ' p = 0 := by simp [hφv, hp]
    refine mem_of_superset ((φ'.isOpen_inter_preimage (isOpen_ball (x := (0 : ℂ))
      (ε := R / 2))).mem_nhds ⟨hsrc ▸ hφ0, by simp [h0, half_pos hR]⟩)
      fun a ha => ⟨φ' a, ball_subset_closedBall ha.2, φ'.left_inv ha.1⟩
  obtain ⟨Ea, hEa, Eb, hEb, hEV⟩ := eventually_prod_iff.1 (hloc.eventually_mem hVn)
  obtain ⟨δ, hδ, hδE⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hEb)
  obtain ⟨δ', hδ', hδO⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hO.mem_nhds hz₀)
  have hW₀d : DifferentiableOn ℂ W₀ O :=
    hWlim.differentiableOn (Eventually.of_forall hW) hO
  obtain ⟨M, hM⟩ := (isCompact_closedBall z₀ δ').exists_bound_of_continuousOn
    (hW₀d.continuousOn.mono hδO)
  have hunif : ∀ᶠ n in atTop, ∀ z ∈ closedBall z₀ δ', dist (W₀ z) (W n z) < 1 :=
    Metric.tendstoUniformlyOn_iff.1 ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
      (isCompact_closedBall z₀ δ')).1 (hWlim.mono hδO)) 1 one_pos
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hEa.and (hunif.and
    (if h : z₀.im = 0 then (hedge h).mono fun n hn (_ : z₀.im = 0) => hn
      else Eventually.of_forall fun n h' => absurd h' h)))
  -- the scale and the position of the rectangle
  obtain ⟨ε, hε, hεδ, hεδ', hεim⟩ : ∃ ε > 0, 12 * ε ≤ δ ∧ 12 * ε ≤ δ' ∧
      (z₀.im ≠ 0 → ε < 2 * z₀.im) := by
    rcases eq_or_lt_of_le hz₀' with h | h
    · exact ⟨min δ δ' / 12, by positivity, by linarith [min_le_left δ δ'],
        by linarith [min_le_right δ δ'], fun h' => absurd h.symm h'⟩
    · exact ⟨min (min δ δ' / 12) z₀.im, by positivity,
        by linarith [min_le_left δ δ', min_le_left (min δ δ' / 12) z₀.im],
        by linarith [min_le_right δ δ', min_le_left (min δ δ' / 12) z₀.im],
        fun _ => by linarith [min_le_right (min δ δ' / 12) z₀.im]⟩
  obtain ⟨h, hh, s₁, hs₁⟩ : ∃ h : ℝ, 0 ≤ h ∧ ∃ s₁ : ℝ, (z₀.im = 0 ∧ h = 0 ∧ s₁ = -1) ∨
      (z₀.im ≠ 0 ∧ h = z₀.im - ε / 2 ∧ 0 < h ∧ s₁ = 0) := by
    by_cases h0 : z₀.im = 0
    · exact ⟨0, le_rfl, -1, Or.inl ⟨h0, rfl, rfl⟩⟩
    · have := hεim h0
      exact ⟨z₀.im - ε / 2, by linarith, 0, Or.inr ⟨h0, rfl, by linarith, rfl⟩⟩
  have hh₀ : |h - z₀.im| ≤ ε / 2 := by
    rcases hs₁ with ⟨h0, rfl, -⟩ | ⟨-, rfl, -⟩
    · rw [h0, sub_zero, abs_zero]; linarith
    · rw [sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hε)]
  obtain ⟨Γ, hΓ⟩ := exists_scaling (b := (ε : ℂ) * Complex.I)
    (mul_ne_zero (by exact_mod_cast hε.ne') Complex.I_ne_zero)
  set a : ℂ := z₀.re + h * Complex.I with ha
  set ψ : ℝ × ℝ → ℂ := fun q => a + Γ q with hψ
  have hψre : ∀ q, (ψ q).re = z₀.re - ε * q.2 := fun q => by
    simp [hψ, ha, hΓ, sub_eq_add_neg]
  have hψim : ∀ q, (ψ q).im = h + ε * q.1 := fun q => by simp [hψ, ha, hΓ]
  set Rect : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (-6 : ℝ) 6 with hRect
  have hψrect : MapsTo ψ Rect (closedBall z₀ (8 * ε)) := fun q hq => by
    have h1 : |(ψ q - z₀).re| ≤ ε * 6 := by
      rw [Complex.sub_re, hψre, sub_sub_cancel_left, abs_neg, abs_mul, abs_of_pos hε]
      exact mul_le_mul_of_nonneg_left (abs_le.2 hq.2) hε.le
    have h2 : |(ψ q - z₀).im| ≤ ε / 2 + ε := by
      rw [Complex.sub_im, hψim, add_sub_right_comm]
      refine (abs_add_le _ _).trans (add_le_add hh₀ ?_)
      rw [abs_of_nonneg (mul_nonneg hε.le hq.1.1)]
      exact mul_le_of_le_one_right hε.le hq.1.2
    rw [mem_closedBall, dist_eq_norm]
    exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)
  have hψH : ∀ q ∈ Rect, ψ q ∈ H := fun q hq => by
    show 0 ≤ (ψ q).im
    rw [hψim]
    exact add_nonneg hh (mul_nonneg hε.le hq.1.1)
  have hRectO : ∀ q ∈ Rect, ψ q ∈ O := fun q hq =>
    hδO (closedBall_subset_closedBall (by linarith) (hψrect hq))
  have hψV : ∀ n, ∀ q ∈ Rect, U (n + N) (ψ q) ∈ V := fun n q hq =>
    hEV (hN (n + N) (by omega)).1 (hδE (lt_of_le_of_lt (mem_closedBall.1 (hψrect hq))
      (by linarith)) (hψH q hq))
  -- the strip coordinates
  set σ : ℕ → ℝ × ℝ → ℝ := fun n q => (W (n + N) (ψ q)).re with hσ
  have hRu : UniqueDiffOn ℝ Rect :=
    (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num))
  have hσb : HasUniformDerivBounds ⊤ σ Rect :=
    hasUniformDerivBounds_re_comp (W := fun n => W (n + N)) (c := z₀) (r := 8 * ε) (ρ := ε)
      (M := M + 1) (by positivity) hε
      (fun n => (hW _).mono ((ball_subset_closedBall.trans (closedBall_subset_closedBall
        (by linarith))).trans hδO))
      (fun n z hz => by
        have hz' := closedBall_subset_closedBall (show 8 * ε + ε ≤ δ' by linarith) hz
        have := (hN (n + N) (by omega)).2.1 z hz'
        rw [dist_comm, dist_eq_norm] at this
        linarith [norm_le_norm_add_norm_sub' (W (n + N) z) (W₀ z), hM z hz'])
      Γ a hRu hψrect
  have hσ01 : ∀ n, MapsTo (σ n) Rect (Icc 0 1) := fun n q hq =>
    hW01 _ _ (hRectO q hq) (hψH q hq)
  set σ₀ : ℝ × ℝ → ℝ := fun q => (W₀ (ψ q)).re with hσ₀
  have hσlim : ∀ q ∈ Rect, Tendsto (fun n => σ n q) atTop (𝓝 (σ₀ q)) := fun q hq =>
    (Complex.continuous_re.tendsto _).comp
      ((hWlim.tendsto_at (hRectO q hq)).comp (tendsto_add_atTop_nat N))
  have hσ₀01 : ∀ q ∈ Rect, σ₀ q ∈ Icc (0 : ℝ) 1 := fun q hq =>
    isClosed_Icc.mem_of_tendsto (hσlim q hq) (Eventually.of_forall fun n => hσ01 n hq)
  -- the problem in the chart
  set D : Set (ℝ × ℝ) := Ioo s₁ 1 ×ˢ Ioo (-1) 1 with hD
  set St : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hSt
  have hDR : ∀ q ∈ D ∩ St, q ∈ Rect := fun q hq =>
    ⟨hq.2.1, by linarith [hq.1.2.1], by linarith [hq.1.2.2]⟩
  have hin : ∀ q ∈ D ∩ Ioo (0 : ℝ) 1 ×ˢ univ, q ∈ Rect ∧ 0 < (ψ q).im := fun q hq => by
    refine ⟨hDR q ⟨hq.1, Ioo_subset_Icc_self hq.2.1, trivial⟩, ?_⟩
    rw [hψim]
    exact add_pos_of_nonneg_of_pos hh (mul_pos hε hq.2.1.1)
  have hψs : ContDiff ℝ ∞ ψ := contDiff_const.add Γ.contDiff
  have hUd : ∀ n, ∀ q ∈ D ∩ Ioo (0 : ℝ) 1 ×ˢ univ,
      MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (U (n + N)) (ψ q) := fun n q hq => by
    have ho : IsOpen (O ∩ {z : ℂ | 0 < z.im}) :=
      hO.inter (isOpen_lt continuous_const Complex.continuous_im)
    exact (((hU (n + N)).mono fun z hz => ⟨hz.1, show 0 ≤ z.im from le_of_lt hz.2⟩).contMDiffAt
      (ho.mem_nhds ⟨hRectO q (hin q hq).1, (hin q hq).2⟩)).mdifferentiableAt (by simp)
  have hψd : ∀ q, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ψ q := fun q =>
    hψs.contMDiff.mdifferentiableAt (by simp)
  have hpim : z₀.im = 0 → (φ p).im = 0 := fun h0 => tendsto_nhds_unique
    ((Complex.continuous_im.tendsto _).comp ((φ.continuousAt hφ0).tendsto.comp
      (hlim z₀ hz₀ hz₀')))
    (tendsto_const_nhds.congr' (by
      filter_upwards [(hlim z₀ hz₀ hz₀').eventually (φ.open_source.mem_nhds hφ0),
        hedge h0] with m hm hm' using (hm' z₀ hz₀ h0 hm).symm))
  obtain ⟨hgV, hgs, hgeq, hgd⟩ := tendsto_derivs_chart (P := fun n => P (n + N)) (P₀ := P₀)
    (φ := φ') (σ₀ := σ₀) (D := D) (f := fun n q => U (n + N) (ψ q))
    (g := fun q => U₀ (ψ q)) (hP.comp (tendsto_add_atTop_nat N)) (fun n => hac _) hac₀
    (fun n => hpos _) hφ' hR hsub hdet hσb hσ01 hσlim (isOpen_Ioo.prod isOpen_Ioo)
    (show D ⊆ Iio 1 ×ˢ Icc (-1) 1 from fun q hq => ⟨hq.1.2, hq.2.1.le, hq.2.2.le⟩)
    (fun n => (hU (n + N)).comp hψs.contMDiff.contMDiffOn
      fun q hq => ⟨hRectO q (hDR q hq), hψH q (hDR q hq)⟩)
    (fun n q hq => hψV n q (hDR q hq))
    (fun n q hq => by
      obtain ⟨e1, e2⟩ := mfderiv_comp_coordinate (a := a) hΓ (hUd n q hq)
      refine e2.trans (((equation_iff_coordinate (J := P (n + N) (σ n q) (U (n + N) (ψ q)))
        (fun v => (hac _).1 _ (hσ01 n (hin q hq).1) _ v) hε.ne').2
        (heq _ _ (hRectO q (hin q hq).1) (hin q hq).2)).trans ?_)
      exact congrArg _ e1.symm)
    (fun n t ht => by
      rcases hs₁ with ⟨h0, hh0, -⟩ | ⟨-, -, -, hs0⟩
      · have hq : ((0, t) : ℝ × ℝ) ∈ Rect := hDR _ ⟨ht, by simp, trivial⟩
        show (φ' (U (n + N) (ψ (0, t)))).im = 0
        rw [hφv]
        refine hLim _ ?_
        rw [Complex.sub_im, hpim h0, sub_zero]
        exact (hN (n + N) (by omega)).2.2 h0 _ (hRectO _ hq) (by rw [hψim, hh0]; simp)
          (hsrc ▸ (hVmem _ (hψV n _ hq)).1)
      · exact absurd ht.1.1 (by simp [hs0]))
    (fun q hq => (hlim _ (hRectO q (hDR q hq)) (hψH q (hDR q hq))).comp
      (tendsto_add_atTop_nat N))
  -- back to the coordinate of the source
  have hmapsB : ∀ z ∈ ball z₀ (ε / 4) ∩ H, Γ.symm (z - a) ∈ D ∩ St := fun z hz => by
    have hz1 : |z.re - z₀.re| < ε / 4 := (Complex.abs_re_le_norm (z - z₀)).trans_lt
      (mem_ball_iff_norm.1 hz.1)
    have hz2 : |z.im - z₀.im| < ε / 4 := (Complex.abs_im_le_norm (z - z₀)).trans_lt
      (mem_ball_iff_norm.1 hz.1)
    set q := Γ.symm (z - a) with hq
    have hψq : ψ q = z := by simp [hψ, hq]
    have e1 : z.re = z₀.re - ε * q.2 := by rw [← hψq, hψre]
    have e2 : z.im = h + ε * q.1 := by rw [← hψq, hψim]
    have hz0 : 0 ≤ z.im := hz.2
    rw [abs_lt] at hz1 hz2
    rcases hs₁ with ⟨h0, hh0, rfl⟩ | ⟨h0, hh0, hhp, rfl⟩
    · exact ⟨⟨⟨by nlinarith, by nlinarith⟩, by nlinarith, by nlinarith⟩,
        ⟨by nlinarith, by nlinarith⟩, trivial⟩
    · exact ⟨⟨⟨by nlinarith, by nlinarith⟩, by nlinarith, by nlinarith⟩,
        ⟨by nlinarith, by nlinarith⟩, trivial⟩
  have hsrcB : ∀ z ∈ ball z₀ (ε / 4) ∩ H,
      U₀ z ∈ φ.source ∧ ∀ n, U (n + N) z ∈ φ.source := fun z hz => by
    have hψq : ψ (Γ.symm (z - a)) = z := by simp [hψ]
    have hv : ∀ n, U (n + N) z ∈ V := fun n => by
      simpa only [hψq] using hψV n _ (hDR _ (hmapsB z hz))
    refine ⟨hsrc ▸ (hVmem _ ?_).1, fun n => hsrc ▸ (hVmem _ (hv n)).1⟩
    simpa only [hψq] using hgV (hmapsB z hz)
  have hback : ∀ V' : ℂ → S, φ ∘ V' =
      fun z => φ p + L.symm ((fun q => φ' (V' (ψ q))) (Γ.symm (z - a))) := fun V' => funext
    fun z => by simp [hφv, hψ]
  have hHu : UniqueDiffOn ℝ H := uniqueDiffOn_convex
    (convex_halfSpace_ge Complex.imLm.isLinear 0)
    ⟨Complex.I, interior_mono (show {z : ℂ | 0 < z.im} ⊆ H from fun z hz =>
      show 0 ≤ z.im from le_of_lt hz)
      (by rw [(isOpen_lt continuous_const Complex.continuous_im).interior_eq]; simp)⟩
  have hsm : ContDiffOn ℝ ∞ (φ ∘ U₀) (ball z₀ (ε / 4) ∩ H) := by
    rw [hback]
    exact contDiffOn_const.add (L.symm.contDiff.comp_contDiffOn
      (hgs.comp (Γ.symm.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffOn hmapsB))
  refine ⟨ε / 4, by positivity, (ball_subset_closedBall.trans (closedBall_subset_closedBall
    (by linarith))).trans hδO, fun z hz => (hsrcB z hz).1, hsm, fun z hz hzi => ?_,
    eventually_atTop.2 ⟨N, fun n hn z hz => ?_⟩, fun k => ?_⟩
  · have hzB : z ∈ ball z₀ (ε / 4) ∩ H := ⟨hz, hzi.le⟩
    set q := Γ.symm (z - a) with hq
    have hψq : ψ q = z := by simp [hψ, hq]
    have hqI : q ∈ D ∩ Ioo (0 : ℝ) 1 ×ˢ univ := by
      refine ⟨(hmapsB z hzB).1, ⟨?_, (hmapsB z hzB).1.1.2⟩, trivial⟩
      rcases eq_or_lt_of_le (hmapsB z hzB).2.1.1 with h' | h'
      · have e2 := hψim q
        rw [hψq, ← h', mul_zero, add_zero] at e2
        rcases hs₁ with ⟨-, hh0, -⟩ | ⟨-, -, hhp, rfl⟩
        · linarith
        · exact absurd (hmapsB z hzB).1.1.1 (by rw [← hq, ← h']; exact lt_irrefl 0)
      · exact h'
    have hU₀d : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) U₀ z := by
      have ho : IsOpen (ball z₀ (ε / 4) ∩ {w : ℂ | 0 < w.im}) :=
        isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_im)
      have hc : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ U₀ (ball z₀ (ε / 4) ∩ {w : ℂ | 0 < w.im}) := by
        have hBH : ∀ w ∈ ball z₀ (ε / 4) ∩ {w : ℂ | 0 < w.im}, w ∈ ball z₀ (ε / 4) ∩ H :=
          fun w hw => ⟨hw.1, show 0 ≤ w.im from le_of_lt hw.2⟩
        exact ((contMDiffOn_symm_of_mem_maximalAtlas hφ).comp (hsm.mono hBH).contMDiffOn
          fun w hw => φ.map_source (hsrcB w (hBH w hw)).1).congr
            fun w hw => (φ.left_inv (hsrcB w (hBH w hw)).1).symm
      exact (hc.contMDiffAt (ho.mem_nhds ⟨hz, hzi⟩)).mdifferentiableAt (by simp)
    have hqR := hin q hqI
    rw [← hψq] at hU₀d ⊢
    obtain ⟨e1, e2⟩ := mfderiv_comp_coordinate (a := a) hΓ hU₀d
    refine (equation_iff_coordinate (J := P₀ (σ₀ q) (U₀ (ψ q)))
      (fun v => hac₀.1 _ (hσ₀01 q hqR.1) _ v) hε.ne').1 ?_
    exact e2.symm.trans ((hgeq q hqI).trans (congrArg _ e1))
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [add_comm]
    exact (hsrcB z hz).2 m
  · have hset : ∀ z ∈ ball z₀ (ε / 4) ∩ H,
        H =ᶠ[𝓝 z] (fun w => Γ.symm (w - a)) ⁻¹' St := fun z hz => by
      have hq := hmapsB z hz
      have hcont : ContinuousAt (fun w => Γ.symm (w - a)) z :=
        (Γ.symm.continuous.comp (continuous_id.sub continuous_const)).continuousAt
      filter_upwards [isOpen_ball.mem_nhds hz.1, hcont.eventually_mem
        ((isOpen_Ioo (a := s₁) (b := (1 : ℝ))).prod isOpen_Ioo |>.mem_nhds hq.1)] with w hw hwD
      refine propext ⟨fun hw' => (hmapsB w ⟨hw, hw'⟩).2, fun hw' => ?_⟩
      have := hψim (Γ.symm (w - a))
      rw [show ψ (Γ.symm (w - a)) = w by simp [hψ]] at this
      show 0 ≤ w.im
      rw [this]
      exact add_nonneg hh (mul_nonneg hε.le hw'.1.1)
    have hmain := tendsto_derivs_affine (s := St) uniqueDiffOn_closedStrip hHu inter_subset_right
      Γ.symm a L.symm (φ p) hset inter_subset_right hmapsB (hgd k)
    rw [hback U₀]
    intro u hu z hz
    obtain ⟨t, ht, h'⟩ := hmain u hu z hz
    obtain ⟨N', hN'⟩ := eventually_atTop.1 h'
    refine ⟨t, ht, eventually_atTop.2 ⟨N' + N, fun n hn y hy => ?_⟩⟩
    have h2 := hN' (n - N) (by omega) y hy
    show (_, iteratedFDerivWithin ℝ k (φ ∘ U n) H y) ∈ u
    rw [hback (U n)]
    simpa only [Function.comp_def, show n - N + N = n by omega] using h2

end BorderedFloer.CurveBootstrap
