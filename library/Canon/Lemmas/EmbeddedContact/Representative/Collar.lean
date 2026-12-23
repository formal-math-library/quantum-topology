/-
Surfaces in a product with an interval near the boundary.
-/
import Canon.Lemmas.EmbeddedContact.Adjunction.PushedEnds
import Canon.Lemmas.EmbeddedContact.Representative.CollarCoordinates
import Canon.Lemmas.EmbeddedContact.Representative.Stretch
import Canon.Lemmas.Manifold.LocalDiffeomorphCancel

/-!
# Boundary circles as ends

Near a boundary circle over a closed orbit a surface in `[-1, 1] × M` lifts to the coordinates of a
tube about the orbit.  It is transverse to the level of its boundary, so that the height and the
angle round the orbit are coordinates of the surface.  Once the heights are stretched, the boundary
circle becomes an end of a surface in `ℝ × M`, which is the graph of a braid.

## Main results

* `EmbeddedContact.IsTubeChart.exists_collar_lift`: the lift to a tube.
* `EmbeddedContact.Parametrisation.IsRim.exists_isBraidEnd`: a boundary circle is the end of a
  braid.
* `EmbeddedContact.IsBoundedSurface.isFramedSurface_stretch`: the stretched surface is framed.
-/

open Filter Function Manifold3 Set Topology
open scoped ContDiff Manifold Real

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {o : Manifold.Orientation (𝓡 3) M} {ψ : (x : M) → TangentSpace (𝓡 3) x}
  {γ : ℝ → M} {Ψ : ℝ × ℂ → M} {T ρ : ℝ} {N : Set M} {κ η : M → ℂ}

/-- The coordinates of the points near a closed orbit are smooth. -/
theorem IsTubeChart.eventually_contMDiffAt (hc : IsTubeChart γ Ψ ρ N κ η)
    (hΨ : IsOrbitTube α γ T Ψ) (hT : 0 < T) (t : ℝ) : ∀ᶠ y in 𝓝 (γ t),
      ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ κ y ∧ ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ η y := by
  have hN : γ t ∈ N := hc.range_subset (mem_range_self t)
  have hη : η (γ t) = 0 := by
    have h1 := (hc.map_eq (t / T) (w := 0) (by simpa using hc.pos)).2
    rwa [hΨ.map_zero, mul_div_cancel₀ _ hT.ne'] at h1
  obtain ⟨Φ, hx, hΦ⟩ := hΨ.isLocalDiffeomorphAt (hc.ne_zero hN)
  have h1 : ContinuousAt (fun y => (κ y, η y)) (γ t) :=
    (hc.continuousOn_angle.prodMk hc.continuousOn).continuousAt (hc.isOpen.mem_nhds hN)
  filter_upwards [hc.isOpen.mem_nhds hN,
    h1.eventually (Φ.open_source.mem_nhds (by beta_reduce; rwa [hη]))] with y hy hyΦ
  let f (x : ℝ × M) : ℂ × ℂ := (Real.exp x.1 * κ x.2, η x.2)
  have h2 : f (0, y) = (κ y, η y) := by simp [f]
  have h3 : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (cylinderPoint Ψ) (f (0, y)) :=
    ⟨Φ, h2 ▸ hyΦ, hΦ⟩
  have h4 : cylinderPoint Ψ (f (0, y)) = (0, y) := hc.cylinderPoint_eq hy 0
  have h5 := h3.contMDiffAt_of_comp (f := f) (I'' := 𝓘(ℝ, ℂ × ℂ))
    (contMDiffAt_id.congr_of_eventuallyEq (by
      have h6 : ∀ᶠ q in 𝓝 (f (0, y)), q.1 ≠ 0 ∧ ‖q.2‖ < ρ := by
        have h7 := hc.ne_zero hy
        have h8 := hc.norm_lt hy
        exact (continuous_fst.continuousAt.eventually_ne (by simpa [h2])).and
          (continuous_snd.norm.continuousAt.eventually_lt continuousAt_const (by simpa [h2]))
      filter_upwards [h6, h3.contMDiffAt.continuousAt.snd.eventually
        (hc.isOpen.mem_nhds (by beta_reduce; rwa [h4]))] with q hq hqN
      refine hc.injOn ⟨mul_ne_zero (by simp) (hc.ne_zero hqN), hc.norm_lt hqN⟩ hq ?_
      exact hc.cylinderPoint_eq hqN _))
  rw [h4] at h5
  have h6 : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ × ℂ) ∞ (fun y => f (0, y)) y :=
    h5.comp y (contMDiffAt_const.prodMk contMDiffAt_id)
  refine ⟨((contDiff_fst (𝕜 := ℝ) (E := ℂ) (F := ℂ) (n := ∞)).contMDiff.contMDiffAt.comp y
    h6).congr_of_eventuallyEq (.of_forall fun y => ?_),
    (contDiff_snd (𝕜 := ℝ) (E := ℂ) (F := ℂ) (n := ∞)).contMDiff.contMDiffAt.comp y h6⟩
  simp [f]

/-- **Maps near a boundary circle over a closed orbit lift** to coordinates near the orbit. -/
theorem IsTubeChart.exists_collar_lift (hc : IsTubeChart γ Ψ ρ N κ η) (hΨ : IsOrbitTube α γ T Ψ)
    (hT : 0 < T) {G : ℝ × ℝ → M} {c δ : ℝ} {m : ℕ} (hδ : 0 < δ)
    (hG : ∀ q : ℝ × ℝ, |q.1| < δ → ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ G q)
    (hp : ∀ r t, G (r, t + 1) = G (r, t)) (h0 : ∀ t, G (0, t) = γ (c + m * T * t)) :
    ∃ δ₁ > 0, δ₁ ≤ δ ∧ ∃ (θ : ℝ × ℝ → ℝ) (w : ℝ × ℝ → ℂ), (∀ q : ℝ × ℝ, |q.1| < δ₁ →
      ContDiffAt ℝ ∞ θ q ∧ ContDiffAt ℝ ∞ w q ∧ Ψ (θ q, w q) = G q) ∧
        (∀ r t, θ (r, t + 1) = θ (r, t) + m ∧ w (r, t + 1) = w (r, t)) ∧
          ∀ t, θ (0, t) = c / T + m * t ∧ w (0, t) = 0 := by
  have h2 (t : ℝ) : κ (γ t) = Complex.exp (2 * π * (t / T : ℝ) * Complex.I) ∧ η (γ t) = 0 := by
    have h1 := hc.map_eq (t / T) (w := 0) (by simpa using hc.pos)
    rwa [hΨ.map_zero, mul_div_cancel₀ _ hT.ne'] at h1
  have hy {y : M} (hy : y ∈ N) : ‖κ y‖ = 1 ∧
      ∀ θ : ℝ, Complex.exp (2 * π * θ * Complex.I) = κ y → Ψ (θ, η y) = y := by
    have h3 : cylinderPoint Ψ (κ y, η y) = (0, y) := by simpa using hc.cylinderPoint_eq hy 0
    refine ⟨?_, fun θ hθ => ?_⟩
    · have h4 : Real.log ‖κ y‖ = 0 := (Complex.log_re _).symm.trans (congrArg Prod.fst h3)
      rw [← Real.exp_log (norm_pos_iff.2 (hc.ne_zero hy)), h4, Real.exp_zero]
    · rw [← hθ, cylinderPoint_exp hΨ.map_add_one] at h3
      have h4 : (2 * π * θ * Complex.I : ℂ).im / (2 * π) = θ := by
        have := Real.pi_ne_zero
        simp
      have h5 : Ψ ((2 * π * θ * Complex.I : ℂ).im / (2 * π), η y) = y := congrArg Prod.snd h3
      rwa [h4] at h5
  have hT' : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hT.ne'
  let u (q : ℝ × ℝ) : ℂ := κ (G q) * Complex.exp (-(2 * π * (c / T + m * q.2) * Complex.I))
  have hu0 (t : ℝ) : u (0, t) = 1 := by
    simp only [u]
    rw [h0, (h2 _).1, ← Complex.exp_add, ← Complex.exp_zero]
    congr 1
    push_cast
    field_simp
    ring
  have hup (r t : ℝ) : u (r, t + 1) = u (r, t) := by
    simp only [u]
    rw [hp]
    congr 1
    have h3 : -(2 * π * (c / T + m * ((t + 1 : ℝ) : ℂ)) * Complex.I) =
        -(2 * π * (c / T + m * (t : ℂ)) * Complex.I) - m * (2 * π * Complex.I) := by
      push_cast
      ring
    rw [h3, Complex.exp_sub, Complex.exp_nat_mul_two_pi_mul_I, div_one]
  let θ (q : ℝ × ℝ) : ℝ := c / T + m * q.2 + (Complex.log (u q)).im / (2 * π)
  obtain ⟨δ₁, hδ₁, h3⟩ := Metric.eventually_nhds_iff_ball.1 (Ends.eventually_forall_of_periodic
    (a₀ := (0 : ℝ)) (P := fun t r => |r| < δ → ((ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ κ (G (r, t)) ∧
      ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ η (G (r, t))) ∧ G (r, t) ∈ N) ∧ u (r, t) ∈ Complex.slitPlane)
      (fun t => by
      have h3 := (hG (0, t) (by simpa)).continuousAt
      have h4 : ContinuousAt u (0, t) := by
        refine ContinuousAt.mul (f := fun q => κ (G q)) ?_ (by fun_prop)
        refine ContinuousAt.comp (g := κ) ?_ h3
        rw [h0]
        exact (hc.eventually_contMDiffAt hΨ hT _).self_of_nhds.1.continuousAt
      have h5 := (hc.eventually_contMDiffAt hΨ hT (c + m * T * t)).and
        (hc.isOpen.mem_nhds (hc.range_subset (mem_range_self _)))
      filter_upwards [h3.eventually (h0 t ▸ h5), h4.eventually (Complex.isOpen_slitPlane.mem_nhds
        (hu0 t ▸ Complex.one_mem_slitPlane))] with q h5 h6 _ using ⟨h5, h6⟩) fun r t => by
    beta_reduce
    rw [hp, hup])
  have h4 {q : ℝ × ℝ} (hq : |q.1| < min δ₁ δ) := h3 q.1 (mem_ball_zero_iff.2
    (hq.trans_le (min_le_left _ _))) q.2 (hq.trans_le (min_le_right _ _))
  refine ⟨min δ₁ δ, lt_min hδ₁ hδ, min_le_right _ _, θ, fun q => η (G q), fun q hq => ?_,
    fun r t => ?_, fun t => ?_⟩
  · obtain ⟨⟨⟨h5, h6⟩, h7⟩, h9⟩ := h4 hq
    obtain ⟨h7, h8⟩ := hy h7
    have h10 := hG q (hq.trans_le (min_le_right _ _))
    have h11 : ContDiffAt ℝ ∞ u q := by
      have h12 : ContDiff ℝ ∞ fun q : ℝ × ℝ => (q.2 : ℂ) :=
        Complex.ofRealCLM.contDiff.comp contDiff_snd
      exact ContDiffAt.mul (f := fun q => κ (G q)) (h5.comp q h10).contDiffAt
        ((contDiff_const.mul (contDiff_const.add (contDiff_const.mul h12))).mul
          contDiff_const).neg.cexp.contDiffAt
    refine ⟨?_, (h6.comp q h10).contDiffAt, h8 _ ?_⟩
    · have h12 : ContDiffAt ℝ ∞ (fun q => Complex.log (u q)) q :=
        ((Complex.contDiffAt_log h9).restrict_scalars ℝ).comp q h11
      have h13 := Complex.imCLM.contDiff.contDiffAt.comp q h12
      exact (by fun_prop : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => c / T + m * q.2) q).add
        (h13.div_const _)
    · have h12 : Complex.log (u q) = (Complex.log (u q)).im * Complex.I := by
        refine Complex.ext ?_ (by simp)
        have h13 : ‖u q‖ = 1 := by
          simp only [u]
          rw [norm_mul, h7, one_mul, Complex.norm_exp]
          simp
        simp [Complex.log_re, h13]
      have h13 : (2 * π * (θ q : ℂ) * Complex.I) = Complex.log (u q) +
          2 * π * (c / T + m * q.2) * Complex.I := by
        rw [h12]
        simp only [θ]
        push_cast
        field_simp
        ring
      rw [h13, Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero h9)]
      simp only [u]
      rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  · refine ⟨?_, congrArg η (hp r t)⟩
    simp only [θ]
    rw [hup]
    ring
  · refine ⟨?_, ?_⟩
    · simp [θ, hu0]
    · beta_reduce
      rw [h0, (h2 _).2]

variable {S : Parametrisation M} {p : S.Domain} {σ : ℤˣ} {m : ℕ} {C : Set M}

/-- The small circles round a puncture avoid the punctures. -/
theorem IsBoundedSurface.eventually_endPoint_mem (hS : IsBoundedSurface α S) (p : S.Domain)
    (σ : ℤˣ) : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ t, S.endPoint p σ (r, t) ∈ S.interior :=
  have := hS.t2Space
  Parametrisation.eventually_endPoint σ
    (S.punctures.finite_toSet.eventually_cofinite_notMem.filter_mono (nhdsNE_le_cofinite p))

/-- **A boundary circle is the end of a braid** once the heights are stretched. -/
theorem Parametrisation.IsRim.exists_isBraidEnd [T2Space M] (hα : IsContactForm o α)
    (hΨ : IsOrbitTube α γ T Ψ) (hγ : IsReebOrbit α γ T) (hS : IsBoundedSurface α S)
    (h : S.IsRim α p σ (range γ) m) :
    ∃ (x₀ : ℝ) (R : ℂ → S.Domain) (g : ℂ → ℂ), IsBraidEnd T Ψ σ S.stretch.map p m x₀ R g ∧
      ∀ b : ℂ, x₀ < b.re →
        S.map (R b) = ((σ : ℤ) * Real.tanh (T * b.re), Ψ ((σ : ℤ) * b.im, g b)) := by
  have := hS.isManifold
  have := hS.t2Space
  obtain ⟨hm, γ', T', c, δ, F, hγ', hC, hδ, hF, hF1, hF0, hFS⟩ := h
  obtain ⟨hT, d, hd⟩ := exists_shift hα hγ hγ' hC
  subst T'
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hσ : ((σ : ℤ) : ℝ) * (σ : ℤ) = 1 := by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
  have hσ' (x : ℝ) : ((σ : ℤ) : ℝ) * ((σ : ℤ) * x) = x := by rw [← mul_assoc, hσ, one_mul]
  have hFs (q : ℝ × ℝ) (hq : |q.1| < δ) :
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ F q :=
    hF.contMDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨abs_lt.1 hq, mem_univ _⟩)
  -- the lift to the tube
  obtain ⟨ρ, N, κ, η, hc⟩ := hΨ.exists_isTubeChart hγ
  obtain ⟨δ₁, hδ₁, hδ₁δ, θ, w, hθ, hθp, hθ0⟩ := hc.exists_collar_lift hΨ hγ.1
    (G := fun q => (F q).2) (c := c + d) (m := m) hδ (fun q hq => (hFs q hq).snd)
    (fun r t => congrArg Prod.snd (hF1 r t)) fun t => by
      rw [(hF0 t).1, hd]
      exact congrArg γ (by ring)
  -- the universal cover of a punctured disc
  obtain ⟨s₀, hE⟩ := exists_isEndCover_disc p
  have hEp (z : ℝ × ℝ) : (chartAt ℂ p).symm (chartAt ℂ p p +
      Complex.exp (-(2 * π * (z.1 + (z.2 + (0 : ℝ)) * Complex.I)))) =
        S.endPoint p σ (Real.exp (-(2 * π * z.1)), (σ : ℤ) * z.2) := by
    refine congrArg (fun x => (chartAt ℂ p).symm (_ + x)) ?_
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    have h1 : ((σ : ℤ) : ℂ) * (σ : ℤ) = 1 := by exact_mod_cast hσ
    push_cast
    linear_combination (2 * π * z.2 * Complex.I) * h1
  let Φ (q : ℝ × ℝ) : ℝ × ℝ := (1 - (σ : ℤ) * (F q).1, θ q)
  have hΦ (q : ℝ × ℝ) (hq : |q.1| < δ₁) : ContDiffAt ℝ ∞ Φ q :=
    (contDiffAt_const.sub (contDiffAt_const.mul (hFs q (hq.trans_le hδ₁δ)).fst.contDiffAt)).prodMk
      (hθ q hq).1
  have hr (t : ℝ) : 0 < (fderiv ℝ Φ (0, t) (1, 0)).1 := by
    have h1 : HasDerivAt (fun r => Φ (r, t)) (fderiv ℝ Φ (0, t) (1, 0)) 0 :=
      HasFDerivAt.comp_hasDerivAt (0 : ℝ)
        ((hΦ (0, t) (by simpa)).differentiableAt (by simp)).hasFDerivAt
        ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) t))
    have h2 : HasDerivAt (fun r => (Φ (r, t)).1) (fderiv ℝ Φ (0, t) (1, 0)).1 0 :=
      h1.hasFDerivAt.fst.hasDerivAt.congr_deriv (by simp)
    refine lt_of_le_of_ne (ge_of_tendsto h2.tendsto_slope_zero_right ?_) fun h3 => ?_
    · filter_upwards [Ioo_mem_nhdsGT hδ, hS.eventually_endPoint_mem p σ] with r hr hi
      have h3 := hS.height_mem _ (hi t)
      rw [hFS r hr] at h3
      simp only [Φ]
      rw [zero_add, (hF0 t).1, hσ, sub_self, sub_zero, smul_eq_mul]
      refine mul_nonneg (inv_nonneg.2 hr.1.le) ?_
      rcases Int.units_eq_one_or σ with rfl | rfl
      · simpa using h3.2.le
      · simpa [neg_le_iff_add_nonneg'] using h3.1.le
    · refine (hF0 t).2 ?_
      have h4 : (fun r => (F (r, t)).1) = fun r => ((σ : ℤ) : ℝ) * (1 - (Φ (r, t)).1) :=
        funext fun r => by simp [Φ, hσ']
      rw [h4, ((h2.const_sub 1).const_mul ((σ : ℤ) : ℝ)).deriv, ← h3, neg_zero, mul_zero]
  obtain ⟨s, Y, e, hs, hY, he, hes, hep, h1, h2⟩ := exists_collar_chart (b₀ := (c + d) / T) hm
    hγ.1 σ (lt_min hδ₁ (Real.exp_pos (-(2 * π * s₀))))
    (fun q hq => hΦ q (hq.trans_le (min_le_left _ _)))
    (fun r t => Prod.ext (by simp [Φ, hF1]) (hθp r t).1)
    (fun t => Prod.ext (by simp [Φ, (hF0 t).1, hσ]) (hθ0 t).1) hr
  have hs₀ : s₀ ≤ s := le_of_forall_gt fun x hx => by
    have h3 := (he (x, 0) hx).1.trans_le (min_le_right _ _)
    have h4 := Real.exp_lt_exp.1 h3
    exact lt_of_mul_lt_mul_left (neg_lt_neg_iff.1 h4) Real.two_pi_pos.le
  have hR := hE.comp_symm e hs hs₀ hY (fun z hz => (he z hz).2.2.2) hep h1 h2 hm 0
  let ζ (b : ℂ) : ℝ × ℝ := e.symm (b.re / m, b.im / m)
  let q (b : ℂ) : ℝ × ℝ := (Real.exp (-(2 * π * (ζ b).1)), (σ : ℤ) * (ζ b).2)
  have hζ {b : ℂ} (hb : m * Y < b.re) : (b.re / m, b.im / m) ∈ e.target ∧ s < (ζ b).1 ∧
      (q b).1 ∈ Ioo 0 δ₁ ∧ (Φ (q b)).1 ∈ Ioo 0 2 ∧ Real.artanh (1 - (Φ (q b)).1) = T * b.re ∧
        θ (q b) = (σ : ℤ) * b.im := by
    have h3 : (b.re / m, b.im / m) ∈ e.target := hY _ (by rwa [lt_div_iff₀' hm0])
    have h4 : s < (ζ b).1 := by
      have h4 := e.map_target h3
      rwa [hs] at h4
    obtain ⟨h5, h6, h7, -⟩ := he _ h4
    rw [show e (ζ b) = _ from e.right_inv h3] at h7
    have h8 := congrArg Prod.fst h7
    have h9 := congrArg Prod.snd h7
    simp only at h8 h9
    rw [div_eq_div_iff hm0.ne' (by have := hγ.1; positivity)] at h8
    rw [div_left_inj' hm0.ne'] at h9
    refine ⟨h3, h4, ⟨Real.exp_pos _, h5.trans_le (min_le_left _ _)⟩, h6, ?_, ?_⟩
    · refine mul_right_cancel₀ hm0.ne' (h8.symm.trans ?_)
      ring
    · rw [h9]
      exact (hσ' _).symm
  have hmap {b : ℂ} (hb : m * Y < b.re) : S.map (S.endPoint p σ (q b)) =
      ((σ : ℤ) * Real.tanh (T * b.re), Ψ ((σ : ℤ) * b.im, w (q b))) := by
    obtain ⟨-, -, h3, h4, h5, h6⟩ := hζ hb
    have h7 : 1 - (Φ (q b)).1 ∈ Ioo (-1) 1 := ⟨by linarith [h4.2], by linarith [h4.1]⟩
    refine (hFS _ ⟨h3.1, h3.2.trans_le hδ₁δ⟩ _).trans (Prod.ext ?_ ?_)
    · rw [← h5, Real.tanh_artanh h7, sub_sub_cancel, hσ']
    · rw [← h6]
      exact ((hθ (q b) (by rw [abs_of_pos h3.1]; exact h3.2)).2.2).symm
  refine ⟨m * Y, _, fun b => if m * Y < b.re then w (q b) else 0, ⟨hR, fun {b} hb => ?_,
    fun {b} hb => ?_, fun b => ?_, ?_⟩, fun b hb => ?_⟩
  · rw [if_pos hb]
    refine (congrArg S.stretch.map (hEp (ζ b))).trans
      ((congrArg (fun x : ℝ × M => (Real.artanh x.1, x.2)) (hmap hb)).trans (Prod.ext ?_ rfl))
    rcases Int.units_eq_one_or σ with rfl | rfl
    · simp [tubePoint, Real.artanh_tanh]
    · simp [tubePoint, ← Real.tanh_neg, Real.artanh_tanh]
  · obtain ⟨h3, -, h4, -⟩ := hζ hb
    have h5 : ContDiffAt ℝ ∞ ζ b := ContDiffAt.comp (g := e.symm)
      (f := fun b : ℂ => (b.re / (m : ℝ), b.im / (m : ℝ))) b
      (hes.contDiffAt (e.open_target.mem_nhds h3)) ((Complex.reCLM.contDiff.div_const _).prodMk
        (Complex.imCLM.contDiff.div_const _)).contDiffAt
    have h6 : ContDiffAt ℝ ∞ q b :=
      (contDiffAt_const.mul h5.fst).neg.exp.prodMk (contDiffAt_const.mul h5.snd)
    refine (ContDiffAt.comp (g := w) b (hθ (q b) (by rw [abs_of_pos h4.1]; exact h4.2)).2.1
      h6).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hb] with b' hb'
      using if_pos hb'
  · have h3 : (b + m * Complex.I).re = b.re := by simp
    simp only [h3]
    split_ifs with hb
    · obtain ⟨h4, h5, -⟩ := hζ hb
      have h6 : ζ (b + m * Complex.I) = ((ζ b).1, (ζ b).2 + 1) := by
        have h7 := hep _ (ζ b).2 h5
        rw [show e ((ζ b).1, (ζ b).2) = _ from e.right_inv h4] at h7
        have h8 : ((b + m * Complex.I).re / m, (b + m * Complex.I).im / m) =
            (b.re / m, b.im / m) + (0, (1 : ℝ)) := by
          refine Prod.ext (by simp) ?_
          simp [add_div, hm0.ne']
        simp only [ζ]
        rw [h8, ← h7]
        exact e.left_inv (hs ▸ h5)
      simp only [q, h6]
      rcases Int.units_eq_one_or σ with rfl | rfl
      · simpa using (hθp _ (ζ b).2).2
      · have h7 := (hθp (Real.exp (-(2 * π * (ζ b).1))) (-((ζ b).2 + 1))).2
        rw [neg_add, neg_add_cancel_right] at h7
        simpa [neg_add, add_comm] using h7.symm
    · rfl
  · refine Metric.tendsto_nhds.2 fun ε hε => ?_
    have h3 := Ends.eventually_forall_of_periodic (a₀ := (0 : ℝ))
      (P := fun t r => ‖w (r, t)‖ < ε) (fun t => (hθ (0, t) (by simpa)).2.1.continuousAt.norm
        |>.eventually_lt continuousAt_const (by simpa [hθ0])) fun r t => by simp [hθp]
    have h4 : Tendsto (fun b => (ζ b).1) (comap Complex.re atTop) atTop :=
      h2.comp (tendsto_comap_iff.2 (tendsto_comap.atTop_div_const hm0))
    have h5 : Tendsto (fun b => (q b).1) (comap Complex.re atTop) (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (h4.const_mul_atTop Real.two_pi_pos)
    filter_upwards [h5.eventually h3] with b hb
    rw [dist_zero_right]
    split_ifs
    · exact hb _
    · simpa
  · beta_reduce
    rw [if_pos hb]
    exact (congrArg S.map (hEp (ζ b))).trans (hmap hb)

/-- **A boundary circle is an end** once the heights are stretched. -/
theorem Parametrisation.IsRim.isEnd_stretch (hS : IsBoundedSurface α S) (h : S.IsRim α p σ C m) :
    S.stretch.IsEnd α p σ C m := by
  obtain ⟨hm, γ, T, c, δ, F, hγ, hC, hδ, hF, hF1, hF0, hFS⟩ := h
  have hFc (t : ℝ) : ContinuousAt F (0, t) := (hF.contMDiffAt
    ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨⟨neg_lt_zero.2 hδ, hδ⟩, mem_univ _⟩)).continuousAt
  have hF0c (t : ℝ) : ContinuousAt (fun q : ℝ × ℝ => (F (0, q.2)).2) (0, t) :=
    ContinuousAt.comp (g := fun q => (F q).2) (f := fun q : ℝ × ℝ => ((0 : ℝ), q.2)) (hFc t).snd
      (by fun_prop)
  refine ⟨hm, γ, T, c, hγ, hC, ?_, fun W hW => ?_⟩
  · have h1 : Tendsto (fun q => ((σ : ℤ) : ℝ) * (F q).1) (𝓝[>] 0 ×ˢ ⊤) (𝓝 1) := by
      refine Metric.tendsto_nhds.2 fun ε hε => ?_
      rw [← principal_univ, eventually_prod_principal_iff]
      refine nhdsWithin_le_nhds ?_
      refine (Ends.eventually_forall_of_periodic (a₀ := (0 : ℝ))
        (P := fun t r => dist (((σ : ℤ) : ℝ) * (F (r, t)).1) 1 < ε) (fun t => ?_)
        fun r t => by simp only [hF1]).mono fun r hr t _ => hr t
      have h2 : ContinuousAt (fun q => dist (((σ : ℤ) : ℝ) * (F q).1) 1) (0, t) :=
        (continuousAt_const.mul (hFc t).fst).dist continuousAt_const
      refine h2.eventually_lt continuousAt_const ?_
      rw [(hF0 t).1]
      rcases Int.units_eq_one_or σ with rfl | rfl <;> simpa
    have h2 : ∀ᶠ q in 𝓝[>] (0 : ℝ) ×ˢ (⊤ : Filter ℝ), ((σ : ℤ) : ℝ) * (F q).1 < 1 ∧
        Real.artanh (((σ : ℤ) : ℝ) * (F q).1) =
          (σ : ℤ) * (S.stretch.map (S.stretch.endPoint p σ q)).1 := by
      rw [← principal_univ, eventually_prod_principal_iff]
      filter_upwards [Ioo_mem_nhdsGT hδ, hS.eventually_endPoint_mem p σ] with r hr hi t _
      have h3 := hS.height_mem _ (hi t)
      change _ ∧ _ = ((σ : ℤ) : ℝ) * Real.artanh (S.map (S.endPoint p σ (r, t))).1
      rw [hFS r hr] at h3 ⊢
      rcases Int.units_eq_one_or σ with rfl | rfl
      · simpa using h3.2
      · simpa [Real.artanh_neg_eq h3, neg_lt] using h3.1
    exact (Real.tendsto_artanh_atTop.comp (tendsto_nhdsWithin_iff.2
      ⟨h1, h2.mono fun q hq => hq.1⟩)).congr' (h2.mono fun q hq => hq.2)
  · have h1 := Ends.eventually_forall_of_periodic (a₀ := (0 : ℝ))
      (P := fun t r => ((F (r, t)).2, (F (0, t)).2) ∈ W) (fun t =>
        ((hFc t).snd.prodMk (hF0c t)).eventually (mem_nhdsSet_iff_forall.1 hW _ rfl))
      fun r t => by simp only [hF1]
    filter_upwards [Ioo_mem_nhdsGT hδ, nhdsWithin_le_nhds h1] with r hr h2 t
    have h3 := h2 t
    rw [← hFS r hr, (hF0 t).1] at h3
    exact h3

/-- **The stretched surface** is framed by a trivialisation over its orbits. -/
theorem IsBoundedSurface.isFramedSurface_stretch (hS : IsBoundedSurface α S)
    (hψ : ∀ p ∈ S.punctures, ∀ σ C m, S.IsRim α p σ C m → IsFrameOn α ψ C ∧
      ∀ y ∈ C, ContinuousAt (fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M)) y) :
    IsFramedSurface α ψ S.stretch := by
  have h1 : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      (fun z => (Real.artanh (S.map z).1, (S.map z).2)) S.interior := fun z hz =>
    ((Real.contDiffAt_artanh (hS.height_mem z hz)).contMDiffAt.comp_contMDiffWithinAt z
      (hS.contMDiffOn z hz).fst).prodMk (hS.contMDiffOn z hz).snd
  refine ⟨hS.isManifold, hS.compactSpace, hS.t2Space, h1, fun p hp => ?_⟩
  obtain ⟨σ, C, m, h⟩ := hS.exists_isRim p hp
  exact ⟨σ, C, m, h.isEnd_stretch hS, hψ p hp σ C m h⟩

end EmbeddedContact
