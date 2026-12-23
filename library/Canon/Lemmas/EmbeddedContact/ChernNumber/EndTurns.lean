/-
The turns of a pairing of two fields of the contact planes near an end of a curve.
-/
import Canon.Lemmas.EmbeddedContact.FrameTurns
import Canon.Lemmas.EmbeddedContact.Intersection.Ends

/-!
# Turns near an end

Near an end at the `m`-fold cover of a closed orbit the pairing of two fields of vectors of the
contact planes turns, along small circles, `m` times as often as the second field turns with respect
to the first one along the orbit.

## Main results

* `EmbeddedContact.Parametrisation.IsEnd.eventually_hasTurns`: the turns along small circles.
* `EmbeddedContact.hasLogOn_of_hasTurns`: they give the winding number about the puncture.
-/

open scoped Manifold ContDiff Topology
open Set Filter Module Metric

noncomputable section

namespace EmbeddedContact

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {u : Parametrisation M} {p : u.Domain}

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- A function that turns `q` times along a small circle about a puncture, read as an end of sign
`σ`, winds `-σ q` times about the puncture. -/
theorem hasLogOn_of_hasTurns {w : u.Domain → ℂ} {σ : ℤˣ} {q : ℤ} {r : ℝ} (hr : 0 < r)
    (hw : Continuous fun t => w (u.endPoint p σ (r, t))) (h0 : ∀ t, w (u.endPoint p σ (r, t)) ≠ 0)
    (hq : Circle.HasTurns (fun t => Circle.exp (w (u.endPoint p σ (r, t))).arg) q) :
    ContinuousLog.HasLogOn (fun ζ => w ((chartAt ℂ p).symm (chartAt ℂ p p + ζ)) *
      ζ ^ ((σ : ℤ) * q)) (sphere 0 r) := by
  obtain ⟨D, hD, hDq⟩ := hq
  have hσ : ((σ : ℤ) : ℝ) * ((σ : ℤ) : ℝ) = 1 := by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
  let t : ℝ → ℝ := fun θ => -((σ : ℤ) : ℝ) * θ / (2 * Real.pi)
  have ht : ∀ θ : ℝ, u.endPoint p σ (r, t θ) =
      (chartAt ℂ p).symm (chartAt ℂ p p + r * Complex.exp (θ * Complex.I)) := fun θ => by
    have h1 : -((σ : ℤ) : ℝ) * (2 * Real.pi * t θ) = θ := by
      simp only [t]
      field_simp
      linear_combination θ * hσ
    have h2 : -((σ : ℤ) : ℂ) * ((2 * Real.pi * t θ : ℝ) : ℂ) = θ := by exact_mod_cast h1
    simp only [Parametrisation.endPoint, h2]
  refine ContinuousLog.hasLogOn_sphere_of_periodic hr
    (φ := fun θ => Real.log ‖w (u.endPoint p σ (r, t θ))‖ + D (t θ) * Complex.I +
      ((σ : ℤ) * q : ℤ) * (Real.log r + θ * Complex.I)) ?_ (fun θ => ?_) fun θ => ?_
  · have h1 : Continuous fun θ => w (u.endPoint p σ (r, t θ)) :=
      hw.comp (by fun_prop : Continuous t)
    have h2 : Continuous fun θ => Real.log ‖w (u.endPoint p σ (r, t θ))‖ :=
      h1.norm.log fun θ => norm_ne_zero_iff.2 (h0 _)
    fun_prop
  · have h1 : t (θ + 2 * Real.pi) = t θ - ((σ : ℤ) : ℝ) := by
      simp only [t]
      field_simp
      ring
    have h2 : u.endPoint p σ (r, t (θ + 2 * Real.pi)) = u.endPoint p σ (r, t θ) := by
      rw [ht, ht]
      congr 3
      push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    have h3 : D (t (θ + 2 * Real.pi)) = D (t θ) - ((σ : ℤ) : ℝ) * (q * (2 * Real.pi)) := by
      rw [h1]
      rcases Int.units_eq_one_or σ with rfl | rfl
      · have := hDq (t θ - 1)
        simp at this ⊢
        linarith
      · have := hDq (t θ)
        simp at this ⊢
        linarith
    simp only [h2, h3]
    push_cast
    ring
  · have h1 : (Circle.exp (D (t θ)) : ℂ) = _ := congrArg _ (hD (t θ))
    rw [Circle.coe_exp, Circle.coe_exp] at h1
    rw [← ht, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul, Complex.exp_add, h1,
      ← Complex.ofReal_exp, ← Complex.ofReal_exp, Real.exp_log hr,
      Real.exp_log (norm_pos_iff.2 (h0 _)), Complex.norm_mul_exp_arg_mul_I]

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- The small circles about a puncture run near it and not through it. -/
theorem eventually_endPoint (σ : ℤˣ) {P : u.Domain → Prop} (h : ∀ᶠ z in 𝓝 p, z ≠ p → P z) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), (∀ t, P (u.endPoint p σ (r, t))) ∧
      Continuous fun t => u.endPoint p σ (r, t) := by
  set κ := chartAt ℂ p
  have hp : p ∈ κ.source := mem_chart_source ℂ p
  have h1 : ∀ᶠ ζ in 𝓝 (κ p), ζ ∈ κ.target ∧ (κ.symm ζ ≠ p → P (κ.symm ζ)) := by
    refine (κ.open_target.eventually_mem (κ.map_source hp)).and ?_
    have h2 := κ.continuousAt_symm (κ.map_source hp)
    rw [ContinuousAt, κ.left_inv hp] at h2
    exact h2.eventually h
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff_ball.1 h1
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
  let c : ℝ → ℂ := fun t =>
    κ p + r * Complex.exp (-((σ : ℤ) : ℂ) * (2 * Real.pi * t : ℝ) * Complex.I)
  have hc : ∀ t, ‖c t - κ p‖ = r := fun t => by
    have h2 : -((σ : ℤ) : ℂ) * (2 * Real.pi * t : ℝ) =
        ((-((σ : ℤ) : ℝ) * (2 * Real.pi * t) : ℝ) : ℂ) := by
      push_cast
      ring
    simp only [c, add_sub_cancel_left, norm_mul, h2, Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_real, Real.norm_of_nonneg hr.1.le]
  have hcb : ∀ t, c t ∈ ball (κ p) δ := fun t => by
    rw [mem_ball, dist_eq_norm, hc]
    exact hr.2
  refine ⟨fun t => (hδ' _ (hcb t)).2 fun h2 => ?_, ?_⟩
  · have h3 := hc t
    rw [← κ.right_inv (hδ' _ (hcb t)).1, h2, sub_self, norm_zero] at h3
    exact hr.1.ne h3
  · exact κ.continuousOn_symm.comp_continuous (by fun_prop) fun t => (hδ' _ (hcb t)).1

variable {ψ ψ' : (x : M) → TangentSpace (𝓡 3) x} {n : ℕ} {e : M → EuclideanSpace ℝ (Fin n)}

/-- **The turns of an end**: near an end at the `m`-fold cover of an orbit the pairing of two fields
turns `m` times as often as the second field does with respect to the first one along the orbit. -/
theorem Parametrisation.IsEnd.eventually_hasTurns [T2Space M] [CompactSpace M]
    (hα : Manifold3.IsContactForm o α) {σ : ℤˣ} {C : Set M} {m : ℕ} (h : u.IsEnd α p σ C m)
    (hψ : IsFrameOn α ψ C ∧ ∀ y ∈ C, ContinuousAt (fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M)) y)
    (hψ' : IsFrameOn α ψ' C ∧ ∀ y ∈ C,
      ContinuousAt (fun x => (⟨x, ψ' x⟩ : TangentBundle (𝓡 3) M)) y)
    {w : ℤ} (hw : HasFrameTurns α ψ ψ' C w) (he : ContMDiff (𝓡 3) (𝓡 n) ∞ e)
    (hinj : ∀ x, Function.Injective (diffAt e x)) {W : u.Domain → ℂ}
    (hW : ∀ᶠ z in 𝓝 p, z ≠ p → ContinuousAt W z ∧
      W z = pairingMap α e (u.map z).2 (ψ (u.map z).2) (ψ' (u.map z).2)) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), (∀ t, W (u.endPoint p σ (r, t)) ≠ 0) ∧
      (Continuous fun t => W (u.endPoint p σ (r, t))) ∧
      Circle.HasTurns (fun t => Circle.exp (W (u.endPoint p σ (r, t))).arg) (m * w) := by
  have hC := h.isCompact.isClosed
  obtain ⟨hm, γ, T, c, hγ, hγC, -, hnear⟩ := h
  let G : M → ℂ := fun y => pairingMap α e y (ψ y) (ψ' y)
  have hG : ∀ y ∈ C, ContinuousAt G y := fun y hy =>
    continuousAt_planeMap hα.1 he (f := fun y => y) (hψ.2 y hy) (hψ'.2 y hy)
  have hker : ∀ {φ : (x : M) → TangentSpace (𝓡 3) x}, IsFrameOn α φ C → ∀ y ∈ C,
      GaugeAnalysis.formAt α y (φ y) = 0 := fun {φ} h y hy =>
    (GaugeAnalysis.covector_apply _ _).trans (h y hy).1
  have hG0 : ∀ y ∈ C, G y ≠ 0 := fun y hy h =>
    (planeMap_eq_zero hα (hker hψ.1 y hy) (hker hψ'.1 y hy) (hinj _) h).elim
      (hψ.1 y hy).2 (hψ'.1 y hy).2
  have hV : {q : M × M | q.2 ∈ C → 0 < (G q.1 * starRingEnd ℂ (G q.2)).re} ∈ 𝓝ˢ (diagonal M) := by
    refine mem_nhdsSet_iff_forall.2 fun q (hq : q.1 = q.2) => ?_
    by_cases hy : q.2 ∈ C
    · have h1 : ContinuousAt (fun q : M × M => (G q.1 * starRingEnd ℂ (G q.2)).re) q :=
        Complex.continuous_re.continuousAt.comp
          (((hG _ (hq ▸ hy)).comp continuousAt_fst).mul
            (Complex.continuous_conj.continuousAt.comp ((hG _ hy).comp continuousAt_snd)))
      refine (h1.eventually_const_lt ?_).mono fun q' hq' _ => hq'
      change 0 < (G q.1 * starRingEnd ℂ (G q.2)).re
      rw [hq, Complex.mul_conj, Complex.ofReal_re]
      exact Complex.normSq_pos.2 (hG0 _ hy)
    · exact mem_of_superset ((hC.isOpen_compl.preimage continuous_snd).mem_nhds hy)
        fun q' hq' h => absurd h hq'
  -- the pairing along the orbit
  have hγm : ∀ t, γ t ∈ C := fun t => hγC ▸ mem_range_self t
  obtain ⟨v, hv, hvd⟩ := hw.exists_direction hα hγ hγC
  have hGγ : Continuous fun t => G (γ (c + m * T * t)) := continuous_iff_continuousAt.2 fun t =>
    ContinuousAt.comp (f := fun t => γ (c + m * T * t)) (hG _ (hγm _))
      (hγ.2.1.1.continuous.comp (by fun_prop)).continuousAt
  have h1 : Circle.HasTurns (fun t => Circle.exp (G (γ (c + m * T * t))).arg) (m * w) := by
    refine ((hv.comp_const_add (c / T)).comp_int_mul m).congr_of_ne_neg
      (ContinuousLog.continuousOn_exp_arg.comp_continuous hGγ fun t => hG0 _ (hγm _)) (fun t => ?_)
        fun t h => ?_
    · have h2 : γ (c + m * T * (t + 1)) = γ (c + m * T * t) := by
        rw [mul_add, mul_one, ← add_assoc]
        exact hγ.2.2.1.nat_mul m _
      rw [h2]
    · have h2 : γ (T * (c / T + ((m : ℤ) : ℝ) * t)) = γ (c + m * T * t) := by
        congr 1
        field_simp [hγ.1.ne']
        push_cast
        ring
      have h3 := (hvd (c / T + ((m : ℤ) : ℝ) * t)).planeMap_ne hα (hinj _)
        (norm_nonneg (G (γ (c + m * T * t))))
      rw [h2, ← mul_neg, ← h, Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I] at h3
      exact h3 rfl
  filter_upwards [hnear _ hV, eventually_endPoint σ hW] with r hr hr'
  have hpos : ∀ t, 0 < (W (u.endPoint p σ (r, t)) * starRingEnd ℂ (G (γ (c + m * T * t)))).re :=
    fun t => by
      rw [(hr'.1 t).2]
      exact hr t (hγm _)
  have hW0 : ∀ t, W (u.endPoint p σ (r, t)) ≠ 0 := fun t h => by simpa [h] using hpos t
  have hWc : Continuous fun t => W (u.endPoint p σ (r, t)) := continuous_iff_continuousAt.2 fun t =>
    ContinuousAt.comp (f := fun t => u.endPoint p σ (r, t)) (hr'.1 t).1 hr'.2.continuousAt
  refine ⟨hW0, hWc, h1.congr_of_ne_neg
    (ContinuousLog.continuousOn_exp_arg.comp_continuous hWc hW0) (fun t => ?_) fun t h => ?_⟩
  · have h2 : u.endPoint p σ (r, t + 1) = u.endPoint p σ (r, t) := by
      have h3 : -((σ : ℤ) : ℂ) * (2 * Real.pi * (t + 1) : ℝ) * Complex.I =
          -((σ : ℤ) : ℂ) * (2 * Real.pi * t : ℝ) * Complex.I +
            (-(σ : ℤ) : ℤ) * (2 * Real.pi * Complex.I) := by
        push_cast
        ring
      simp only [Parametrisation.endPoint, h3]
      rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [h2]
  · have h2 := hpos t
    rw [← Complex.norm_mul_exp_arg_mul_I (W _), ← Complex.norm_mul_exp_arg_mul_I (G _),
      ← Circle.coe_exp, ← Circle.coe_exp, h] at h2
    have h3 : ∀ (a b : ℝ) (z : Circle), ((a : ℂ) * -z * starRingEnd ℂ (b * z)).re = -(a * b) := by
      intro a b z
      have h4 : (a : ℂ) * -z * starRingEnd ℂ (b * z) = ((-(a * b) : ℝ) : ℂ) := by
        rw [map_mul, Complex.conj_ofReal]
        have h5 := Complex.mul_conj (z : ℂ)
        rw [Circle.normSq_coe, Complex.ofReal_one] at h5
        push_cast
        linear_combination (-(a : ℂ) * b) * h5
      rw [h4, Complex.ofReal_re]
    rw [h3] at h2
    linarith [mul_nonneg (norm_nonneg (W (u.endPoint p σ (r, t))))
      (norm_nonneg (G (γ (c + m * T * t))))]

end EmbeddedContact
