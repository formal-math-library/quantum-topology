/-
The ends of a framed surface are made standard by a homotopy.
-/
import Canon.Lemmas.EmbeddedContact.ChernNumber.EndTurns
import Canon.Lemmas.EmbeddedContact.EndHomotopy
import Canon.Lemmas.EmbeddedContact.FrameChoice
import Canon.Lemmas.EmbeddedContact.StandardEnd

/-!
# Standard ends by a homotopy

A punctured surface with ends at closed Reeb orbits is homotopic to one that covers half-cylinders
over these orbits near the punctures.  During the homotopy each end stays near its orbit and far up
or down.

## Main results

* `EmbeddedContact.Parametrisation.IsStandardEnd.isEnd`: a standard end is an end.
* `EmbeddedContact.IsFramedSurface.exists_homotopy_standard`: the homotopy.
-/

universe u

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace EmbeddedContact

variable {M : Type u} {γ : ℝ → M} {T : ℝ}

/-- The half-cylinder over an orbit, read with any angle of the coordinate. -/
theorem halfCylinder_mul_exp (hγ : Function.Periodic γ T) (σ : ℤˣ) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    halfCylinder γ T σ (r * Complex.exp (θ * Complex.I)) =
      (-((σ : ℤ) : ℝ) * T * Real.log r / (2 * Real.pi),
        γ (-((σ : ℤ) : ℝ) * T * θ / (2 * Real.pi))) := by
  unfold halfCylinder
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg hr.le, Complex.arg_real_mul _ hr, Complex.arg_exp_mul_I,
    ← self_sub_toIocDiv_zsmul]
  refine congrArg _ (Eq.trans (congrArg γ ?_)
    (hγ.int_mul ((σ : ℤ) * toIocDiv Real.two_pi_pos (-Real.pi) θ) _))
  rw [zsmul_eq_mul]
  push_cast
  field_simp
  ring

variable [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The half-cylinder over a smooth orbit is smooth off its end. -/
theorem contMDiffAt_halfCylinder (hγ : Function.Periodic γ T)
    (hs : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ) (σ : ℤˣ) {ζ : ℂ} (hζ : ζ ≠ 0) :
    ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (halfCylinder γ T σ) ζ := by
  have hsl : ∀ᶠ η in 𝓝 ζ, η / ζ ∈ Complex.slitPlane :=
    (continuousAt_id.div_const ζ).eventually_mem (Complex.isOpen_slitPlane.mem_nhds (by
      simp [div_self hζ]))
  have h : halfCylinder γ T σ =ᶠ[𝓝 ζ] fun η =>
      (-((σ : ℤ) : ℝ) * T * Real.log ‖η‖ / (2 * Real.pi),
        γ (-((σ : ℤ) : ℝ) * T * ((Complex.log (η / ζ)).im + ζ.arg) / (2 * Real.pi))) := by
    filter_upwards [hsl] with η hη
    have h0 : η ≠ 0 := fun e => by simp [e] at hη
    have he : η = ‖η‖ * Complex.exp (((Complex.log (η / ζ)).im + ζ.arg : ℝ) * Complex.I) := by
      have h1 : (‖η‖ : ℂ) = ‖η / ζ‖ * ‖ζ‖ := by
        rw [← Complex.ofReal_mul, ← norm_mul, div_mul_cancel₀ _ hζ]
      rw [Complex.log_im, Complex.ofReal_add, add_mul, Complex.exp_add, h1, mul_mul_mul_comm,
        Complex.norm_mul_exp_arg_mul_I, Complex.norm_mul_exp_arg_mul_I, div_mul_cancel₀ _ hζ]
    conv_lhs => rw [he]
    exact halfCylinder_mul_exp hγ σ (norm_pos_iff.2 h0) _
  refine ContMDiffAt.congr_of_eventuallyEq ?_ h
  have h1 : ContDiffAt ℝ ∞ (fun η : ℂ => Complex.log (η / ζ)) ζ :=
    ((Complex.contDiffAt_log (by simp [div_self hζ])).restrict_scalars ℝ).comp ζ
      (contDiffAt_id.div_const ζ)
  have h2 : ContDiffAt ℝ ∞ (fun η : ℂ =>
      -((σ : ℤ) : ℝ) * T * ((Complex.log (η / ζ)).im + ζ.arg) / (2 * Real.pi)) ζ :=
    (contDiffAt_const.mul ((Complex.imCLM.contDiff.contDiffAt.comp ζ h1).add
      contDiffAt_const)).div_const _
  exact ((contDiffAt_const.mul ((contDiffAt_norm ℝ hζ).log
    (norm_ne_zero_iff.2 hζ))).div_const _).contMDiffAt.prodMk
      (hs.contMDiffAt.comp ζ h2.contMDiffAt)

/-- A closed orbit parametrised from another point. -/
theorem isReebOrbit_shift [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
    {o : Manifold.Orientation (𝓡 3) M} {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (hα : Manifold3.IsContactForm o α) (hγ : Manifold3.IsReebOrbit α γ T) (c : ℝ) :
    Manifold3.IsReebOrbit α (fun t => γ (t + c)) T := by
  have hlt : ∀ s ∈ Ico 0 T, ∀ t ∈ Ico 0 T, γ (s + c) = γ (t + c) → ¬ s < t :=
    fun s hs t ht h hst => by
      have h1 := Manifold3.Reeb.period_le hγ (sub_pos.2 hst) fun x => by
        have h2 := Manifold3.Reeb.trajectory_add_eq hα hγ.2.1 hγ.2.1 h (x - (s + c))
        rw [add_sub_cancel] at h2
        rw [h2]
        congr 1
        ring
      linarith [hs.1, ht.2]
  exact ⟨hγ.1, Manifold3.Reeb.isReebTrajectory_shift hγ.2.1 c,
    fun t => (congrArg γ (add_right_comm t T c)).trans (hγ.2.2.1 _),
    fun s hs t ht h => le_antisymm (not_lt.1 (hlt t ht s hs h.symm)) (not_lt.1 (hlt s hs t ht h))⟩

namespace Parametrisation

variable {u : Parametrisation M} {p : u.Domain} {σ : ℤˣ} {C : Set M} {m : ℕ}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- The coordinate of the points on small circles about a puncture. -/
theorem eventually_chartAt_endPoint (u : Parametrisation M) (p : u.Domain) (σ : ℤˣ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ t : ℝ, chartAt ℂ p (u.endPoint p σ (r, t)) - chartAt ℂ p p =
      r * Complex.exp ((-((σ : ℤ) : ℝ) * (2 * Real.pi * t) : ℝ) * Complex.I) := by
  obtain ⟨δ, hδ, hδ'⟩ := Metric.isOpen_iff.1 (chartAt ℂ p).open_target _
    ((chartAt ℂ p).map_source (mem_chart_source ℂ p))
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr t
  have h : -((σ : ℤ) : ℂ) * (2 * Real.pi * t : ℝ) =
      ((-((σ : ℤ) : ℝ) * (2 * Real.pi * t) : ℝ) : ℂ) := by
    push_cast
    ring
  unfold endPoint
  rw [h, (chartAt ℂ p).right_inv (hδ' _), add_sub_cancel_left]
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I,
    mul_one, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
  exact hr.2

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- A point near a puncture lies on a circle about it, at the angle of its coordinate. -/
theorem endPoint_norm_arg {z : u.Domain} (hz : z ∈ (chartAt ℂ p).source) (σ : ℤˣ) :
    u.endPoint p σ (‖chartAt ℂ p z - chartAt ℂ p p‖,
      -((σ : ℤ) : ℝ) * (chartAt ℂ p z - chartAt ℂ p p).arg / (2 * Real.pi)) = z := by
  unfold endPoint
  have hσ : ((σ : ℤ) : ℂ) * ((σ : ℤ) : ℂ) = 1 := by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
  have h : -((σ : ℤ) : ℂ) * (2 * Real.pi * (-((σ : ℤ) : ℝ) *
      (chartAt ℂ p z - chartAt ℂ p p).arg / (2 * Real.pi)) : ℝ) =
        (chartAt ℂ p z - chartAt ℂ p p).arg := by
    rw [mul_div_cancel₀ _ Real.two_pi_pos.ne']
    push_cast
    linear_combination ((chartAt ℂ p z - chartAt ℂ p p).arg : ℂ) * hσ
  rw [h, Complex.norm_mul_exp_arg_mul_I, add_sub_cancel, (chartAt ℂ p).left_inv hz]

variable [IsManifold (𝓡 3) ∞ M]

/-- **A standard end is an end.** -/
theorem IsStandardEnd.isEnd (h : u.IsStandardEnd α p σ C m) : u.IsEnd α p σ C m := by
  obtain ⟨hm, γ, T, hγ, rfl, h⟩ := h
  have hσ : ((σ : ℤ) : ℝ) * ((σ : ℤ) : ℝ) = 1 := by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
  have hE : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ t : ℝ,
      u.map (u.endPoint p σ (r, t)) =
        (-((σ : ℤ) : ℝ) * T * (m * Real.log r) / (2 * Real.pi), γ (m * T * t)) := by
    filter_upwards [eventually_endPoint σ (eventually_nhdsWithin_iff.1 h),
      eventually_chartAt_endPoint u p σ, self_mem_nhdsWithin] with r h1 h2 hr t
    have e : ((r : ℂ) * Complex.exp ((-((σ : ℤ) : ℝ) * (2 * Real.pi * t) : ℝ) * Complex.I)) ^ m =
        (r ^ m : ℝ) * Complex.exp ((m * (-((σ : ℤ) : ℝ) * (2 * Real.pi * t)) : ℝ) * Complex.I) := by
      rw [mul_pow, ← Complex.exp_nat_mul]
      push_cast
      ring_nf
    rw [h1.1 t, h2 t, e, halfCylinder_mul_exp hγ.2.2.1 σ (pow_pos hr m), Real.log_pow]
    refine congrArg _ (congrArg γ ((div_eq_iff Real.two_pi_pos.ne').2 ?_))
    linear_combination (m * T * t * (2 * Real.pi)) * hσ
  refine ⟨hm, γ, T, 0, hγ, rfl, ?_, fun W hW => hE.mono fun r hr t => ?_⟩
  · refine Tendsto.congr' ((hE.prod_inl ⊤).mono fun q hq => ?_) (tendsto_neg_atBot_atTop.comp
      ((Real.tendsto_log_nhdsGT_zero.comp tendsto_fst).const_mul_atBot
        (div_pos (mul_pos hγ.1 (Nat.cast_pos.2 hm)) Real.two_pi_pos)))
    have e : u.map (u.endPoint p σ q) = _ := hq q.2
    simp only [Function.comp_apply, e]
    linear_combination (T * m / (2 * Real.pi) * Real.log q.1) * hσ
  · rw [hr t, zero_add]
    exact subset_of_mem_nhdsSet hW rfl

variable [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}

/-- **The half-cylinder near an end**: near a puncture the surface is close to a standard end. -/
theorem IsEnd.exists_standard [IsManifold 𝓘(ℝ, ℂ) ∞ u.Domain]
    (hα : Manifold3.IsContactForm o α) (h : u.IsEnd α p σ C m) :
    ∃ n : u.Domain → ℝ × M, (u.withMap n).IsStandardEnd α p σ C m ∧
      (∀ᶠ z in 𝓝[≠] p, ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ n z) ∧
      Tendsto (fun z => ((u.map z).2, (n z).2)) (𝓝[≠] p) (𝓝ˢ (diagonal M)) := by
  obtain ⟨hm, γ, T, c, hγ, rfl, -, h⟩ := h
  have hγ' := isReebOrbit_shift hα hγ c
  have hκ : ∀ᶠ z in 𝓝[≠] p, z ∈ (chartAt ℂ p).source ∧ chartAt ℂ p z - chartAt ℂ p p ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (chart_source_mem_nhds ℂ p)] with z hzp hz
    exact ⟨hz, sub_ne_zero.2 fun e => hzp ((chartAt ℂ p).injOn hz (mem_chart_source ℂ p) e)⟩
  refine ⟨fun z => halfCylinder (fun t => γ (t + c)) T σ ((chartAt ℂ p z - chartAt ℂ p p) ^ m),
    ⟨hm, _, T, hγ', ?_, .of_forall fun z => rfl⟩, ?_, fun W hW => mem_map.2 ?_⟩
  · exact (Equiv.addRight c).surjective.range_comp γ
  · filter_upwards [hκ] with z hz
    have h1 : ContDiff ℝ ∞ fun ζ : ℂ => (ζ - chartAt ℂ p p) ^ m := by fun_prop
    have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (chartAt ℂ p) z := contMDiffAt_extChartAt' hz.1
    exact ContMDiffAt.comp z (contMDiffAt_halfCylinder hγ'.2.2.1
      (Manifold3.Reeb.contMDiff_trajectory hα hγ'.2.1) σ (pow_ne_zero m hz.2))
        (h1.contMDiff.contMDiffAt.comp z h2)
  · have hr : Tendsto (fun z => ‖chartAt ℂ p z - chartAt ℂ p p‖) (𝓝[≠] p) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, hκ.mono fun z hz => norm_pos_iff.2 hz.2⟩
      have h1 := (((chartAt ℂ p).continuousAt (mem_chart_source ℂ p)).sub
        (continuousAt_const (y := chartAt ℂ p p))).norm
      simpa using h1.tendsto.mono_left nhdsWithin_le_nhds
    filter_upwards [hκ, hr.eventually (h W hW)] with z hz h1
    have h2 := h1 (-((σ : ℤ) : ℝ) * (chartAt ℂ p z - chartAt ℂ p p).arg / (2 * Real.pi))
    rw [endPoint_norm_arg hz.1] at h2
    have h3 : (chartAt ℂ p z - chartAt ℂ p p) ^ m = (‖chartAt ℂ p z - chartAt ℂ p p‖ ^ m : ℝ) *
        Complex.exp ((m * (chartAt ℂ p z - chartAt ℂ p p).arg : ℝ) * Complex.I) := by
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (chartAt ℂ p z - chartAt ℂ p p), mul_pow,
        ← Complex.exp_nat_mul]
      push_cast
      ring_nf
    rw [mem_preimage, h3, halfCylinder_mul_exp hγ'.2.2.1 σ (pow_pos (norm_pos_iff.2 hz.2) m)]
    convert h2 using 3
    ring

end Parametrisation

variable [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {ψ : (x : M) → TangentSpace (𝓡 3) x}
  {u : Parametrisation M}

/-- **The ends of a framed surface are made standard** by a homotopy that keeps the ends near their
orbits. -/
theorem IsFramedSurface.exists_homotopy_standard [T2Space M] [CompactSpace M]
    (hα : Manifold3.IsContactForm o α) (hu : IsFramedSurface α ψ u) :
    ∃ U : ℝ × u.Domain → ℝ × M,
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ U (univ ×ˢ u.interior) ∧
      (∀ z ∈ u.interior, U (0, z) = u.map z) ∧
      ∀ p ∈ u.punctures, ∀ σ C m, u.IsEnd α p σ C m →
        (u.withMap fun z => U (1, z)).IsStandardEnd α p σ C m ∧
        (u.withMap fun z => U (1, z)).IsEnd α p σ C m ∧
        ∀ (R : ℝ), ∀ O ∈ 𝓝ˢ C, ∀ᶠ z in 𝓝[≠] p, ∀ t ∈ Icc (0 : ℝ) 1,
          R < ((σ : ℤ) : ℝ) * (U (t, z)).1 ∧ (U (t, z)).2 ∈ O := by
  obtain ⟨hman, hcomp, hT2, hsm, hend⟩ := hu
  choose! σ C m hend using hend
  have hn := fun p hp => (hend p hp).1.exists_standard hα
  have : Nonempty (u.Domain → ℝ × M) := ⟨u.map⟩
  choose! n hn hs hW using hn
  obtain ⟨U, hU, hU0, hU1⟩ := Parametrisation.exists_homotopy hsm hs hW
  refine ⟨U, hU, fun z _ => hU0 z, fun p hp σ' C' m' h => ?_⟩
  obtain ⟨rfl, rfl, rfl⟩ := (hend p hp).1.unique h
  obtain ⟨h1, h2, h3⟩ := hU1 p hp
  have hst : (u.withMap fun z => U (1, z)).IsStandardEnd α p (σ p) (C p) (m p) := by
    obtain ⟨hm, γ, T, hγ, hC, he⟩ := hn p hp
    exact ⟨hm, γ, T, hγ, hC, by filter_upwards [he, h1] with z h4 h5 using h5.trans h4⟩
  refine ⟨hst, hst.isEnd, fun R O hO => ?_⟩
  filter_upwards [(hend p hp).1.eventually_homotopy (tendsto_atTop.2 fun R =>
    eventually_nhdsWithin_iff.2 (((hn p hp).isEnd.eventually_height R).mono
      fun z hz h => (hz h).le)) h2 h3 R hO] with z hz t _ using hz t

end EmbeddedContact
