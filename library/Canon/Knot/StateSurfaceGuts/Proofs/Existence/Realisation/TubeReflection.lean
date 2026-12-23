/-
A glued tube in an oriented manifold does not come back reflected.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Realisation.ReflectingTube
import Canon.Lemmas.SkeinStructure.Guts.GluedCylinders
import Canon.Lemmas.TopManifold.DomainImage

/-!
# Tubes and reflections

A tube `D² × ℝ` that repeats after a reflection of the disc, and is injective on one period, holds
an open reflecting tube, which an oriented 3-manifold does not have.

## Main results

* `SkeinStructure.Guts.false_of_reflection`.
-/

open Set Metric Topology ComplexConjugate

noncomputable section

namespace SkeinStructure.Guts

/-- **A tube in an oriented 3-manifold does not come back by a reflection.** -/
theorem false_of_reflection {X : Type} [TopologicalSpace X]
    (hX : TopManifold.IsTopologicalManifold 3 X) (o : Nonempty (TopManifold.Orientation 3 X))
    {h : closedBall (0 : ℂ) 1 × ℝ → X} (hc : Continuous h) {G : ℂ ≃ₗᵢ[ℝ] ℂ} {η : ℂ}
    (hη : ‖η‖ = 1) (hG : ∀ w, G w = η ^ 2 * conj w)
    (hper : ∀ z t, h (z, t + 1) = h (discAct G z, t))
    (hinj : InjOn h {p | p.2 ∈ Ico (0 : ℝ) 1}) : False := by
  have hpos : ∀ w : ℂ, (0 : ℝ) < 1 + ‖w‖ := fun w => by linarith [norm_nonneg w]
  let g : ℂ → closedBall (0 : ℂ) 1 := fun w => ⟨η * (((1 + ‖w‖)⁻¹ : ℝ) * w), by
    rw [mem_closedBall_zero_iff, norm_mul, norm_mul, hη, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.2 (hpos w).le), inv_mul_le_iff₀ (hpos w)]
    linarith⟩
  have hgc : Continuous g := by
    refine Continuous.subtype_mk (continuous_const.mul ((Complex.continuous_ofReal.comp ?_).mul
      continuous_id)) _
    exact (continuous_const.add continuous_norm).inv₀ fun w => (hpos w).ne'
  have hgi : Function.Injective g := fun w w' e => by
    have h1 := mul_left_cancel₀ (norm_ne_zero_iff.1 (by rw [hη]; exact one_ne_zero))
      (congrArg Subtype.val e)
    have h2 : (1 + ‖w‖)⁻¹ * ‖w‖ = (1 + ‖w'‖)⁻¹ * ‖w'‖ := by
      have := congrArg (fun v : ℂ => ‖v‖) h1
      simpa only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (hpos _).le)]
        using this
    have h3 : ‖w‖ = ‖w'‖ := by
      have := hpos w
      have := hpos w'
      field_simp at h2
      linarith
    rw [h3] at h1
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (inv_ne_zero (hpos w').ne')) h1
  have hgG : ∀ w, discAct G (g w) = g (conj w) := fun w => Subtype.ext <| by
    have h1 : η * conj η = 1 := by rw [Complex.mul_conj', hη]; norm_num
    show G (η * ((((1 + ‖w‖)⁻¹ : ℝ) : ℂ) * w)) =
      η * ((((1 + ‖conj w‖)⁻¹ : ℝ) : ℂ) * conj w)
    rw [hG, map_mul, map_mul, Complex.conj_ofReal, Complex.norm_conj]
    linear_combination (η * ((((1 + ‖w‖)⁻¹ : ℝ) : ℂ) * conj w)) * h1
  refine TopManifold.false_of_reflecting_tube hX o (fun p => h (g p.1, p.2))
    (fun w t => by rw [hper, hgG]) fun a => ?_
  set U : Set (ℂ × ℝ) := {p | p.2 ∈ Ioo a (a + 1)} with hU
  have hUo : IsOpen U := isOpen_Ioo.preimage continuous_snd
  have hcont : Continuous fun p : ℂ × ℝ => h (g p.1, p.2) :=
    hc.comp ((hgc.comp continuous_fst).prodMk continuous_snd)
  have hUi : InjOn (fun p : ℂ × ℝ => h (g p.1, p.2)) U := fun p hp q hq e => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj (injOn_window_of_periodic hper hinj a
      (x₁ := (g p.1, p.2)) ⟨hp.1.le, hp.2⟩ (x₂ := (g q.1, q.2)) ⟨hq.1.le, hq.2⟩ e)
    exact Prod.ext (hgi h1) h2
  refine .of_continuous_injective_isOpenMap (hcont.comp continuous_subtype_val)
    (fun p q e => Subtype.ext (hUi p.2 q.2 e)) fun S hS => ?_
  obtain ⟨V, hV, rfl⟩ := hS
  let c : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℂ × ℝ := ContinuousLinearEquiv.ofFinrankEq (by simp)
  have hopen := (TopManifold.isOpen_image_and_exists_chart_of_injOn hX
    ((hV.inter hUo).preimage c.continuous) (f := fun v => h (g (c v).1, (c v).2))
    (hcont.comp c.continuous).continuousOn
    fun v hv v' hv' e => c.injective (hUi hv.2 hv'.2 e)).1
  convert hopen using 1
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine ⟨c.symm p, ?_, by simp⟩
    rw [mem_preimage, c.apply_symm_apply]
    exact ⟨hp, p.2⟩
  · rintro ⟨v, ⟨hv, hv'⟩, rfl⟩
    exact ⟨⟨c v, hv'⟩, hv, rfl⟩

end SkeinStructure.Guts

end
