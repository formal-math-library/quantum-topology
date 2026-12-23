/-
Charts that stay near their links.
-/
import Canon.Lasagna.KhovanovTheory.Proofs.Charts
import Canon.Lasagna.KhovanovTheory.Proofs.GenericRecord

/-!
# Charts near a link

A small shear puts a link in general position, so in every open set that contains a link there is
a chart whose track never leaves it.  In particular a link between two planes has a chart between
them.

## Main results

* `Lasagna.GlTwo.Chart.exists_mem_isOpen`: charts inside an open set.
-/

open scoped Manifold ContDiff
open Set Real Filter Topology

noncomputable section

namespace Lasagna.GlTwo

/-- **A link has charts in every open set that contains it.** -/
theorem Chart.exists_mem_isOpen {L : SpaceLink} {Ω : Set R3} (hΩ : IsOpen Ω)
    (hL : ∀ x ∈ L.2.carrier, x ∈ Ω) : ∃ d : Chart L, ∀ p ∈ d.track.carrier, p.1 ∈ Ω := by
  have hc : Continuous fun q : (ℝ × ℝ) × R3 => Canon.GeneralPosition.shearBy q.1 q.2 := by
    unfold Canon.GeneralPosition.shearBy
    fun_prop
  have hev : ∀ᶠ v in 𝓝 (0 : ℝ × ℝ), ∀ x ∈ L.2.carrier,
      Canon.GeneralPosition.shearBy v x ∈ Ω :=
    L.2.isCompact_carrier.eventually_forall_of_forall_eventually fun x hx =>
      hc.continuousAt.eventually (hΩ.mem_nhds (by
        show Canon.GeneralPosition.shearBy 0 x ∈ Ω
        rw [Canon.GeneralPosition.shearBy_zero]; exact hL x hx))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  obtain ⟨v, hv, hgen⟩ := Canon.GeneralPosition.exists_mem_isGeneric_shearLink L.2.toPeriodOne
    Metric.isOpen_ball ⟨0, Metric.mem_ball_self hδ⟩
  have hsmall : ∀ r ∈ Icc (0 : ℝ) 1, r • v ∈ Metric.ball (0 : ℝ × ℝ) δ := fun r hr => by
    rw [mem_ball_zero_iff] at hv ⊢
    rw [norm_smul, Real.norm_of_nonneg hr.1]
    nlinarith [norm_nonneg v, hr.2, hr.1]
  set M := Canon.GeneralPosition.shearLink L.2.toPeriodOne v
  let S : ℝ × ℝ → Knot.Link (𝓡 3) R3 L.1 := fun w =>
    Knot.Link.ofPeriodOne (Canon.GeneralPosition.shearLink L.2.toPeriodOne w) (Equiv.refl _)
  have hsh : ∀ w (i : Fin L.1) t, S w i t = Canon.GeneralPosition.shearBy w (L.2 i t) :=
    fun w i t => by
      show Canon.GeneralPosition.shearBy w (L.2 i (2 * π * ((2 * π)⁻¹ * t))) = _
      rw [mul_inv_cancel_left₀ (by positivity)]
  set K : Knot.Link (𝓡 3) R3 L.1 := Knot.Link.ofPeriodOne M (Equiv.refl _)
  have hK : K.toPeriodOne.IsGeneric := by
    rw [show K.toPeriodOne = M from Knot.Link.toPeriodOne_ofPeriodOne M]
    exact hgen
  obtain ⟨R, σ, hσ⟩ := exists_record_of_isGeneric hK
  let τ : ℝ → ℝ := fun t => smoothTransition (3 * t - 1)
  have hτ : ContDiff ℝ ∞ τ :=
    smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hτ0 : ∀ t, t ≤ 1 / 3 → τ t = 0 := fun t ht =>
    smoothTransition.zero_of_nonpos (by linarith)
  have hτ1 : ∀ t, 2 / 3 ≤ t → τ t = 1 := fun t ht => smoothTransition.one_of_one_le (by linarith)
  let g : ℝ → Knot.Link (𝓡 3) R3 L.1 := fun t => S (τ t • v)
  let f : L.2.Isotopy K :=
    ⟨g, fun i => Knot.Link.contMDiff_prod_iff_contDiff.2 (by
      show ContDiff ℝ ∞ fun q : ℝ × ℝ => g q.1 i q.2
      simp only [g, hsh]
      have hs : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × R3 => Canon.GeneralPosition.shearBy q.1 q.2 :=
        contDiff_euclidean.2 fun j => by
          fin_cases j <;> simp [Canon.GeneralPosition.shearBy] <;> fun_prop
      exact hs.comp (((hτ.comp contDiff_fst).smul contDiff_const).prodMk
        ((L.2.contDiff i).comp contDiff_snd))),
      ⟨1 / 3, by norm_num, fun t ht => Knot.Link.ext fun i s => by
        show g t i s = L.2 i s
        simp only [g, hsh, hτ0 t ht.le, zero_smul, Canon.GeneralPosition.shearBy_zero]⟩,
      ⟨1 / 3, by norm_num, fun t ht => Knot.Link.ext fun i s => by
        show g t i s = g 1 i s
        simp only [g, hsh, hτ1 t (by linarith), hτ1 1 (by norm_num)]⟩,
      1, fun _ => id, fun i => ⟨contDiff_id, fun t => by simp, fun _ => rfl, fun t => by
        show g 1 i t = S v i t
        simp only [g, hτ1 1 (by norm_num), one_smul]⟩⟩
  refine ⟨⟨R, f.track σ fun i s => ?_, _, f, f.isTrackOf_track _ _⟩, fun p hp => ?_⟩
  · exact hσ i s
  · have hp' : p.1 ∈ (g p.2).carrier := hp
    obtain ⟨i, s, hs⟩ := mem_iUnion.1 hp'
    rw [← hs]
    show g p.2 i s ∈ Ω
    simp only [g, hsh]
    exact hball _ (hsmall _ ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩) _
      (Knot.Link.apply_mem_carrier _ i s)

end Lasagna.GlTwo

end
