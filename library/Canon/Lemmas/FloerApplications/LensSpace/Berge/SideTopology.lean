/-
The topology of the upper open side.
-/
import Canon.Lemmas.FloerApplications.LensSpace.Berge.ChordComplement
import Canon.Lemmas.FloerApplications.LensSpace.Berge.SideModel

/-!
# The topology of the upper open side

The upper open side of the simple knot is the open solid torus without an arc, hence without a
chord: it is path connected with free fundamental group of rank two, and a meridian of the knot
over the middle of the arc is primitive in it.

## Main results

* `FarFloer.LensBerge.Datum.isPathConnected_upperSide`: it is path connected.
* `FarFloer.LensBerge.Datum.nonempty_freeGroup_mulEquiv_upperSide`: its group is free of rank two.
* `FarFloer.LensBerge.Datum.isPrimitiveElement_meridian`: the meridian is primitive.
-/

open Set Metric Real Topology
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace FarFloer.LensBerge.Datum

variable (d : Datum) {L : Type} [TopologicalSpace L]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) L] [IsManifold (𝓡 3) ∞ L]
  {oL : Manifold.Orientation (𝓡 3) L} (π' : Projection d.p d.q oL)

/-- The upper open side as the solid torus without a chord. -/
theorem exists_homeomorph_chordSpace :
    ∃ e : d.upperSide π' ≃ₜ ChordSpace, ∀ (x : d.upperSide π') (c : ℂ × Circle),
      ‖c.1‖ < 1 → (x : L) = π'.solidCoords c →
        (e x : ℂ × Circle) = (straighten d.riseB (2 * π / 3) arcRadius chordRadius c.1, c.2) := by
  obtain ⟨e, he⟩ := d.exists_homeomorph_upperSide_straighten π'
    (c₁ := 2 * π / 3) ⟨by positivity, by linarith [pi_pos]⟩ isArcRadius_chordRadius
  have hset : polarArcComplement (2 * π / 3) chordRadius =
      {p : ℂ × Circle | ‖p.1‖ < 1 ∧ ¬(chordCoord p.1 = 1 / 2 ∧ p.2 = 1)} :=
    Set.ext fun p => and_congr_right fun hp => not_congr <|
      and_comm.trans (and_congr_left' (chordCoord_eq_half_iff hp).symm)
  exact ⟨e.trans (Homeomorph.setCongr hset), fun x c hc hx => he x c hc hx⟩

/-- The upper open side is path connected. -/
theorem isPathConnected_upperSide : IsPathConnected (d.upperSide π') := by
  obtain ⟨e, -⟩ := d.exists_homeomorph_chordSpace π'
  have := pathConnectedSpace_chordSpace
  exact isPathConnected_iff_pathConnectedSpace.2
    (e.symm.surjective.pathConnectedSpace e.symm.continuous)

/-- The fundamental group of the upper open side is free of rank two at every point. -/
theorem nonempty_freeGroup_mulEquiv_upperSide (x : d.upperSide π') :
    Nonempty (FreeGroup (Fin 2) ≃* FundamentalGroup (d.upperSide π') x) := by
  obtain ⟨e, -⟩ := d.exists_homeomorph_chordSpace π'
  obtain ⟨f⟩ := nonempty_freeGroup_mulEquiv (e x)
  exact ⟨f.trans (FundamentalGroup.mulEquivOfHomotopyEquiv e.toHomotopyEquiv x).symm⟩

/-- A meridian of the knot over the middle of the arc is primitive in the upper open side. -/
theorem isPrimitiveElement_meridian {r : ℝ} (hr : 0 < r) (hr' : r < 1 / 2)
    (hinj : ∀ w : ℂ, 0 < ‖w‖ → ‖w‖ ≤ r → π' (d.chart (π / 2, w)) ∉ d.knotSet π'.toFun)
    (φ : ℝ) {x : d.upperSide π'} (γ : Path x x)
    (hγ : ∀ s : I, (γ s : L) = π' (d.chart (π / 2,
      (r : ℂ) * Complex.exp (((φ - 2 * π * s : ℝ) : ℂ) * Complex.I)))) :
    IsFreeGroup.IsPrimitiveElement
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) := by
  have hp : (0 : ℝ) < d.p := by exact_mod_cast d.p_pos
  set ε := min r (1 / d.p) with hεdef
  have hε : 0 < ε := lt_min hr (by positivity)
  have hεp : d.p * ε ≤ 1 := by
    rw [mul_comm, ← le_div_iff₀ hp]
    exact min_le_right _ _
  refine d.isPrimitiveElement_meridian_of_radius π' hr hr' hε (min_le_left _ _) hinj φ ?_ γ hγ
  intro x γ hγ
  obtain ⟨e, he⟩ := d.exists_homeomorph_chordSpace π'
  let E : FundamentalGroup (d.upperSide π') x ≃* FundamentalGroup ChordSpace (e x) :=
    FundamentalGroup.mulEquivOfHomotopyEquiv e.toHomotopyEquiv x
  suffices h : IsFreeGroup.IsPrimitiveElement
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ.map e.continuous))) by
    obtain ⟨ι, B, i, hB⟩ := h
    refine ⟨ι, B.map E.symm, i, ?_⟩
    change E.symm (B i) = _
    rw [hB, E.symm_apply_eq]
    rfl
  let ψ : I → ℝ := fun s => φ - 2 * π * s
  have hw : ∀ s : I, ‖(ε : ℂ) * Complex.exp ((ψ s : ℂ) * Complex.I)‖ < 1 / 2 := fun s => by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hε.le]
    exact (min_le_left _ _).trans_lt hr'
  have hre : ∀ s, ((ε : ℂ) * Complex.exp ((ψ s : ℂ) * Complex.I)).re = ε * cos (ψ s) := fun s => by
    simp [Complex.exp_ofReal_mul_I_re]
  have him : ∀ s, ((ε : ℂ) * Complex.exp ((ψ s : ℂ) * Complex.I)).im = ε * sin (ψ s) := fun s => by
    simp [Complex.exp_ofReal_mul_I_im]
  have hx : ∀ s : I, ε * cos (ψ s) ∈ Ioo (-(1 / 2)) (1 / 2) := fun s =>
    abs_lt.1 ((hre s ▸ Complex.abs_re_le_norm _ : |ε * cos (ψ s)| ≤ _).trans_lt (hw s))
  let c : I → ℂ := fun s => (radius (1 / 2 + ε * cos (ψ s)) : ℂ) * Complex.exp
    (((d.riseB * turn (π / 2) - d.q * (ε * sin (ψ s)) : ℝ) : ℂ) * Complex.I)
  have hc : ∀ s, ‖c s‖ < 1 := fun s => by
    simp only [c, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (radius_nonneg _)]
    calc radius (1 / 2 + ε * cos (ψ s)) < radius 0 :=
          radius_lt_radius (by norm_num) (by linarith [(hx s).1]) (by linarith [(hx s).2])
      _ = 1 := by simp [radius, radiusW, radiusZ]
  have hval : ∀ s, (e (γ s) : ℂ × Circle) =
      (straighten d.riseB (2 * π / 3) arcRadius chordRadius (c s),
        Circle.exp (d.p * (ε * sin (ψ s)))) :=
    fun s => he (γ s) (c s, Circle.exp (d.p * (ε * sin (ψ s)))) (hc s) (by
      rw [hγ s, d.proj_chart_pi_div_two π' (hw s), hre, him])
  have hside : ∀ s : I, sin (ψ s) = 0 →
      (0 < cos (ψ s) → chordCoord (e (γ s)).1.1 < 1 / 2) ∧
      (cos (ψ s) < 0 → 1 / 2 < chordCoord (e (γ s)).1.1) := fun s h => by
    obtain ⟨ρ, h1, h2, h3⟩ :=
      d.straighten_meridian_radius (c₁ := 2 * π / 3) isArcRadius_chordRadius (hx s)
    have hcos := half_le_cos (Ioo_subset_Icc_self turn_pi_div_two_mem)
    have hb : chordRadius (turn (π / 2)) * cos (2 * π / 3 * (turn (π / 2) - 1 / 2)) = 1 / 2 := by
      rw [chordRadius, div_mul_eq_mul_div, one_mul, mul_comm 2 (cos _), ← div_div,
        div_self (by linarith)]
    simp only [hval, c, h, mul_zero, sub_zero, h1, chordCoord_mul_exp,
      show 2 * π / 3 * turn (π / 2) - π / 3 = 2 * π / 3 * (turn (π / 2) - 1 / 2) by ring]
    have h0 : 0 < cos (2 * π / 3 * (turn (π / 2) - 1 / 2)) := by linarith
    exact ⟨fun hc => (mul_lt_mul_of_pos_right (h2 (mul_pos hε hc)) h0).trans_eq hb,
      fun hc => hb.symm.trans_lt (mul_lt_mul_of_pos_right (h3 (mul_neg_of_pos_of_neg hε hc)) h0)⟩
  refine FarFloer.LensBerge.isPrimitiveElement_of_meridian _ φ
    (Y := fun s => d.p * (ε * sin (ψ s))) (fun s => ?_) (fun s => congrArg Prod.snd (hval s))
    (fun s => ?_) (fun s h => ?_) (fun s h => (hside s h).1) (fun s h => (hside s h).2)
  · rw [abs_mul, abs_mul, abs_of_pos hp, abs_of_pos hε, ← mul_assoc]
    exact ((mul_le_of_le_one_right (by positivity) (abs_sin_le_one _)).trans hεp).trans_lt
      (by linarith [pi_gt_three])
  · rw [show d.p * (ε * sin (ψ s)) * sin (φ - 2 * π * s) = d.p * ε * sin (ψ s) ^ 2 by
      simp only [ψ]; ring]
    positivity
  · simpa [hε.ne', hp.ne', ψ, d.p_pos.ne'] using h

end FarFloer.LensBerge.Datum

end
