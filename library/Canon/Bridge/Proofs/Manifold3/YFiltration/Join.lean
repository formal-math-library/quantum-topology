import Canon.Bridge.Proofs.Manifold3.YFiltration.Flip

/-!
# The two filtrations from a straight move of the mirrored cores

The turned cores of the flat Y-clasper move to the mirrored cores off the three lines, and their
images in space then move straight to the six standard curves.  The two moves, joined smoothly,
give the isotopy which makes the two filtrations by Y-graphs agree, as soon as the straight move
stays an embedded link inside the handlebody.

## Main definitions and results

* `Clasper.straightFamily`: the straight move.
* `Clasper.range_targetCurve`: it ends at the six standard curves.
* `Clasper.map_yFiltration_eq_of_straightFamily`: the two filtrations agree.
-/

open Real Set Function
open scoped ContDiff

noncomputable section

attribute [-simp] Complex.ofReal_sin Complex.ofReal_cos

namespace Clasper

/-- The straight move from the images in space of the mirrored cores to the standard curves. -/
def straightFamily (c : Bool × Fin 3) (u t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (1 - u) • spaceMap (mirroredCore c t) + u • targetCurve c t

/-- The change of coordinates to space is the straightening undone, after an affine change of
the height. -/
theorem spaceMap_eq (p : ℝ × ℂ) :
    spaceMap p = yGraphUnstraighten (heightMap (fun h => 5 / 7 * h + 10 / 3) p) := by
  have e : lineFactor p.1 = axisFactor (5 / 7 * p.1 + 10 / 3) := by
    rw [lineFactor, axisFactor, show 5 / 7 * p.1 + 10 / 3 - 7 / 3 = 5 / 7 * p.1 + 1 by ring]
  refine PiLp.ext fun i => ?_
  show _ = ((5 / 7 * p.1 + 10 / 3) + 2 * ((starRingEnd ℂ) (slotDir i) *
    ((straightFactor (5 / 7 * p.1 + 10 / 3))⁻¹ * p.2)).re) / 3
  rw [show ((starRingEnd ℂ) (slotDir i) * ((straightFactor (5 / 7 * p.1 + 10 / 3))⁻¹ * p.2)) =
    5 / 26 * p.2 * lineFactor p.1 * (starRingEnd ℂ) (slotDir i) by
      rw [e, straightFactor, inv_div]; ring]
  simp [spaceMap]
  ring

/-- A point of the circle with given coordinates. -/
private theorem exists_cos_sin {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) :
    ∃ t, cos t = a ∧ sin t = b := by
  have hn : ‖(⟨a, b⟩ : ℂ)‖ = 1 := by
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, Complex.sq_norm,
      Complex.normSq_mk]
    linarith
  refine ⟨Complex.arg ⟨a, b⟩, ?_, ?_⟩
  · rw [Complex.cos_arg (fun h0 => by simp [h0] at hn), hn, div_one]
  · rw [Complex.sin_arg, hn, div_one]

/-- The target curves run over the six standard curves. -/
theorem range_targetCurve (c : Bool × Fin 3) :
    range (targetCurve c) = Canon.yGraphComponent c := by
  obtain ⟨b, j⟩ := c
  refine Subset.antisymm ?_ fun p hp => ?_
  · rintro _ ⟨t, rfl⟩
    have h := sin_sq_add_cos_sq t
    cases b <;> fin_cases j <;> simp [targetCurve, Canon.yGraphComponent] <;> grind
  · cases b
    · obtain ⟨h1, h2⟩ := hp
      obtain ⟨t, hc, hs⟩ := exists_cos_sin (a := 15 / 17 * (p j / 2) + 8 / 17 * p (j + 1))
        (b := -(8 / 17) * (p j / 2) + 15 / 17 * p (j + 1)) (by linear_combination h1)
      refine ⟨t, PiLp.ext fun i => ?_⟩
      fin_cases j <;> fin_cases i <;> simp [targetCurve, hc, hs] at h2 ⊢ <;> linarith
    · obtain ⟨h1, h2⟩ := hp
      obtain ⟨t, hc, hs⟩ := exists_cos_sin (a := 2 * (2 - p j)) (b := -2 * p (j + 2))
        (by linear_combination 4 * h1)
      refine ⟨t, PiLp.ext fun i => ?_⟩
      fin_cases j <;> fin_cases i <;> simp [targetCurve, hc, hs] at h2 ⊢ <;> linarith

/-- The target curves are smooth. -/
theorem contDiff_targetCurve (c : Bool × Fin 3) : ContDiff ℝ ∞ (targetCurve c) := by
  rw [contDiff_piLp]
  intro i
  obtain ⟨b, j⟩ := c
  cases b <;> simp only [targetCurve] <;> split_ifs <;> fun_prop

/-- The target curves have period `2π`. -/
theorem periodic_targetCurve (c : Bool × Fin 3) : Periodic (targetCurve c) (2 * π) := fun t => by
  obtain ⟨b, j⟩ := c
  cases b <;> simp [targetCurve]

/-! ### The joined move -/

/-- The turn in the first half of the time, then the straight move in the second, both slowed
down smoothly at their ends. -/
private def joinedFamily (c : Bool × Fin 3) (u t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (1 - smoothTransition (2 * u - 1)) •
      spaceMap (turnedFamily c (smoothTransition (2 * u)) (2 * π * t)) +
    smoothTransition (2 * u - 1) • targetCurve c (2 * π * t)

private theorem joinedFamily_cases (c : Bool × Fin 3) (u : ℝ) :
    (joinedFamily c u = fun t =>
        spaceMap (turnedFamily c (smoothTransition (2 * u)) (2 * π * t))) ∨
      joinedFamily c u = fun t => straightFamily c (smoothTransition (2 * u - 1)) (2 * π * t) := by
  rcases le_total u (1 / 2) with h | h
  · refine Or.inl (funext fun t => ?_)
    rw [joinedFamily, smoothTransition.zero_of_nonpos (by linarith)]
    simp
  · refine Or.inr (funext fun t => ?_)
    rw [joinedFamily, smoothTransition.one_of_one_le (show 1 ≤ 2 * u by linarith),
      turnedFamily_one, straightFamily]

private theorem exists_int_of_exp_eq {s t : ℝ}
    (h : Circle.exp (2 * π * s) = Circle.exp (2 * π * t)) : ∃ k : ℤ, t = s + k := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h.symm
  refine ⟨m, mul_left_cancel₀ two_pi_pos.ne' ?_⟩
  rw [hm]
  ring

/-- **The two filtrations agree once the straight move is an isotopy in the handlebody.** -/
theorem map_yFiltration_eq_of_straightFamily
    (hD : ∀ c, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, straightFamily c u t ∈ Canon.yGraphDomain)
    (hd : ∀ c, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, deriv (straightFamily c u) t ≠ 0)
    (hi : ∀ u ∈ Icc (0 : ℝ) 1, ∀ c d s t, straightFamily c u s = straightFamily d u t →
      c = d ∧ Circle.exp s = Circle.exp t)
    (A : Type) [CommRing A] (d : ℕ) :
    (Manifold3.yFiltration A d).map
        (Finsupp.lmapDomain A A Manifold3.HomologySphereClass.otherEquiv) =
      Canon.yGraphFiltration A d := by
  have hmem : ∀ u, smoothTransition (2 * u - 1) ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  have hG : ContDiff ℝ ∞ spaceMap := by
    rw [funext spaceMap_eq]
    exact (contMDiff_iff_contDiff.1 contMDiff_yGraphUnstraighten).comp
      (contDiff_heightMap ((contDiff_const.mul contDiff_id).add contDiff_const))
  -- the change of coordinates undone
  let L : EuclideanSpace ℝ (Fin 3) → ℝ × ℂ :=
    heightMap (fun h => 7 / 5 * (h - 10 / 3)) ∘ yGraphStraighten
  have hL : ∀ p, L (spaceMap p) = p := fun p => by
    simp only [L, comp_apply, spaceMap_eq, yGraphStraighten_unstraighten, heightMap]
    ring_nf
  have hLc : ContDiff ℝ ∞ L :=
    (contDiff_heightMap (contDiff_const.mul (contDiff_id.sub contDiff_const))).comp
      (contMDiff_iff_contDiff.1 contMDiff_yGraphStraighten)
  refine map_yFiltration_eq_of_turns (α := fun _ => flipAngle) (fun _ => contDiff_flipAngle)
    (fun _ => by rw [flipAngle_hole, sin_neg, sin_pi, neg_zero]) (fun _ => flipAngle_far)
    (a := 5 / 7) (b := 10 / 3) (a' := 1) (b' := 0) (by norm_num) one_pos (σ := Equiv.refl _)
    (H := joinedFamily) (fun c => ?_) (fun c u t => ?_) (fun c u _ t => ?_) (fun c u _ t => ?_)
    (fun u _ c e s t h => ?_) (fun c t => ?_) (fun c => ?_) A d
  · have hv : ContDiff ℝ ∞ fun p : ℝ × ℝ => smoothTransition (2 * p.1 - 1) :=
      smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_fst).sub contDiff_const)
    exact ((contDiff_const.sub hv).smul (hG.comp ((contDiff_turnedFamily c).comp
      ((smoothTransition.contDiff.comp (contDiff_const.mul contDiff_fst)).prodMk
        (contDiff_const.mul contDiff_snd))))).add
      (hv.smul ((contDiff_targetCurve c).comp (contDiff_const.mul contDiff_snd)))
  · simp only [joinedFamily, mul_add, mul_one, periodic_turnedFamily c _ _,
      periodic_targetCurve c _]
  · rcases joinedFamily_cases c u with e | e <;> rw [e]
    · beta_reduce
      rw [spaceMap_eq]
      exact mapsTo_yGraphUnstraighten
        (mapsTo_heightMap_flatYPunctured _ (turnedFamily_mem c _ _))
    · exact hD c _ (hmem u) _
  · rcases joinedFamily_cases c u with e | e <;> rw [e]
    · intro h0
      have hF : ContDiff ℝ ∞ fun t => turnedFamily c (smoothTransition (2 * u)) t :=
        (contDiff_turnedFamily c).comp (contDiff_prodMk_right _)
      have hK : ContDiff ℝ ∞ fun t =>
          spaceMap (turnedFamily c (smoothTransition (2 * u)) (2 * π * t)) :=
        hG.comp (hF.comp (contDiff_const.mul contDiff_id))
      have h1 := (hLc.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
        (hK.differentiable (by simp) t).hasDerivAt
      rw [comp_def, h0, map_zero] at h1
      have h2 : HasDerivAt (fun t => turnedFamily c (smoothTransition (2 * u)) (2 * π * t)) 0 t := by
        simpa only [hL] using h1
      have h3 := h2.unique (HasDerivAt.scomp t (hF.differentiable (by simp) _).hasDerivAt
        ((hasDerivAt_id t).const_mul (2 * π)))
      rw [mul_one, eq_comm, smul_eq_zero] at h3
      exact deriv_turnedFamily_ne_zero c _ _ (h3.resolve_left two_pi_pos.ne')
    · intro h0
      rw [deriv_comp_mul_left] at h0
      exact hd c _ (hmem u) _ ((smul_eq_zero.1 h0).resolve_left two_pi_pos.ne')
  · rcases le_total u (1 / 2) with hu | hu
    · simp only [joinedFamily, smoothTransition.zero_of_nonpos (show 2 * u - 1 ≤ 0 by linarith),
        sub_zero, one_smul, zero_smul, add_zero] at h
      obtain ⟨h1, h2⟩ := eq_of_turnedFamily_eq ((LeftInverse.injective hL) h)
      exact ⟨h1, exists_int_of_exp_eq h2⟩
    · simp only [joinedFamily, smoothTransition.one_of_one_le (show 1 ≤ 2 * u by linarith),
        turnedFamily_one] at h
      obtain ⟨h1, h2⟩ := hi _ (hmem u) c e _ _ h
      exact ⟨h1, exists_int_of_exp_eq h2⟩
  · simp only [joinedFamily, mul_zero, zero_sub,
      smoothTransition.zero_of_nonpos (show (-1 : ℝ) ≤ 0 by norm_num),
      smoothTransition.zero_of_nonpos (le_refl (0 : ℝ)), sub_zero, one_smul, zero_smul, add_zero,
      spaceMap_eq, turnedFamily_zero, Equiv.refl_apply, one_mul, heightMap]
  · have e : joinedFamily c 1 = targetCurve c ∘ fun t => 2 * π * t := funext fun t => by
      norm_num [joinedFamily, smoothTransition.one]
    rw [e, Surjective.range_comp (mul_left_surjective₀ two_pi_pos.ne'), range_targetCurve]

end Clasper

end
