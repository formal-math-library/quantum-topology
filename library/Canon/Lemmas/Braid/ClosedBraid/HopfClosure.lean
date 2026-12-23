/-
The closed braid of two crossings of two strands is the Hopf link.
-/
import Canon.Lemmas.Braid.ClosedBraid.Closure
import Canon.Lemmas.Kirby.HopfTube
import Canon.Lemmas.Knot.SphereCurveFamily
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.Knot.TorusPoint

/-!
# The closed braid of `σ₀²`

The two strands of the closed braid of `σ₀²` turn once around each other, as the circles
`t ↦ (e^{it}, ± i e^{it}) / √2` of the 3-sphere do around its first axis, and these circles move
to the two axes.  So the closed braid is the complex Hopf link.

## Main results

* `FurtherProofs.Orbifold.isotopicB_hopfClosure`: the closed braid of `σ₀²` is the Hopf link.
-/

open scoped Manifold ContDiff
open Real Braid Braid.ClosedBraid

noncomputable section

namespace FurtherProofs.Orbifold

/-- The smooth step from `0` to `1` stays within distance less than `1 / 2` of the identity on the
unit interval. -/
theorem abs_smoothTransition_sub_lt_half {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    |smoothTransition x - x| < 1 / 2 := by
  have hhalf : smoothTransition (1 / 2) = 1 / 2 := by
    have h : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    have hp : expNegInvGlue (1 / 2) ≠ 0 := (expNegInvGlue.pos_of_pos (by norm_num)).ne'
    rw [smoothTransition, h]
    field_simp
    norm_num
  rw [abs_lt]
  rcases lt_trichotomy x (1 / 2) with h | rfl | h
  · have h2 : smoothTransition x ≤ 1 / 2 := hhalf ▸ smoothTransition.monotone h.le
    rcases h0.eq_or_lt with rfl | h3
    · simp
    · constructor <;> linarith [smoothTransition.nonneg x]
  · rw [hhalf]
    norm_num
  · have h2 : 1 / 2 ≤ smoothTransition x := hhalf ▸ smoothTransition.monotone h.le
    rcases h1.eq_or_lt with rfl | h3
    · simp
    · constructor <;> linarith [smoothTransition.le_one x]

/-- The word `σ₀²` on two strands. -/
abbrev hopfWord : List (Fin (2 - 1) × Bool) := [(0, true), (0, true)]

theorem strandPerm_hopfWord : strandPerm hopfWord = 1 := by decide

theorem existsUnique_sameCycle_hopfWord (k : Fin 2) :
    ∃! c : Fin 2, (strandPerm hopfWord).SameCycle (id c) k := by
  rw [strandPerm_hopfWord]
  simp

/-- The closed braid of `σ₀²`. -/
def hopfClosure : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2 :=
  closedBraid hopfWord id existsUnique_sameCycle_hopfWord

/-- During the first turn, the two strands of the closed braid of `σ₀²` are opposite points of the
circle of radius `1 / 2` about the point at distance `3 / 2` from the axis, at an angle `- π s` that
differs by less than `π / 2` from `- θ`, up to a common sign `e`. -/
theorem strandPos_hopfWord {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 2 * π) :
    ∃ e s x : ℝ, e * e = 1 ∧ |s - x| < 1 / 2 ∧
      strandPos hopfWord 0 θ = (3 / 2 + e * (1 / 2 * cos (π * s)), -(e * (1 / 2 * sin (π * s)))) ∧
      strandPos hopfWord 1 θ = (3 / 2 - e * (1 / 2 * cos (π * s)), e * (1 / 2 * sin (π * s))) ∧
      cos θ = e * cos (π * x) ∧ sin θ = e * sin (π * x) := by
  have hu0 : 0 ≤ 2 * (θ / (2 * π)) := by positivity
  have hu2 : 2 * (θ / (2 * π)) < 2 := by
    have : θ / (2 * π) < 1 := (div_lt_one (by positivity)).2 h1
    linarith
  have hθ : θ = π * (2 * (θ / (2 * π))) := by field_simp
  have hswap : BraidGroup.adjSwap 2 ((0, false) : Fin (2 - 1) × Bool).1 0 = 1 ∧
      BraidGroup.adjSwap 2 ((0, false) : Fin (2 - 1) × Bool).1 1 = 0 := by decide
  have hword : hopfWord = ([(0, false), (0, false)] : List (Fin (2 - 1) × Bool)).map
    fun a => (a.1, !a.2) := rfl
  have hlen : ((([(0, false), (0, false)] : List (Fin (2 - 1) × Bool)).length : ℕ) : ℝ) = 2 := by
    norm_num
  rw [hword, strandPos_map_not, strandPos_map_not, strandPos_of_mem_Ico _ _ h0 h1,
    strandPos_of_mem_Ico _ _ h0 h1, hlen, congrArg cos hθ, congrArg sin hθ]
  set u := 2 * (θ / (2 * π))
  rcases le_or_gt u 1 with hu1 | hu1
  · refine ⟨1, smoothTransition u, u, by norm_num, abs_smoothTransition_sub_lt_half hu0 hu1, ?_, ?_,
      by simp, by simp⟩
    · rw [strand_cons_of_le _ _ _ hu1, pagePos_halfTurn_zero]; simp
    · rw [strand_cons_of_le _ _ _ hu1, pagePos_halfTurn_one]; simp
  · have hπ : π * u = π * (u - 1) + π := by ring
    refine ⟨-1, smoothTransition (u - 1), u - 1, by norm_num,
      abs_smoothTransition_sub_lt_half (by linarith) (by linarith), ?_, ?_, ?_, ?_⟩
    · rw [strand_cons_of_one_le _ _ _ hu1.le, strand_cons_of_le _ _ _ (by linarith), hswap.1,
        pagePos_halfTurn_one]
      simp [sub_eq_add_neg]
    · rw [strand_cons_of_one_le _ _ _ hu1.le, strand_cons_of_le _ _ _ (by linarith), hswap.2,
        pagePos_halfTurn_zero]
      simp
    · rw [hπ, cos_add_pi]; ring
    · rw [hπ, sin_add_pi]; ring

/-- The sign of a strand. -/
def side : Fin 2 → ℝ := ![1, -1]

theorem side_sq (k : Fin 2) : side k ^ 2 = 1 := by
  fin_cases k <;> simp [side]

theorem side_mul_cos_lt (k : Fin 2) (θ : ℝ) : 0 < √2 - side k * cos θ := by
  have h : (1 : ℝ) < √2 := (lt_sqrt zero_le_one).2 (by norm_num)
  fin_cases k <;> simp [side] <;> linarith [cos_le_one θ, neg_one_le_cos θ]

/-- The places in the half-plane at the angle `θ` of the circles `t ↦ (e^{it}, ± i e^{it}) / √2` of
the 3-sphere. -/
def fibrePos (k : Fin 2) (θ : ℝ) : ℝ × ℝ :=
  (1 / (√2 - side k * cos θ), -(side k * sin θ) / (√2 - side k * cos θ))

theorem contDiff_fibrePos (k : Fin 2) : ContDiff ℝ ∞ (fibrePos k) := by
  have h : ContDiff ℝ ∞ fun θ => √2 - side k * cos θ :=
    contDiff_const.sub (contDiff_const.mul contDiff_cos)
  have h0 := fun θ => (side_mul_cos_lt k θ).ne'
  exact (contDiff_const.div h h0).prodMk ((contDiff_const.mul contDiff_sin).neg.div h h0)

theorem fibrePos_add_two_pi (k : Fin 2) (θ : ℝ) :
    fibrePos k (θ + 2 * π) = fibrePos (strandPerm hopfWord k) θ := by
  rw [strandPerm_hopfWord]
  simp [fibrePos]

/-- On the way from the strands of the braid to the circles, the two places are apart. -/
theorem segment_fibrePos_ne {a θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 2 * π) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    (1 - a) • strandPos hopfWord 0 θ + a • fibrePos 0 θ ≠
      (1 - a) • strandPos hopfWord 1 θ + a • fibrePos 1 θ := by
  intro h
  obtain ⟨e, s, x, he, hsx, hp0, hp1, hcos, hsin⟩ := strandPos_hopfWord h0 h1
  have hm := side_mul_cos_lt 0 θ
  have hp := side_mul_cos_lt 1 θ
  have he0 : e ≠ 0 := left_ne_zero_of_mul_eq_one he
  have h2 := sq_sqrt (zero_le_two (α := ℝ))
  have hD : 0 < 2 - cos θ ^ 2 := by
    have := mul_pos hm hp
    simp only [side, Matrix.cons_val_zero, Matrix.cons_val_one] at this
    linarith
  rw [hp0, hp1] at h
  have e1 := congrArg Prod.fst h
  have e2 := congrArg Prod.snd h
  simp only [fibrePos, side, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, neg_mul, neg_neg,
    sub_neg_eq_add, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    at e1 e2 hm hp
  have f1 : (2 - cos θ ^ 2) * (1 - a) * cos (π * s) + 2 * a * cos (π * x) = 0 := by
    field_simp at e1
    refine (mul_eq_zero.1 ?_).resolve_left he0
    linear_combination e1 / 2 - (1 - a) * e * cos (π * s) * h2 - 2 * a * hcos
  have f2 : (2 - cos θ ^ 2) * (1 - a) * sin (π * s) + 2 * √2 * a * sin (π * x) = 0 := by
    field_simp at e2
    refine (mul_eq_zero.1 ?_).resolve_left he0
    linear_combination -e2 / 2 - (1 - a) * e * sin (π * s) * h2 - 2 * √2 * a * hsin
  have hc : 0 < cos (π * s - π * x) := cos_pos_of_mem_Ioo (by
    have := abs_lt.1 hsx
    constructor <;> nlinarith [pi_pos])
  have h3 : 1 ≤ cos (π * x) ^ 2 + √2 * sin (π * x) ^ 2 := by
    nlinarith [sq_nonneg (sin (π * x)), cos_sq_add_sin_sq (π * x),
      one_le_sqrt.2 (one_le_two (α := ℝ))]
  have key : (2 - cos θ ^ 2) * (1 - a) * cos (π * s - π * x) +
      2 * a * (cos (π * x) ^ 2 + √2 * sin (π * x) ^ 2) = 0 := by
    rw [cos_sub]
    linear_combination cos (π * x) * f1 + sin (π * x) * f2
  have h4 := mul_nonneg (mul_nonneg hD.le (sub_nonneg.2 ha1)) hc.le
  obtain rfl : a = 0 := by nlinarith
  nlinarith [mul_pos hD hc]

/-- The radii in the two complex lines of the circles that move to the two axes. -/
def fibreRadius (u : ℝ) : Fin 2 → ℝ × ℝ :=
  ![(cos ((1 - u) * (π / 4)), sin ((1 - u) * (π / 4))),
    (sin ((1 - u) * (π / 4)), cos ((1 - u) * (π / 4)))]

/-- The phases in the two complex lines of these circles. -/
def fibrePhase (u : ℝ) : Fin 2 → ℝ × ℝ :=
  ![(0, π / 2), (u * (π / 2), u * (π / 2) - π / 2)]

/-- The circles that move from the strands to the two axes. -/
def fibreFamily (u : ℝ) (k : Fin 2) (t : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  Knot.torusPoint (fibreRadius u k).1 (fibreRadius u k).2 (t + (fibrePhase u k).1)
    (t + (fibrePhase u k).2)

theorem fibreRadius_sq (u : ℝ) (k : Fin 2) :
    (fibreRadius u k).1 ^ 2 + (fibreRadius u k).2 ^ 2 = 1 := by
  fin_cases k <;> simp [fibreRadius]

theorem contDiff_fibreFamily (k : Fin 2) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => fibreFamily p.1 k p.2 := by
  unfold fibreFamily fibreRadius fibrePhase
  fin_cases k <;> simp <;> apply Knot.torusPoint.contDiff <;> fun_prop

theorem fibreFamily_injective (u : ℝ) (k l : Fin 2) (s t : ℝ)
    (h : fibreFamily u k s = fibreFamily u l t) : k = l ∧ ∃ n : ℤ, s - t = n * (2 * π) := by
  have hcross : ∀ s t : ℝ, fibreFamily u 0 s ≠ fibreFamily u 1 t := by
    intro s t h
    simp only [fibreFamily, fibreRadius, fibrePhase, Matrix.cons_val_zero, Matrix.cons_val_one,
      Knot.euclidean_four_ext_iff, Knot.torusPoint.apply_zero, Knot.torusPoint.apply_one,
      Knot.torusPoint.apply_two, Knot.torusPoint.apply_three, ← add_sub_assoc, cos_sub_pi_div_two,
      sin_sub_pi_div_two, cos_add_pi_div_two, sin_add_pi_div_two, add_zero] at h
    obtain ⟨h0, h1, h2, h3⟩ := h
    have hw := sin_sq_add_cos_sq ((1 - u) * (π / 4))
    set c := cos ((1 - u) * (π / 4))
    set w := sin ((1 - u) * (π / 4))
    have hc : cos s = 0 := by linear_combination c * h0 + w * h3 - cos s * hw
    have hs : sin s = 0 := by linear_combination c * h1 - w * h2 - sin s * hw
    simpa [hc, hs] using sin_sq_add_cos_sq s
  have hsame : ∀ k, fibreFamily u k s = fibreFamily u k t → ∃ n : ℤ, s - t = n * (2 * π) := by
    intro k h
    obtain ⟨h1 | ⟨n, hn⟩, h2 | ⟨n', hn'⟩⟩ := Knot.torusPoint.eq_iff.1 h
    · simpa [h1, h2] using fibreRadius_sq u k
    · exact ⟨n', by linarith⟩
    · exact ⟨n, by linarith⟩
    · exact ⟨n, by linarith⟩
  revert k l
  exact Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨fun h => ⟨rfl, hsame 0 h⟩,
    fun h => absurd h (hcross s t)⟩, Fin.forall_fin_two.2 ⟨fun h => absurd h.symm (hcross t s),
      fun h => ⟨rfl, hsame 1 h⟩⟩⟩

/-- The circles of the strands in the 3-sphere. -/
theorem stereoInv_fibrePos (k : Fin 2) (t : ℝ) :
    (Knot.stereoInv (cyl (fibrePos k t) t) : EuclideanSpace ℝ (Fin 4)) = fibreFamily 0 k t := by
  have hd := (side_mul_cos_lt k t).ne'
  have h2 := sq_sqrt (zero_le_two (α := ℝ))
  have hk := side_sq k
  have hcs := cos_sq_add_sin_sq t
  have hnorm : ‖cyl (fibrePos k t) t‖ ^ 2 = (√2 + side k * cos t) / (√2 - side k * cos t) := by
    rw [Knot.norm_sq_eq_sum_three]
    simp only [cyl, fibrePos, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    field_simp
    linear_combination (1 + side k ^ 2) * hcs + hk - h2
  have hsum : (√2 + side k * cos t) / (√2 - side k * cos t) + 1 =
      2 * √2 / (√2 - side k * cos t) := by
    field_simp
    ring
  rw [Knot.stereoInv_apply, hnorm, hsum]
  have hk' : fibreFamily 0 k t = !₂[√2 / 2 * cos t, √2 / 2 * sin t, -(√2 / 2 * (side k * sin t)),
      √2 / 2 * (side k * cos t)] := by
    fin_cases k <;> simp [fibreFamily, fibreRadius, fibrePhase, side, Knot.torusPoint,
      cos_add_pi_div_two, sin_add_pi_div_two, ← sub_eq_add_neg, cos_sub_pi_div_two,
      sin_sub_pi_div_two]
  rw [hk', Knot.euclidean_four_ext_iff]
  simp only [cyl, fibrePos, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> rw [h2] <;> ring

/-- **The closed braid of `σ₀²` is the Hopf link** of the 3-sphere. -/
theorem isotopicB_hopfClosure : hopfClosure.toSphere.IsotopicB Kirby.complexHopf := by
  have hper : ∀ k : Fin 2, Function.minimalPeriod (strandPerm hopfWord) k = 1 := fun k => by
    rw [strandPerm_hopfWord, Equiv.Perm.coe_one, Function.minimalPeriod_id]
  have hpos : ∀ k θ, 0 < (fibrePos k θ).1 := fun k θ => one_div_pos.2 (side_mul_cos_lt k θ)
  have hne := segment_ne_of_first_turn _ _ _ (strandPos_add_two_pi hopfWord) fibrePos_add_two_pi
    fun a ha θ hθ => by
      have h := segment_fibrePos_ne hθ.1 hθ.2 ha.1 ha.2
      exact Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨fun hk => absurd rfl hk, fun _ => h⟩,
        Fin.forall_fin_two.2 ⟨fun _ => h.symm, fun hk => absurd rfl hk⟩⟩
  let C := strandLink (strandPerm hopfWord) fibrePos id existsUnique_sameCycle_hopfWord
    contDiff_fibrePos fibrePos_add_two_pi
    (fun θ k l h => by_contra fun hkl => hne 1 ⟨zero_le_one, le_rfl⟩ θ k l hkl (by simpa using h))
    hpos
  have h : hopfClosure.IsotopicB C := isotopic_of_strand_segment _ _
    existsUnique_sameCycle_hopfWord _ _ (contDiff_strandPos _) contDiff_fibrePos
    (strandPos_add_two_pi _) fibrePos_add_two_pi
    (fun k θ => lt_of_lt_of_le one_pos (one_le_strandPos_fst _ k θ)) hpos hne _ _
    (fun _ _ => rfl) fun _ _ => rfl
  refine (Knot.Link.isotopic_toSphere_iff.2 h).trans (Knot.Link.isotopic_of_sphereCurveFamily _ _
    fibreFamily contDiff_fibreFamily
    (fun u _ k t => Knot.torusPoint.mem_sphere _ _ (fibreRadius_sq u k)) (fun u _ k t => ?_)
    (fun u _ k t => ?_) (fun u _ => fibreFamily_injective u) (fun k t => ?_) fun k t => ?_)
  · refine Eq.trans ?_ (Knot.torusPoint.add_int_mul_two_pi _ _ _ _ 1 1)
    unfold fibreFamily
    congr 1 <;> push_cast <;> ring
  · refine Knot.torusPoint.deriv_ne_zero ((hasDerivAt_id t).add_const _)
      ((hasDerivAt_id t).add_const _) ?_
    by_contra! h
    simpa [by simpa using h.1, by simpa using h.2] using fibreRadius_sq u k
  · have hC : C k t = cyl (fibrePos k t) t :=
      (strandLink_apply ..).trans (by rw [hper, id, Nat.cast_one, one_mul])
    rw [Knot.Link.toSphere_apply, hC, stereoInv_fibrePos]
  · revert k
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · rw [Kirby.coe_complexHopf_zero]
      simp [fibreFamily, fibreRadius, fibrePhase, Knot.torusPoint]
    · rw [Kirby.coe_complexHopf_one]
      simp [fibreFamily, fibreRadius, fibrePhase, Knot.torusPoint]

end FurtherProofs.Orbifold
