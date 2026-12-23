/-
Tests for `Canon.Knot.FigureEight`: the figure-eight knot.
-/
import Canon.Knot.FigureEight
import Canon.Diagram.Presents.Sanity
import Canon.Lemmas.Knot.FigureEightCurve
import Canon.Lemmas.Knot.FigureEightMirror
import Canon.Lemmas.Knot.CurveFamily
import Canon.Lemmas.Knot.Isotopy

namespace Knot

namespace FigureEightSanity

open scoped Manifold ContDiff

/-! ### Points of the knot -/

/-- The figure-eight knot starts at the point `(3, 0, 0)`. -/
theorem apply_zero : figureEight 0 0 = !₂[3, 0, 0] :=
  figureEightCurve_zero

/-- After a quarter of the period the figure-eight knot is at the point `(0, -1, 0)`. -/
theorem apply_pi_div_two : figureEight 0 (Real.pi / 2) = !₂[0, -1, 0] :=
  figureEightCurve_pi_div_two

/-- The figure-eight knot stays between the cylinders of radius `1` and `3` about the vertical
axis, and between the planes of height `-1` and `1`. -/
theorem apply_bounds (t : ℝ) :
    1 ≤ figureEight 0 t 0 ^ 2 + figureEight 0 t 1 ^ 2 ∧
      figureEight 0 t 0 ^ 2 + figureEight 0 t 1 ^ 2 ≤ 9 ∧ |figureEight 0 t 2| ≤ 1 := by
  have hr : figureEight 0 t 0 ^ 2 + figureEight 0 t 1 ^ 2 = (2 + Real.cos (2 * t)) ^ 2 := by
    change ((2 + Real.cos (2 * t)) * Real.cos (3 * t)) ^ 2
      + ((2 + Real.cos (2 * t)) * Real.sin (3 * t)) ^ 2 = _
    have := Real.sin_sq_add_cos_sq (3 * t)
    linear_combination (2 + Real.cos (2 * t)) ^ 2 * this
  have h1 := Real.neg_one_le_cos (2 * t)
  have h2 := Real.cos_le_one (2 * t)
  refine ⟨by rw [hr]; nlinarith, by rw [hr]; nlinarith, ?_⟩
  exact Real.abs_sin_le_one (4 * t)

/-! ### The diagram of the knot in the horizontal plane -/

/-- The projection of the figure-eight knot to the horizontal plane is an immersed curve: the
horizontal part of the velocity vanishes nowhere. -/
theorem planar_velocity_ne_zero (t : ℝ) :
    deriv (figureEight 0) t 0 ≠ 0 ∨ deriv (figureEight 0) t 1 ≠ 0 := by
  have hd : deriv (figureEight 0) t = _ := (hasDerivAt_figureEightCurve t).deriv
  rw [hd]
  by_contra h
  obtain ⟨h0, h1⟩ := not_or.mp h
  rw [not_not] at h0 h1
  have h0' : -(2 * Real.sin (2 * t)) * Real.cos (3 * t)
      + (2 + Real.cos (2 * t)) * (-(3 * Real.sin (3 * t))) = 0 := h0
  have h1' : -(2 * Real.sin (2 * t)) * Real.sin (3 * t)
      + (2 + Real.cos (2 * t)) * (3 * Real.cos (3 * t)) = 0 := h1
  have key := figureEightCurve_planar_speed_sq t
  rw [h0', h1'] at key
  have hpos : 0 < 2 + Real.cos (2 * t) := by linarith [Real.neg_one_le_cos (2 * t)]
  nlinarith [sq_nonneg (Real.sin (2 * t)), sq_pos_of_pos hpos]

/-- Two parameters of the figure-eight knot lie over the same point of the horizontal plane
exactly when they differ by a multiple of the period, or their sum is a multiple of `π` and their
difference is a multiple of `2π / 3`. -/
theorem planar_eq_iff (s t : ℝ) :
    (figureEight 0 s 0 = figureEight 0 t 0 ∧ figureEight 0 s 1 = figureEight 0 t 1) ↔
      (∃ k : ℤ, s - t = k * (2 * Real.pi)) ∨
        ∃ a b : ℤ, s + t = b * Real.pi ∧ 3 * (s - t) = a * (2 * Real.pi) :=
  figureEightCurve_planar_eq_iff

/-- A multiple of `2π / 3` by an integer not divisible by three is not a multiple of `2π`. -/
theorem mul_two_pi_div_three_ne (m : ℤ) (hm : ¬ (3 : ℤ) ∣ m) (k : ℤ) :
    (m : ℝ) * (2 * Real.pi / 3) ≠ k * (2 * Real.pi) := by
  intro h
  have hpi := Real.pi_pos
  have h' : ((m : ℝ) - 3 * k) * Real.pi = 0 := by linarith
  have h'' : (m : ℝ) - 3 * k = 0 := by
    rcases mul_eq_zero.mp h' with h0 | h0
    · exact h0
    · exact absurd h0 hpi.ne'
  have h3 : m = 3 * k := by
    have : (m : ℝ) = ((3 * k : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  exact hm ⟨k, h3⟩

/-- The diagram of the figure-eight knot has exactly four crossings: the points of the horizontal
plane that lie under two distinct points of the knot are `(-3/2, 0)`, `(3/2, 0)`, `(0, 5/2)` and
`(0, -5/2)`. -/
theorem doublePoints_eq :
    {p : ℝ × ℝ | ∃ s t : ℝ, (∀ k : ℤ, s - t ≠ k * (2 * Real.pi)) ∧
        (figureEight 0 s 0, figureEight 0 s 1) = p ∧ (figureEight 0 t 0, figureEight 0 t 1) = p} =
      {(-(3 / 2), 0), (3 / 2, 0), (0, 5 / 2), (0, -(5 / 2))} := by
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨s, t, hne, rfl, h⟩
    have h0 : figureEightCurve s 0 = figureEightCurve t 0 := (congrArg Prod.fst h).symm
    have h1 : figureEightCurve s 1 = figureEightCurve t 1 := (congrArg Prod.snd h).symm
    rcases (figureEightCurve_doublePoint hne h0 h1).1 with ⟨ha | ha, hb⟩ | ⟨ha, hb | hb⟩
    · exact Or.inl (Prod.ext ha hb)
    · exact Or.inr (Or.inl (Prod.ext ha hb))
    · exact Or.inr (Or.inr (Or.inl (Prod.ext ha hb)))
    · exact Or.inr (Or.inr (Or.inr (Prod.ext ha hb)))
  · rintro (rfl | rfl | rfl | rfl)
    · refine ⟨Real.pi / 3, -(Real.pi / 3), fun k hk => ?_, ?_, ?_⟩
      · exact mul_two_pi_div_three_ne 1 (by norm_num) k (by push_cast; linarith)
      · change (figureEightCurve (Real.pi / 3) 0, figureEightCurve (Real.pi / 3) 1) = _
        rw [figureEightCurve_pi_div_three]
        simp
      · change (figureEightCurve (-(Real.pi / 3)) 0, figureEightCurve (-(Real.pi / 3)) 1) = _
        rw [figureEightCurve_neg_pi_div_three]
        simp
    · refine ⟨2 * Real.pi / 3, -(2 * Real.pi / 3), fun k hk => ?_, ?_, ?_⟩
      · exact mul_two_pi_div_three_ne 2 (by norm_num) k (by push_cast; linarith)
      · change (figureEightCurve (2 * Real.pi / 3) 0, figureEightCurve (2 * Real.pi / 3) 1) = _
        rw [figureEightCurve_two_pi_div_three]
        simp
      · change (figureEightCurve (-(2 * Real.pi / 3)) 0,
          figureEightCurve (-(2 * Real.pi / 3)) 1) = _
        rw [figureEightCurve_neg_two_pi_div_three]
        simp
    · refine ⟨Real.pi / 6, 5 * Real.pi / 6, fun k hk => ?_, ?_, ?_⟩
      · exact mul_two_pi_div_three_ne (-1) (by norm_num) k (by push_cast; linarith)
      · change (figureEightCurve (Real.pi / 6) 0, figureEightCurve (Real.pi / 6) 1) = _
        rw [figureEightCurve_pi_div_six]
        simp
      · change (figureEightCurve (5 * Real.pi / 6) 0, figureEightCurve (5 * Real.pi / 6) 1) = _
        rw [figureEightCurve_five_pi_div_six]
        simp
    · refine ⟨-(Real.pi / 6), -(5 * Real.pi / 6), fun k hk => ?_, ?_, ?_⟩
      · exact mul_two_pi_div_three_ne 1 (by norm_num) k (by push_cast; linarith)
      · change (figureEightCurve (-(Real.pi / 6)) 0, figureEightCurve (-(Real.pi / 6)) 1) = _
        rw [figureEightCurve_neg_pi_div_six]
        simp
      · change (figureEightCurve (-(5 * Real.pi / 6)) 0,
          figureEightCurve (-(5 * Real.pi / 6)) 1) = _
        rw [figureEightCurve_neg_five_pi_div_six]
        simp

/-- No point of the horizontal plane lies under three distinct points of the knot: among three
parameters over the same point, two differ by a multiple of the period. -/
theorem no_triple_point (r s t : ℝ)
    (hrs : figureEight 0 r 0 = figureEight 0 s 0 ∧ figureEight 0 r 1 = figureEight 0 s 1)
    (hst : figureEight 0 s 0 = figureEight 0 t 0 ∧ figureEight 0 s 1 = figureEight 0 t 1) :
    (∃ k : ℤ, r - s = k * (2 * Real.pi)) ∨ (∃ k : ℤ, s - t = k * (2 * Real.pi)) ∨
      ∃ k : ℤ, r - t = k * (2 * Real.pi) := by
  have hrt : figureEight 0 r 0 = figureEight 0 t 0 ∧ figureEight 0 r 1 = figureEight 0 t 1 :=
    ⟨hrs.1.trans hst.1, hrs.2.trans hst.2⟩
  rcases (planar_eq_iff r s).mp hrs with h | ⟨a, b, hb, ha⟩
  · exact Or.inl h
  rcases (planar_eq_iff s t).mp hst with h | ⟨-, b', hb', -⟩
  · exact Or.inr (Or.inl h)
  rcases (planar_eq_iff r t).mp hrt with h | ⟨-, b'', hb'', -⟩
  · exact Or.inr (Or.inr h)
  left
  refine ⟨a - (b'' - b'), ?_⟩
  push_cast
  linarith

/-- The knot passes through the crossings of its diagram at exactly eight parameters of one
period: the multiples `m π / 6` of `π / 6` with `-6 < m ≤ 6` and `m` not divisible by three, two
for each of the four crossings. -/
theorem passages_eq :
    {t : ℝ | t ∈ Set.Ioc (-Real.pi) Real.pi ∧ ∃ s : ℝ, (∀ k : ℤ, s - t ≠ k * (2 * Real.pi)) ∧
        figureEight 0 s 0 = figureEight 0 t 0 ∧ figureEight 0 s 1 = figureEight 0 t 1} =
      (fun m : ℤ => (m : ℝ) * (Real.pi / 6)) '' {-5, -4, -2, -1, 1, 2, 4, 5} := by
  have hpi := Real.pi_pos
  ext t
  simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨hlo, hhi⟩, s, hne, h⟩
    rcases (planar_eq_iff s t).mp h with ⟨k, hk⟩ | ⟨a, b, hb, ha⟩
    · exact absurd hk (hne k)
    · have ht : t = ((3 * b - 2 * a : ℤ) : ℝ) * (Real.pi / 6) := by
        push_cast
        linarith
      have h3 : ¬ (3 : ℤ) ∣ 3 * b - 2 * a := by
        rintro ⟨c, hc⟩
        have ha3 : a = 3 * (a - b + c) := by omega
        apply hne (a - b + c)
        have : (a : ℝ) = 3 * ((a : ℝ) - b + c) := by exact_mod_cast ha3
        push_cast
        linear_combination (1 / 3 : ℝ) * ha + (2 * Real.pi / 3) * this
      generalize 3 * b - 2 * a = m at ht h3
      have hm1 : -6 < m := by
        have : (-6 : ℝ) < m := by
          rw [ht] at hlo
          nlinarith
        exact_mod_cast this
      have hm2 : m ≤ 6 := by
        have : (m : ℝ) ≤ 6 := by
          rw [ht] at hhi
          nlinarith
        exact_mod_cast this
      refine ⟨m, ?_, ht.symm⟩
      omega
  · rintro ⟨m, hm, rfl⟩
    have hm3 : ¬ (3 : ℤ) ∣ m := by omega
    have hm1 : (-6 : ℝ) < m := by
      have : -6 < m := by omega
      exact_mod_cast this
    have hm2 : (m : ℝ) ≤ 6 := by
      have : m ≤ 6 := by omega
      exact_mod_cast this
    refine ⟨⟨by nlinarith, by nlinarith⟩, m * Real.pi - m * (Real.pi / 6), fun k hk => ?_, ?_⟩
    · exact mul_two_pi_div_three_ne m hm3 k (by linarith)
    · exact (planar_eq_iff _ _).mpr (Or.inr ⟨m, m, by ring, by ring⟩)

/-- The four crossings cut the knot into eight arcs: in one period the knot passes eight times
through a crossing of its diagram. -/
theorem ncard_passages :
    {t : ℝ | t ∈ Set.Ioc (-Real.pi) Real.pi ∧ ∃ s : ℝ, (∀ k : ℤ, s - t ≠ k * (2 * Real.pi)) ∧
        figureEight 0 s 0 = figureEight 0 t 0 ∧ figureEight 0 s 1 = figureEight 0 t 1}.ncard =
      8 := by
  have hinj : Function.Injective fun m : ℤ => (m : ℝ) * (Real.pi / 6) := fun m n h => by
    have h6 : Real.pi / 6 ≠ 0 := by positivity
    exact_mod_cast mul_right_cancel₀ h6 h
  have hs : ({-5, -4, -2, -1, 1, 2, 4, 5} : Set ℤ) =
      (({-5, -4, -2, -1, 1, 2, 4, 5} : Finset ℤ) : Set ℤ) := by
    simp
  rw [passages_eq, Set.ncard_image_of_injective _ hinj, hs, Set.ncard_coe_finset]
  rfl

/-- At each crossing the two branches of the knot have the opposite heights `√3 / 2` and
`-√3 / 2`: one passes over the other. -/
theorem doublePoint_height (s t : ℝ) (hne : ∀ k : ℤ, s - t ≠ k * (2 * Real.pi))
    (h0 : figureEight 0 s 0 = figureEight 0 t 0) (h1 : figureEight 0 s 1 = figureEight 0 t 1) :
    figureEight 0 s 2 ^ 2 = 3 / 4 ∧ figureEight 0 t 2 = -figureEight 0 s 2 :=
  (figureEightCurve_doublePoint hne h0 h1).2

/-- The first four of the eight passages of the knot through its four crossings, in the order of
the parameter from `-π` to `0`: over `(0, -5/2)`, under `(3/2, 0)`, over `(-3/2, 0)`, under
`(0, -5/2)`. -/
theorem crossings_neg :
    figureEight 0 (-(5 * Real.pi / 6)) = !₂[0, -(5 / 2), Real.sqrt 3 / 2] ∧
      figureEight 0 (-(2 * Real.pi / 3)) = !₂[3 / 2, 0, -(Real.sqrt 3 / 2)] ∧
      figureEight 0 (-(Real.pi / 3)) = !₂[-(3 / 2), 0, Real.sqrt 3 / 2] ∧
      figureEight 0 (-(Real.pi / 6)) = !₂[0, -(5 / 2), -(Real.sqrt 3 / 2)] :=
  ⟨figureEightCurve_neg_five_pi_div_six, figureEightCurve_neg_two_pi_div_three,
    figureEightCurve_neg_pi_div_three, figureEightCurve_neg_pi_div_six⟩

/-- The last four passages, in the order of the parameter from `0` to `π`: over `(0, 5/2)`, under
`(-3/2, 0)`, over `(3/2, 0)`, under `(0, 5/2)`. With `crossings_neg`: over- and undercrossings
alternate along the knot, and the crossings are met in the cyclic order `1 2 3 1 4 3 2 4`. -/
theorem crossings_pos :
    figureEight 0 (Real.pi / 6) = !₂[0, 5 / 2, Real.sqrt 3 / 2] ∧
      figureEight 0 (Real.pi / 3) = !₂[-(3 / 2), 0, -(Real.sqrt 3 / 2)] ∧
      figureEight 0 (2 * Real.pi / 3) = !₂[3 / 2, 0, Real.sqrt 3 / 2] ∧
      figureEight 0 (5 * Real.pi / 6) = !₂[0, 5 / 2, -(Real.sqrt 3 / 2)] :=
  ⟨figureEightCurve_pi_div_six, figureEightCurve_pi_div_three,
    figureEightCurve_two_pi_div_three, figureEightCurve_five_pi_div_six⟩

/-! ### Symmetry -/

/-- The figure-eight knot is invertible: the knot run backwards is isotopic to the knot. The
isotopy turns the knot by a half turn about the first coordinate axis. -/
theorem reverse_isotopic : figureEight.reverse.IsotopicB figureEight := by
  have h : figureEight.IsotopicB figureEight.reverse := by
    refine Link.isotopic_of_curveFamily figureEight figureEight.reverse
      (fun u _ t => figureEightTurn u t) (fun _ => contDiff_figureEightTurn_uncurry)
      (fun u _ _ => periodic_figureEightTurn u) (fun u _ _ t => deriv_figureEightTurn_ne_zero u t)
      (fun u _ i j s t hst => ⟨Subsingleton.elim i j, figureEightTurn_injective u hst⟩)
      (fun _ t => ?_) (fun _ t => ?_)
    · exact figureEightTurn_zero t
    · exact figureEightTurn_one t
  exact h.symm

/-- The figure-eight knot is amphichiral: it is isotopic to its mirror image. -/
theorem isotopic_mirror : figureEight.IsotopicB figureEight.mirror :=
  figureEight_isotopic_mirror

/-! ### The knot type -/

/-- The figure-eight knot is knotted, and it is not a trefoil: it is isotopic neither to the
unknot nor to the left-handed or the right-handed trefoil knot. The proof compares the Jones
polynomials of their diagrams. -/
theorem not_isotopic_unknot_trefoil :
    ¬ figureEight.IsotopicB unknot ∧ ¬ figureEight.IsotopicB leftTrefoil ∧
      ¬ figureEight.IsotopicB rightTrefoil :=
  Diagram.PD.PresentsSanity.isDiagramOf_figureEight.2.2

end FigureEightSanity

end Knot
