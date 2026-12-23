/-
The pair of pants times the circle with one leg filled along the twisted fibre is a solid torus.
-/
import Canon.Lemmas.Bordism.CircleBalancePlanar
import Canon.Lemmas.BordismPresentation.Model.AnomalyTube.Coordinates

/-!
# The space of the bubble with one twist

Take the product of the segment and a pair of pants, collapse every segment over the two legs and
glue the end `0` to the end `1` by the positive twist of the first leg.  The turns which undo the
twist along the segment, followed by the coordinates of the pants, carry this space onto the
product of the square and the circle, and the segment over a point of the waist runs round the
boundary of the square.

## Main definitions

* `BordismPresentation.Model.Anomaly.tubeMap`: the map.

## Main results

* `BordismPresentation.Model.Anomaly.tubeMap_eq_iff`, `exists_tubeMap_eq`: it is that quotient.
* `BordismPresentation.Model.Anomaly.tubeMap_waist`: the waist.
-/

open Set Real Function BordismB.PlanarBalance

noncomputable section

namespace BordismPresentation.Model.Anomaly

/-- A profile of the positive twist of a leg: `0` at the leg and `1` outside radius `1 / 8`. -/
structure IsLegProfile (G : ℝ → ℝ) : Prop where
  continuous : Continuous G
  zero : G (1 / 12) = 0
  one : ∀ r, 1 / 8 ≤ r → G r = 1

variable {G : ℝ → ℝ}

/-- The turn which, at the time `s`, undoes what is left of the twist of the first leg. -/
def untwist (G : ℝ → ℝ) (s : ℝ) (z : ℂ) : ℂ := radialTurn (-1 / 4) G (-(2 * π * (1 - s)), z)

theorem norm_untwist_add (s : ℝ) (z : ℂ) : ‖untwist G s z + 1 / 4‖ = ‖z + 1 / 4‖ := by
  rw [untwist, show ∀ a : ℂ, a + 1 / 4 = a - -1 / 4 from fun a => by ring, norm_radialTurn_sub,
    show z - -1 / 4 = z + 1 / 4 by ring]

theorem untwist_of_far (hG : IsLegProfile G) (s : ℝ) {z : ℂ} (h : 1 / 8 ≤ ‖z + 1 / 4‖) :
    untwist G s z = z :=
  radialTurn_of_one (hG.one _ (by rwa [show z - -1 / 4 = z + 1 / 4 by ring])) _

theorem untwist_one (z : ℂ) : untwist G 1 z = z := by
  simp [untwist, radialTurn]

theorem untwist_zero (z : ℂ) : untwist G 0 z = radialTurn (-1 / 4) G (-(2 * π), z) := by
  rw [untwist, sub_zero, mul_one]

theorem untwist_mem (hG : IsLegProfile G) (s : ℝ) {z : ℂ} (hz : z ∈ pantsSet) :
    untwist G s z ∈ pantsSet := by
  by_cases h : 1 / 8 ≤ ‖z + 1 / 4‖
  · rwa [untwist_of_far hG s h]
  · have b := bounds_of_near_leg (z := untwist G s z)
      ((norm_untwist_add s z).trans_le (not_le.1 h).le)
    exact ⟨by linarith [b.1], (norm_untwist_add s z).symm ▸ hz.2.1, by linarith [b.2]⟩

theorem injective_untwist (s : ℝ) : Injective (untwist G s) := fun a b h => by
  have key : ∀ z, radialTurn (-1 / 4) G (-(-(2 * π * (1 - s))), untwist G s z) = z := fun z =>
    radialTurn_neg _ _ _ _
  rw [← key a, h, key b]

/-- The point of the pants to which `(s, z)` is untwisted. -/
def untwisted (hG : IsLegProfile G) (p : Icc (0 : ℝ) 1 × pantsSet) : pantsSet :=
  ⟨untwist G p.1 p.2, untwist_mem hG _ p.2.2⟩

theorem continuous_untwisted (hG : IsLegProfile G) : Continuous (untwisted hG) := by
  have := hG.continuous
  refine Continuous.subtype_mk ?_ _
  unfold untwist radialTurn
  fun_prop

/-- The map of the segment times the pants onto the square times the circle. -/
def tubeMap (hG : IsLegProfile G) (p : Icc (0 : ℝ) 1 × pantsSet) : (ℝ × ℝ) × Circle :=
  (squareCone (((pantsCoord (untwisted hG p)).1 : ℝ), turn p.1 * legPhase (untwisted hG p)),
    (pantsCoord (untwisted hG p)).2)

theorem continuous_tubeMap (hG : IsLegProfile G) : Continuous (tubeMap hG) := by
  have h₁ := continuous_pantsCoord.comp (continuous_untwisted hG)
  have h₂ := continuous_legPhase.comp (continuous_untwisted hG)
  exact (continuous_squareCone.comp ((continuous_subtype_val.comp (continuous_fst.comp h₁)).prodMk
    (((continuous_turn.comp continuous_subtype_val).comp continuous_fst).mul h₂))).prodMk
      (continuous_snd.comp h₁)

/-- On the first leg the phase of the untwisted point cancels the parameter. -/
theorem turn_mul_legPhase_leg (hG : IsLegProfile G) (s : Icc (0 : ℝ) 1) {z : pantsSet}
    {w : Circle} (h : (z : ℂ) + 1 / 4 = 1 / 12 * w) :
    turn s * legPhase (untwisted hG (s, z)) = Circle.exp π / w := by
  have hn : ‖(z : ℂ) - -1 / 4‖ = 1 / 12 := by
    rw [show (z : ℂ) - -1 / 4 = z + 1 / 4 by ring, h, norm_mul, Circle.norm_coe]; norm_num
  have e : (untwisted hG (s, z) : ℂ) + 1 / 4 = 1 / 12 * (turn ((s : ℝ) - 1) * w : Circle) := by
    show untwist G s z + 1 / 4 = _
    rw [untwist, radialTurn, hn, hG.zero, Circle.coe_mul, turn, Circle.coe_exp,
      show (z : ℂ) - -1 / 4 = z + 1 / 4 by ring, h,
      show -(2 * π * (1 - (s : ℝ))) * (1 - 0) = 2 * π * ((s : ℝ) - 1) by ring]
    ring
  rw [legPhase_leg e,
    show turn s = turn ((s : ℝ) - 1) by
      conv_lhs => rw [← sub_add_cancel (s : ℝ) 1, turn_add, turn_one, mul_one],
    mul_div_assoc', mul_div_mul_left_eq_div]

theorem exists_circle_leg {z : ℂ} (h : ‖z + 1 / 4‖ = 1 / 12) :
    ∃ w : Circle, z + 1 / 4 = 1 / 12 * w := by
  refine ⟨⟨12 * (z + 1 / 4), mem_sphere_zero_iff_norm.2 (by rw [norm_mul, h]; norm_num)⟩, ?_⟩
  show z + 1 / 4 = 1 / 12 * (12 * (z + 1 / 4))
  ring

/-- The parameters `0` and `1` are the only different ones with the same turn. -/
theorem eq_or_of_turn_eq {s t : Icc (0 : ℝ) 1} (h : turn s = turn t) :
    s = t ∨ (s : ℝ) = 0 ∧ (t : ℝ) = 1 ∨ (s : ℝ) = 1 ∧ (t : ℝ) = 0 := by
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 h
  have e : (s : ℝ) - t = n := by
    have hπ : (2 * π : ℝ) ≠ 0 := by positivity
    apply mul_left_cancel₀ hπ
    linarith
  have h₁ : (n : ℝ) ≤ 1 ∧ -1 ≤ (n : ℝ) := by
    constructor <;> linarith [s.2.1, s.2.2, t.2.1, t.2.2]
  have hn₁ : n ≤ 1 := by exact_mod_cast h₁.1
  have hn₂ : -1 ≤ n := by exact_mod_cast h₁.2
  interval_cases n <;> norm_num at e
  · exact Or.inr (Or.inl ⟨by linarith [s.2.1, t.2.2], by linarith [s.2.1, t.2.2]⟩)
  · exact Or.inl (Subtype.ext (by linarith))
  · exact Or.inr (Or.inr ⟨by linarith [s.2.2, t.2.1], by linarith [s.2.2, t.2.1]⟩)

/-- **The quotient.**  The map identifies exactly the segments over the legs to points and the
end `0` with the end `1` by the twist. -/
theorem tubeMap_eq_iff (hG : IsLegProfile G) (a b : Icc (0 : ℝ) 1 × pantsSet) :
    tubeMap hG a = tubeMap hG b ↔ a = b ∨
      (a.2 = b.2 ∧ (‖(a.2 : ℂ) + 1 / 4‖ = 1 / 12 ∨ ‖(a.2 : ℂ) - 1 / 4‖ = 1 / 12)) ∨
      ((a.1 : ℝ) = 0 ∧ (b.1 : ℝ) = 1 ∧ (b.2 : ℂ) = radialTurn (-1 / 4) G (-(2 * π), (a.2 : ℂ))) ∨
      ((a.1 : ℝ) = 1 ∧ (b.1 : ℝ) = 0 ∧
        (a.2 : ℂ) = radialTurn (-1 / 4) G (-(2 * π), (b.2 : ℂ))) := by
  obtain ⟨s, z⟩ := a
  obtain ⟨s', z'⟩ := b
  have hfar : ∀ (t : Icc (0 : ℝ) 1) (y : pantsSet),
      ‖(untwisted hG (t, y) : ℂ) - 1 / 4‖ = 1 / 12 → untwisted hG (t, y) = y := by
    intro t y hy
    refine Subtype.ext (untwist_of_far hG _ ?_)
    by_contra hc
    have := (bounds_of_near_leg (z := untwist G t y)
      ((norm_untwist_add _ _).trans_le (not_le.1 hc).le)).2
    change ‖untwist G t y - 1 / 4‖ = 1 / 12 at hy
    linarith
  constructor
  · intro h
    set q := untwisted hG (s, z) with hq
    set q' := untwisted hG (s', z') with hq'
    obtain ⟨hc, hw⟩ := Prod.ext_iff.1 h
    obtain ⟨hR, hσ⟩ := (squareCone_eq_iff (pantsCoord q).1.2.1 (pantsCoord q').1.2.1 _ _).1 hc
    have hco : pantsCoord q = pantsCoord q' := Prod.ext (Subtype.ext hR) hw
    rcases (pantsCoord_eq_iff q q').1 hco with heq | ⟨hl, hl'⟩
    · rcases hσ with h0 | hσ
      · have hz₂ : ‖(q : ℂ) - 1 / 4‖ = 1 / 12 := (pantsCoord_fst_eq_zero_iff q).1 h0
        have e₁ : q = z := hfar s z hz₂
        have e₂ : q' = z' := hfar s' z' (by rw [← hq', ← heq]; exact hz₂)
        refine Or.inr (Or.inl ⟨e₁.symm.trans (heq.trans e₂), Or.inr ?_⟩)
        rwa [← e₁]
      · have hqz : untwist G s z = untwist G s' z' := congrArg Subtype.val heq
        rw [← hq, ← hq', heq] at hσ
        rcases eq_or_of_turn_eq (mul_right_cancel hσ) with rfl | ⟨h0, h1⟩ | ⟨h1, h0⟩
        · exact Or.inl (Prod.ext rfl (Subtype.ext (injective_untwist _ hqz)))
        · rw [h0, h1, untwist_zero, untwist_one] at hqz
          exact Or.inr (Or.inr (Or.inl ⟨h0, h1, hqz.symm⟩))
        · rw [h0, h1, untwist_zero, untwist_one] at hqz
          exact Or.inr (Or.inr (Or.inr ⟨h1, h0, hqz⟩))
    · have hz : ‖(z : ℂ) + 1 / 4‖ = 1 / 12 := (norm_untwist_add _ _).symm.trans hl
      have hz' : ‖(z' : ℂ) + 1 / 4‖ = 1 / 12 := (norm_untwist_add _ _).symm.trans hl'
      obtain ⟨w, hzw⟩ := exists_circle_leg hz
      obtain ⟨w', hzw'⟩ := exists_circle_leg hz'
      rcases hσ with h0 | hσ
      · exfalso
        have := (pantsCoord_fst_eq_zero_iff q).1 h0
        linarith [(bounds_of_near_leg (z := (q : ℂ)) (by rw [hl]; norm_num)).2]
      · rw [turn_mul_legPhase_leg hG s hzw, turn_mul_legPhase_leg hG s' hzw',
          div_right_inj] at hσ
        refine Or.inr (Or.inl ⟨Subtype.ext (add_right_cancel (hzw.trans ?_)), Or.inl hz⟩)
        rw [hσ, hzw']
  · rintro (h | ⟨h, hl | hl⟩ | ⟨h0, h1, h⟩ | ⟨h1, h0, h⟩)
    · rw [h]
    · obtain rfl := h
      obtain ⟨w, hzw⟩ := exists_circle_leg hl
      have hq := (pantsCoord_eq_iff (untwisted hG (s, z)) (untwisted hG (s', z))).2
        (Or.inr ⟨(norm_untwist_add _ _).trans hl, (norm_untwist_add _ _).trans hl⟩)
      simp only [tubeMap, hq, turn_mul_legPhase_leg hG _ hzw]
    · obtain rfl := h
      have hz : ∀ t : Icc (0 : ℝ) 1, untwisted hG (t, z) = z := fun t =>
        Subtype.ext (untwist_of_far hG _ (by
          by_contra hc
          linarith [(bounds_of_near_leg (not_le.1 hc).le).2]))
      refine Prod.ext ((squareCone_eq_iff (pantsCoord _).1.2.1 (pantsCoord _).1.2.1 _ _).2 ?_) ?_
      · dsimp only
        rw [hz, hz]
        exact ⟨rfl, Or.inl ((pantsCoord_fst_eq_zero_iff z).2 hl)⟩
      · dsimp only [tubeMap]
        rw [hz, hz]
    · have e : untwisted hG (s, z) = untwisted hG (s', z') := Subtype.ext (by
        show untwist G s z = untwist G s' z'
        rw [h0, h1, untwist_zero, untwist_one, h])
      dsimp only at h0 h1
      simp only [tubeMap, e, h0, h1, turn_zero, turn_one]
    · have e : untwisted hG (s, z) = untwisted hG (s', z') := Subtype.ext (by
        show untwist G s z = untwist G s' z'
        rw [h0, h1, untwist_zero, untwist_one, h])
      dsimp only at h0 h1
      simp only [tubeMap, e, h0, h1, turn_zero, turn_one]

/-- The map stays in the square. -/
theorem tubeMap_mem (hG : IsLegProfile G) (p : Icc (0 : ℝ) 1 × pantsSet) :
    (tubeMap hG p).1.1 ∈ Icc (0 : ℝ) 1 ∧ (tubeMap hG p).1.2 ∈ Icc (0 : ℝ) 1 :=
  squareCone_mem (pantsCoord _).1.2.1 (pantsCoord _).1.2.2 _

/-- The map fills the square times the circle. -/
theorem exists_tubeMap_eq (hG : IsLegProfile G) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) (w : Circle) : ∃ p, tubeMap hG p = ((a, b), w) := by
  obtain ⟨ρ, hρ, ζ, hζ⟩ := exists_squareCone_eq ha hb
  obtain ⟨q, hq⟩ := surjective_pantsCoord (⟨ρ, hρ⟩, w)
  by_cases hl : ‖(q : ℂ) + 1 / 4‖ = 1 / 12
  · let v : Circle := Circle.exp π / ζ
    have hn : ‖(-1 / 4 + 1 / 12 * (v : ℂ)) + 1 / 4‖ = 1 / 12 := by
      rw [show -1 / 4 + 1 / 12 * (v : ℂ) + 1 / 4 = 1 / 12 * (v : ℂ) by ring, norm_mul,
        Circle.norm_coe]
      norm_num
    have b' := bounds_of_near_leg (z := -1 / 4 + 1 / 12 * (v : ℂ)) (by rw [hn]; norm_num)
    let z : pantsSet := ⟨-1 / 4 + 1 / 12 * (v : ℂ), by linarith [b'.1], hn.ge, by linarith [b'.2]⟩
    let one : Icc (0 : ℝ) 1 := ⟨1, right_mem_Icc.2 zero_le_one⟩
    refine ⟨(one, z), ?_⟩
    have e : pantsCoord (untwisted hG (one, z)) = pantsCoord q :=
      (pantsCoord_eq_iff _ _).2 (Or.inr ⟨(norm_untwist_add _ _).trans hn, hl⟩)
    rw [tubeMap, e, hq, turn_mul_legPhase_leg hG one
      (show (z : ℂ) + 1 / 4 = 1 / 12 * v by simp only [z]; ring), div_div_cancel, hζ]
  · obtain ⟨t, -, -, ht⟩ := exists_turn_eq (ζ / legPhase q)
    let s : Icc (0 : ℝ) 1 := ⟨Int.fract t, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    have hs : turn s = ζ / legPhase q := by
      rw [← ht, turn, turn, Circle.exp_eq_exp]
      exact ⟨-⌊t⌋, by simp only [s, Int.fract]; push_cast; ring⟩
    have hinv : untwist G s (radialTurn (-1 / 4) G (2 * π * (1 - (s : ℝ)), q)) = q := by
      rw [untwist, radialTurn_neg]
    have hn : ‖radialTurn (-1 / 4) G (2 * π * (1 - (s : ℝ)), (q : ℂ)) + 1 / 4‖ =
        ‖(q : ℂ) + 1 / 4‖ := by
      conv_rhs => rw [← hinv, norm_untwist_add]
    have hmem : radialTurn (-1 / 4) G (2 * π * (1 - (s : ℝ)), (q : ℂ)) ∈ pantsSet := by
      have e : radialTurn (-1 / 4) G (2 * π * (1 - (s : ℝ)), (q : ℂ)) =
          untwist G (2 - s) q := by
        rw [untwist, show -(2 * π * (1 - (2 - (s : ℝ)))) = 2 * π * (1 - s) by ring]
      rw [e]
      exact untwist_mem hG _ q.2
    refine ⟨(s, ⟨_, hmem⟩), ?_⟩
    have e : untwisted hG (s, ⟨_, hmem⟩) = q := Subtype.ext hinv
    rw [tubeMap, e, hq, hs, div_mul_cancel, hζ]

/-- **The waist.**  The segment over a point of the waist runs round the boundary of the square,
at that point of the circle. -/
theorem tubeMap_waist (hG : IsLegProfile G) (s : Icc (0 : ℝ) 1) {z : pantsSet} {w : Circle}
    (h : (z : ℂ) = w) : tubeMap hG (s, z) = (squareLoop (turn s), w) := by
  have e : untwisted hG (s, z) = z := Subtype.ext (untwist_of_far hG _ (by
    by_contra hc
    have := (bounds_of_near_leg (not_le.1 hc).le).1
    rw [h, Circle.norm_coe] at this
    linarith))
  rw [tubeMap, e, pantsCoord_waist h, legPhase_waist h, mul_one]
  simp only [squareCone, one_mul, add_sub_cancel, Prod.mk.eta]

end BordismPresentation.Model.Anomaly
