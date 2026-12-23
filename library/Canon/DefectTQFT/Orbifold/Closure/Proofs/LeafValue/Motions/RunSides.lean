/-
The sides of the squashed picture: climbing, joined, turning once at the right rim.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.RunCrossing

/-!
# The sides on the runs

The squash keeps the place of a side, and its height rises or falls as the signs of a small scale
say.  So an inner side climbs to the neighbour whose end it shares, the left rim falls and the
right rim turns once beyond all strands.  Between the first and the last place all of them are in
the band, so their heights are among the times of their layer.

## Main results

* `FurtherProofs.Orbifold.RunSetting.side_climbs`, `side_time`, `side_join`, `side_start`,
  `rim_shape`: the sides of the squashed picture.
-/

open CategoryTheory MonoidalCategory Set Filter Topology RibbonGraphB DefectTQFT
open FieldTheoryResults.Orbifold RibbonGraphB.Diagram
open DefectTQFT.DualModel (abs_outward)

universe v u

noncomputable section

namespace FurtherProofs.Orbifold

variable {C : Type u} [Category.{v} C] {g : ℕ} {E : Figure C} {T : C} {sl : Fin g → C}
  {R : ℝ × ℝ → ℝ × ℝ} {N : ℕ} {coupon : RegionIndex g → Bool → Arrow C}
  {P : StraightenedPicture E T sl R N coupon}

namespace RunSetting

variable {S : RunSetting P} (x : RegionIndex g) (c : Bool)

/-- The velocity of a leg after the squash, by its old place and its height. -/
theorem deriv_leg (j : Fin 4) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (deriv (S.leg x c j) t).2.1 = deriv (P.across x c j) t ∧
      outward c * (deriv (S.leg x c j) t).2.2 = deriv (S.height x c j) t := by
  obtain ⟨hu, hz, -⟩ := S.exists_deriv_height x c j ht
  refine ⟨hu, ?_⟩
  rw [hz, ← mul_assoc, show outward c * outward c = 1 by cases c <;> simp [outward], one_mul]

/-- In the band a height is among the times of the run of its layer. -/
theorem height_mem (j : Fin 4) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hT : P.sheet x c j t ∈ Icc P.p P.q) :
    S.height x c j t ∈ Ioo (S.low (layerOf x)) (S.high (layerOf x)) := by
  rw [(S.height_band x c j ht hT).1]
  obtain ⟨φ₀, φ₁⟩ := S.profile.range (layerOf x) (P.across x c j t)
  obtain ⟨T₀, T₁⟩ := hT
  have hpq := P.p_lt
  have hε := S.ε_pos
  have hε' := S.ε_le
  have hl := mul_le_mul_of_nonneg_left φ₀ (by linarith : (0 : ℝ) ≤ (P.q - P.p) / 10)
  have hh := mul_le_mul_of_nonneg_left φ₁ (by linarith : (0 : ℝ) ≤ (P.q - P.p) / 10)
  have hTl := mul_le_mul_of_nonneg_left T₀ hε.le
  have hTh := mul_le_mul_of_nonneg_left T₁ hε.le
  have hεδ := mul_pos hε S.δ_pos
  generalize layerOf x = i at *
  fin_cases i <;> simp [low, high] at * <;> constructor <;> linarith

/-- **A side leg is in the times of its layer** between the first and the last place. -/
theorem side_time (out : Bool) : ∀ t ∈ Icc (0 : ℝ) 1,
    (S.leg x c (outLeg x out) t).2.1 ∈ Icc S.first S.last →
      sheetTime c (S.leg x c (outLeg x out) t).2.2 ∈
        Ioo (S.low (layerOf x)) (S.high (layerOf x)) := by
  intro t ht hmem
  rw [S.leg_place x c _ ht] at hmem
  refine height_mem x c _ ht ?_
  rcases le_or_gt t P.tip with htt | htt
  · exact Ioo_subset_Icc_self (P.side_band x c out ⟨ht.1, htt⟩)
  refine (P.side_across x c out (fun hx => ?_) t ⟨htt.le, ht.2⟩).2
  have hb := StraightenedPicture.rim_beyond S.profile c hx (t := t) ⟨htt.le, ht.2⟩
  have := S.profile.start_lt
  have := S.profile.last_lt
  have := S.profile.top_lt
  cases out <;> simp only [Bool.false_eq_true, if_false, if_true] at hb <;>
    linarith [hmem.1, hmem.2]

/-- **An inner side leg climbs**, moving across outside the room. -/
theorem side_climbs (hS : S.IsRunScale) (out : Bool) (hx : ¬ IsRim x out) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      (|(S.leg x c (outLeg x out) t).2.1 - rayPlace (.inl x)| < P.room ∨
        P.room ≤ outward out * ((S.leg x c (outLeg x out) t).2.1 - rayPlace (.inl x)) ∧
          0 < outward out * (deriv (S.leg x c (outLeg x out)) t).2.1) ∧
      0 < outward out * outward c * (deriv (S.leg x c (outLeg x out)) t).2.2 := by
  intro t ht
  obtain ⟨hu, hh⟩ := deriv_leg (S := S) x c (outLeg x out) ht
  rw [hu, S.leg_place x c _ ht, mul_assoc, hh]
  exact ⟨P.side_step c hx ht, hS.climbs x c out hx t ht⟩

/-- **A side leg leaves its strand** for the places of its side. -/
theorem side_start (out : Bool) :
    P.room ≤ |(S.leg x c (outLeg x out) 1).2.1 - rayPlace (.inl x)| ∧
      |(S.leg x c (outLeg x out) 0).2.1 - rayPlace (.inl x)| < P.room := by
  rw [S.leg_place x c _ (right_mem_Icc.2 zero_le_one),
    S.leg_place x c _ (left_mem_Icc.2 zero_le_one)]
  refine ⟨?_, (S.scaled_zero x c _).1⟩
  have h := (P.side_own x c out 1 ⟨P.tip_mem.2.le, le_rfl⟩).trans_le (le_abs_self _)
  rw [abs_mul, abs_outward, one_mul] at h
  simp only [StraightenedPicture.across]
  linarith [P.room_pos]

/-- **Neighbours share the ends of their side legs**, strictly between their strands. -/
theorem side_join (out : Bool) (x' : RegionIndex g) (l : Fin 3) (h : regionAcross x
      (bif out == x.isLeft then leftIdx (regionAbove x) else rightIdx (regionAbove x)) =
        some (x', l)) :
    S.leg x c (outLeg x out) 1 = S.leg x' c (outLeg x' !out) 1 ∧
      P.room < outward out * ((S.leg x c (outLeg x out) 1).2.1 - rayPlace (.inl x)) ∧
      P.room < outward out * (rayPlace (.inl x') - (S.leg x c (outLeg x out) 1).2.1) := by
  have e := P.side_join x c out x' l h
  refine ⟨congrArg S.move e, ?_⟩
  rw [S.leg_place x c _ (right_mem_Icc.2 zero_le_one)]
  simp only [StraightenedPicture.across]
  have hown := P.side_own x c out 1 ⟨P.tip_mem.2.le, le_rfl⟩
  have hown' := P.side_own x' c (!out) 1 ⟨P.tip_mem.2.le, le_rfl⟩
  rw [← e] at hown'
  have := P.room_pos
  constructor <;> cases out <;>
    simp only [outward, Bool.not_false, Bool.not_true, Bool.false_eq_true, if_false,
      if_true] at * <;>
    linarith

/-- **A rim leg climbs beyond the strands**: on the right it turns there once and has come down
under the level at `last`, on the left it falls all along. -/
theorem rim_shape (hS : S.IsRunScale) (out : Bool) (hx : IsRim x out) :
    ∃ s₁ ∈ Ioo (0 : ℝ) 1,
    (∀ t ∈ Icc 0 s₁, |(S.leg x c (outLeg x out) t).2.1 - rayPlace (.inl x)| < P.room ∨
      P.room ≤ outward out * ((S.leg x c (outLeg x out) t).2.1 - rayPlace (.inl x)) ∧
        0 < outward out * (deriv (S.leg x c (outLeg x out)) t).2.1) ∧
    (∀ t ∈ Icc s₁ 1, if out then S.last < (S.leg x c (outLeg x out) t).2.1
      else (S.leg x c (outLeg x out) t).2.1 < S.first) ∧
    if out then ∃ t₀ ∈ Ioo 0 s₁,
      S.last < (S.leg x c (outLeg x out) t₀).2.1 ∧
      sheetTime c (S.leg x c (outLeg x out) t₀).2.2 < S.high (layerOf x) ∧
      (∀ t ∈ Ico 0 t₀, 0 < outward c * (deriv (S.leg x c (outLeg x out)) t).2.2) ∧
      (∀ t ∈ Ioc t₀ 1, outward c * (deriv (S.leg x c (outLeg x out)) t).2.2 < 0) ∧
      iteratedDeriv 2 (fun t => (S.leg x c (outLeg x out) t).2.2) t₀ ≠ 0 ∧
      ∀ t ∈ Icc 0 t₀, (S.leg x c (outLeg x out) t).2.1 = S.last →
        sheetTime c (S.leg x c (outLeg x out) s₁).2.2 < sheetTime c (S.leg x c (outLeg x out) t).2.2
    else ∀ t ∈ Icc (0 : ℝ) 1, outward c * (deriv (S.leg x c (outLeg x out)) t).2.2 < 0 := by
  have hpos : (0 : ℝ) < P.tip := by linarith [P.tip_mem.1]
  have hsub : ∀ t ∈ Icc 0 P.tip, t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨ht.1, ht.2.trans P.tip_mem.2.le⟩
  refine ⟨P.tip, ⟨hpos, P.tip_mem.2⟩, fun t ht => ?_, fun t ht => ?_, ?_⟩
  · rw [S.leg_place x c _ (hsub t ht), (deriv_leg x c _ (hsub t ht)).1]
    exact P.side_screen x c out ht
  · rw [S.leg_place x c _ ⟨hpos.le.trans ht.1, ht.2⟩]
    have := StraightenedPicture.rim_beyond S.profile c hx ht
    have := S.profile.start_lt
    have := S.profile.last_lt
    have := S.profile.top_lt
    cases out <;> simp only [Bool.false_eq_true, if_false, if_true] at * <;> linarith
  cases out
  · simp only [Bool.false_eq_true, if_false]
    intro t ht
    rw [(deriv_leg x c _ ht).2]
    exact hS.falls x c hx t ht
  simp only [if_true]
  obtain ⟨t₀, ht₀, hlast, hup, hdown, hsecond, hbelow⟩ := hS.turns x c hx
  have ht₀' : t₀ ∈ Icc 0 P.tip := Ioo_subset_Icc_self ht₀
  refine ⟨t₀, ht₀, ?_, ?_, fun t ht => ?_, fun t ht => ?_, ?_, fun t ht he => ?_⟩
  · rwa [S.leg_place x c _ (hsub t₀ ht₀')]
  · exact (height_mem x c _ (hsub t₀ ht₀')
      (Ioo_subset_Icc_self (P.side_band x c true ht₀'))).2
  · rw [(deriv_leg x c _ ⟨ht.1, (ht.2.trans ht₀.2).le.trans P.tip_mem.2.le⟩).2]
    exact hup t ht
  · rw [(deriv_leg x c _ ⟨(ht₀.1.trans ht.1).le, ht.2⟩).2]
    exact hdown t ht
  · rw [show (fun t => (S.leg x c (outLeg x true) t).2.2) =
      fun t => 1 / 2 + outward c * S.height x c (outLeg x true) t from
      funext fun t => (half_add_sheetTime c _).symm,
      iteratedDeriv_const_add two_pos, iteratedDeriv_const_mul_field]
    exact mul_ne_zero (by cases c <;> simp [outward]) hsecond
  · rw [S.leg_place x c _ (hsub t ⟨ht.1, ht.2.trans ht₀.2.le⟩)] at he
    exact hbelow t ht he

end RunSetting

end FurtherProofs.Orbifold

end
