import Canon.Lemmas.Braid.Homological.DehnTwistLift
import Canon.Lemmas.Braid.Homological.FigureEightTorus
import Canon.Lemmas.Braid.Homological.TorusTwist
import Canon.Lemmas.SingularHomology.TorusEigenclass

/-!
# A class of the second homology on which a half twist acts as `-q`

Let `h` be a member of `Braid.discHomeoGroup P` that acts as the twist of angle `π` about a
centre `c` with radius `ρ`, so that it turns the disc of radius `ρ / 2` about `c` by a half
turn, and suppose that exactly two marked points lie in that disc and all others at distance
at least `ρ` from `c`: `h` is a half twist that exchanges the two marked points.  Let `τ` be a
torus in the cover `Braid.LKCover P` above the torus of configurations `(s, t) ↦ {X s, Y t}`
of a closed curve `X` in the disc of radius `ρ / 2` and a closed curve `Y` outside the twist.

The lift `F` of `h` satisfies `F (F e) = q (q e)` at the points `e` of the torus, where `q` is
the covering transformation `(1, 0)`: the square of `h` is the full twist, which turns the
difference of `X s` and each of the two marked points once.  So on the image `v` of the
fundamental class of the torus `F² v = q² v`, and the class `w = F v - q v` satisfies
`F w = -q w`.  The cup functional of the directions of `{x, y} ↦ (x - b) (y - b)` at two marked
points does not see `q`, and it tells `v` from `F v` when the curves `h ∘ X`, `h ∘ Y` have a
different integer `turns X b₁ * turns Y b₂ - turns Y b₁ * turns X b₂`; then `w` is not zero.

A twist does not change the number of turns of a closed curve about a point, so the integer
of the image curves at `b₁`, `b₂` is the integer of `X`, `Y` at the marked points that `h`
maps to `b₁`, `b₂`.

## Main results

* `Braid.exists_homologyTwo_map_eq_neg_deck_of_pairTorus`: a non-zero class `w` of the second
  homology of the cover with `F w = -q w`.
* `Braid.exists_homologyTwo_map_eq_neg_deck_of_rotate`: the same, with the condition stated by
  the numbers of turns of `X` and `Y` alone.
* `Braid.exists_homologyTwo_map_eq_neg_deck_of_halfTwist_of_pairTorus`: the same for the half
  twists of the disc with its `n` standard punctures.
* `Braid.exists_homologyTwo_map_eq_neg_deck_four`: for four punctures, the lift of the half
  twist `σ_0` with the radius `1 / 2` acts as `-q` on a non-zero class of the second homology.
-/

open CategoryTheory Metric

namespace Braid

variable {P : Finset (Metric.ball (0 : ℂ) 1)}

/-- **A class of the second homology on which a half twist acts as `-q`.**  Let `h` be a member
of `discHomeoGroup P` that acts as the twist of angle `π` about `c` with radius `ρ`, with exactly
two marked points in the disc of radius `ρ / 2` about `c` and all others at distance at least
`ρ` from `c`.  Let `F` be a continuous self-map of the cover that lies above the action of `h`,
commutes with the covering transformations and fixes the base point.  Let `τ` be a torus in the
cover above the torus of configurations `(s, t) ↦ {X s, Y t}`, with the curve `X` in the disc of
radius `ρ / 2` about `c` and the curve `Y` at distance at least `ρ` from `c`, let `X' = h ∘ X`
and `Y' = h ∘ Y` be the image curves and `b₁`, `b₂` marked points.  If the integers
`turns X b₁ * turns Y b₂ - turns Y b₁ * turns X b₂` and
`turns X' b₁ * turns Y' b₂ - turns Y' b₁ * turns X' b₂` are different, then the second singular
homology of the cover has a non-zero class `w` with `F w = -q w` for the induced maps, where
`q` is the covering transformation `(1, 0)`. -/
theorem exists_homologyTwo_map_eq_neg_deck_of_pairTorus {c : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hc : ‖c‖ + ρ ≤ 1) (h : discHomeoGroup P)
    (hh : ∀ z : closedBall (0 : ℂ) 1, (h.1 z : ℂ) = DiscTwist.rotate c ρ Real.pi z)
    (hP : ∀ p ∈ P, ‖(p : ℂ) - c‖ ≤ ρ / 2 ∨ ρ ≤ ‖(p : ℂ) - c‖)
    (hcard : (P.filter fun p : ball (0 : ℂ) 1 => ‖(p : ℂ) - c‖ ≤ ρ / 2).card = 2)
    (F : C(LKCover P, LKCover P))
    (hF : ∀ e, LKCover.proj P (F e) = PairConfig.map P h (LKCover.proj P e))
    (hFdeck : ∀ a e, F (LKCover.deck P a e) = LKCover.deck P a (F e))
    (hFbase : F (LKCover.base P) = LKCover.base P)
    (τ : C(Circle × Circle, LKCover P))
    {X Y : Circle → ℂ} (hX : Continuous X) (hY : Continuous Y)
    (hX1 : ∀ s, ‖X s‖ ≤ 1) (hY1 : ∀ t, ‖Y t‖ ≤ 1)
    (hXP : ∀ s, X s ∉ punctures P) (hYP : ∀ t, Y t ∉ punctures P) (hXY : ∀ s t, X s ≠ Y t)
    (hτ : ∀ s t, LKCover.proj P (τ (s, t)) =
      PairConfig.mk P ⟨X s, mem_closedBall_zero_iff.2 (hX1 s)⟩
        ⟨Y t, mem_closedBall_zero_iff.2 (hY1 t)⟩ (hXP s) (hYP t)
        (fun h => hXY s t (congrArg Subtype.val h)))
    (hXin : ∀ s, ‖X s - c‖ ≤ ρ / 2) (hYout : ∀ t, ρ ≤ ‖Y t - c‖)
    {X' Y' : Circle → ℂ} (hX' : Continuous X') (hY' : Continuous Y')
    (hXX' : ∀ s, ((h.1 ⟨X s, mem_closedBall_zero_iff.2 (hX1 s)⟩ : closedBall (0 : ℂ) 1) : ℂ) =
      X' s)
    (hYY' : ∀ t, ((h.1 ⟨Y t, mem_closedBall_zero_iff.2 (hY1 t)⟩ : closedBall (0 : ℂ) 1) : ℂ) =
      Y' t)
    (hX'P : ∀ s, X' s ∉ punctures P) (hY'P : ∀ t, Y' t ∉ punctures P)
    {b₁ b₂ : ℂ} (hb₁ : b₁ ∈ punctures P) (hb₂ : b₂ ∈ punctures P)
    (hdeg : Circle.turns hX (ne_of_mem_punctures hXP hb₁) *
        Circle.turns hY (ne_of_mem_punctures hYP hb₂) -
      Circle.turns hY (ne_of_mem_punctures hYP hb₁) *
        Circle.turns hX (ne_of_mem_punctures hXP hb₂) ≠
      Circle.turns hX' (ne_of_mem_punctures hX'P hb₁) *
        Circle.turns hY' (ne_of_mem_punctures hY'P hb₂) -
      Circle.turns hY' (ne_of_mem_punctures hY'P hb₁) *
        Circle.turns hX' (ne_of_mem_punctures hX'P hb₂)) :
    ∃ w : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 2).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of (LKCover P)),
      w ≠ 0 ∧
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom F)).hom w =
      -(((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom ((LKCover.deck P (Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ))) :
          LKCover P ≃ₜ LKCover P) : C(LKCover P, LKCover P)))).hom w := by
  -- the direction maps along the image of the torus under `F`
  have key : ∀ {b : ℂ} (hb : b ∈ punctures P) (s t : Circle),
      LKCover.pointDir P hb (F (τ (s, t))) =
        Circle.direction (X' s - b) (sub_ne_zero.2 (ne_of_mem_punctures hX'P hb s)) *
          Circle.direction (Y' t - b) (sub_ne_zero.2 (ne_of_mem_punctures hY'P hb t)) := by
    intro b hb s t
    have he : LKCover.proj P (F (τ (s, t))) = _ :=
      ((hF _).trans (congrArg _ (hτ s t))).trans (PairConfig.map_mk h _ _ _)
    rw [LKCover.pointDir_of_proj_eq hb _ _ _ _ he
      (by rw [hXX']; exact sub_ne_zero.2 (ne_of_mem_punctures hX'P hb s))
      (by rw [hYY']; exact sub_ne_zero.2 (ne_of_mem_punctures hY'P hb t))]
    congr 1
    · exact Circle.direction_eq_direction (by rw [hXX']) _ _
    · exact Circle.direction_eq_direction (by rw [hYY']) _ _
  -- the square of `F` on the torus
  have hsq : ∀ p : Circle × Circle, F (F (τ p)) =
      LKCover.deck P (Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ)))
        (LKCover.deck P (Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ))) (τ p)) := by
    rintro ⟨s, t⟩
    have h2 : ∀ z : closedBall (0 : ℂ) 1, (((h * h : discHomeoGroup P).1 z :
        closedBall (0 : ℂ) 1) : ℂ) = DiscTwist.rotate c ρ (2 * Real.pi) z := by
      intro z
      show ((h.1 (h.1 z) : closedBall (0 : ℂ) 1) : ℂ) = _
      rw [hh, hh, DiscTwist.rotate_rotate]
      congr 1
      ring
    have h3 := LKCover.eq_deck_of_rotate_two_pi hρ hc (h * h) h2 hP
      (F := fun e => F (F e)) (F.continuous.comp F.continuous)
      (fun e => by
        rw [hF, hF]
        exact (PairConfig.mapFun_mul P h h _).symm)
      (fun a e => by rw [hFdeck, hFdeck]) (by rw [hFbase, hFbase])
      (hXP s) (hYP t) (fun h => hXY s t (congrArg Subtype.val h)) (hXin s) (hYout t)
      (τ (s, t)) (hτ s t)
    rw [hcard] at h3
    rw [h3, ← Homeomorph.mul_apply, ← map_mul]
    rfl
  exact AlgebraicTopology.exists_homologyTwo_map_eq_neg_map_of_torus F
    ((LKCover.deck P (Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ))) : LKCover P ≃ₜ LKCover P) :
      C(LKCover P, LKCover P)) τ (LKCover.pointDir P hb₁) (LKCover.pointDir P hb₂) _ _ _ _ _ _ _ _
    (fun s t => LKCover.pointDir_pairTorus τ hX1 hY1 hXP hYP hXY hτ hb₁ s t)
    (fun s t => LKCover.pointDir_pairTorus τ hX1 hY1 hXP hYP hXY hτ hb₂ s t)
    (fun s t => key hb₁ s t) (fun s t => key hb₂ s t) (fun _ => rfl) (fun _ => rfl)
    (fun e => hFdeck _ e) hsq hdeg

/-- **A class of the second homology on which a half twist acts as `-q`, by numbers of turns.**
Let `h` be a member of `discHomeoGroup P` that acts as the twist of angle `π` about `c` with
radius `ρ`, with exactly two marked points in the disc of radius `ρ / 2` about `c` and all
others at distance at least `ρ` from `c`; let it map the marked point `a₁` to the marked point
`b₁` and fix the marked point `b₂`.  Let `F` be a continuous self-map of the cover that lies
above the action of `h`, commutes with the covering transformations and fixes the base point,
and `τ` a torus in the cover above the torus of configurations `(s, t) ↦ {X s, Y t}`, with the
curve `X` in the disc of radius `ρ / 2` about `c` and the curve `Y` at distance at least `ρ`
from `c`.  If the integer
`(turns X b₁ - turns X a₁) * turns Y b₂ - (turns Y b₁ - turns Y a₁) * turns X b₂` is not zero,
then the second singular homology of the cover has a non-zero class `w` with `F w = -q w`,
where `q` is the covering transformation `(1, 0)`. -/
theorem exists_homologyTwo_map_eq_neg_deck_of_rotate {c : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hc : ‖c‖ + ρ ≤ 1) (h : discHomeoGroup P)
    (hh : ∀ z : closedBall (0 : ℂ) 1, (h.1 z : ℂ) = DiscTwist.rotate c ρ Real.pi z)
    (hP : ∀ p ∈ P, ‖(p : ℂ) - c‖ ≤ ρ / 2 ∨ ρ ≤ ‖(p : ℂ) - c‖)
    (hcard : (P.filter fun p : ball (0 : ℂ) 1 => ‖(p : ℂ) - c‖ ≤ ρ / 2).card = 2)
    {a₁ b₁ b₂ : ℂ} (ha₁ : a₁ ∈ punctures P) (hb₁ : b₁ ∈ punctures P) (hb₂ : b₂ ∈ punctures P)
    (hab : DiscTwist.rotate c ρ Real.pi a₁ = b₁) (hbb : DiscTwist.rotate c ρ Real.pi b₂ = b₂)
    (F : C(LKCover P, LKCover P))
    (hF : ∀ e, LKCover.proj P (F e) = PairConfig.map P h (LKCover.proj P e))
    (hFdeck : ∀ a e, F (LKCover.deck P a e) = LKCover.deck P a (F e))
    (hFbase : F (LKCover.base P) = LKCover.base P)
    (τ : C(Circle × Circle, LKCover P))
    {X Y : Circle → ℂ} (hX : Continuous X) (hY : Continuous Y)
    (hX1 : ∀ s, ‖X s‖ ≤ 1) (hY1 : ∀ t, ‖Y t‖ ≤ 1)
    (hXP : ∀ s, X s ∉ punctures P) (hYP : ∀ t, Y t ∉ punctures P) (hXY : ∀ s t, X s ≠ Y t)
    (hτ : ∀ s t, LKCover.proj P (τ (s, t)) =
      PairConfig.mk P ⟨X s, mem_closedBall_zero_iff.2 (hX1 s)⟩
        ⟨Y t, mem_closedBall_zero_iff.2 (hY1 t)⟩ (hXP s) (hYP t)
        (fun h => hXY s t (congrArg Subtype.val h)))
    (hXin : ∀ s, ‖X s - c‖ ≤ ρ / 2) (hYout : ∀ t, ρ ≤ ‖Y t - c‖)
    (hdeg : (Circle.turns hX (ne_of_mem_punctures hXP hb₁) -
          Circle.turns hX (ne_of_mem_punctures hXP ha₁)) *
        Circle.turns hY (ne_of_mem_punctures hYP hb₂) -
      (Circle.turns hY (ne_of_mem_punctures hYP hb₁) -
          Circle.turns hY (ne_of_mem_punctures hYP ha₁)) *
        Circle.turns hX (ne_of_mem_punctures hXP hb₂) ≠ 0) :
    ∃ w : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 2).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of (LKCover P)),
      w ≠ 0 ∧
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom F)).hom w =
      -(((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom ((LKCover.deck P (Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ))) :
          LKCover P ≃ₜ LKCover P) : C(LKCover P, LKCover P)))).hom w := by
  have hX'P : ∀ s, DiscTwist.rotate c ρ Real.pi (X s) ∉ punctures P := fun s hs =>
    hXP s ((h.2.2 ⟨X s, mem_closedBall_zero_iff.2 (hX1 s)⟩).1 (by rw [hh]; exact hs))
  have hY'P : ∀ t, DiscTwist.rotate c ρ Real.pi (Y t) ∉ punctures P := fun t ht =>
    hYP t ((h.2.2 ⟨Y t, mem_closedBall_zero_iff.2 (hY1 t)⟩).1 (by rw [hh]; exact ht))
  have e : ∀ {Z : Circle → ℂ} (hZ : Continuous Z) (hZP : ∀ s, Z s ∉ punctures P)
      (hZ'P : ∀ s, DiscTwist.rotate c ρ Real.pi (Z s) ∉ punctures P) {p b : ℂ}
      (hp : p ∈ punctures P) (hb : b ∈ punctures P) (_ : DiscTwist.rotate c ρ Real.pi p = b),
      Circle.turns (X := fun s => DiscTwist.rotate c ρ Real.pi (Z s))
        ((DiscTwist.continuous_rotate c ρ Real.pi).comp hZ) (ne_of_mem_punctures hZ'P hb) =
      Circle.turns hZ (ne_of_mem_punctures hZP hp) := by
    intro Z hZ hZP hZ'P p b hp hb hpb
    rw [← Circle.turns_rotate c hρ.ne' Real.pi hZ (ne_of_mem_punctures hZP hp)
      (fun s hs => ne_of_mem_punctures hZ'P hb s (hs.trans hpb))]
    exact Circle.turns_congr _ hpb.symm _ _
  refine exists_homologyTwo_map_eq_neg_deck_of_pairTorus hρ hc h hh hP hcard F hF hFdeck hFbase
    τ hX hY hX1 hY1 hXP hYP hXY hτ hXin hYout
    (X' := fun s => DiscTwist.rotate c ρ Real.pi (X s))
    (Y' := fun t => DiscTwist.rotate c ρ Real.pi (Y t))
    ((DiscTwist.continuous_rotate c ρ Real.pi).comp hX)
    ((DiscTwist.continuous_rotate c ρ Real.pi).comp hY)
    (fun s => hh _) (fun t => hh _) hX'P hY'P hb₁ hb₂ ?_
  rw [e hX hXP hX'P ha₁ hb₁ hab, e hY hYP hY'P ha₁ hb₁ hab, e hX hXP hX'P hb₂ hb₂ hbb,
    e hY hYP hY'P hb₂ hb₂ hbb]
  intro heq
  apply hdeg
  linear_combination heq

/-- For a radius `ρ` between `2 / (n + 1)` and `3 / (n + 1)`, each standard puncture lies in the
disc of radius `ρ / 2` about the midpoint of `p_i` and `p_{i+1}`, which happens exactly for
`p_i` and `p_{i+1}`, or at distance at least `ρ` from the midpoint. -/
theorem standardCoord_sub_standardMid_cases (n i j : ℕ) {ρ : ℝ}
    (h₁ : 2 / ((n : ℝ) + 1) ≤ ρ) (h₂ : ρ ≤ 3 / ((n : ℝ) + 1)) :
    ((j = i ∨ j = i + 1) ∧ ‖(standardCoord n j : ℂ) - (standardMid n i : ℂ)‖ ≤ ρ / 2) ∨
      ((j ≠ i ∧ j ≠ i + 1) ∧ ρ ≤ ‖(standardCoord n j : ℂ) - (standardMid n i : ℂ)‖) := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h3 : 1 / ((n : ℝ) + 1) ≤ ρ / 2 := by
    have e : 2 / ((n : ℝ) + 1) = 2 * (1 / ((n : ℝ) + 1)) := by ring
    linarith
  rw [norm_standardCoord_sub_standardMid]
  rcases lt_trichotomy j i with hlt | rfl | hgt
  · right
    refine ⟨⟨by omega, by omega⟩, h₂.trans ?_⟩
    rw [div_le_div_iff_of_pos_right hn]
    have h' : (j : ℝ) + 1 ≤ i := by exact_mod_cast hlt
    rw [abs_of_nonpos (by linarith)]
    linarith
  · left
    refine ⟨Or.inl rfl, ?_⟩
    rw [sub_self, mul_zero, zero_sub, abs_neg, abs_one]
    exact h3
  · rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with heq | hlt
    · left
      refine ⟨Or.inr heq.symm, ?_⟩
      have h' : (j : ℝ) = (i : ℝ) + 1 := by exact_mod_cast heq.symm
      rw [h', add_sub_cancel_left, mul_one]
      norm_num
      simpa using h3
    · right
      refine ⟨⟨by omega, by omega⟩, h₂.trans ?_⟩
      rw [div_le_div_iff_of_pos_right hn]
      have h' : (i : ℝ) + 2 ≤ j := by exact_mod_cast hlt
      rw [abs_of_nonneg (by linarith)]
      linarith

/-- For a radius `ρ` between `2 / (n + 1)` and `3 / (n + 1)`, every standard puncture lies in the
disc of radius `ρ / 2` about the midpoint of `p_i` and `p_{i+1}` or at distance at least `ρ`
from the midpoint. -/
theorem standardPunctures_sub_standardMid (n i : ℕ) {ρ : ℝ} (h₁ : 2 / ((n : ℝ) + 1) ≤ ρ)
    (h₂ : ρ ≤ 3 / ((n : ℝ) + 1)) (p : ball (0 : ℂ) 1) (hp : p ∈ standardPunctures n) :
    ‖(p : ℂ) - (standardMid n i : ℂ)‖ ≤ ρ / 2 ∨ ρ ≤ ‖(p : ℂ) - (standardMid n i : ℂ)‖ := by
  obtain ⟨j, hj⟩ := mem_punctures_standardPunctures.1 ⟨p, hp, rfl⟩
  rw [← hj]
  rcases standardCoord_sub_standardMid_cases n i j h₁ h₂ with h | h
  · exact Or.inl h.2
  · exact Or.inr h.2

/-- For a radius `ρ` between `2 / (n + 1)` and `3 / (n + 1)`, exactly two standard punctures lie
in the disc of radius `ρ / 2` about the midpoint of `p_i` and `p_{i+1}`. -/
theorem card_filter_standardPunctures {n i : ℕ} (hi : i + 1 < n) {ρ : ℝ}
    (h₁ : 2 / ((n : ℝ) + 1) ≤ ρ) (h₂ : ρ ≤ 3 / ((n : ℝ) + 1)) :
    ((standardPunctures n).filter fun p : ball (0 : ℂ) 1 =>
      ‖(p : ℂ) - (standardMid n i : ℂ)‖ ≤ ρ / 2).card = 2 := by
  have hρ : 0 < ρ := lt_of_lt_of_le (by positivity) h₁
  obtain ⟨a, ha, hac⟩ := standardCoord_mem_punctures (n := n) (j := i) (by omega)
  obtain ⟨b, hb, hbc⟩ := standardCoord_mem_punctures (n := n) (j := i + 1) hi
  have hab : a ≠ b := by
    intro h
    have h1 : (standardCoord n i : ℂ) = (standardCoord n (i + 1) : ℂ) := by
      rw [← hac, ← hbc, h]
    have h2 := Complex.ofReal_injective h1
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [standardCoord, standardCoord, div_left_inj' hn.ne'] at h2
    push_cast at h2
    linarith
  rw [Finset.card_eq_two]
  refine ⟨a, b, hab, ?_⟩
  ext p
  rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hp, hle⟩
    obtain ⟨j, hj⟩ := mem_punctures_standardPunctures.1 ⟨p, hp, rfl⟩
    rw [← hj] at hle
    rcases standardCoord_sub_standardMid_cases n i j h₁ h₂ with h | h
    · rcases h.1 with h' | h'
      · exact Or.inl (Subtype.ext (by rw [← hj, h', hac]))
      · exact Or.inr (Subtype.ext (by rw [← hj, h', hbc]))
    · exact absurd (hle.trans_lt (half_lt_self hρ)) (not_lt.2 h.2)
  · rintro (rfl | rfl)
    · refine ⟨ha, ?_⟩
      rw [hac]
      rcases standardCoord_sub_standardMid_cases n i i h₁ h₂ with h | h
      · exact h.2
      · exact absurd rfl h.1.1
    · refine ⟨hb, ?_⟩
      rw [hbc]
      rcases standardCoord_sub_standardMid_cases n i (i + 1) h₁ h₂ with h | h
      · exact h.2
      · exact absurd rfl h.1.2

/-- **The half twists act as `-q` on a class of the second homology.**  For the disc with its
`n` standard punctures, let `g` be a member of the group that acts as the twist of angle `π`
about the midpoint of `p_i` and `p_{i+1}` with a radius `ρ` between `2 / (n + 1)` and
`3 / (n + 1)`, a half twist that exchanges `p_i` and `p_{i+1}`, and let `F` be a continuous
self-map of the cover that lies above the action of `g`, commutes with the covering
transformations and fixes the base point.  Let `τ` be a torus in the cover above the torus of
configurations `(s, t) ↦ {X s, Y t}`, with the curve `X` in the disc of radius `ρ / 2` about the
midpoint and the curve `Y` at distance at least `ρ` from it, and let `p_j` be a puncture other
than `p_i` and `p_{i+1}`.  If the integer
`(turns X p_i - turns X p_{i+1}) * turns Y p_j - (turns Y p_i - turns Y p_{i+1}) * turns X p_j`
is not zero, then the second singular homology of the cover has a non-zero class `w` with
`F w = -q w`, where `q` is the covering transformation `(1, 0)`. -/
theorem exists_homologyTwo_map_eq_neg_deck_of_halfTwist_of_pairTorus (n : ℕ) (i : Fin (n - 1))
    {j : ℕ} (hj : j < n) (hji : j ≠ i) (hji' : j ≠ i + 1) {ρ : ℝ}
    (h₁ : 2 / ((n : ℝ) + 1) ≤ ρ) (h₂ : ρ ≤ 3 / ((n : ℝ) + 1))
    (g : discHomeoGroup (standardPunctures n))
    (hg : ∀ z : closedBall (0 : ℂ) 1,
      (g.1 z : ℂ) = DiscTwist.rotate (standardMid n i) ρ Real.pi z)
    (F : C(LKCover (standardPunctures n), LKCover (standardPunctures n)))
    (hF : ∀ e, LKCover.proj (standardPunctures n) (F e) =
      PairConfig.map (standardPunctures n) g (LKCover.proj (standardPunctures n) e))
    (hFdeck : ∀ a e, F (LKCover.deck (standardPunctures n) a e) =
      LKCover.deck (standardPunctures n) a (F e))
    (hFbase : F (LKCover.base (standardPunctures n)) = LKCover.base (standardPunctures n))
    (τ : C(Circle × Circle, LKCover (standardPunctures n)))
    {X Y : Circle → ℂ} (hX : Continuous X) (hY : Continuous Y)
    (hX1 : ∀ s, ‖X s‖ ≤ 1) (hY1 : ∀ t, ‖Y t‖ ≤ 1)
    (hXP : ∀ s, X s ∉ punctures (standardPunctures n))
    (hYP : ∀ t, Y t ∉ punctures (standardPunctures n)) (hXY : ∀ s t, X s ≠ Y t)
    (hτ : ∀ s t, LKCover.proj (standardPunctures n) (τ (s, t)) =
      PairConfig.mk (standardPunctures n) ⟨X s, mem_closedBall_zero_iff.2 (hX1 s)⟩
        ⟨Y t, mem_closedBall_zero_iff.2 (hY1 t)⟩ (hXP s) (hYP t)
        (fun h => hXY s t (congrArg Subtype.val h)))
    (hXin : ∀ s, ‖X s - (standardMid n i : ℂ)‖ ≤ ρ / 2)
    (hYout : ∀ t, ρ ≤ ‖Y t - (standardMid n i : ℂ)‖)
    (hi : (i : ℕ) < n) (hi' : (i : ℕ) + 1 < n)
    (hdeg : (Circle.turns hX (ne_of_mem_punctures hXP (standardCoord_mem_punctures hi)) -
          Circle.turns hX (ne_of_mem_punctures hXP (standardCoord_mem_punctures hi'))) *
        Circle.turns hY (ne_of_mem_punctures hYP (standardCoord_mem_punctures hj)) -
      (Circle.turns hY (ne_of_mem_punctures hYP (standardCoord_mem_punctures hi)) -
          Circle.turns hY (ne_of_mem_punctures hYP (standardCoord_mem_punctures hi'))) *
        Circle.turns hX (ne_of_mem_punctures hXP (standardCoord_mem_punctures hj)) ≠ 0) :
    ∃ w : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 2).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of (LKCover (standardPunctures n))),
      w ≠ 0 ∧
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom F)).hom w =
      -(((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom ((LKCover.deck (standardPunctures n)
          (Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ))) :
            LKCover (standardPunctures n) ≃ₜ LKCover (standardPunctures n)) :
              C(LKCover (standardPunctures n), LKCover (standardPunctures n))))).hom w :=
  have hρ : 0 < ρ := lt_of_lt_of_le (by positivity) h₁
  exists_homologyTwo_map_eq_neg_deck_of_rotate hρ (norm_standardMid_add_le i.isLt h₂) g hg
    (standardPunctures_sub_standardMid n i h₁ h₂) (card_filter_standardPunctures hi' h₁ h₂)
    (standardCoord_mem_punctures hi') (standardCoord_mem_punctures hi)
    (standardCoord_mem_punctures hj)
    (rotate_standardCoord_right n i h₁ Complex.exp_pi_mul_I)
    (rotate_standardCoord_of_ne n hji hji' hρ h₂ Real.pi)
    F hF hFdeck hFbase τ hX hY hX1 hY1 hXP hYP hXY hτ hXin hYout hdeg

open FigureEight in
/-- **The half twist `σ_0` acts as `-q` on a class of the second homology for four punctures.**
Let `g` be a member of the group of the disc with its four standard punctures that acts as the
twist of angle `π` and radius `1 / 2` about the midpoint `-2 / 5` of the punctures `-3 / 5` and
`-1 / 5`; it turns the disc of radius `1 / 4` about the midpoint, which contains the
figure-eight curve around these two punctures, by a half turn, and it fixes the mirror image of
this curve around `1 / 5` and `3 / 5`.  For every continuous self-map `F` of the cover
`LKCover (standardPunctures 4)` that lies above the action of `g`, commutes with the covering
transformations and fixes the base point, the second singular homology of the cover has a
non-zero class `w` with `F w = -q w`, where `q` is the covering transformation `(1, 0)`: the
class `F v - q v`, where `v` is the class of the torus above the configurations with one point
on each of the two curves. -/
theorem exists_homologyTwo_map_eq_neg_deck_four (g : discHomeoGroup (standardPunctures 4))
    (hg : ∀ z : closedBall (0 : ℂ) 1,
      (g.1 z : ℂ) = DiscTwist.rotate (standardMid 4 0) (1 / 2) Real.pi z)
    (F : C(LKCover (standardPunctures 4), LKCover (standardPunctures 4)))
    (hF : ∀ e, LKCover.proj (standardPunctures 4) (F e) =
      PairConfig.map (standardPunctures 4) g (LKCover.proj (standardPunctures 4) e))
    (hFdeck : ∀ a e, F (LKCover.deck (standardPunctures 4) a e) =
      LKCover.deck (standardPunctures 4) a (F e))
    (hFbase : F (LKCover.base (standardPunctures 4)) = LKCover.base (standardPunctures 4)) :
    ∃ w : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 2).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of (LKCover (standardPunctures 4))),
      w ≠ 0 ∧
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom F)).hom w =
      -(((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom ((LKCover.deck (standardPunctures 4)
          (Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ))) :
            LKCover (standardPunctures 4) ≃ₜ LKCover (standardPunctures 4)) :
              C(LKCover (standardPunctures 4), LKCover (standardPunctures 4))))).hom w := by
  have hmid : ((standardMid 4 ((0 : Fin (4 - 1)) : ℕ) : ℝ) : ℂ) = -(2 / 5) := by
    simp [standardMid]
    norm_num
  refine exists_homologyTwo_map_eq_neg_deck_of_halfTwist_of_pairTorus 4 0 (j := 3) (by norm_num)
    (by decide) (by decide) (ρ := 1 / 2) (by norm_num) (by norm_num) g hg F hF hFdeck hFbase
    torus continuous_curve (Y := fun b => -curve b) continuous_curve.neg norm_curve_le
    (fun t => by rw [norm_neg]; exact norm_curve_le t) curve_not_mem neg_curve_not_mem
    curve_ne_neg_curve (fun s t => rfl)
    (fun s => by
      rw [hmid, sub_neg_eq_add]
      exact (norm_curve_add_le s).trans (by norm_num))
    (fun t => by
      rw [hmid, sub_neg_eq_add]
      exact le_norm_neg_curve_add t)
    (by decide) (by decide) ?_
  rw [turns_curve_zero, turns_curve_one, turns_curve_three, turns_neg_curve_zero,
    turns_neg_curve_one, turns_neg_curve_three]
  norm_num

end Braid
