/-
The polygons of the saturated groupoid are not collapsed.
-/
import Canon.Lemmas.Checks.FockGoncharov.TrivialPolygons

/-!
# The order of the polygons in the saturated groupoid

The tropical points of the feed `X`-tori show that a composite `(σ ∘ μ) ^ n` from a feed to itself
is the identity of the saturated groupoid only if `h + 2` divides `n`, and for no positive `n` at two
labels with `ε i j * ε j i ≤ -4`.

## Main results

* `Checks.FeedTori.dvd_of_isPolygonWalk`: the `(h + 2)`-gon has no smaller period.
* `Checks.FeedTori.eq_zero_of_isPolygonWalk`: other pairs of labels have no polygon.
-/

open CategoryTheory Cluster ClusterAlgebra RationalFeed RationalFeed.ensemblePoints

namespace Checks.FeedTori

universe u

/-- The turn of a strand on its tropical coordinates. -/
theorem untrop_turn (s : Strand (Tropical ℤ)) :
    Tropical.untrop s.turn.a = Tropical.untrop s.b + max s.β 0 * Tropical.untrop s.a -
        s.β * min (Tropical.untrop s.a) 0 ∧
      Tropical.untrop s.turn.b = -Tropical.untrop s.a := by
  refine ⟨?_, rfl⟩
  simp only [Strand.turn, Tropical.untrop_mul, Tropical.untrop_zpow, Tropical.untrop_add,
    Tropical.untrop_one, smul_eq_mul]
  ring

/-- The turns of the tropical point `(1, 0)` have no smaller period than `h + 2`. -/
theorem eq_zero_of_turn_iterate (p : Fin 4) {s : Strand (Tropical ℤ)}
    (h1 : s.γ = -((p : ℕ) : ℤ)) (h2 : s.β = min ((p : ℕ) : ℤ) 1) (ha : Tropical.untrop s.a = 1)
    (hb : Tropical.untrop s.b = 0) {n : ℕ} (hn : n < ![2, 3, 4, 6] p + 2)
    (h : Tropical.untrop (Strand.turn^[n] s).a = 1 ∧ Tropical.untrop (Strand.turn^[n] s).b = 0) :
    n = 0 := by
  have hβ : ∀ t : Strand (Tropical ℤ), t.turn.β = -t.γ := fun t => rfl
  have hγ : ∀ t : Strand (Tropical ℤ), t.turn.γ = -t.β := fun t => rfl
  fin_cases p <;> simp at h1 h2 hn <;> interval_cases n <;>
    simp [Function.iterate_succ_apply', untrop_turn, hβ, hγ, h1, h2, ha, hb] at h ⊢

attribute [local instance] FintypeCat.fintype in
/-- **The `(h + 2)`-gon has no smaller period.** If a composite `(σ ∘ μ) ^ n` from a feed to itself
is the identity of the saturated groupoid, then `h + 2` divides `n`. -/
theorem dvd_of_isPolygonWalk {I : FintypeCat.{u}} [DecidableEq I] {i j : I} (hij : i ≠ j)
    (p : Fin 4) {f : RationalFeed I} (h1 : f.ε i j = -(((p : ℕ) : ℤ) * f.ε j i))
    (h2 : f.ε i j = -((p : ℕ) : ℤ)) {n : ℕ}
    {w : (Paths.of IndexedFeed.{u}).obj ⟨I, f⟩ ⟶ (Paths.of IndexedFeed.{u}).obj ⟨I, f⟩}
    (hw : IsPolygonWalk i j n f f w)
    (h : (CategoryTheory.Quotient.functor SaturatedRel.{u}).map w = 𝟙 _) :
    ![2, 3, 4, 6] p + 2 ∣ n := by
  have h3 : f.ε j i = min ((p : ℕ) : ℤ) 1 := by
    have h := (isGonPair_of_saturated f hij p h1 (s := -1) (Or.inr rfl) (by rw [h2]; ring)).snd
    linarith
  set x : I → Tropical ℤ := fun l => Tropical.trop (if l = i then 1 else 0) with hx
  set s : Strand (Tropical ℤ) := ⟨x i, x j, 1, f.ε j i, f.ε i j, 0, 0⟩
  have hm : mapX (Tropical ℤ) w x = x :=
    ((map_eq_of_isSameMorphism (c := w) (c' := 𝟙 ((Paths.of IndexedFeed.{u}).obj ⟨I, f⟩)) h).1
      x).trans (mapX_id (f := ⟨I, f⟩) x)
  have hP := (hasPair_walk hij n hw (x := x) (s := s) ⟨rfl, rfl, rfl, rfl⟩).1
  rw [hm] at hP
  have hg : Function.IsPeriodicPt Strand.turn (![2, 3, 4, 6] p + 2) s := turn_iterate_gon p h2 h3
  rw [← hg.iterate_mod_apply] at hP
  have hi : Tropical.untrop (x i) = 1 := by simp [hx]
  have hj : Tropical.untrop (x j) = 0 := by simp [hx, hij.symm]
  exact Nat.dvd_of_mod_eq_zero (eq_zero_of_turn_iterate p (s := s) h2 h3 hi hj
    (Nat.mod_lt _ (Nat.succ_pos _)) ⟨by rw [hP.1, hi], by rw [hP.2.1, hj]⟩)

/-- If the product of the two entries is at most `-4`, the turns of a tropical strand go on for
ever: the inequalities are kept, and they force the second coordinate away from `0`. -/
theorem turn_growth {t : ℤ} (ht : t = 1 ∨ t = -1) {s : Strand (Tropical ℤ)}
    (h : 0 < t * s.β ∧ t * s.γ < 0 ∧ s.β * s.γ ≤ -4 ∧ 0 < t * Tropical.untrop s.a ∧
      t * Tropical.untrop s.b ≤ 0 ∧ s.γ * Tropical.untrop s.b ≤ 2 * (t * Tropical.untrop s.a)) :
    (0 < t * s.turn.β ∧ t * s.turn.γ < 0 ∧ s.turn.β * s.turn.γ ≤ -4 ∧
      0 < t * Tropical.untrop s.turn.a ∧ t * Tropical.untrop s.turn.b ≤ 0 ∧
        s.turn.γ * Tropical.untrop s.turn.b ≤ 2 * (t * Tropical.untrop s.turn.a)) ∧
      Tropical.untrop s.turn.b ≠ 0 := by
  have hβ : s.turn.β = -s.γ := rfl
  have hγ : s.turn.γ = -s.β := rfl
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  rw [hβ, hγ, (untrop_turn s).1, (untrop_turn s).2]
  generalize Tropical.untrop s.a = a at *
  generalize Tropical.untrop s.b = b at *
  generalize s.β = β at *
  generalize s.γ = γ at *
  rcases ht with rfl | rfl
  · simp only [one_mul] at *
    rw [max_eq_left h1.le, min_eq_right h4.le]
    refine ⟨⟨by omega, by omega, by linarith, ?_, by omega, ?_⟩, by omega⟩ <;> nlinarith
  · simp only [neg_mul, one_mul] at *
    rw [max_eq_right (by omega), min_eq_left (by omega)]
    refine ⟨⟨by omega, by omega, by linarith, ?_, by omega, ?_⟩, by omega⟩ <;> nlinarith

/-- **Other pairs of labels have no polygon.** If `ε i j * ε j i ≤ -4`, no composite `(σ ∘ μ) ^ n`
from the feed to itself with `n ≠ 0` is the identity of the saturated groupoid. -/
theorem eq_zero_of_isPolygonWalk {I : FintypeCat.{u}} [DecidableEq I] {i j : I} (hij : i ≠ j)
    {f : RationalFeed I} (hf : f.ε i j * f.ε j i ≤ -4) {n : ℕ}
    {w : (Paths.of IndexedFeed.{u}).obj ⟨I, f⟩ ⟶ (Paths.of IndexedFeed.{u}).obj ⟨I, f⟩}
    (hw : IsPolygonWalk i j n f f w)
    (h : (CategoryTheory.Quotient.functor SaturatedRel.{u}).map w = 𝟙 _) : n = 0 := by
  obtain ⟨t, ht, ht'⟩ : ∃ t : ℤ, (t = 1 ∨ t = -1) ∧ 0 < t * f.ε j i := by
    rcases lt_trichotomy (f.ε j i) 0 with h0 | h0 | h0
    · exact ⟨-1, Or.inr rfl, by omega⟩
    · rw [h0, mul_zero] at hf
      omega
    · exact ⟨1, Or.inl rfl, by omega⟩
  set x : I → Tropical ℤ := fun l => Tropical.trop (if l = i then t else 0) with hx
  have hi : Tropical.untrop (x i) = t := by simp [hx]
  have hj : Tropical.untrop (x j) = 0 := by simp [hx, hij.symm]
  set s : Strand (Tropical ℤ) := ⟨x i, x j, 1, f.ε j i, f.ε i j, 0, 0⟩
  have hm : mapX (Tropical ℤ) w x = x :=
    ((map_eq_of_isSameMorphism (c := w) (c' := 𝟙 ((Paths.of IndexedFeed.{u}).obj ⟨I, f⟩)) h).1
      x).trans (mapX_id (f := ⟨I, f⟩) x)
  have hP := (hasPair_walk hij n hw (x := x) (s := s) ⟨rfl, rfl, rfl, rfl⟩).1.2.1
  rw [hm] at hP
  have key : ∀ m : ℕ, 0 < t * (Strand.turn^[m] s).β ∧ t * (Strand.turn^[m] s).γ < 0 ∧
      (Strand.turn^[m] s).β * (Strand.turn^[m] s).γ ≤ -4 ∧
      0 < t * Tropical.untrop (Strand.turn^[m] s).a ∧
      t * Tropical.untrop (Strand.turn^[m] s).b ≤ 0 ∧
      (Strand.turn^[m] s).γ * Tropical.untrop (Strand.turn^[m] s).b ≤
        2 * (t * Tropical.untrop (Strand.turn^[m] s).a) := by
    intro m
    induction m with
    | zero =>
      have htt : t * t = 1 := by rcases ht with rfl | rfl <;> rfl
      change 0 < t * f.ε j i ∧ t * f.ε i j < 0 ∧ f.ε j i * f.ε i j ≤ -4 ∧
        0 < t * Tropical.untrop (x i) ∧ t * Tropical.untrop (x j) ≤ 0 ∧
        f.ε i j * Tropical.untrop (x j) ≤ 2 * (t * Tropical.untrop (x i))
      rw [hi, hj, htt]
      refine ⟨ht', ?_, by linarith, one_pos, by simp, by simp⟩
      rcases ht with rfl | rfl <;> nlinarith
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact (turn_growth ht ih).1
  rcases n with _ | n
  · rfl
  · refine absurd ?_ (turn_growth ht (key n)).2
    rw [← Function.iterate_succ_apply' Strand.turn, hP, hj]

end Checks.FeedTori
