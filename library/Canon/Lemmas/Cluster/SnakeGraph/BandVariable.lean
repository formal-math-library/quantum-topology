/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Cluster.SemifieldSeed.RankTwoTable
import Canon.Lemmas.Cluster.SnakeGraph.BandSum
import Canon.Lemmas.Cluster.SnakeGraph.StripVariable
import Mathlib.Algebra.Group.WithOne.Basic

/-!
# The normalised sum of a band

In the values of an evaluation the normalised sum of a band of triangles, over the product of the
crossed variables, is the band sum in the field, divided by the product of the crossed variables
and by the band sum taken in the semifield with all variables one.

## Main results

* `Cluster.Farey.map_stripState`: naturality of the states.
* `Cluster.Farey.Chart.bandSum_mem`: the sum of a band is positive.
* `Cluster.Farey.Chart.Evaluation.exists_normalized_band`: the normalised sum.
-/

namespace Cluster.Farey

variable {D R S : Type*} [CommSemiring R] [CommSemiring S]

/-- The states are natural in maps that respect sums and products on a set closed under both. -/
theorem map_stripState {f : R → S} (U : R → Prop)
    (hadd : ∀ {a b}, U a → U b → U (a + b) ∧ f (a + b) = f a + f b)
    (hmul : ∀ {a b}, U a → U b → U (a * b) ∧ f (a * b) = f a * f b) (rot glue : D → D)
    {x y : D → R} (hx : ∀ d, U (x d)) (hy : ∀ d, U (y d)) (e : D) (l : List Bool) {s : R × R}
    (h1 : U s.1) (h2 : U s.2) :
    U (stripState rot glue x y e l s).1 ∧ U (stripState rot glue x y e l s).2 ∧
      Prod.map f f (stripState rot glue x y e l s) =
        stripState rot glue (fun d => f (x d)) (fun d => f (y d)) e l (f s.1, f s.2) := by
  induction l generalizing e s with
  | nil => exact ⟨h1, h2, rfl⟩
  | cons b l ih =>
    have ha := hmul (hx (rot (rot e))) h1
    have hb := hmul (hx (rot e)) h2
    have hs := hadd ha.1 hb.1
    have hp := hmul (hx e) h1
    have hq := hmul (hx e) h2
    cases b with
    | false =>
      have hy' := hmul (hy (stripNext rot glue e false)) hs.1
      have h := ih (stripNext rot glue e false) (s := stripStep rot glue x y e false s) hp.1 hy'.1
      refine ⟨h.1, h.2.1, h.2.2.trans ?_⟩
      simp only [stripState, stripStep, cond_false, hp.2, hy'.2, hs.2, ha.2, hb.2]
    | true =>
      have hy' := hmul (hy (stripNext rot glue e true)) hq.1
      have h := ih (stripNext rot glue e true) (s := stripStep rot glue x y e true s) hs.1 hy'.1
      refine ⟨h.1, h.2.1, h.2.2.trans ?_⟩
      simp only [stripState, stripStep, cond_true, hq.2, hy'.2, hs.2, ha.2, hb.2]

namespace Chart

variable {L : Type*} [Field L] (C : Chart D L)

/-- The sum of a band is positive. -/
theorem bandSum_mem (e : D) (l : List Bool) : bandSum C.rot C.glue C.x C.y e l ∈ C.pos := by
  have hy : ∀ d, C.y d ∈ C.pos := fun d => C.mono_le (C.y_mem d)
  have sum : ∀ {a b : L}, a ∈ C.pos → (b = 0 ∨ b ∈ C.pos) → a + b ∈ C.pos := by
    rintro a b ha (rfl | hb)
    exacts [by rwa [add_zero], C.pos.add_mem ha hb]
  have prod : ∀ {a b : L}, a ∈ C.pos → (b = 0 ∨ b ∈ C.pos) → a * b = 0 ∨ a * b ∈ C.pos := by
    rintro a b ha (rfl | hb)
    exacts [Or.inl (mul_zero _), Or.inr (C.pos.mul_mem ha hb)]
  have key : ∀ (l : List Bool) (e : D) (s : L × L),
      (s.1 ∈ C.pos → (s.2 = 0 ∨ s.2 ∈ C.pos) →
        (stripState C.rot C.glue C.x C.y e l s).1 ∈ C.pos) ∧
      ((s.1 = 0 ∨ s.1 ∈ C.pos) → s.2 ∈ C.pos →
        (stripState C.rot C.glue C.x C.y e l s).2 ∈ C.pos) := by
    intro l
    induction l with
    | nil => exact fun e s => ⟨fun h _ => h, fun _ h => h⟩
    | cons b l ih =>
      intro e s
      cases b with
      | false =>
        refine ⟨fun ha hb => (ih _ _).1 (C.pos.mul_mem (C.x_mem e) ha) (prod (hy _) (Or.inr
          (sum (C.pos.mul_mem (C.x_mem _) ha) (prod (C.x_mem _) hb)))),
          fun ha hb => (ih _ _).2 (prod (C.x_mem e) ha) (C.pos.mul_mem (hy _) ?_)⟩
        rw [add_comm]
        exact sum (C.pos.mul_mem (C.x_mem _) hb) (prod (C.x_mem _) ha)
      | true =>
        refine ⟨fun ha hb => (ih _ _).1 (sum (C.pos.mul_mem (C.x_mem _) ha) (prod (C.x_mem _) hb))
          (prod (hy _) (prod (C.x_mem e) hb)),
          fun ha hb => (ih _ _).2 (Or.inr ?_)
            (C.pos.mul_mem (hy _) (C.pos.mul_mem (C.x_mem e) hb))⟩
        rw [stripStep, cond_true, add_comm]
        exact sum (C.pos.mul_mem (C.x_mem _) hb) (prod (C.x_mem _) ha)
  exact C.pos.add_mem ((key l e (1, 0)).1 C.pos.one_mem (Or.inl rfl))
    ((key l e (0, 1)).2 (Or.inl rfl) C.pos.one_mem)

/-- A map that respects sums, products and one on the positive elements maps band sums to band
sums, zero going to zero. -/
theorem map_bandSum {T : Type*} [CommSemiring T] (f : L → T)
    (hf : ∀ {a b}, a ∈ C.pos → b ∈ C.pos → f (a + b) = f a + f b ∧ f (a * b) = f a * f b)
    (h1 : f 1 = 1) (e : D) (l : List Bool) :
    f (bandSum C.rot C.glue C.x C.y e l) =
      bandSum C.rot C.glue (fun d => f (C.x d)) (fun d => f (C.y d)) e l := by
  classical
  have hy : ∀ d, C.y d ∈ C.pos := fun d => C.mono_le (C.y_mem d)
  let U : L → Prop := fun a => a = 0 ∨ a ∈ C.pos
  let f' : L → T := fun a => if a = 0 then 0 else f a
  have hne : ∀ {a}, a ∈ C.pos → f' a = f a := fun ha => if_neg (C.pos.ne_zero ha)
  have h0 : f' 0 = 0 := if_pos rfl
  have hadd : ∀ {a b}, U a → U b → U (a + b) ∧ f' (a + b) = f' a + f' b := by
    rintro a b (rfl | ha) (rfl | hb)
    · simp [U, h0]
    · exact ⟨Or.inr (by simpa using hb), by rw [zero_add, h0, zero_add]⟩
    · exact ⟨Or.inr (by simpa using ha), by rw [add_zero, h0, add_zero]⟩
    · have := C.pos.add_mem ha hb
      exact ⟨Or.inr this, by rw [hne this, hne ha, hne hb, (hf ha hb).1]⟩
  have hmul : ∀ {a b}, U a → U b → U (a * b) ∧ f' (a * b) = f' a * f' b := by
    rintro a b (rfl | ha) (rfl | hb)
    · simp [U, h0]
    · simp [U, h0]
    · simp [U, h0]
    · have := C.pos.mul_mem ha hb
      exact ⟨Or.inr this, by rw [hne this, hne ha, hne hb, (hf ha hb).2]⟩
  obtain ⟨a1, -, m1⟩ := map_stripState U hadd hmul C.rot C.glue (fun d => Or.inr (C.x_mem d))
    (fun d => Or.inr (hy d)) e l (s := ((1 : L), (0 : L))) (Or.inr C.pos.one_mem) (Or.inl rfl)
  obtain ⟨-, a2, m2⟩ := map_stripState U hadd hmul C.rot C.glue (fun d => Or.inr (C.x_mem d))
    (fun d => Or.inr (hy d)) e l (s := ((0 : L), (1 : L))) (Or.inl rfl) (Or.inr C.pos.one_mem)
  simp only [hne C.pos.one_mem, h0, h1, funext fun d => hne (C.x_mem d),
    funext fun d => hne (hy d)] at m1 m2
  rw [← hne (C.bandSum_mem e l), bandSum, bandSum, (hadd a1 a2).2, ← m1, ← m2]
  rfl

namespace Evaluation

variable {C} {P F : Type*} [ClusterAlgebra.CoefficientSemifield P] [Field F]
  (E : C.Evaluation P F)

/-- The values at one are one. -/
theorem toP_one_and_toF_one : E.toP 1 = 1 ∧ E.toF 1 = 1 := by
  have h := E.toP_mul C.pos.one_mem C.pos.one_mem
  rw [one_mul, left_eq_mul] at h
  exact ⟨h, by rw [E.toF_mono C.mono.one_mem, h, map_one]⟩

/-- The value in the field of a product of variables, and that it is positive of value one in the
semifield. -/
theorem toF_prod_x (l : List D) :
    (l.map C.x).prod ∈ C.pos ∧ E.toF (l.map C.x).prod = (l.map fun d => E.toF (C.x d)).prod ∧
      E.toP (l.map C.x).prod = 1 := by
  induction l with
  | nil => exact ⟨C.pos.one_mem, E.toP_one_and_toF_one.2, E.toP_one_and_toF_one.1⟩
  | cons d l ih =>
    obtain ⟨hm, hF, hP⟩ := ih
    simp only [List.map_cons, List.prod_cons]
    exact ⟨C.pos.mul_mem (C.x_mem d) hm, by rw [E.toF_mul (C.x_mem d) hm, hF],
      by rw [E.toP_mul (C.x_mem d) hm, hP, E.toP_x, one_mul]⟩

/-- **The normalised sum of a band.** -/
theorem exists_normalized_band (e : D) (l : List Bool) :
    letI := RankTwo.semiringWithZero P
    ∃ s : P,
      (s : WithZero P) = bandSum C.rot C.glue (fun _ => (1 : WithZero P))
        (fun d => ((E.toP (C.y d) : P) : WithZero P)) e l ∧
      E.coeff s * (((stripDarts C.rot C.glue e l).take l.length).map fun d => E.toF (C.x d)).prod *
          E.normalized (bandSum C.rot C.glue C.x C.y e l /
            (((stripDarts C.rot C.glue e l).take l.length).map C.x).prod) =
        bandSum C.rot C.glue (fun d => E.toF (C.x d)) (fun d => E.coeff (E.toP (C.y d))) e l := by
  let _ := RankTwo.semiringWithZero P
  have hBm := C.bandSum_mem e l
  obtain ⟨hXm, hXF, hXP⟩ := E.toF_prod_x ((stripDarts C.rot C.glue e l).take l.length)
  obtain ⟨hP1, hF1⟩ := E.toP_one_and_toF_one
  refine ⟨E.toP (bandSum C.rot C.glue C.x C.y e l), ?_, ?_⟩
  · have := C.map_bandSum (fun a => ((E.toP a : P) : WithZero P)) (fun {a b} ha hb =>
      ⟨by rw [E.toP_add ha hb, WithZero.coe_add], by rw [E.toP_mul ha hb, WithZero.coe_mul]⟩)
      (by rw [hP1, WithZero.coe_one]) e l
    simpa only [E.toP_x, WithZero.coe_one] using this
  · have hB := C.map_bandSum E.toF (fun {a b} ha hb => ⟨E.toF_add ha hb, E.toF_mul ha hb⟩) hF1 e l
    simp only [E.toF_mono (C.y_mem _)] at hB
    have h := E.normalized_mul (C.pos.div_mem hBm hXm) hXm
    rw [div_mul_cancel₀ _ (C.pos.ne_zero hXm)] at h
    rw [← hXF, ← hB]
    simp only [normalized, hXP, map_one, div_one] at h ⊢
    rw [mul_right_comm, mul_assoc, ← h, mul_div_cancel₀ _ (E.coeff_ne_zero _)]

end Evaluation

end Chart

end Cluster.Farey
