/-
The free group on two generators as a group of integral Lorentz transformations.
-/
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-!
# The hyperbolic punctured torus, linear algebra

The form `2 t t' - u u' - v v'` on `ℝ³` and the two integral transformations that map the sides of
the square `|u| ≤ t`, `|v| ≤ t` inscribed in the light cone to the opposite ones, generate a free
group for which that square is a fundamental domain.  In the projective plane this is the complete
hyperbolic punctured torus in the Klein model.

## Main definitions

* `BorderedFloer.CurvePosition.form`: the Lorentz form.
* `BorderedFloer.CurvePosition.boost`: the action of the free group.
* `BorderedFloer.CurvePosition.sideForm`: the four linear forms cutting out the square.
* `BorderedFloer.CurvePosition.cr`: the cross product of the form.

## Main results

* `BorderedFloer.CurvePosition.eq_one_of_mem_square`: translates of the square are disjoint.
* `BorderedFloer.CurvePosition.finite_fst_le`: the orbit of the centre is discrete.
* `BorderedFloer.CurvePosition.exists_mem_square`: translates of the square cover the light cone.
-/

open Set

noncomputable section

namespace BorderedFloer.CurvePosition

/-- Three-dimensional space, the time coordinate first. -/
abbrev Space : Type :=
  ℝ × ℝ × ℝ

/-- The Lorentz form `2 t t' - u u' - v v'`. -/
def form (x y : Space) : ℝ :=
  2 * x.1 * y.1 - x.2.1 * y.2.1 - x.2.2 * y.2.2

/-- The cross product of the form, with integral coefficients. -/
def cr (x y : Space) : Space :=
  (x.2.1 * y.2.2 - x.2.2 * y.2.1, 2 * (x.1 * y.2.2 - x.2.2 * y.1),
    2 * (x.2.1 * y.1 - x.1 * y.2.1))

/-- The future timelike vectors. -/
def Timelike (x : Space) : Prop :=
  0 < x.1 ∧ 0 < form x x

/-- The future causal vectors. -/
def Causal (x : Space) : Prop :=
  0 < x.1 ∧ 0 ≤ form x x

/-- The vectors with integral coordinates. -/
def IsIntegral (x : Space) : Prop :=
  ∃ a b c : ℤ, x = ((a : ℝ), (b : ℝ), (c : ℝ))

/-- The centre of the square. -/
def origin : Space :=
  (1, 0, 0)

/-- The two generators: each maps a side of the square to the opposite one. -/
def gen : Fin 2 → (Space ≃ₗ[ℝ] Space) :=
  ![{ toFun := fun x => (3 * x.1 + 2 * x.2.1, 4 * x.1 + 3 * x.2.1, x.2.2)
      map_add' := fun x y => by simp [Prod.ext_iff]; constructor <;> ring
      map_smul' := fun a x => by simp [Prod.ext_iff]; constructor <;> ring
      invFun := fun x => (3 * x.1 - 2 * x.2.1, -4 * x.1 + 3 * x.2.1, x.2.2)
      left_inv := fun x => by simp [Prod.ext_iff]; constructor <;> ring
      right_inv := fun x => by simp [Prod.ext_iff]; constructor <;> ring },
    { toFun := fun x => (3 * x.1 + 2 * x.2.2, x.2.1, 4 * x.1 + 3 * x.2.2)
      map_add' := fun x y => by simp [Prod.ext_iff]; constructor <;> ring
      map_smul' := fun a x => by simp [Prod.ext_iff]; constructor <;> ring
      invFun := fun x => (3 * x.1 - 2 * x.2.2, x.2.1, -4 * x.1 + 3 * x.2.2)
      left_inv := fun x => by simp [Prod.ext_iff]; constructor <;> ring
      right_inv := fun x => by simp [Prod.ext_iff]; constructor <;> ring }]

/-- The free group acts by Lorentz transformations. -/
def boost : FreeGroup (Fin 2) →* (Space ≃ₗ[ℝ] Space) :=
  FreeGroup.lift gen

/-- The transformation of a letter. -/
def letterBoost (s : Fin 2 × Bool) : Space ≃ₗ[ℝ] Space :=
  if s.2 then gen s.1 else (gen s.1)⁻¹

/-- The linear form that is not positive on the square and vanishes on the side of a letter. -/
def sideForm (s : Fin 2 × Bool) (x : Space) : ℝ :=
  (if s.2 then 1 else -1) * (if s.1 = 0 then x.2.1 else x.2.2) - x.1

/-- The first generator. -/
theorem gen_zero_apply (x : Space) :
    gen 0 x = (3 * x.1 + 2 * x.2.1, 4 * x.1 + 3 * x.2.1, x.2.2) := rfl

/-- The second generator. -/
theorem gen_one_apply (x : Space) :
    gen 1 x = (3 * x.1 + 2 * x.2.2, x.2.1, 4 * x.1 + 3 * x.2.2) := rfl

/-- The inverse of the first generator. -/
theorem gen_zero_inv_apply (x : Space) :
    (gen 0)⁻¹ x = (3 * x.1 - 2 * x.2.1, -4 * x.1 + 3 * x.2.1, x.2.2) := rfl

/-- The inverse of the second generator. -/
theorem gen_one_inv_apply (x : Space) :
    (gen 1)⁻¹ x = (3 * x.1 - 2 * x.2.2, x.2.1, -4 * x.1 + 3 * x.2.2) := rfl

/-- A product acts by composition. -/
theorem boost_mul_apply (g h : FreeGroup (Fin 2)) (x : Space) :
    boost (g * h) x = boost g (boost h x) := by
  rw [map_mul]; rfl

/-- The neutral element acts trivially. -/
@[simp] theorem boost_one_apply (x : Space) : boost 1 x = x := by
  rw [map_one]; rfl

/-- The inverse undoes the action. -/
@[simp] theorem boost_inv_boost (g : FreeGroup (Fin 2)) (x : Space) :
    boost g⁻¹ (boost g x) = x := by
  rw [← boost_mul_apply, inv_mul_cancel, boost_one_apply]

/-- The action undoes the inverse. -/
@[simp] theorem boost_boost_inv (g : FreeGroup (Fin 2)) (x : Space) :
    boost g (boost g⁻¹ x) = x := by
  rw [← boost_mul_apply, mul_inv_cancel, boost_one_apply]

/-- The word of a list of letters acts letter by letter. -/
theorem boost_mk_cons (s : Fin 2 × Bool) (L : List (Fin 2 × Bool)) (x : Space) :
    boost (FreeGroup.mk (s :: L)) x = letterBoost s (boost (FreeGroup.mk L) x) := by
  obtain ⟨i, b⟩ := s
  cases b <;> simp [boost, FreeGroup.lift_mk, letterBoost, LinearEquiv.mul_apply]

/-- An invariant of the generators is one of the whole group. -/
theorem boost_induction {P : (Space ≃ₗ[ℝ] Space) → Prop} (one : P 1)
    (letter : ∀ s, P (letterBoost s)) (mul : ∀ f f', P f → P f' → P (f * f'))
    (g : FreeGroup (Fin 2)) : P (boost g) := by
  rw [← FreeGroup.mk_toWord (x := g)]
  induction g.toWord with
  | nil => rw [← FreeGroup.one_eq_mk, map_one]; exact one
  | cons s L ih =>
    have e : boost (FreeGroup.mk (s :: L)) = letterBoost s * boost (FreeGroup.mk L) :=
      LinearEquiv.ext fun x => boost_mk_cons s L x
    rw [e]
    exact mul _ _ (letter s) ih

/-- The four letters. -/
theorem letter_cases (s : Fin 2 × Bool) :
    s = (0, true) ∨ s = (0, false) ∨ s = (1, true) ∨ s = (1, false) := by
  revert s; decide

/-- The form is symmetric. -/
theorem form_comm (x y : Space) : form x y = form y x := by simp [form]; ring

/-- The form is additive in the first argument. -/
theorem form_add_left (x y z : Space) : form (x + y) z = form x z + form y z := by
  simp [form]; ring

/-- The form is additive in the second argument. -/
theorem form_add_right (x y z : Space) : form x (y + z) = form x y + form x z := by
  simp [form]; ring

/-- The form is homogeneous in the first argument. -/
theorem form_smul_left (a : ℝ) (x z : Space) : form (a • x) z = a * form x z := by
  simp [form]; ring

/-- The form is homogeneous in the second argument. -/
theorem form_smul_right (a : ℝ) (x z : Space) : form x (a • z) = a * form x z := by
  simp [form]; ring

/-- The form respects differences in the first argument. -/
theorem form_sub_left (x y z : Space) : form (x - y) z = form x z - form y z := by
  simp [form]; ring

/-- The form respects differences in the second argument. -/
theorem form_sub_right (x y z : Space) : form x (y - z) = form x y - form x z := by
  simp [form]; ring

/-- The group preserves the form. -/
theorem form_boost (g : FreeGroup (Fin 2)) (x y : Space) :
    form (boost g x) (boost g y) = form x y := by
  revert x y
  refine boost_induction (P := fun f => ∀ x y, form (f x) (f y) = form x y) (fun x y => rfl)
    (fun s x y => ?_) (fun f f' hf hf' x y => ?_) g
  · rcases letter_cases s with rfl | rfl | rfl | rfl <;>
      simp [letterBoost, form, gen_zero_apply, gen_one_apply, gen_zero_inv_apply,
        gen_one_inv_apply] <;> ring
  · rw [LinearEquiv.mul_apply, LinearEquiv.mul_apply, hf, hf']

/-- The group commutes with the cross product. -/
theorem cr_boost (g : FreeGroup (Fin 2)) (x y : Space) :
    cr (boost g x) (boost g y) = boost g (cr x y) := by
  revert x y
  refine boost_induction (P := fun f => ∀ x y, cr (f x) (f y) = f (cr x y)) (fun x y => rfl)
    (fun s x y => ?_) (fun f f' hf hf' x y => ?_) g
  · rcases letter_cases s with rfl | rfl | rfl | rfl <;>
      simp [letterBoost, cr, gen_zero_apply, gen_one_apply, gen_zero_inv_apply,
        gen_one_inv_apply] <;> (try constructorm* _ ∧ _) <;> ring
  · rw [LinearEquiv.mul_apply, LinearEquiv.mul_apply, LinearEquiv.mul_apply, hf, hf']

/-- The group preserves integral vectors. -/
theorem isIntegral_boost (g : FreeGroup (Fin 2)) {x : Space} (hx : IsIntegral x) :
    IsIntegral (boost g x) := by
  revert x
  refine boost_induction (P := fun f => ∀ {x}, IsIntegral x → IsIntegral (f x)) (fun h => h)
    (fun s x hx => ?_) (fun f f' hf hf' x hx => hf (hf' hx)) g
  obtain ⟨a, b, c, rfl⟩ := hx
  rcases letter_cases s with rfl | rfl | rfl | rfl
  · exact ⟨3 * a + 2 * b, 4 * a + 3 * b, c, by simp [letterBoost, gen_zero_apply]⟩
  · exact ⟨3 * a - 2 * b, -4 * a + 3 * b, c, by simp [letterBoost, gen_zero_inv_apply]⟩
  · exact ⟨3 * a + 2 * c, b, 4 * a + 3 * c, by simp [letterBoost, gen_one_apply]⟩
  · exact ⟨3 * a - 2 * c, b, -4 * a + 3 * c, by simp [letterBoost, gen_one_inv_apply]⟩

/-- The group preserves the future causal cone. -/
theorem causal_boost (g : FreeGroup (Fin 2)) {x : Space} (hx : Causal x) :
    Causal (boost g x) := by
  refine ⟨?_, by rw [form_boost]; exact hx.2⟩
  suffices h : ∀ x : Space, Causal x → Causal (boost g x) from (h x hx).1
  refine boost_induction (P := fun f => ∀ x, Causal x → Causal (f x)) (fun _ h => h)
    (fun s x h => ?_) (fun f f' hf hf' x h => hf _ (hf' x h)) g
  obtain ⟨h0, h1⟩ := h
  simp only [form] at h1
  rcases letter_cases s with rfl | rfl | rfl | rfl <;>
    simp only [letterBoost, if_true, Bool.false_eq_true, if_false, gen_zero_apply, gen_one_apply,
      gen_zero_inv_apply, gen_one_inv_apply, Causal, form] <;>
    refine ⟨?_, by nlinarith⟩ <;>
    nlinarith [sq_nonneg x.2.1, sq_nonneg x.2.2, sq_nonneg (x.2.1 + x.1),
      sq_nonneg (x.2.1 - x.1), sq_nonneg (x.2.2 + x.1), sq_nonneg (x.2.2 - x.1)]

/-- The group preserves the future timelike cone. -/
theorem timelike_boost (g : FreeGroup (Fin 2)) {x : Space} (hx : Timelike x) :
    Timelike (boost g x) :=
  ⟨(causal_boost g ⟨hx.1, hx.2.le⟩).1, by rw [form_boost]; exact hx.2⟩

/-- The centre is timelike. -/
theorem timelike_origin : Timelike origin := by norm_num [Timelike, origin, form]

/-- The centre is integral. -/
theorem isIntegral_origin : IsIntegral origin := ⟨1, 0, 0, by simp [origin]⟩

/-- A letter maps its inverse's side to its own, reversing the sign of the forms. -/
theorem sideForm_letterBoost (s : Fin 2 × Bool) (x : Space) :
    sideForm s (letterBoost s x) = -sideForm (s.1, !s.2) x := by
  rcases letter_cases s with rfl | rfl | rfl | rfl <;>
    simp [letterBoost, sideForm, gen_zero_apply, gen_one_apply, gen_zero_inv_apply,
      gen_one_inv_apply] <;> ring

/-- Two side forms are both nonnegative on a causal vector only at a vertex of the square. -/
theorem vertex_of_sideForm_nonneg {x : Space} (hx : Causal x) {s s' : Fin 2 × Bool} (h : s ≠ s')
    (hs : 0 ≤ sideForm s x) (hs' : 0 ≤ sideForm s' x) :
    sideForm s x = 0 ∧ sideForm s' x = 0 ∧ form x x = 0 := by
  obtain ⟨h0, h1⟩ := hx
  simp only [form] at h1 ⊢
  rcases letter_cases s with rfl | rfl | rfl | rfl <;>
    rcases letter_cases s' with rfl | rfl | rfl | rfl <;>
    first
      | exact absurd rfl h
      | (simp [sideForm] at hs hs' ⊢; constructorm* _ ∧ _ <;> nlinarith)

/-- The first letter of a reduced word is read off from the position of the image of a point of
the square: it lies beyond the side of that letter, strictly unless the word is that letter and
the point is on the opposite side. -/
theorem sideForm_boost_nonneg {x : Space} (hx : Timelike x) (hsq : ∀ s, sideForm s x ≤ 0) :
    ∀ (L : List (Fin 2 × Bool)) (s : Fin 2 × Bool), FreeGroup.IsReduced (s :: L) →
      0 ≤ sideForm s (boost (FreeGroup.mk (s :: L)) x) ∧
        (sideForm s (boost (FreeGroup.mk (s :: L)) x) = 0 →
          L = [] ∧ sideForm (s.1, !s.2) x = 0)
  | [], s, _ => by
    rw [boost_mk_cons, ← FreeGroup.one_eq_mk, boost_one_apply, sideForm_letterBoost]
    exact ⟨neg_nonneg.2 (hsq _), fun h => ⟨rfl, neg_eq_zero.1 h⟩⟩
  | s' :: L, s, hr => by
    have hred := FreeGroup.isReduced_cons_cons.1 hr
    obtain ⟨h1, h2⟩ := sideForm_boost_nonneg hx hsq L s' hred.2
    set y := boost (FreeGroup.mk (s' :: L)) x with hy
    have hyt : Timelike y := timelike_boost _ hx
    have hne : s' ≠ (s.1, !s.2) := fun e => by
      have := hred.1 (by rw [e])
      rw [e] at this
      simp at this
    have hneg : sideForm (s.1, !s.2) y < 0 := by
      by_contra hc
      exact hyt.2.ne' (vertex_of_sideForm_nonneg ⟨hyt.1, hyt.2.le⟩ hne h1 (not_lt.1 hc)).2.2
    rw [boost_mk_cons, ← hy, sideForm_letterBoost]
    exact ⟨by linarith, fun h => absurd (neg_eq_zero.1 h) hneg.ne⟩

/-- The square, closed on the right and on the top only. -/
def square : Set Space :=
  {x | Timelike x ∧ -x.1 < x.2.1 ∧ x.2.1 ≤ x.1 ∧ -x.1 < x.2.2 ∧ x.2.2 ≤ x.1}

/-- The side forms are not positive on the square. -/
theorem sideForm_nonpos_of_mem_square {x : Space} (hx : x ∈ square) (s : Fin 2 × Bool) :
    sideForm s x ≤ 0 := by
  obtain ⟨-, h1, h2, h3, h4⟩ := hx
  rcases letter_cases s with rfl | rfl | rfl | rfl <;> simp [sideForm] <;> linarith

/-- The translates of the square are disjoint. -/
theorem eq_one_of_mem_square {g : FreeGroup (Fin 2)} {x : Space} (hx : x ∈ square)
    (hgx : boost g x ∈ square) : g = 1 := by
  cases hL : g.toWord with
  | nil => rwa [FreeGroup.toWord_eq_nil_iff] at hL
  | cons s L =>
    exfalso
    have hg : g = FreeGroup.mk (s :: L) := by rw [← hL, FreeGroup.mk_toWord]
    obtain ⟨h1, h2⟩ := sideForm_boost_nonneg hx.1 (sideForm_nonpos_of_mem_square hx) L s
      (hL ▸ FreeGroup.isReduced_toWord)
    rw [← hg] at h1 h2
    have h0 : sideForm s (boost g x) = 0 :=
      le_antisymm (sideForm_nonpos_of_mem_square hgx s) h1
    have hx0 := (h2 h0).2
    obtain ⟨-, a1, a2, a3, a4⟩ := hx
    obtain ⟨-, b1, b2, b3, b4⟩ := hgx
    rcases letter_cases s with rfl | rfl | rfl | rfl <;> simp [sideForm] at h0 hx0 <;> linarith

/-- The centre lies in the square. -/
theorem origin_mem_square : origin ∈ square :=
  ⟨timelike_origin, by norm_num [origin]⟩

/-- The action on the orbit of the centre is free. -/
theorem boost_origin_injective : Function.Injective fun g => boost g origin := fun g h e => by
  have : boost (h⁻¹ * g) origin = origin := by
    rw [boost_mul_apply, show boost g origin = boost h origin from e, boost_inv_boost]
  exact (inv_mul_eq_one.1
    (eq_one_of_mem_square origin_mem_square (this.symm ▸ origin_mem_square))).symm

/-- The action is faithful. -/
theorem boost_injective : Function.Injective boost := fun g h e =>
  boost_origin_injective (show boost g origin = boost h origin by rw [e])

/-- An integral vector with bounded coordinates has only finitely many possibilities. -/
theorem finite_integral_le (C : ℝ) :
    {x : Space | IsIntegral x ∧ |x.1| ≤ C ∧ |x.2.1| ≤ C ∧ |x.2.2| ≤ C}.Finite := by
  have hZ : {a : ℤ | |(a : ℝ)| ≤ C}.Finite := by
    refine (Set.finite_Icc (-⌈C⌉) ⌈C⌉).subset fun a ha => ?_
    obtain ⟨h1, h2⟩ := abs_le.1 (show |(a : ℝ)| ≤ C from ha)
    have := Int.le_ceil C
    have e1 : ((-⌈C⌉ : ℤ) : ℝ) ≤ (a : ℝ) := by push_cast; linarith
    have e2 : ((a : ℤ) : ℝ) ≤ ((⌈C⌉ : ℤ) : ℝ) := by linarith
    exact ⟨Int.cast_le.1 e1, Int.cast_le.1 e2⟩
  refine (((hZ.prod (hZ.prod hZ))).image
    fun p : ℤ × ℤ × ℤ => ((p.1 : ℝ), (p.2.1 : ℝ), (p.2.2 : ℝ))).subset ?_
  rintro x ⟨⟨a, b, c, rfl⟩, h1, h2, h3⟩
  exact ⟨(a, b, c), ⟨h1, h2, h3⟩, rfl⟩

/-- The time coordinate of the orbit of the centre tends to infinity. -/
theorem finite_fst_le (C : ℝ) :
    {g : FreeGroup (Fin 2) | (boost g origin).1 ≤ C}.Finite := by
  refine Set.Finite.of_finite_image ((finite_integral_le (2 * C)).subset ?_)
    boost_origin_injective.injOn
  rintro _ ⟨g, hg, rfl⟩
  have ht := timelike_boost g timelike_origin
  have hC : (boost g origin).1 ≤ C := hg
  obtain ⟨h0, h1⟩ := ht
  simp only [form] at h1
  refine ⟨isIntegral_boost g isIntegral_origin, ?_, ?_, ?_⟩ <;>
    · rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (boost g origin).2.1, sq_nonneg (boost g origin).2.2]

/-- The form of two future timelike vectors grows with the time coordinate of the first. -/
theorem exists_pos_mul_fst_le {x : Space} (hx : Timelike x) :
    ∃ c > (0 : ℝ), ∀ y, Causal y → c * y.1 ≤ form y x := by
  obtain ⟨h0, h1⟩ := hx
  simp only [form] at h1
  set r := Real.sqrt (2 * (x.2.1 ^ 2 + x.2.2 ^ 2)) with hr
  have hr2 : r ^ 2 = 2 * (x.2.1 ^ 2 + x.2.2 ^ 2) :=
    Real.sq_sqrt (by positivity)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  refine ⟨2 * x.1 - r, by nlinarith, fun y hy => ?_⟩
  obtain ⟨hy0, hy1⟩ := hy
  simp only [form] at hy1 ⊢
  have key : (x.2.1 * y.2.1 + x.2.2 * y.2.2) ^ 2 ≤ (r * y.1) ^ 2 := by
    rw [mul_pow, hr2]
    nlinarith [sq_nonneg (x.2.1 * y.2.2 - x.2.2 * y.2.1), sq_nonneg x.2.1, sq_nonneg x.2.2,
      mul_nonneg (add_nonneg (sq_nonneg x.2.1) (sq_nonneg x.2.2))
        (show (0 : ℝ) ≤ 2 * y.1 ^ 2 - y.2.1 ^ 2 - y.2.2 ^ 2 by nlinarith)]
  nlinarith [abs_le_of_sq_le_sq' key (mul_nonneg hr0 hy0.le)]

/-- The translates of the closed square cover the future timelike cone. -/
theorem exists_sideForm_nonpos {x : Space} (hx : Timelike x) :
    ∃ g, ∀ s, sideForm s (boost g⁻¹ x) ≤ 0 := by
  obtain ⟨c, hc, hle⟩ := exists_pos_mul_fst_le hx
  set f : FreeGroup (Fin 2) → ℝ := fun g => form (boost g origin) x with hf
  have hfin : {g | f g ≤ f 1}.Finite := (finite_fst_le (f 1 / c)).subset fun g hg =>
    show (boost g origin).1 ≤ f 1 / c by
      rw [le_div_iff₀ hc]
      have := hle _ ⟨(timelike_boost g timelike_origin).1,
        (timelike_boost g timelike_origin).2.le⟩
      linarith [show f g ≤ f 1 from hg]
  obtain ⟨g, hg, hmin⟩ := Set.exists_min_image _ f hfin ⟨1, show f 1 ≤ f 1 from le_rfl⟩
  have hall : ∀ h, f g ≤ f h := fun h => by
    by_cases hh : f h ≤ f 1
    · exact hmin h hh
    · exact le_trans hg (le_of_not_ge hh)
  refine ⟨g, fun s => ?_⟩
  have h1 := hall (g * FreeGroup.mk [s])
  have e1 : f g = 2 * (boost g⁻¹ x).1 := by
    simp only [hf]
    rw [← form_boost g⁻¹, boost_inv_boost]
    simp [form, origin]
  have e2 : f (g * FreeGroup.mk [s]) = form (letterBoost s origin) (boost g⁻¹ x) := by
    simp only [hf]
    rw [← form_boost g⁻¹, boost_mul_apply, boost_inv_boost, boost_mk_cons, ← FreeGroup.one_eq_mk,
      boost_one_apply]
  rw [e1, e2] at h1
  rcases letter_cases s with rfl | rfl | rfl | rfl <;>
    simp [letterBoost, sideForm, origin, form, gen_zero_apply, gen_one_apply, gen_zero_inv_apply,
      gen_one_inv_apply] at h1 ⊢ <;> linarith

/-- The translates of the square, closed on two sides, cover the future timelike cone. -/
theorem exists_mem_square {x : Space} (hx : Timelike x) : ∃ g, boost g⁻¹ x ∈ square := by
  obtain ⟨g, hg⟩ := exists_sideForm_nonpos hx
  have ht := timelike_boost g⁻¹ hx
  set y := boost g⁻¹ x with hy
  have hR := hg (0, true)
  have hL := hg (0, false)
  have hT := hg (1, true)
  have hB := hg (1, false)
  simp [sideForm] at hR hL hT hB
  have ht' := ht
  obtain ⟨h0, h1⟩ := ht
  simp only [form] at h1
  by_cases hl : y.2.1 = -y.1
  · refine ⟨g * (FreeGroup.of 0)⁻¹, ?_⟩
    rw [mul_inv_rev, inv_inv, boost_mul_apply, ← hy]
    have e : boost (FreeGroup.of 0) y = gen 0 y := by simp [boost]
    refine ⟨timelike_boost _ ht', ?_⟩
    rw [e, gen_zero_apply]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only <;> nlinarith
  · by_cases hb : y.2.2 = -y.1
    · refine ⟨g * (FreeGroup.of 1)⁻¹, ?_⟩
      rw [mul_inv_rev, inv_inv, boost_mul_apply, ← hy]
      have e : boost (FreeGroup.of 1) y = gen 1 y := by simp [boost]
      refine ⟨timelike_boost _ ht', ?_⟩
      rw [e, gen_one_apply]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only <;> nlinarith
    · exact ⟨g, ht', lt_of_le_of_ne (by linarith) (Ne.symm hl), by linarith,
        lt_of_le_of_ne (by linarith) (Ne.symm hb), by linarith⟩

end BorderedFloer.CurvePosition
