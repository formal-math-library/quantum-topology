import Canon.CategoryTheory.Monoidal.Braided.Deformation
import Canon.Models.Given_9ffabad9
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.RingTheory.Binomial

namespace CategoryTheory.BraidedDeformationSanity

open MonoidalCategory
open Given_9ffabad9.GivenExample.Sol

universe v u

/-- A threefold sum over the triples `i + j + k = n` as an iterated sum over pairs. -/
theorem sum_antidiagonalTuple_three {M : Type*} [AddCommMonoid M] (n : ℕ)
    (g : (Fin 3 → ℕ) → M) :
    ∑ t ∈ Finset.Nat.antidiagonalTuple 3 n, g t =
      ∑ p ∈ Finset.antidiagonal n, ∑ q ∈ Finset.antidiagonal p.2, g ![p.1, q.1, q.2] := by
  have vec : ∀ t : Fin 3 → ℕ, ![t 0, t 1, t 2] = t := fun t => by
    funext i
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl
    | ⟨k + 3, h⟩ => exact (by omega : False).elim
  rw [Finset.sum_sigma']
  refine Finset.sum_bij' (fun t _ => ⟨(t 0, t 1 + t 2), (t 1, t 2)⟩)
    (fun x _ => ![x.1.1, x.2.1, x.2.2]) ?_ ?_ ?_ ?_ ?_
  · intro t ht
    rw [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_three] at ht
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal, and_true]
    omega
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hx
    rw [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    omega
  · intro t _
    exact vec t
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hx
    obtain rfl : b = c + d := hx.2.symm
    rfl
  · intro t _
    exact congrArg g (vec t).symm

/-- The threefold Chu–Vandermonde identity over `ℤ`, the `ħⁿ`-coefficient of
`(1 + ħ) ^ r (1 + ħ) ^ s (1 + ħ) ^ u = (1 + ħ) ^ (r + s + u)`. -/
theorem choose_triple (r s u : ℤ) (n : ℕ) :
    ∑ t ∈ Finset.Nat.antidiagonalTuple 3 n,
        Ring.choose r (t 0) * (Ring.choose s (t 1) * Ring.choose u (t 2)) =
      Ring.choose (r + s + u) n := by
  rw [sum_antidiagonalTuple_three, add_assoc, Ring.add_choose_eq n (Commute.all _ _)]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  rw [Ring.add_choose_eq p.2 (Commute.all _ _), Finset.mul_sum]

/-- The morphism of graded lines of scalar `z` between objects of equal degree. -/
def sc {X Y : Obj} (h : X.deg = Y.deg) (z : ℤ) : X ⟶ Y :=
  ⟨z, fun h' => absurd h h'⟩

/-- The scalar of `sc h z` is `z`. -/
@[simp] theorem val_sc {X Y : Obj} (h : X.deg = Y.deg) (z : ℤ) : Hom.val (sc h z) = z := rfl

/-- The unit object has degree `0`. -/
@[simp] theorem unit_deg : (𝟙_ Obj).deg = 0 := rfl

/-- The scalar of a conditional morphism. -/
theorem val_ite {X Y : Obj} (P : Prop) [Decidable P] (f g : X ⟶ Y) :
    Hom.val (if P then f else g) = if P then Hom.val f else Hom.val g := by
  split_ifs <;> rfl

section Series

variable {C : Type u} [Category.{v} C] [Preadditive C] {A B : C}

/-- The right Cauchy inverse of a series `b` whose constant term has inverse `e`. -/
def seriesRightInv (b : ℕ → (A ⟶ B)) (e : B ⟶ A) : ℕ → (B ⟶ A)
  | 0 => e
  | n + 1 => -(e ≫ ∑ i : Fin (n + 1), b (i.val + 1) ≫ seriesRightInv b e (n - i.val))
decreasing_by omega

/-- The left Cauchy inverse of a series `b` whose constant term has inverse `e`. -/
def seriesLeftInv (b : ℕ → (A ⟶ B)) (e : B ⟶ A) : ℕ → (B ⟶ A)
  | 0 => e
  | n + 1 => -((∑ i : Fin (n + 1), seriesLeftInv b e i.val ≫ b (n - i.val + 1)) ≫ e)
decreasing_by omega

/-- `seriesRightInv` is a right Cauchy inverse. -/
theorem seriesRightInv_spec (b : ℕ → (A ⟶ B)) (e : B ⟶ A) (h : b 0 ≫ e = 𝟙 A) (n : ℕ) :
    ∑ p ∈ Finset.antidiagonal n, b p.1 ≫ seriesRightInv b e p.2 = if n = 0 then 𝟙 A else 0 := by
  rcases n with _ | n
  · simp [seriesRightInv, h]
  · rw [Finset.Nat.sum_antidiagonal_succ]
    simp only [Nat.add_one_ne_zero, if_false]
    rw [seriesRightInv, Preadditive.comp_neg, ← Category.assoc, h, Category.id_comp,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => b (i + 1) ≫ seriesRightInv b e j),
      ← Fin.sum_univ_eq_sum_range (fun i => b (i + 1) ≫ seriesRightInv b e (n - i))]
    exact neg_add_cancel _

/-- `seriesLeftInv` is a left Cauchy inverse. -/
theorem seriesLeftInv_spec (b : ℕ → (A ⟶ B)) (e : B ⟶ A) (h : e ≫ b 0 = 𝟙 B) (n : ℕ) :
    ∑ p ∈ Finset.antidiagonal n, seriesLeftInv b e p.1 ≫ b p.2 = if n = 0 then 𝟙 B else 0 := by
  rcases n with _ | n
  · simp [seriesLeftInv, h]
  · rw [Finset.Nat.sum_antidiagonal_succ']
    simp only [Nat.add_one_ne_zero, if_false]
    rw [seriesLeftInv, Preadditive.neg_comp, Category.assoc, h, Category.comp_id,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => seriesLeftInv b e i ≫ b (j + 1)),
      ← Fin.sum_univ_eq_sum_range (fun i => seriesLeftInv b e i ≫ b (n - i + 1))]
    exact neg_add_cancel _

/-- Reassociation of an iterated Cauchy sum. -/
theorem sum_antidiagonal_reassoc {M : Type*} [AddCommMonoid M] (n : ℕ) (F : ℕ → ℕ → ℕ → M) :
    ∑ p ∈ Finset.antidiagonal n, ∑ q ∈ Finset.antidiagonal p.2, F p.1 q.1 q.2 =
      ∑ p ∈ Finset.antidiagonal n, ∑ q ∈ Finset.antidiagonal p.1, F q.1 q.2 p.2 := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun x _ => ⟨(x.1.1 + x.2.1, x.2.2), (x.1.1, x.2.1)⟩)
    (fun x _ => ⟨(x.2.1, x.2.2 + x.1.2), (x.2.2, x.1.2)⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hx
    rw [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_antidiagonal] at hx ⊢
    obtain ⟨h1, h2⟩ := hx
    exact ⟨by dsimp only at h1 h2 ⊢; omega, by dsimp only at h1 h2 ⊢; try omega⟩
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hx
    rw [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_antidiagonal] at hx ⊢
    obtain ⟨h1, h2⟩ := hx
    exact ⟨by dsimp only at h1 h2 ⊢; omega, by dsimp only at h1 h2 ⊢; try omega⟩
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hx
    obtain rfl : b = c + d := hx.2.symm
    rfl
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hx
    obtain rfl : a = c + d := hx.2.symm
    rfl
  · intro x _
    rfl

/-- The left and the right Cauchy inverse agree. -/
theorem seriesLeftInv_eq_seriesRightInv (b : ℕ → (A ⟶ B)) (e : B ⟶ A) (h : b 0 ≫ e = 𝟙 A)
    (h' : e ≫ b 0 = 𝟙 B) (n : ℕ) : seriesLeftInv b e n = seriesRightInv b e n := by
  have key := sum_antidiagonal_reassoc n
    (fun i j k => seriesLeftInv b e i ≫ b j ≫ seriesRightInv b e k)
  have hl : ∑ p ∈ Finset.antidiagonal n, ∑ q ∈ Finset.antidiagonal p.2,
      seriesLeftInv b e p.1 ≫ b q.1 ≫ seriesRightInv b e q.2 = seriesLeftInv b e n := by
    simp_rw [← Preadditive.comp_sum, seriesRightInv_spec b e h]
    rw [Finset.sum_eq_single (n, 0)]
    · simp
    · rintro ⟨i, j⟩ hij hne
      have hj : j ≠ 0 := fun hj => hne (by
        rw [Finset.mem_antidiagonal] at hij
        subst hj
        simp_all)
      simp [hj]
    · intro hn
      exact absurd (by simp) hn
  have hr : ∑ p ∈ Finset.antidiagonal n, ∑ q ∈ Finset.antidiagonal p.1,
      seriesLeftInv b e q.1 ≫ b q.2 ≫ seriesRightInv b e p.2 = seriesRightInv b e n := by
    simp_rw [← Category.assoc, ← Preadditive.sum_comp, seriesLeftInv_spec b e h']
    rw [Finset.sum_eq_single (0, n)]
    · simp
    · rintro ⟨i, j⟩ hij hne
      have hi : i ≠ 0 := fun hi => hne (by
        rw [Finset.mem_antidiagonal] at hij
        subst hi
        simp_all)
      simp [hi]
    · intro hn
      exact absurd (by simp) hn
  rw [← hl, ← hr, key]

/-- The right Cauchy inverse is natural when the series and the inverse of its constant
term are. -/
theorem seriesRightInv_natural {A' B' : C} (b : ℕ → (A ⟶ B)) (e : B ⟶ A) (b' : ℕ → (A' ⟶ B'))
    (e' : B' ⟶ A') (u : A ⟶ A') (w : B ⟶ B') (hb : ∀ n, u ≫ b' n = b n ≫ w)
    (he : w ≫ e' = e ≫ u) (n : ℕ) :
    w ≫ seriesRightInv b' e' n = seriesRightInv b e n ≫ u := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · simpa [seriesRightInv] using he
    · rw [seriesRightInv, seriesRightInv]
      simp only [Preadditive.comp_neg, Preadditive.neg_comp, Preadditive.comp_sum,
        Preadditive.sum_comp]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Category.assoc w e', he, Category.assoc, Category.assoc, Category.assoc,
        ← Category.assoc u, hb, Category.assoc, ih (n - i.val) (by omega)]

end Series

/-- The deformation `Φ = (1 + ħ) ^ (2 a b c)`, `B = (1 + ħ) ^ (a b (a - b))` of the graded lines
`⟨a⟩`: the associator is deformed already at first order, `Φ₁(⟨1⟩, ⟨1⟩, ⟨1⟩) = 2`. -/
def cubicModel : BraidedDeformation Obj :=
  { assoc := fun n X Y Z =>
      sc (Nat.add_assoc X.deg Y.deg Z.deg) (Ring.choose (2 * (X.deg : ℤ) * Y.deg * Z.deg) n)
    assocInv := fun n X Y Z =>
      sc (Nat.add_assoc X.deg Y.deg Z.deg).symm
        (Ring.choose (-(2 * (X.deg : ℤ) * Y.deg * Z.deg)) n)
    assoc_zero := fun X Y Z => Hom.ext (by simp)
    assocInv_zero := fun X Y Z => Hom.ext (by simp)
    assoc_naturality_left := fun n X X' f Y Z => Hom.ext (by
      by_cases h : X.deg = X'.deg
      · simp [h, mul_comm]
      · simp [Hom.eq_zero f h])
    assoc_naturality_middle := fun n X Y Y' f Z => Hom.ext (by
      by_cases h : Y.deg = Y'.deg
      · simp [h, mul_comm]
      · simp [Hom.eq_zero f h])
    assoc_naturality_right := fun n X Y Z Z' f => Hom.ext (by
      by_cases h : Z.deg = Z'.deg
      · simp [h, mul_comm]
      · simp [Hom.eq_zero f h])
    assocInv_naturality_left := fun n X X' f Y Z => Hom.ext (by
      by_cases h : X.deg = X'.deg
      · simp [h, mul_comm]
      · simp [Hom.eq_zero f h])
    assocInv_naturality_middle := fun n X Y Y' f Z => Hom.ext (by
      by_cases h : Y.deg = Y'.deg
      · simp [h, mul_comm]
      · simp [Hom.eq_zero f h])
    assocInv_naturality_right := fun n X Y Z Z' f => Hom.ext (by
      by_cases h : Z.deg = Z'.deg
      · simp [h, mul_comm]
      · simp [Hom.eq_zero f h])
    assoc_assocInv := fun n X Y Z => Hom.ext (by
      rw [sum_val, val_ite]
      simp only [comp_val, val_sc]
      rw [← Ring.add_choose_eq n (Commute.all _ _), add_neg_cancel, Ring.choose_zero_ite]
      split_ifs <;> rfl)
    assocInv_assoc := fun n X Y Z => Hom.ext (by
      rw [sum_val, val_ite]
      simp only [comp_val, val_sc]
      rw [← Ring.add_choose_eq n (Commute.all _ _), neg_add_cancel, Ring.choose_zero_ite]
      split_ifs <;> rfl)
    pentagon := fun n W X Y Z => Hom.ext (by
      rw [sum_val, sum_val]
      simp only [comp_val, val_sc, whiskerLeft_val, whiskerRight_val, tensorObj_deg]
      rw [choose_triple, ← Ring.add_choose_eq n (Commute.all _ _)]
      congr 1
      push_cast
      ring)
    triangle := fun n X Y => Hom.ext (by
      rw [val_ite]
      simp only [comp_val, val_sc, whiskerLeft_val, whiskerRight_val, unit_deg,
        leftUnitor_hom_val, rightUnitor_hom_val, zero_val, Nat.cast_zero, mul_zero, zero_mul,
        mul_one]
      rw [Ring.choose_zero_ite])
    braid := fun n X Y =>
      sc (Nat.add_comm X.deg Y.deg)
        (Ring.choose ((X.deg : ℤ) * Y.deg * ((X.deg : ℤ) - Y.deg)) n)
    braid_zero := fun X Y => Hom.ext (by simp)
    braid_naturality_right := fun n X Y Z f => Hom.ext (by
      by_cases h : Y.deg = Z.deg
      · simp [h, mul_comm]
      · simp [Hom.eq_zero f h])
    braid_naturality_left := fun n X Y f Z => Hom.ext (by
      by_cases h : X.deg = Y.deg
      · simp [h, mul_comm]
      · simp [Hom.eq_zero f h])
    hexagon_forward := fun n X Y Z => Hom.ext (by
      rw [sum_val, sum_val]
      simp only [comp_val, val_sc, whiskerLeft_val, whiskerRight_val, tensorObj_deg]
      rw [choose_triple, choose_triple]
      congr 1
      push_cast
      ring)
    hexagon_reverse := fun n X Y Z => Hom.ext (by
      rw [sum_val, sum_val]
      simp only [comp_val, val_sc, whiskerLeft_val, whiskerRight_val, tensorObj_deg]
      rw [choose_triple, choose_triple]
      congr 1
      push_cast
      ring) }

/-- Test (model): in `cubicModel` the first-order coefficient of the associator on
`⟨1⟩ ⊗ ⟨1⟩ ⊗ ⟨1⟩` has scalar `2` (positive) and that of its inverse `-2` (negative), while the
first-order coefficient of the braiding on `⟨2⟩ ⊗ ⟨1⟩` has scalar `2 · 1 · (2 - 1) = 2`. -/
theorem cubicModel_values :
    Hom.val (cubicModel.assoc 1 ⟨1⟩ ⟨1⟩ ⟨1⟩) = 2 ∧
      Hom.val (cubicModel.assocInv 1 ⟨1⟩ ⟨1⟩ ⟨1⟩) = -2 ∧
      Hom.val (cubicModel.braid 1 ⟨2⟩ ⟨1⟩) = 2 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [cubicModel]

/-- Probe: there is a deformation among braided monoidal categories whose associator deforms,
`Φ₁ ≠ 0`, on a symmetric monoidal category with additive hom groups. A deformation of the
braiding alone (`BraidingDeformation.toBraidedDeformation`) has `Φ₁ = 0` everywhere
(`toBraidedDeformation_assoc_succ`). -/
theorem exists_assoc_one_ne_zero :
    ∃ (C : Type) (_ : Category.{0} C) (_ : Preadditive C) (_ : MonoidalCategory C)
      (_ : MonoidalPreadditive C) (_ : SymmetricCategory C) (D : BraidedDeformation C)
      (X Y Z : C), D.assoc 1 X Y Z ≠ 0 := by
  refine ⟨Obj, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    cubicModel, ⟨1⟩, ⟨1⟩, ⟨1⟩, fun h => ?_⟩
  have := congrArg Hom.val h
  rw [cubicModel_values.1] at this
  exact absurd this (by decide)

/-- Characterisation: the comparison map keeps the associator undeformed, `Φₙ = 0` for
`n ≥ 1`. -/
theorem toBraidedDeformation_assoc_succ {C : Type*} [Category C] [Preadditive C]
    [MonoidalCategory C] [MonoidalPreadditive C] [SymmetricCategory C]
    (D : BraidingDeformation C) (n : ℕ) (X Y Z : C) :
    D.toBraidedDeformation.assoc (n + 1) X Y Z = 0 ∧
      D.toBraidedDeformation.assocInv (n + 1) X Y Z = 0 := by
  simp [BraidingDeformation.toBraidedDeformation]

/-- The deformation of the braiding alone `B = (1 + ħ) ^ (a b)` of graded lines,
`rₙ(⟨a⟩, ⟨b⟩) = (a b choose n)`; the hexagons are Vandermonde's identity. -/
def binomialBraiding : BraidingDeformation Obj :=
  { coeff := qCoeff
    coeff_zero := fun X Y => Hom.ext (by simp)
    naturality_right := fun n X Y Z f => Hom.ext (by
      by_cases h : Y.deg = Z.deg
      · simp [h, mul_comm]
      · simp [Hom.eq_zero f h])
    naturality_left := fun n X Y f Z => Hom.ext (by
      by_cases h : X.deg = Y.deg
      · simp [h, mul_comm]
      · simp [Hom.eq_zero f h])
    hexagon_forward := fun n X Y Z => Hom.ext (by
      rw [sum_val]
      simp [Nat.mul_add, vandermonde])
    hexagon_reverse := fun n X Y Z => Hom.ext (by
      rw [sum_val]
      simp [Nat.add_mul, Nat.add_comm (X.deg * Z.deg), vandermonde]) }

/-- Test (model): the comparison map applied to the binomial braiding deformation
`B = (1 + ħ) ^ (a b)` of graded lines: its braiding keeps `r₁(⟨2⟩, ⟨3⟩) = 6`, and its associator
is `α` at `ħ⁰` (scalar `1`) and `0` at `ħ¹`. -/
theorem toBraidedDeformation_values :
    Hom.val ((BraidingDeformation.toBraidedDeformation binomialBraiding).braid 1 ⟨2⟩ ⟨3⟩) = 6 ∧
      Hom.val
          ((BraidingDeformation.toBraidedDeformation binomialBraiding).assoc 0 ⟨1⟩ ⟨1⟩ ⟨1⟩) = 1 ∧
      (BraidingDeformation.toBraidedDeformation binomialBraiding).assoc 1 ⟨1⟩ ⟨1⟩ ⟨1⟩ = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [BraidingDeformation.toBraidedDeformation, binomialBraiding]

/-- Characterisation (the readers' lemma): the braiding series of a `BraidedDeformation` has a
two-sided Cauchy inverse whose coefficients are natural in both variables. -/
theorem braid_cauchy_inverse {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
    [MonoidalPreadditive C] [SymmetricCategory C] (D : BraidedDeformation C) :
    ∃ inv : ℕ → ∀ X Y : C, Y ⊗ X ⟶ X ⊗ Y,
      (∀ (n : ℕ) (X : C) {Y Z : C} (f : Y ⟶ Z), f ▷ X ≫ inv n X Z = inv n X Y ≫ X ◁ f) ∧
      (∀ (n : ℕ) {X Y : C} (f : X ⟶ Y) (Z : C), Z ◁ f ≫ inv n Y Z = inv n X Z ≫ f ▷ Z) ∧
      (∀ (n : ℕ) (X Y : C), ∑ p ∈ Finset.antidiagonal n, D.braid p.1 X Y ≫ inv p.2 X Y =
        if n = 0 then 𝟙 _ else 0) ∧
      (∀ (n : ℕ) (X Y : C), ∑ p ∈ Finset.antidiagonal n, inv p.1 X Y ≫ D.braid p.2 X Y =
        if n = 0 then 𝟙 _ else 0) := by
  have h : ∀ X Y : C, D.braid 0 X Y ≫ (β_ X Y).inv = 𝟙 _ := fun X Y => by
    rw [D.braid_zero, Iso.hom_inv_id]
  have h' : ∀ X Y : C, (β_ X Y).inv ≫ D.braid 0 X Y = 𝟙 _ := fun X Y => by
    rw [D.braid_zero, Iso.inv_hom_id]
  refine ⟨fun n X Y => seriesRightInv (fun k => D.braid k X Y) (β_ X Y).inv n, ?_, ?_, ?_, ?_⟩
  · intro n X Y Z f
    exact seriesRightInv_natural _ _ _ _ (X ◁ f) (f ▷ X)
      (fun k => D.braid_naturality_right k X f) (BraidedCategory.braiding_inv_naturality_left f X) n
  · intro n X Y f Z
    exact seriesRightInv_natural _ _ _ _ (f ▷ Z) (Z ◁ f)
      (fun k => D.braid_naturality_left k f Z) (BraidedCategory.braiding_inv_naturality_right Z f) n
  · intro n X Y
    exact seriesRightInv_spec (fun k => D.braid k X Y) (β_ X Y).inv (h X Y) n
  · intro n X Y
    simp_rw [← seriesLeftInv_eq_seriesRightInv (fun k => D.braid k X Y) (β_ X Y).inv (h X Y)
      (h' X Y)]
    exact seriesLeftInv_spec (fun k => D.braid k X Y) (β_ X Y).inv (h' X Y) n

end CategoryTheory.BraidedDeformationSanity
