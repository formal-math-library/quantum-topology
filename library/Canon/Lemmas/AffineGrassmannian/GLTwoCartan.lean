import Canon.AlgebraicGeometry.AffineGrassmannian.Basic
import Canon.Lemmas.AffineGrassmannian.GeneralLinearTwo
import Mathlib.GroupTheory.DoubleCoset

/-!
# The Cartan decomposition of `GL₂`

Every loop of `GL₂` over a field `F` is a product `a · diag(t^m, t^n) · b` with arcs `a` and `b`,
so the arcs have countably many double cosets in the loops.

## Main results

* `AlgebraicGeometry.GLTwoCartan.exists_rel_diagonalLoop`: the decomposition.
* `AlgebraicGeometry.GLTwoCartan.countable_doubleCoset`: the double cosets are countable.
-/

noncomputable section

open HopfAlgebra HopfPoint WithConv

namespace AlgebraicGeometry.GLTwoCartan

universe u

variable (F : Type u) [Field F]

/-- The entries of an arc of `GL₂`, seen as a loop. -/
theorem toLoopGroup_val_x (a : ArcGroup F (GLTwo F) F) (i j : Fin 2) :
    (Units.val (ArcGroup.toLoopGroup F (GLTwo F) F a)).ofConv (GLTwo.x i j) =
      HahnSeries.ofPowerSeries ℤ F ((Units.val a).ofConv (GLTwo.x i j)) :=
  rfl

/-- Two loops are in one double coset of the arcs. -/
def Rel (g g' : LoopGroup F (GLTwo F) F) : Prop :=
  DoubleCoset.setoid ((ArcGroup.toLoopGroup F (GLTwo F) F).range : Set (LoopGroup F (GLTwo F) F))
    (ArcGroup.toLoopGroup F (GLTwo F) F).range g g'

variable {F}

theorem rel_mul_arc (g : LoopGroup F (GLTwo F) F) (a : ArcGroup F (GLTwo F) F) :
    Rel F g (g * ArcGroup.toLoopGroup F (GLTwo F) F a) :=
  DoubleCoset.rel_iff.2 ⟨1, one_mem _, _, ⟨a, rfl⟩, by rw [one_mul]⟩

theorem rel_arc_mul (g : LoopGroup F (GLTwo F) F) (a : ArcGroup F (GLTwo F) F) :
    Rel F g (ArcGroup.toLoopGroup F (GLTwo F) F a * g) :=
  DoubleCoset.rel_iff.2 ⟨_, ⟨a, rfl⟩, 1, one_mem _, by rw [mul_one]⟩

theorem Rel.trans {g g' g'' : LoopGroup F (GLTwo F) F} (h : Rel F g g') (h' : Rel F g' g'') :
    Rel F g g'' :=
  Setoid.trans' _ h h'

/-- The determinant of a loop is not zero. -/
theorem det_ne_zero (g : LoopGroup F (GLTwo F) F) :
    (Units.val g).ofConv (GLTwo.x 0 0) * (Units.val g).ofConv (GLTwo.x 1 1) -
      (Units.val g).ofConv (GLTwo.x 0 1) * (Units.val g).ofConv (GLTwo.x 1 0) ≠ 0 := by
  have h := congrArg (Units.val g).ofConv (GLTwo.det_mul_dinv (k := F))
  simp only [map_mul, map_sub, map_one] at h
  exact left_ne_zero_of_mul_eq_one h

/-- Of two Laurent series over a field one is a multiple of the other by a power series. -/
theorem exists_mul_eq (x y : LaurentSeries F) :
    (∃ q : PowerSeries F, x = y * HahnSeries.ofPowerSeries ℤ F q) ∨
      ∃ q : PowerSeries F, y = x * HahnSeries.ofPowerSeries ℤ F q := by
  by_cases hy : y = 0
  · exact Or.inr ⟨0, by simp [hy]⟩
  by_cases hx : x = 0
  · exact Or.inl ⟨0, by simp [hx]⟩
  rcases ValuationRing.isInteger_or_isInteger (PowerSeries F) (x / y) with ⟨q, hq⟩ | ⟨q, hq⟩
  · refine Or.inl ⟨q, ?_⟩
    rw [show HahnSeries.ofPowerSeries ℤ F q = x / y from hq, mul_div_cancel₀ _ hy]
  · refine Or.inr ⟨q, ?_⟩
    rw [show HahnSeries.ofPowerSeries ℤ F q = (x / y)⁻¹ from hq, inv_div, mul_div_cancel₀ _ hx]

/-- The entries of a loop times an arc. -/
theorem mul_arc_val (g : LoopGroup F (GLTwo F) F) (v : Fin 2 → Fin 2 → PowerSeries F)
    (hv : IsUnit (v 0 0 * v 1 1 - v 0 1 * v 1 0)) (i j : Fin 2) :
    (Units.val (g * ArcGroup.toLoopGroup F (GLTwo F) F (GLTwo.pointOfMatrix v hv))).ofConv
        (GLTwo.x i j) =
      (Units.val g).ofConv (GLTwo.x i 0) * HahnSeries.ofPowerSeries ℤ F (v 0 j) +
        (Units.val g).ofConv (GLTwo.x i 1) * HahnSeries.ofPowerSeries ℤ F (v 1 j) := by
  rw [GLTwo.mul_val_x, Fin.sum_univ_two, toLoopGroup_val_x, toLoopGroup_val_x,
    GLTwo.pointOfMatrix_val_x, GLTwo.pointOfMatrix_val_x]

/-- The entries of an arc times a loop. -/
theorem arc_mul_val (g : LoopGroup F (GLTwo F) F) (v : Fin 2 → Fin 2 → PowerSeries F)
    (hv : IsUnit (v 0 0 * v 1 1 - v 0 1 * v 1 0)) (i j : Fin 2) :
    (Units.val (ArcGroup.toLoopGroup F (GLTwo F) F (GLTwo.pointOfMatrix v hv) * g)).ofConv
        (GLTwo.x i j) =
      HahnSeries.ofPowerSeries ℤ F (v i 0) * (Units.val g).ofConv (GLTwo.x 0 j) +
        HahnSeries.ofPowerSeries ℤ F (v i 1) * (Units.val g).ofConv (GLTwo.x 1 j) := by
  rw [GLTwo.mul_val_x, Fin.sum_univ_two, toLoopGroup_val_x, toLoopGroup_val_x,
    GLTwo.pointOfMatrix_val_x, GLTwo.pointOfMatrix_val_x]

/-- Arcs on the right make the lower left entry zero. -/
theorem exists_rel_lower (g : LoopGroup F (GLTwo F) F) :
    ∃ g', Rel F g g' ∧ (Units.val g').ofConv (GLTwo.x 1 0) = 0 := by
  rcases exists_mul_eq ((Units.val g).ofConv (GLTwo.x 1 0)) ((Units.val g).ofConv (GLTwo.x 1 1))
    with ⟨q, hq⟩ | ⟨q, hq⟩
  · refine ⟨_, rel_mul_arc g (GLTwo.pointOfMatrix ![![1, 0], ![-q, 1]] (by simp)), ?_⟩
    rw [mul_arc_val, hq]
    simp
  · refine ⟨_, rel_mul_arc g (GLTwo.pointOfMatrix ![![-q, 1], ![1, 0]] (by simp)), ?_⟩
    rw [mul_arc_val, hq]
    simp

/-- Arcs on both sides make the loop diagonal. -/
theorem exists_rel_diagonal (g : LoopGroup F (GLTwo F) F) :
    ∃ g', Rel F g g' ∧ (Units.val g').ofConv (GLTwo.x 1 0) = 0 ∧
      (Units.val g').ofConv (GLTwo.x 0 1) = 0 := by
  obtain ⟨g₁, h₁, h10⟩ := exists_rel_lower g
  rcases exists_mul_eq ((Units.val g₁).ofConv (GLTwo.x 0 1)) ((Units.val g₁).ofConv (GLTwo.x 0 0))
    with ⟨p, hp⟩ | ⟨q, hq⟩
  · refine ⟨_, h₁.trans (rel_mul_arc g₁ (GLTwo.pointOfMatrix ![![1, -p], ![0, 1]] (by simp))),
      ?_, ?_⟩ <;> rw [mul_arc_val]
    · simp [h10]
    · simp [hp]
  rcases exists_mul_eq ((Units.val g₁).ofConv (GLTwo.x 0 1)) ((Units.val g₁).ofConv (GLTwo.x 1 1))
    with ⟨p, hp⟩ | ⟨r, hr⟩
  · refine ⟨_, h₁.trans (rel_arc_mul g₁ (GLTwo.pointOfMatrix ![![1, -p], ![0, 1]] (by simp))),
      ?_, ?_⟩ <;> rw [arc_mul_val]
    · simp [h10]
    · simp [hp, mul_comm]
  · refine ⟨_, (h₁.trans (rel_mul_arc g₁
      (GLTwo.pointOfMatrix ![![0, 1], ![1, -q]] (by simp)))).trans
        (rel_arc_mul _ (GLTwo.pointOfMatrix ![![1, 0], ![-r, 1]] (by simp))), ?_, ?_⟩ <;>
      rw [arc_mul_val, mul_arc_val, mul_arc_val]
    · simp [hr, mul_comm]
    · simp [hq]

/-- A nonzero Laurent series over a field is a power of `t` up to an invertible power series. -/
theorem exists_mul_unit_eq_single {x : LaurentSeries F} (hx : x ≠ 0) :
    ∃ (n : ℤ) (u : (PowerSeries F)ˣ),
      x * HahnSeries.ofPowerSeries ℤ F u = HahnSeries.single n 1 := by
  have hu : IsUnit x.powerSeriesPart := by
    rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      LaurentSeries.powerSeriesPart_coeff, Nat.cast_zero, add_zero, isUnit_iff_ne_zero]
    exact HahnSeries.coeff_order_eq_zero.not.2 hx
  refine ⟨x.order, hu.unit⁻¹, ?_⟩
  refine (congrArg (· * HahnSeries.ofPowerSeries ℤ F ↑hu.unit⁻¹)
    x.single_order_mul_powerSeriesPart.symm).trans ?_
  rw [mul_assoc, ← map_mul, hu.mul_val_inv, map_one (HahnSeries.ofPowerSeries ℤ F), mul_one]

variable (F) in
/-- The loop `diag(t^m, t^n)` of `GL₂`. -/
def diagonalLoop (m n : ℤ) : LoopGroup F (GLTwo F) F :=
  GLTwo.pointOfMatrix ![![HahnSeries.single m 1, 0], ![0, HahnSeries.single n 1]]
    (by simp [HahnSeries.single_mul_single])

/-- The **Cartan decomposition**: every loop of `GL₂` over a field is `a · diag(t^m, t^n) · b` with
arcs `a` and `b`. -/
theorem exists_rel_diagonalLoop (g : LoopGroup F (GLTwo F) F) :
    ∃ m n : ℤ, Rel F g (diagonalLoop F m n) := by
  obtain ⟨g₁, h₁, h10, h01⟩ := exists_rel_diagonal g
  have hd := det_ne_zero g₁
  rw [h10, mul_zero, sub_zero] at hd
  obtain ⟨m, u, hu⟩ := exists_mul_unit_eq_single (left_ne_zero_of_mul hd)
  obtain ⟨n, v, hv⟩ := exists_mul_unit_eq_single (right_ne_zero_of_mul hd)
  refine ⟨m, n, ?_⟩
  have h := h₁.trans (rel_mul_arc g₁ (GLTwo.pointOfMatrix ![![u, 0], ![0, v]]
    (by simp)))
  convert h using 1
  refine Units.ext (WithConv.ofConv_injective (GLTwo.algHom_ext fun i j => ?_))
  rw [mul_arc_val]
  refine (GLTwo.pointOfMatrix_val_x _ _ i j).trans ?_
  fin_cases i <;> fin_cases j <;> simp [h10, h01, hu, hv]

variable (F) in
/-- The arcs of `GL₂` have countably many double cosets in the loops. -/
theorem countable_doubleCoset : Countable (DoubleCoset.Quotient
    ((ArcGroup.toLoopGroup F (GLTwo F) F).range : Set (LoopGroup F (GLTwo F) F))
      (ArcGroup.toLoopGroup F (GLTwo F) F).range) := by
  refine Function.Surjective.countable (f := fun n : ℤ × ℤ => DoubleCoset.mk
    (ArcGroup.toLoopGroup F (GLTwo F) F).range (ArcGroup.toLoopGroup F (GLTwo F) F).range
      (diagonalLoop F n.1 n.2)) fun q => ?_
  induction q using Quotient.inductionOn' with
  | h g =>
    obtain ⟨m, n, h⟩ := exists_rel_diagonalLoop g
    exact ⟨(m, n), (Quotient.sound' h).symm⟩

end AlgebraicGeometry.GLTwoCartan
