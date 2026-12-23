/-
Power series that count points with exponents, and matrices with diagonal squares.
-/
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Canon.Lemmas.FloerAnalysis.HAT.BrokenCount

/-!
# Counting series and diagonal squares

In a diagram without admissibility a monomial in the variables of the regions still has finitely
many points, so discs, continuation points and triangles are counted by power series.  The series
of composable pairs is the product of the series.  If two matrices over a domain have diagonal
squares and a third one intertwines them, the diagonal entries agree along its non-zero entries;
for the sum of two tensor factors in characteristic two this is additivity along a triangle.

## Main definitions

* `FloerAnalysis.Degeneration.series e`: the series of the points with exponents `e`.

## Main results

* `FloerAnalysis.Degeneration.sum_series_mul_series`: a sum of products counts composable pairs.
* `FloerAnalysis.Degeneration.series_eq_zero_of_fibres`: even fibres give the series zero.
* `FloerAnalysis.Degeneration.series_eq_monomial_of_fibres`: even fibres outside a set.
* `FloerAnalysis.Degeneration.eq_of_intertwine`, `add_eq_of_intertwine`: the diagonal entries.
-/

open scoped Kronecker

noncomputable section

namespace FloerAnalysis.Degeneration

variable {σ : Type*}

/-- The series whose coefficient at `k` is the number, modulo two, of the points of exponent
`k`. -/
def series {T : Type*} (e : T → σ →₀ ℕ) : MvPowerSeries σ (ZMod 2) :=
  fun k => (Nat.card {t // e t = k} : ZMod 2)

/-- The coefficients of a counting series. -/
theorem coeff_series {T : Type*} (e : T → σ →₀ ℕ) (k : σ →₀ ℕ) :
    MvPowerSeries.coeff k (series e) = (Nat.card {t // e t = k} : ZMod 2) := rfl

/-- The pairs with a given sum of exponents, sorted by their antidiagonal. -/
def pairEquiv [DecidableEq σ] {T T' : Type*} (e : T → σ →₀ ℕ) (e' : T' → σ →₀ ℕ) (k : σ →₀ ℕ) :
    {t : T × T' // e t.1 + e' t.2 = k} ≃
      Σ p : ↥(Finset.HasAntidiagonal.antidiagonal k), {t // e t = p.1.1} × {t // e' t = p.1.2} where
  toFun t := ⟨⟨(e t.1.1, e' t.1.2), Finset.mem_antidiagonal.2 t.2⟩, ⟨_, rfl⟩, ⟨_, rfl⟩⟩
  invFun s := ⟨(s.2.1.1, s.2.2.1), by
    rw [s.2.1.2, s.2.2.2]
    exact Finset.mem_antidiagonal.1 s.1.2⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨⟨p, q⟩, hp⟩, ⟨t, ht⟩, ⟨t', ht'⟩⟩
    dsimp only at ht ht'
    subst ht ht'
    rfl

/-- A product of two series counts the pairs. -/
theorem coeff_series_mul {T T' : Type*} {e : T → σ →₀ ℕ} {e' : T' → σ →₀ ℕ}
    (h : ∀ k, Finite {t // e t = k}) (h' : ∀ k, Finite {t // e' t = k}) (k : σ →₀ ℕ) :
    MvPowerSeries.coeff k (series e * series e') =
      (Nat.card {t : T × T' // e t.1 + e' t.2 = k} : ZMod 2) := by
  classical
  rw [MvPowerSeries.coeff_mul, Nat.card_congr (pairEquiv e e' k), Nat.card_sigma, Nat.cast_sum,
    ← Finset.sum_coe_sort (Finset.HasAntidiagonal.antidiagonal k)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [coeff_series, coeff_series, Nat.card_prod, Nat.cast_mul]

/-- Finitely many pairs have a given sum of exponents. -/
theorem finite_pairs {T T' : Type*} {e : T → σ →₀ ℕ} {e' : T' → σ →₀ ℕ}
    (h : ∀ k, Finite {t // e t = k}) (h' : ∀ k, Finite {t // e' t = k}) (k : σ →₀ ℕ) :
    Finite {t : T × T' // e t.1 + e' t.2 = k} := by
  classical
  exact Finite.of_equiv _ (pairEquiv e e' k).symm

variable {G : Type*} [Fintype G]

/-- The composable pairs of a given sum of exponents, sorted by the middle generator. -/
def sigmaEquiv {T : G → Type*} (e : ∀ y, T y → σ →₀ ℕ) (k : σ →₀ ℕ) :
    {t : Σ y, T y // e t.1 t.2 = k} ≃ Σ y, {t : T y // e y t = k} where
  toFun t := ⟨t.1.1, t.1.2, t.2⟩
  invFun s := ⟨⟨s.1, s.2.1⟩, s.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Finitely many composable pairs have a given sum of exponents. -/
theorem finite_composite {T T' : G → Type*} {e : ∀ y, T y → σ →₀ ℕ}
    {e' : ∀ y, T' y → σ →₀ ℕ} (h : ∀ y k, Finite {t // e y t = k})
    (h' : ∀ y k, Finite {t // e' y t = k}) (k : σ →₀ ℕ) :
    Finite {t : Σ y, T y × T' y // e t.1 t.2.1 + e' t.1 t.2.2 = k} :=
  have := fun y => finite_pairs (h y) (h' y) k
  Finite.of_equiv _ (sigmaEquiv (fun y (t : T y × T' y) => e y t.1 + e' y t.2) k).symm

omit [Fintype G] in
/-- A disjoint union has finitely many points of each exponent. -/
theorem finite_elim {T T' : Type*} {e : T → σ →₀ ℕ} {e' : T' → σ →₀ ℕ}
    (h : ∀ k, Finite {t // e t = k}) (h' : ∀ k, Finite {t // e' t = k}) (k : σ →₀ ℕ) :
    Finite {t // Sum.elim e e' t = k} :=
  have : Finite {t // Sum.elim e e' (Sum.inl t) = k} := h k
  have : Finite {t // Sum.elim e e' (Sum.inr t) = k} := h' k
  Finite.of_equiv _ Equiv.subtypeSum.symm

/-- **A sum of products counts the composable pairs.** -/
theorem sum_series_mul_series {T T' : G → Type*} {e : ∀ y, T y → σ →₀ ℕ}
    {e' : ∀ y, T' y → σ →₀ ℕ} (h : ∀ y k, Finite {t // e y t = k})
    (h' : ∀ y k, Finite {t // e' y t = k}) :
    ∑ y, series (e y) * series (e' y) =
      series fun t : Σ y, T y × T' y => e t.1 t.2.1 + e' t.1 t.2.2 := by
  ext k
  have := fun y => finite_pairs (h y) (h' y) k
  rw [map_sum, coeff_series,
    Nat.card_congr (sigmaEquiv (fun y (t : T y × T' y) => e y t.1 + e' y t.2) k),
    Nat.card_sigma, Nat.cast_sum]
  exact Finset.sum_congr rfl fun y _ => coeff_series_mul (h y) (h' y) k

omit [Fintype G] in
/-- The series of a disjoint union is the sum of the series. -/
theorem series_add {T T' : Type*} {e : T → σ →₀ ℕ} {e' : T' → σ →₀ ℕ}
    (h : ∀ k, Finite {t // e t = k}) (h' : ∀ k, Finite {t // e' t = k}) :
    series e + series e' = series (Sum.elim e e') := by
  ext k
  have : Finite {t // Sum.elim e e' (Sum.inl t) = k} := h k
  have : Finite {t // Sum.elim e e' (Sum.inr t) = k} := h' k
  rw [map_add, coeff_series, coeff_series, coeff_series, Nat.card_congr (Equiv.subtypeSum),
    Nat.card_sum, Nat.cast_add]
  rfl

omit [Fintype G] in
/-- **Even fibres.**  When the exponent of a point is that of its image under a map with even
fibres, the series is zero. -/
theorem series_eq_zero_of_fibres {T C : Type*} {e : T → σ →₀ ℕ} (g : T → C) (E : C → σ →₀ ℕ)
    (hE : ∀ t, e t = E (g t)) (hfin : ∀ k, Finite {t // e t = k})
    (heven : ∀ c, (Nat.card {t // g t = c} : ZMod 2) = 0) : series e = 0 := by
  ext k
  have := hfin k
  rw [coeff_series, map_zero]
  refine BrokenCount.natCard_eq_zero_of_fibers (fun t : {t // e t = k} => g t.1) fun c => ?_
  by_cases hc : E c = k
  · rw [← heven c]
    exact congrArg Nat.cast (Nat.card_congr
      { toFun := fun t => ⟨t.1.1, t.2⟩
        invFun := fun t => ⟨⟨t.1, by rw [hE, t.2, hc]⟩, t.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl })
  · have : IsEmpty {t : {t // e t = k} // g t.1 = c} :=
      ⟨fun t => hc (by rw [← t.2, ← hE, t.1.2])⟩
    simp

omit [Fintype G] in
/-- When the fibres outside a set of values are even and the values in the set have one exponent,
the series is the monomial that counts the points over the set. -/
theorem series_eq_monomial_of_fibres {T C : Type*} {e : T → σ →₀ ℕ} (g : T → C)
    (E : C → σ →₀ ℕ) (P : C → Prop) {k₀ : σ →₀ ℕ} (hE : ∀ t, e t = E (g t))
    (hP : ∀ c, P c → E c = k₀) (hfin : ∀ k, Finite {t // e t = k})
    (heven : ∀ c, ¬ P c → (Nat.card {t // g t = c} : ZMod 2) = 0) :
    series e = MvPowerSeries.monomial k₀ (Nat.card {t // P (g t)} : ZMod 2) := by
  classical
  ext k
  have := hfin k
  rw [coeff_series, MvPowerSeries.coeff_monomial,
    Nat.card_congr (Equiv.sumCompl fun t : {t // e t = k} => P (g t.1)).symm, Nat.card_sum,
    Nat.cast_add]
  have h₂ : (Nat.card {t : {t // e t = k} // ¬ P (g t.1)} : ZMod 2) = 0 := by
    refine BrokenCount.natCard_eq_zero_of_fibers
      (fun t : {t : {t // e t = k} // ¬ P (g t.1)} => g t.1.1) fun c => ?_
    by_cases hc : ¬ P c ∧ E c = k
    · rw [← heven c hc.1]
      exact congrArg Nat.cast (Nat.card_congr
        { toFun := fun t => ⟨t.1.1.1, t.2⟩
          invFun := fun t => ⟨⟨⟨t.1, (hE t.1).trans (t.2.symm ▸ hc.2)⟩, t.2.symm ▸ hc.1⟩, t.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl })
    · have : IsEmpty {t : {t : {t // e t = k} // ¬ P (g t.1)} // g t.1.1 = c} :=
        ⟨fun t => hc ⟨t.2 ▸ t.1.2, (congrArg E t.2).symm.trans ((hE t.1.1.1).symm.trans t.1.1.2)⟩⟩
      simp
  rw [h₂, add_zero]
  split_ifs with hk
  · refine congrArg Nat.cast (Nat.card_congr ?_)
    exact
      { toFun := fun t => ⟨t.1.1, t.2⟩
        invFun := fun t => ⟨⟨t.1, (hE t.1).trans ((hP _ t.2).trans hk.symm)⟩, t.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  · have : IsEmpty {t : {t // e t = k} // P (g t.1)} :=
      ⟨fun t => hk ((t.1.2.symm.trans (hE t.1.1)).trans (hP _ t.2))⟩
    simp

/-- Series modulo two have characteristic two. -/
instance : CharP (MvPowerSeries σ (ZMod 2)) 2 :=
  charP_of_injective_ringHom (f := (MvPowerSeries.C : ZMod 2 →+* MvPowerSeries σ (ZMod 2)))
    (fun r r' h => by simpa using congrArg (MvPowerSeries.coeff 0) h) 2

/-! ### Matrices with diagonal squares -/

variable {R : Type*} [CommRing R] [NoZeroDivisors R] [DecidableEq G] {G' G'' : Type*}
  [Fintype G'] [DecidableEq G']

/-- Diagonal squares agree along the non-zero entries of an intertwining matrix. -/
theorem eq_of_intertwine {A : Matrix G G R} {A' : Matrix G' G' R} {F : Matrix G G' R}
    {u : G → R} {u' : G' → R} (hA : A * A = Matrix.diagonal u)
    (hA' : A' * A' = Matrix.diagonal u') (hF : A * F = F * A') {x : G} {y : G'}
    (h : F x y ≠ 0) : u x = u' y := by
  have key : Matrix.diagonal u * F = F * Matrix.diagonal u' := by
    rw [← hA, ← hA', Matrix.mul_assoc, hF, ← Matrix.mul_assoc, hF, Matrix.mul_assoc]
  have := congrFun₂ key x y
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm] at this
  exact mul_left_cancel₀ h this

/-- In characteristic two, where three matrices with diagonal squares are intertwined by a
trilinear array, the diagonal entries add along its non-zero entries. -/
theorem add_eq_of_intertwine [CharP R 2] [Fintype G''] [DecidableEq G''] {A : Matrix G G R}
    {B : Matrix G' G' R} {C : Matrix G'' G'' R} {F : Matrix (G × G') G'' R}
    {u : G → R} {u' : G' → R} {u'' : G'' → R} (hA : A * A = Matrix.diagonal u)
    (hB : B * B = Matrix.diagonal u') (hC : C * C = Matrix.diagonal u'')
    (hF : (A ⊗ₖ (1 : Matrix G' G' R) + (1 : Matrix G G R) ⊗ₖ B) * F = F * C)
    {x : G} {y : G'} {v : G''} (h : F (x, y) v ≠ 0) : u x + u' y = u'' v := by
  refine eq_of_intertwine (u := fun p : G × G' => u p.1 + u' p.2) ?_ hC hF h
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  simp only [Matrix.mul_one, Matrix.one_mul, hA, hB]
  have h2 : A ⊗ₖ B + A ⊗ₖ B = 0 := Matrix.ext fun i j => CharTwo.add_self_eq_zero _
  rw [add_assoc, ← add_assoc (A ⊗ₖ B), h2, zero_add, ← Matrix.diagonal_one, ← Matrix.diagonal_one,
    Matrix.diagonal_kronecker_diagonal, Matrix.diagonal_kronecker_diagonal, Matrix.diagonal_add]
  simp

end FloerAnalysis.Degeneration
