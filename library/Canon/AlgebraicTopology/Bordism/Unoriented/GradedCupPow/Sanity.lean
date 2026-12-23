import Canon.AlgebraicTopology.Bordism.Unoriented.GradedCupPow
import Canon.AlgebraicTopology.CharacteristicClass.SplittingPrinciple

universe u

open CategoryTheory Opposite TopPair

namespace MultiplicativeCohomologyTheory

/-- Carrying `x ∈ Aᵃ(X)` to the equal degree `b` and multiplying by `v` on the left is the product
`v · x` carried to the equal degree.

Catalogue: ht-con-divided-polynomial-homology-generators-i-of-h-bu-1-and-h-bo. -/
theorem mul_eqToHom_hom (T : MultiplicativeCohomologyTheory.{u}) (X : TopCat.{u})
    {n a b c d : ℤ} (hab : a = b) (hcd : c = d) (h₁ : n + a = c) (h₂ : n + b = d)
    (v : (incl.op ⋙ T.A n).obj (op X)) (x : (incl.op ⋙ T.A a).obj (op X)) :
    T.mul X h₂ v ((eqToHom (congrArg (fun k : ℤ => (incl.op ⋙ T.A k).obj (op X)) hab)).hom x) =
      (eqToHom (congrArg (fun k : ℤ => (incl.op ⋙ T.A k).obj (op X)) hcd)).hom
        (T.mul X h₁ v x) := by
  subst hab hcd
  rfl

/-- Carrying a class along `a = b` and then along `b = c` is carrying it along `a = c`.

Catalogue: ht-con-divided-polynomial-homology-generators-i-of-h-bu-1-and-h-bo. -/
theorem eqToHom_hom_eqToHom_hom (T : MultiplicativeCohomologyTheory.{u}) (X : TopCat.{u})
    {a b c : ℤ} (hab : a = b) (hbc : b = c) (x : (incl.op ⋙ T.A a).obj (op X)) :
    (eqToHom (congrArg (fun k : ℤ => (incl.op ⋙ T.A k).obj (op X)) hbc)).hom
        ((eqToHom (congrArg (fun k : ℤ => (incl.op ⋙ T.A k).obj (op X)) hab)).hom x) =
      (eqToHom (congrArg (fun k : ℤ => (incl.op ⋙ T.A k).obj (op X)) (hab.trans hbc))).hom x := by
  subst hab hbc
  rfl

/-- The tie at degree one: for `v ∈ A¹(X)`, the power `vⁱ ∈ A^{1·i}(X)` of `gradedCupPow`, carried
to degree `i`, is the standing `cupPow`, for every `i`.
No printed source.
Catalogue: ht-con-divided-polynomial-homology-generators-i-of-h-bu-1-and-h-bo. -/
theorem eqToHom_gradedCupPow_eq_cupPow (T : MultiplicativeCohomologyTheory.{u})
    (X : TopCat.{u}) (v : (incl.op ⋙ T.A 1).obj (op X)) (i : ℕ) :
    (eqToHom (congrArg (fun k : ℤ => (incl.op ⋙ T.A k).obj (op X))
      (_root_.one_mul (i : ℤ)))).hom (T.gradedCupPow X v i) = T.cupPow X v i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [MultiplicativeCohomologyTheory.cupPow, ← ih]
    exact (T.mul_eqToHom_hom X (_root_.one_mul (i : ℤ)) (_root_.one_mul ((i + 1 : ℕ) : ℤ))
      (by push_cast; ring) (by push_cast; ring) v _).symm

/-- The square: `v²`, carried to degree `n + n`, is `v · v`.
No printed source.
Catalogue: ht-con-divided-polynomial-homology-generators-i-of-h-bu-1-and-h-bo. -/
theorem eqToHom_gradedCupPow_two (T : MultiplicativeCohomologyTheory.{u}) (X : TopCat.{u})
    {n : ℤ} (v : (incl.op ⋙ T.A n).obj (op X)) :
    (eqToHom (congrArg (fun k : ℤ => (incl.op ⋙ T.A k).obj (op X))
      (by push_cast; ring : n * ((2 : ℕ) : ℤ) = n + n))).hom (T.gradedCupPow X v 2) =
      T.mul X rfl v v := by
  have h1 : T.gradedCupPow X v 1 =
      (eqToHom (congrArg (fun k : ℤ => (incl.op ⋙ T.A k).obj (op X))
        (by push_cast; ring : n = n * ((1 : ℕ) : ℤ)))).hom v := by
    have e := T.mul_eqToHom_hom X (by push_cast; ring : (0 : ℤ) = n * ((0 : ℕ) : ℤ))
      (by push_cast; ring : n = n * ((1 : ℕ) : ℤ)) (add_zero n) (by push_cast; ring) v (T.one X)
    rw [T.mul_one] at e
    exact e
  have h2 : T.gradedCupPow X v 2 = T.mul X (by push_cast; ring) v (T.gradedCupPow X v 1) := rfl
  rw [h2, h1, T.mul_eqToHom_hom X (by push_cast; ring : n = n * ((1 : ℕ) : ℤ))
    (by push_cast; ring : n + n = n * ((2 : ℕ) : ℤ)) rfl,
    T.eqToHom_hom_eqToHom_hom X (by push_cast; ring : n + n = n * ((2 : ℕ) : ℤ))
      (by push_cast; ring : n * ((2 : ℕ) : ℤ) = n + n)]
  rfl

/-- The powers of the zero class vanish at positive exponents: `0ⁱ⁺¹ = 0`, whatever the degree.
No printed source.
Catalogue: ht-con-divided-polynomial-homology-generators-i-of-h-bu-1-and-h-bo. -/
theorem gradedCupPow_zero_succ (T : MultiplicativeCohomologyTheory.{u}) (X : TopCat.{u})
    (n : ℤ) (i : ℕ) : T.gradedCupPow X (0 : (incl.op ⋙ T.A n).obj (op X)) (i + 1) = 0 := by
  rw [MultiplicativeCohomologyTheory.gradedCupPow, map_zero, AddMonoidHom.zero_apply]

/-- The tie at degree two: in an ordinary integral theory, for `x ∈ H²(X; ℤ)` (as `c₁`), the power
`xⁱ ∈ H^{2·i}(X; ℤ)` of `gradedCupPow`, carried to degree `2i`, is the library's
`Bundle.evenCupPow`, which multiplies on the other side; the two agree since the degree is even.
So the powers `c₁ⁱ`, outside the domain of `cupPow`, are rendered.
No printed source.
Catalogue: ht-con-divided-polynomial-homology-generators-i-of-h-bu-1-and-h-bo. -/
theorem eqToHom_gradedCupPow_eq_evenCupPow (T : OrdinaryCohomologyWithCup.{0} ℤ)
    (X : TopCat.{0}) (x : (incl.op ⋙ T.A 2).obj (op X)) (i : ℕ) :
    (eqToHom (congrArg (fun k : ℤ => (incl.op ⋙ T.A k).obj (op X))
      (by push_cast; ring : (2 : ℤ) * i = ((2 * i : ℕ) : ℤ)))).hom
      (T.toMultiplicativeCohomologyTheory.gradedCupPow X x i) = Bundle.evenCupPow T x i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Bundle.evenCupPow, ← ih, T.mul_comm X _
        (by push_cast; ring : (2 : ℤ) + ((2 * i : ℕ) : ℤ) = ((2 * (i + 1) : ℕ) : ℤ)),
      Int.negOnePow_even _ (even_two.mul_left _), Units.val_one, one_smul]
    exact (T.toMultiplicativeCohomologyTheory.mul_eqToHom_hom X
      (by push_cast; ring : (2 : ℤ) * i = ((2 * i : ℕ) : ℤ))
      (by push_cast; ring : (2 : ℤ) * ((i + 1 : ℕ) : ℤ) = ((2 * (i + 1) : ℕ) : ℤ))
      (by push_cast; ring) _ x _).symm

end MultiplicativeCohomologyTheory
