import Canon.AlgebraicTopology.Bordism.Unoriented

universe u

open CategoryTheory Opposite TopPair

namespace MultiplicativeCohomologyTheory

/-- The cup power `vⁱ ∈ A^{n·i}(X)` of a class `v ∈ Aⁿ(X)` of any degree `n`: `v⁰ = 1 ∈ A⁰(X)`,
carried to the equal degree `n · 0`, and `vⁱ⁺¹ = v · vⁱ`. For `n = 2` and `A = H^*(−; ℤ)` it
agrees with the standing `Bundle.evenCupPow`; for `n = 1` it agrees with `cupPow`.
No printed source.
Catalogue: ht-con-divided-polynomial-homology-generators-i-of-h-bu-1-and-h-bo. -/
noncomputable def gradedCupPow (T : MultiplicativeCohomologyTheory.{u}) (X : TopCat.{u}) {n : ℤ}
    (v : (incl.op ⋙ T.A n).obj (op X)) : (i : ℕ) → (incl.op ⋙ T.A (n * i)).obj (op X)
  | 0 => (eqToHom (congrArg (fun k : ℤ => (incl.op ⋙ T.A k).obj (op X))
      (by rw [Nat.cast_zero, mul_zero]))).hom (T.one X)
  | i + 1 => T.mul X (by push_cast; ring) v (gradedCupPow T X v i)

end MultiplicativeCohomologyTheory
