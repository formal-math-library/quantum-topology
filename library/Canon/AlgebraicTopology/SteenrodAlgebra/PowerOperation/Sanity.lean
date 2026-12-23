import Canon.AlgebraicTopology.SteenrodAlgebra.PowerOperation

open CategoryTheory Opposite PointedSSet

namespace PowerOperationSanity

/-- Agreement with `Nat.choose`: `binom(5, 2) = 10`.
Catalogue: ht-not-generalized-binomial-coefficient. -/
theorem chooseInt_five_two : Ring.chooseInt (5 : ℤ) 2 = 10 := by decide

/-- Negative upper index: `binom(-1, 3) = (-1)(-2)(-3)/3! = -1`.
Catalogue: ht-not-generalized-binomial-coefficient. -/
theorem chooseInt_neg_one_three : Ring.chooseInt (-1 : ℤ) 3 = -1 := by decide

/-- Negative upper index: `binom(-2, 2) = (-2)(-3)/2! = 3`.
Catalogue: ht-not-generalized-binomial-coefficient. -/
theorem chooseInt_neg_two_two : Ring.chooseInt (-2 : ℤ) 2 = 3 := by decide

/-- Negative lower index: `binom(r, -1) = 0` for every `r` in every binomial ring.
Catalogue: ht-not-generalized-binomial-coefficient. -/
theorem chooseInt_neg_lower {R : Type*} [AddCommGroupWithOne R] [Pow R ℕ] [BinomialRing R]
    (r : R) : Ring.chooseInt r (-1) = 0 := rfl

/-- Transport `H̃ᵃ(X; A) → H̃ᵇ(X; A)` along `a = b`. -/
noncomputable def castRC {A : Type} [AddCommGroup A] {a b : ℕ} (h : a = b) (X : PointedSSet.{0}) :
    (reducedCohomology A a).obj (op X) → (reducedCohomology A b).obj (op X) :=
  (eqToHom (congrArg (reducedCohomology A) h)).app (op X)

/-- Stable operations with the same components are equal. -/
theorem stOp_ext {A B : Type} [AddCommGroup A] [AddCommGroup B] {i : ℕ}
    {s t : StableCohomologyOperation A B i} (h : ∀ n, s.τ n = t.τ n) : s = t := by
  cases s; cases t; congr 1; funext n; exact h n

/-- The unit `1 ∈ (A_p)₀` (`P⁰`, `Sq⁰` at `p = 2`) is the identity operation.
Catalogue: ht-def-steenrod-algebra. -/
theorem one_apply (p : ℕ) [Fact p.Prime] (n : ℕ) (X : PointedSSet.{0})
    (x : (reducedCohomology (ZMod p) n).obj (op X)) :
    ((GradedMonoid.GOne.one : StableSteenrodAlgebra p 0).τ n).app (op X) x =
      castRC (Nat.zero_add n).symm X x :=
  rfl

/-- The unit is a right unit for the product: `θ · 1 = θ` in `(A_p)_i`.
Catalogue: ht-def-steenrod-algebra. -/
theorem mul_one' (p : ℕ) [Fact p.Prime] {i : ℕ} (θ : StableSteenrodAlgebra p i) :
    GradedMonoid.GMul.mul θ (GradedMonoid.GOne.one : StableSteenrodAlgebra p 0) = θ := by
  refine stOp_ext fun n => ?_
  have key : ∀ k (h : n = k), eqToHom (congrArg (reducedCohomology (ZMod p)) h) ≫ θ.τ k ≫
      eqToHom (congrArg (reducedCohomology (ZMod p)) (congrArg (i + ·) h).symm) = θ.τ n := by
    rintro k rfl
    simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
  exact key (0 + n) (Nat.zero_add n).symm

/-- The product is composition with the right factor applied first:
`(θ · φ)(x) = θ(φ(x))`.
Catalogue: ht-def-steenrod-algebra. -/
theorem mul_apply (p : ℕ) [Fact p.Prime] {i j : ℕ} (θ : StableSteenrodAlgebra p i)
    (φ : StableSteenrodAlgebra p j) (n : ℕ) (X : PointedSSet.{0})
    (x : (reducedCohomology (ZMod p) n).obj (op X)) :
    ((GradedMonoid.GMul.mul θ φ).τ n).app (op X) x =
      castRC (Nat.add_assoc i j n).symm X ((θ.τ (j + n)).app (op X) ((φ.τ n).app (op X) x)) :=
  rfl

end PowerOperationSanity
