/-
The invariant of the induction on the height that constructs the global bases.
-/
import Canon.Crystal.GlobalBasis
import Canon.Lemmas.Crystal.RootFormGlobal
import Canon.Lemmas.Crystal.Loop.Infinity

/-!
# The invariant for the global bases

Kashiwara's global bases of the negative part `f` and of the modules `V(λ)` are constructed by
induction on the height of the weight.  This file states what is carried along.

Write `A = ℚ[q, q⁻¹]`, `f_A` for the rational form of `f`, `L` for the crystal lattice.

## Main definitions

* `QuantumGroup.LusztigAlgebraB.lowerForm C i c`: the `A`-span of the products `θ_i^(s) y` with
  `s ≥ c` and `y` in `f_A`.
* `QuantumGroup.LusztigAlgebraB.GlobalInv C r`: the invariant for `f` up to height `r`.
* `QuantumGroup.IntegrableModule.RootForm.lowerForm C n i c`: the `A`-span of the vectors `F_i^(s) y`
  with `s ≥ c` and `y` in the rational form of `V(λ)`.
* `QuantumGroup.IntegrableModule.RootForm.GlobalInv C n r`: the invariant for `V(λ)` up to height `r`.
-/

namespace QuantumGroup

open scoped Pointwise

namespace LusztigAlgebraB

variable {I : Type*} (C : CartanDatum I)

/-- The `ℚ[q, q⁻¹]`-span of the products `θ_i^(s) y` with `s ≥ c` and `y` in the rational form
of `f`. -/
noncomputable def lowerForm (i : I) (c : ℕ) :
    Submodule (laurentSubalgebra ℚ ℚ) (LusztigAlgebraB C) :=
  Submodule.span (laurentSubalgebra ℚ ℚ)
    {x | ∃ s : ℕ, c ≤ s ∧ ∃ y ∈ rationalForm C, x =
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i) s *
        y}

/-- The invariant of the construction of the global basis of `f`, up to height `r`.

* In the rational form, an element of weight of height at most `r` that lies in `q L` and
  whose bar image lies in `L` is zero.
* The part of the rational form of such a weight is spanned over `ℚ[q, q⁻¹]` by the members
  of the global basis of that weight.
* Every monomial of length at most `r` outside `q L` is congruent modulo `q L` to a member of
  the global basis of the same weight.
* Every member `G` of the global basis of such a weight, and every `i`: either `ẽ_i G` lies in
  `q L`, or `G` is a combination of products `θ_i^(s) y` with `s ≥ 1`. -/
structure GlobalInv (r : ℕ) : Prop where
  /-- No nonzero element of the rational form lies in `q L` with bar image in `L`. -/
  inj : ∀ ξ : I →₀ ℕ, ξ.degree ≤ r → ∀ x ∈ rationalForm C, x ∈ weightSpace C ξ →
    x ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C → bar C x ∈ crystalLattice C → x = 0
  /-- The global basis spans the rational form. -/
  span : ∀ ξ : I →₀ ℕ, ξ.degree ≤ r → ∀ x ∈ rationalForm C, x ∈ weightSpace C ξ →
    x ∈ Submodule.span (laurentSubalgebra ℚ ℚ)
      (globalBasis C ∩ (weightSpace C ξ : Set (LusztigAlgebraB C)))
  /-- Every monomial outside `q L` has a member of the global basis in its class. -/
  exists_mk : ∀ w : List I, w.length ≤ r →
    mono C w ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C →
    ∃ G ∈ globalBasis C, G ∈ weightSpace C (LusztigFree.weight w) ∧
      G - mono C w ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C
  /-- A member of the global basis not killed by `ẽ_i` modulo `q` is divisible by `θ_i`. -/
  lower : ∀ ξ : I →₀ ℕ, ξ.degree ≤ r → ∀ G ∈ globalBasis C, G ∈ weightSpace C ξ → ∀ i : I,
    kashiwaraE C i G ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C ∨ G ∈ lowerForm C i 1

end LusztigAlgebraB

namespace IntegrableModule.RootForm

variable {I : Type*} (C : CartanDatum I) (n : I → ℕ)

/-- The `ℚ[q, q⁻¹]`-span of the vectors `θ_i^(s) • y` with `s ≥ c` and `y` in the rational
form of `V(λ)`. -/
noncomputable def lowerForm (i : I) (c : ℕ) :
    Submodule (laurentSubalgebra ℚ ℚ) (IntegrableModule.RootForm C n) :=
  Submodule.span (laurentSubalgebra ℚ ℚ)
    {x | ∃ s : ℕ, c ≤ s ∧ ∃ y ∈ rationalForm C n, x =
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (LusztigAlgebraB.theta C i) s • y}

/-- The invariant of the construction of the global basis of `V(λ)`, up to height `r`: the
four clauses of `QuantumGroup.LusztigAlgebraB.GlobalInv`, for the weights `λ - ξ` with `ξ` of
height at most `r`. -/
structure GlobalInv (r : ℕ) : Prop where
  /-- No nonzero vector of the rational form lies in `q L` with bar image in `L`. -/
  inj : ∀ ξ : I →₀ ℕ, ξ.degree ≤ r → ∀ x ∈ rationalForm C n, x ∈ weightSpace C n ξ →
    x ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n → bar C n x ∈ crystalLattice C n → x = 0
  /-- The global basis spans the rational form. -/
  span : ∀ ξ : I →₀ ℕ, ξ.degree ≤ r → ∀ x ∈ rationalForm C n, x ∈ weightSpace C n ξ →
    x ∈ Submodule.span (laurentSubalgebra ℚ ℚ)
      (globalBasis C n ∩ (weightSpace C n ξ : Set (IntegrableModule.RootForm C n)))
  /-- Every monomial outside `q L` has a member of the global basis in its class. -/
  exists_mk : ∀ w : List I, w.length ≤ r →
    mono C n w ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C n →
    ∃ G ∈ globalBasis C n, G ∈ weightSpace C n (LusztigFree.weight w) ∧
      G - mono C n w ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n
  /-- A member of the global basis not killed by `ẽ_i` modulo `q` is divisible by `F_i`. -/
  lower : ∀ ξ : I →₀ ℕ, ξ.degree ≤ r → ∀ G ∈ globalBasis C n, G ∈ weightSpace C n ξ → ∀ i : I,
    kashiwaraE C n i G ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n ∨ G ∈ lowerForm C n i 1

end IntegrableModule.RootForm

end QuantumGroup
