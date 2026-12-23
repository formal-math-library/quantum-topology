/-
The parts of the lattice `L(λ) ⊗ L(μ)` cut out by sets of weights.
-/
import Canon.Lemmas.Crystal.Loop.TensorLattice
import Mathlib.Data.Finsupp.Weight

/-!
# Weights in the lattice of a tensor product

Vocabulary for the step of the grand loop.

* `totalWeights ξ`, `innerWeights ξ`: the pairs of weights (of nonzero weights) with sum `ξ`.
* `tensorLatticeOn C n m S`: the `A₀`-span of the `x ⊗ y` with `x ∈ L(λ)` of weight `λ - ξ'`,
  `y ∈ L(μ)` of weight `μ - ξ''` and `(ξ', ξ'') ∈ S`.
* `tensorProjRight C n m`: the map `S' : V(λ) ⊗ V(μ) → V(μ)`, `x ⊗ y ↦ c (x) y`.
-/

namespace QuantumGroup

namespace IntegrableModule.RootForm

open scoped Pointwise TensorProduct

variable {I : Type*} (C : CartanDatum I)

/-- The pairs of weights with sum `ξ`. -/
def totalWeights (ξ : I →₀ ℕ) : Set ((I →₀ ℕ) × (I →₀ ℕ)) := {p | p.1 + p.2 = ξ}

/-- The pairs of nonzero weights with sum `ξ`. -/
def innerWeights (ξ : I →₀ ℕ) : Set ((I →₀ ℕ) × (I →₀ ℕ)) :=
  {p | p.1 + p.2 = ξ ∧ p.1 ≠ 0 ∧ p.2 ≠ 0}

/-- The height of `η + α_i` is the height of `η` plus one. -/
theorem degree_add_single (η : I →₀ ℕ) (i : I) :
    (η + Finsupp.single i 1).degree = η.degree + 1 := by
  rw [map_add, Finsupp.degree_single]

/-- `η + α_i` is not zero. -/
theorem add_single_ne_zero (η : I →₀ ℕ) (i : I) : η + Finsupp.single i 1 ≠ 0 := by
  intro h0
  have := congrArg Finsupp.degree h0
  rw [degree_add_single, map_zero] at this
  omega

/-- Two weights with sum `ξ` have height at most that of `ξ`. -/
theorem degree_le_of_mem_totalWeights {ξ : I →₀ ℕ} {p : (I →₀ ℕ) × (I →₀ ℕ)}
    (hp : p ∈ totalWeights ξ) : p.1.degree ≤ ξ.degree ∧ p.2.degree ≤ ξ.degree := by
  have h : p.1 + p.2 = ξ := hp
  have := congrArg Finsupp.degree h
  rw [map_add] at this
  omega

/-- Two nonzero weights with sum `ξ` have height less than that of `ξ`. -/
theorem degree_lt_of_mem_innerWeights {ξ : I →₀ ℕ} {p : (I →₀ ℕ) × (I →₀ ℕ)}
    (hp : p ∈ innerWeights ξ) : p.1.degree < ξ.degree ∧ p.2.degree < ξ.degree := by
  obtain ⟨h, h1, h2⟩ := hp
  have := congrArg Finsupp.degree h
  rw [map_add] at this
  have d1 : p.1.degree ≠ 0 := fun h0 => h1 ((Finsupp.degree_eq_zero_iff _).mp h0)
  have d2 : p.2.degree ≠ 0 := fun h0 => h2 ((Finsupp.degree_eq_zero_iff _).mp h0)
  omega

/-- The part of `L(λ) ⊗ L(μ)` with weights in a set `S` of pairs: the `A₀`-span of the `x ⊗ y`
with `x ∈ L(λ)` of weight `λ - ξ'`, `y ∈ L(μ)` of weight `μ - ξ''` and `(ξ', ξ'') ∈ S`. -/
noncomputable def tensorLatticeOn (n m : I → ℕ) (S : Set ((I →₀ ℕ) × (I →₀ ℕ))) :
    Submodule Crystal.regularAtZero (IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m) :=
  Submodule.span Crystal.regularAtZero {z | ∃ p ∈ S, ∃ x ∈ crystalLattice C n,
    ∃ y ∈ crystalLattice C m, x ∈ weightSpace C n p.1 ∧ y ∈ weightSpace C m p.2 ∧
      z = x ⊗ₜ[RatFunc ℚ] y}

/-- The map `S' : V(λ) ⊗ V(μ) → V(μ)`, `x ⊗ y ↦ c (x) y`, with `c (x)` the coefficient of `v_λ`
in `x`. -/
noncomputable def tensorProjRight (n m : I → ℕ) :
    IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m →ₗ[RatFunc ℚ] IntegrableModule.RootForm C m :=
  (TensorProduct.lid (RatFunc ℚ) (IntegrableModule.RootForm C m)).toLinearMap ∘ₗ
    TensorProduct.map (counit C n) LinearMap.id

variable {C} {n m : I → ℕ}

/-- `S' (x ⊗ y) = c (x) • y`. -/
theorem tensorProjRight_tmul (x : IntegrableModule.RootForm C n) (y : IntegrableModule.RootForm C m) :
    tensorProjRight C n m (x ⊗ₜ[RatFunc ℚ] y) = counit C n x • y := by
  simp [tensorProjRight]

/-- `x ⊗ y` lies in the part of `L(λ) ⊗ L(μ)` with weights in `S` when `x ∈ L(λ)`, `y ∈ L(μ)`
are weight vectors with weights in `S`. -/
theorem tmul_mem_tensorLatticeOn {S : Set ((I →₀ ℕ) × (I →₀ ℕ))} {ξ' ξ'' : I →₀ ℕ}
    (hS : (ξ', ξ'') ∈ S) {x : IntegrableModule.RootForm C n} {y : IntegrableModule.RootForm C m}
    (hx : x ∈ crystalLattice C n) (hxξ : x ∈ weightSpace C n ξ')
    (hy : y ∈ crystalLattice C m) (hyξ : y ∈ weightSpace C m ξ'') :
    x ⊗ₜ[RatFunc ℚ] y ∈ tensorLatticeOn C n m S :=
  Submodule.subset_span ⟨(ξ', ξ''), hS, x, hx, y, hy, hxξ, hyξ, rfl⟩

/-- The part of `L(λ) ⊗ L(μ)` with weights in `S` lies in `L(λ) ⊗ L(μ)`. -/
theorem tensorLatticeOn_le (S : Set ((I →₀ ℕ) × (I →₀ ℕ))) :
    tensorLatticeOn C n m S ≤ tensorLattice C n m := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨p, -, x, hx, y, hy, -, -, rfl⟩
  exact tmul_mem_tensorLattice hx hy

end IntegrableModule.RootForm

end QuantumGroup
