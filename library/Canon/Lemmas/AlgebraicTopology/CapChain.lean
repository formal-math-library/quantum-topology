/-
The cap product of an integral cochain with a singular chain.
-/
import Canon.Lemmas.AlgebraicTopology.CochainCup
import Canon.Lemmas.Bordism.Lagrangian

/-!
# The cap product of a cochain with a chain

For an integral singular `q`-cochain `α` and a singular `n`-chain `μ` of a space, the chain
`α ∩ μ` of degree `p` is the combination of the front `p`-faces of the simplices of `μ`, each
with the value of `α` on the back `q`-face as a coefficient.  It is the chain on which a
`p`-cochain `φ` takes the value of the cup product `φ ⌣ α` on `μ`; for `p = 1`, the cap product
of a cocycle with a cycle is a cycle, and the cap product of a coboundary with a cycle is a
boundary.

## Main definitions and results

* `AlgebraicTopology.capChain p q n α`: the cap product with `α`, from `n`-chains to `p`-chains.
* `AlgebraicTopology.linearCombination_capChain`: the value of a cochain on `α ∩ μ`.
* `AlgebraicTopology.singularChainBoundary_capChain_one`: for `p = 1` the cap product of a
  cocycle with a cycle is a cycle.
* `AlgebraicTopology.singularChainBoundary_capChain_two`: the cap product `δm ∩ μ` of a
  coboundary with a cycle is the boundary of `m ∩ μ`.
-/

open CategoryTheory Simplicial Opposite

universe u v

namespace AlgebraicTopology

variable {X : Type u} [TopologicalSpace X]

/-- The **cap product** of the integral `q`-cochain `α` with singular `n`-chains, a chain of
degree `p`: a simplex `s` goes to its front `p`-face, with the value of `α` on the back `q`-face
of `s` as a coefficient.  The degrees are related by `n = p + q`; the definition makes sense for
all `n`. -/
noncomputable def capChain (p q n : ℕ) (α : singularCochain X ℤ q) :
    singularChain X n →ₗ[ℤ] singularChain X p :=
  Finsupp.linearCombination ℤ fun s =>
    Finsupp.single ((TopCat.toSSet.obj (TopCat.of X)).map (frontFace p n).op s)
      (α ((TopCat.toSSet.obj (TopCat.of X)).map (backFace q n).op s))

/-- The value of a cochain on a cap product `α ∩ μ`: each simplex `s` of `μ` contributes the
value of the cochain on the front face of `s`, multiplied by the value of `α` on the back
face. -/
theorem linearCombination_capChain {A : Type v} [AddCommGroup A] (p q n : ℕ)
    (α : singularCochain X ℤ q) (φ : singularCochain X A p) (μ : singularChain X n) :
    Finsupp.linearCombination ℤ φ (capChain p q n α μ) =
      Finsupp.linearCombination ℤ (fun s =>
        α ((TopCat.toSSet.obj (TopCat.of X)).map (backFace q n).op s) •
          φ ((TopCat.toSSet.obj (TopCat.of X)).map (frontFace p n).op s)) μ := by
  induction μ using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
  | single s k =>
    simp only [capChain, Finsupp.linearCombination_single, map_zsmul]

/-- The value of an integral cochain `φ` on a cap product `α ∩ μ` is the value of the cup
product `φ ⌣ α` on `μ`. -/
theorem linearCombination_capChain_eq_cochainCupAux (p q n : ℕ) (α : singularCochain X ℤ q)
    (φ : singularCochain X ℤ p) (μ : singularChain X n) :
    Finsupp.linearCombination ℤ φ (capChain p q n α μ) =
      Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℤ ℤ) p q n φ α) μ := by
  rw [linearCombination_capChain]
  congr 2
  funext s
  rw [cochainCupAux_apply, LinearMap.mul_apply', smul_eq_mul, mul_comm]

/-- A singular chain on which every integral cochain vanishes is zero. -/
theorem eq_zero_of_forall_linearCombination_eq_zero {n : ℕ} (c : singularChain X n)
    (h : ∀ ψ : singularCochain X ℤ n, Finsupp.linearCombination ℤ ψ c = 0) : c = 0 := by
  classical
  refine Finsupp.ext fun a => ?_
  have h1 := h (fun b => if b = a then 1 else 0)
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at h1
  simp only [smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finsupp.mem_support_iff, ne_eq, ite_not] at h1
  by_cases ha : c a = 0
  · simpa using ha
  · rw [if_neg ha] at h1
    exact absurd h1 ha

/-- **The cap product of a cocycle with a cycle is a cycle**, in degree one: for an integral
`q`-cocycle `α` and a singular `(q + 1)`-cycle `μ`, the `1`-chain `α ∩ μ` is a cycle. -/
theorem singularChainBoundary_capChain_one (q : ℕ) (α : singularCochain X ℤ q)
    (hα : singularCoboundary ℤ X ℤ q α = 0) (μ : singularChain X (0 + q + 1))
    (hμ : singularChainBoundary X (0 + q + 1) μ = 0) :
    singularChainBoundary X (0 + 1) (capChain (0 + 1) q (0 + q + 1) α μ) = 0 := by
  refine eq_zero_of_forall_linearCombination_eq_zero _ fun ψ => ?_
  rw [← linearCombination_singularCoboundary_eq (R := ℤ),
    linearCombination_capChain_eq_cochainCupAux]
  have h1 := singularCoboundary_cochainCupAux (R := ℤ) (LinearMap.mul ℤ ℤ) 0 q ψ α
  rw [hα, map_zero, smul_zero, add_zero] at h1
  rw [← h1, linearCombination_singularCoboundary_eq, hμ, map_zero]

/-- The value of a difference of cochains on a chain. -/
theorem linearCombination_sub_fun {A : Type v} [AddCommGroup A] {n : ℕ}
    (φ ψ : singularCochain X A n) (c : singularChain X n) :
    Finsupp.linearCombination ℤ (φ - ψ) c =
      Finsupp.linearCombination ℤ φ c - Finsupp.linearCombination ℤ ψ c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]; abel
  | single s k => simp [smul_sub]

/-- The value of a sum of cochains on a chain. -/
theorem linearCombination_add_fun {A : Type v} [AddCommGroup A] {n : ℕ}
    (φ ψ : singularCochain X A n) (c : singularChain X n) :
    Finsupp.linearCombination ℤ (φ + ψ) c =
      Finsupp.linearCombination ℤ φ c + Finsupp.linearCombination ℤ ψ c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]; abel
  | single s k => simp [smul_add]

/-- The value of an integer multiple of a cochain on a chain. -/
theorem linearCombination_zsmul_fun {A : Type v} [AddCommGroup A] {n : ℕ} (r : ℤ)
    (φ : singularCochain X A n) (c : singularChain X n) :
    Finsupp.linearCombination ℤ (r • φ) c = r • Finsupp.linearCombination ℤ φ c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg, smul_add]
  | single s k => simp [smul_comm r k]

/-- **The cap product of a coboundary with a cycle is a boundary**, in degree one: for an
integral `q`-cochain `m` and a singular `(q + 2)`-cycle `μ`, the `1`-chain `δm ∩ μ` is the
boundary of the `2`-chain `m ∩ μ`. -/
theorem singularChainBoundary_capChain_two (q : ℕ) (m : singularCochain X ℤ q)
    (μ : singularChain X (1 + q + 1)) (hμ : singularChainBoundary X (1 + q + 1) μ = 0) :
    singularChainBoundary X (1 + 1) (capChain (1 + 1) q (1 + q + 1) m μ) =
      capChain 1 (q + 1) (1 + q + 1) (singularCoboundary ℤ X ℤ q m) μ := by
  rw [← sub_eq_zero]
  refine eq_zero_of_forall_linearCombination_eq_zero _ fun φ => ?_
  rw [map_sub, ← linearCombination_singularCoboundary_eq (R := ℤ),
    linearCombination_capChain_eq_cochainCupAux, linearCombination_capChain_eq_cochainCupAux]
  have h1 := singularCoboundary_cochainCupAux (R := ℤ) (LinearMap.mul ℤ ℤ) 1 q φ m
  have h2 : cochainCupAux (LinearMap.mul ℤ ℤ) 1 (q + 1) (1 + q + 1) φ
        (singularCoboundary ℤ X ℤ q m) =
      cochainCupAux (LinearMap.mul ℤ ℤ) (1 + 1) q (1 + q + 1) (singularCoboundary ℤ X ℤ 1 φ) m -
        singularCoboundary ℤ X ℤ (1 + q) (cochainCupAux (LinearMap.mul ℤ ℤ) 1 q (1 + q) φ m) := by
    rw [h1]
    simp
  rw [h2, linearCombination_sub_fun, linearCombination_singularCoboundary_eq, hμ, map_zero,
    sub_zero, sub_self]

end AlgebraicTopology
