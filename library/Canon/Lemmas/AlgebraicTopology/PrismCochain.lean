/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.SingularCohomology
import Canon.Lemmas.AlgebraicTopology.PrismOperator
import Canon.Lemmas.SingularCohomology.Basic

/-!
# The prism operator on cochains

For a map `H : [0, 1] × X → Y` a cochain `φ` of `Y` of degree `n + 1` gives the cochain
`σ ↦ φ (P σ)` of `X` of degree `n`, `P` the prism operator of `H`.  When the two ends of `H` are
equal it commutes with the coboundary up to sign, so it acts on cohomology: this is the
integration over the circle of the classes pulled back along a family of loops.

* `AlgebraicTopology.prismCochain H n`: the map of cochains.
* `AlgebraicTopology.prismCochain_singularCoboundary`: the prism identity.
* `AlgebraicTopology.prismCohomology H h n`: the map of cohomology, for equal ends.
-/

open CategoryTheory Simplicial Opposite

universe u

noncomputable section

namespace AlgebraicTopology

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- The cochain `σ ↦ φ (P σ)` of `X` of a cochain `φ` of `Y`, `P` the prism operator of `H`. -/
def prismCochain (H : C(unitInterval × X, Y)) (n : ℕ) :
    singularCochain Y ℤ (n + 1) →ₗ[ℤ] singularCochain X ℤ n where
  toFun φ σ := ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • φ (prismSimplex H σ i)
  map_add' φ ψ := by
    funext σ
    simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
  map_smul' r φ := by
    funext σ
    simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _

/-- The value of `prismCochain` is the value of the cochain on the prism over the simplex. -/
theorem linearCombination_prismOperator (H : C(unitInterval × X, Y)) (n : ℕ)
    (φ : singularCochain Y ℤ (n + 1)) (c : singularChain X n) :
    Finsupp.linearCombination ℤ φ (prismOperator H n c) =
      Finsupp.linearCombination ℤ (prismCochain H n φ) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c c' hc hc' => simp only [map_add, hc, hc']
  | single σ a =>
    simp only [prismOperator_single, map_smul, map_sum, Finsupp.linearCombination_single, one_smul]
    rfl

/-- The value of a coboundary on a chain is the value of the cochain on the boundary. -/
theorem linearCombination_singularCoboundary (n : ℕ) (φ : singularCochain Y ℤ n)
    (c : singularChain Y (n + 1)) :
    Finsupp.linearCombination ℤ (singularCoboundary ℤ Y ℤ n φ) c =
      Finsupp.linearCombination ℤ φ (singularChainBoundary Y (n + 1) c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c c' hc hc' => simp only [map_add, hc, hc']
  | single σ a =>
    simp only [singularChainBoundary_single_succ, map_sum, map_smul,
      Finsupp.linearCombination_single, singularCoboundary, LinearMap.coe_mk, AddHom.coe_mk,
      Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _

variable {H : C(unitInterval × X, Y)}

/-- When the ends of `H` are equal, the prism cochain of a coboundary is minus the coboundary of
the prism cochain. -/
theorem prismCochain_singularCoboundary (hH : homotopySlice H 1 = homotopySlice H 0) (n : ℕ)
    (φ : singularCochain Y ℤ (n + 1)) :
    prismCochain H (n + 1) (singularCoboundary ℤ Y ℤ (n + 1) φ) =
      -singularCoboundary ℤ X ℤ n (prismCochain H n φ) := by
  funext σ
  have h₁ := linearCombination_prismOperator H (n + 1)
    (singularCoboundary ℤ Y ℤ (n + 1) φ) (Finsupp.single σ 1)
  rw [linearCombination_singularCoboundary, singularChainBoundary_prismOperator_succ, hH,
    sub_self, zero_sub, map_neg, linearCombination_prismOperator,
    ← linearCombination_singularCoboundary, Finsupp.linearCombination_single,
    Finsupp.linearCombination_single, one_smul, one_smul] at h₁
  exact h₁.symm

/-- When the ends of `H` are equal, the prism cochain of a coboundary of a function is zero. -/
theorem prismCochain_singularCoboundary_zero (hH : homotopySlice H 1 = homotopySlice H 0)
    (φ : singularCochain Y ℤ 0) : prismCochain H 0 (singularCoboundary ℤ Y ℤ 0 φ) = 0 := by
  funext σ
  have h₁ := linearCombination_prismOperator H 0
    (singularCoboundary ℤ Y ℤ 0 φ) (Finsupp.single σ 1)
  rw [linearCombination_singularCoboundary, singularChainBoundary_prismOperator_zero, hH,
    sub_self, map_zero, Finsupp.linearCombination_single, one_smul] at h₁
  exact h₁.symm

/-- When the ends of `H` are equal, the prism cochain of a cocycle is a cocycle. -/
theorem prismCochain_mem_singularCocycles (hH : homotopySlice H 1 = homotopySlice H 0) (n : ℕ)
    {φ : singularCochain Y ℤ (n + 1)} (hφ : φ ∈ singularCocyclesB ℤ Y ℤ (n + 1)) :
    prismCochain H n φ ∈ singularCocyclesB ℤ X ℤ n := by
  rw [mem_singularCocycles_iff] at hφ ⊢
  have h := prismCochain_singularCoboundary hH n φ
  rwa [hφ, map_zero, eq_comm, neg_eq_zero] at h

/-- The map of cohomology `H^(n+1)(Y; ℤ) → H^n(X; ℤ)` of a family of loops, given as a map
`[0, 1] × X → Y` with equal ends. -/
def prismCohomology (H : C(unitInterval × X, Y)) (hH : homotopySlice H 1 = homotopySlice H 0)
    (n : ℕ) : singularCohomologyB ℤ Y ℤ (n + 1) →ₗ[ℤ] singularCohomologyB ℤ X ℤ n :=
  Submodule.mapQ _ _
    ((prismCochain H n).restrict fun _ h => prismCochain_mem_singularCocycles hH n h) (by
      rintro ⟨φ, hφ⟩ hb
      simp only [Submodule.submoduleOf, Submodule.mem_comap, Submodule.subtype_apply,
        singularCoboundariesB, LinearMap.mem_range] at hb
      obtain ⟨ψ, rfl⟩ := hb
      simp only [Submodule.submoduleOf, Submodule.mem_comap, Submodule.subtype_apply,
        LinearMap.coe_restrict_apply]
      cases n with
      | zero =>
        rw [prismCochain_singularCoboundary_zero hH]
        exact Submodule.zero_mem _
      | succ m =>
        rw [prismCochain_singularCoboundary hH]
        exact Submodule.neg_mem _ ⟨_, rfl⟩)

/-- The class of the prism cochain. -/
theorem prismCohomology_mk (hH : homotopySlice H 1 = homotopySlice H 0) (n : ℕ)
    (φ : singularCocyclesB ℤ Y ℤ (n + 1)) :
    prismCohomology H hH n (Submodule.Quotient.mk φ) =
      Submodule.Quotient.mk ⟨prismCochain H n φ, prismCochain_mem_singularCocycles hH n φ.2⟩ :=
  rfl

/-- The map of cohomology of a family of loops is natural in the target: pulling back along
`f ∘ H` is pulling back along `f` first. -/
theorem prismCohomology_comp {Z : Type u} [TopologicalSpace Z] (f : C(Y, Z))
    (hH : homotopySlice H 1 = homotopySlice H 0)
    (hfH : homotopySlice (f.comp H) 1 = homotopySlice (f.comp H) 0) (n : ℕ)
    (a : singularCohomologyB ℤ Z ℤ (n + 1)) :
    prismCohomology (f.comp H) hfH n a =
      prismCohomology H hH n (singularCohomologyB.map ℤ ℤ (n + 1) f a) := by
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq a
  rfl

/-- The map of cohomology of a family of loops is natural in the parameters. -/
theorem map_prismCohomology {W : Type u} [TopologicalSpace W] (g : C(W, X))
    (hH : homotopySlice H 1 = homotopySlice H 0)
    (hg : homotopySlice (H.comp ((ContinuousMap.id unitInterval).prodMap g)) 1 =
      homotopySlice (H.comp ((ContinuousMap.id unitInterval).prodMap g)) 0) (n : ℕ)
    (a : singularCohomologyB ℤ Y ℤ (n + 1)) :
    singularCohomologyB.map ℤ ℤ n g (prismCohomology H hH n a) =
      prismCohomology (H.comp ((ContinuousMap.id unitInterval).prodMap g)) hg n a := by
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq a
  rfl

end AlgebraicTopology
