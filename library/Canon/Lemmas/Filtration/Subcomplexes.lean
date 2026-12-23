/-
The total differential of a family of modules, and the submodules of the direct sum that are
given componentwise.
-/
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Componentwise submodules of a direct sum with a differential

For a family of modules `X i` with linear maps `δ i : X i → X (nxt i)`, the direct sum
`⨁ i, X i` carries the endomorphism `FilteredComplex.totalDiff nxt δ` that is `δ i` on the summand
`X i`.  A family of submodules `S i ≤ X i` gives the submodule `FilteredComplex.componentwise S`
of the direct sum, formed by the elements all of whose components lie in `S`.

* `totalDiff_comp_self`: the total differential squares to zero when `δ (nxt i) ∘ δ i = 0`.
* `map_totalDiff_componentwise_le`: if `δ` carries `S i` into `S (nxt i)`, the total differential
  carries `componentwise S` into itself.
* `eq_componentwise_of_graded`: a submodule of the direct sum that contains the components of its
  elements is given componentwise by its traces on the summands.
-/

namespace FilteredComplex

open DirectSum

variable {R : Type*} [Ring R] {ι : Type*} {X : ι → Type*}
  [∀ i, AddCommGroup (X i)] [∀ i, Module R (X i)]

/-- The submodule of the direct sum formed by the elements all of whose components lie in the
submodules `S i`. -/
def componentwise (S : ∀ i, Submodule R (X i)) : Submodule R (⨁ i, X i) :=
  ⨅ i, (S i).comap (DirectSum.component R ι X i)

/-- An element of the direct sum lies in the submodule exactly when each of its components lies in
the submodule `S i`. -/
theorem mem_componentwise {S : ∀ i, Submodule R (X i)} {x : ⨁ i, X i} :
    x ∈ componentwise S ↔ ∀ i, x i ∈ S i := by
  simp only [componentwise, Submodule.mem_iInf, Submodule.mem_comap]
  rfl

/-- Larger submodules of the summands give a larger submodule of the direct sum. -/
theorem componentwise_mono {S S' : ∀ i, Submodule R (X i)} (h : S ≤ S') :
    componentwise S ≤ componentwise S' := fun _ hx =>
  mem_componentwise.mpr fun i => h i (mem_componentwise.mp hx i)

/-- The submodule of the whole summands is the whole direct sum. -/
theorem componentwise_top : componentwise (⊤ : ∀ i, Submodule R (X i)) = ⊤ :=
  eq_top_iff.mpr fun _ _ => mem_componentwise.mpr fun _ => Submodule.mem_top

/-- The submodule of the zero submodules of the summands is zero. -/
theorem componentwise_bot : componentwise (⊥ : ∀ i, Submodule R (X i)) = ⊥ := by
  refine eq_bot_iff.mpr fun x hx => ?_
  rw [Submodule.mem_bot]
  refine DirectSum.ext fun i => ?_
  have := mem_componentwise.mp hx i
  rwa [Pi.bot_apply, Submodule.mem_bot] at this

variable [DecidableEq ι]

/-- The endomorphism of the direct sum `⨁ i, X i` that is `δ i : X i → X (nxt i)` on the
summand `X i`. -/
noncomputable def totalDiff (nxt : ι → ι) (δ : ∀ i, X i →ₗ[R] X (nxt i)) :
    (⨁ i, X i) →ₗ[R] ⨁ i, X i :=
  DirectSum.toModule R ι _ fun i => DirectSum.lof R ι X (nxt i) ∘ₗ δ i

/-- The total differential on a summand. -/
theorem totalDiff_lof (nxt : ι → ι) (δ : ∀ i, X i →ₗ[R] X (nxt i)) (i : ι) (x : X i) :
    totalDiff nxt δ (DirectSum.lof R ι X i x) = DirectSum.lof R ι X (nxt i) (δ i x) := by
  simp [totalDiff]

/-- The total differential squares to zero when the maps `δ` do. -/
theorem totalDiff_comp_self (nxt : ι → ι) (δ : ∀ i, X i →ₗ[R] X (nxt i))
    (h : ∀ i, δ (nxt i) ∘ₗ δ i = 0) : totalDiff nxt δ ∘ₗ totalDiff nxt δ = 0 := by
  refine DirectSum.linearMap_ext R fun i => ?_
  ext x
  have hx : δ (nxt i) (δ i x) = 0 := LinearMap.congr_fun (h i) x
  simp [totalDiff_lof, hx]

/-- Every element of a direct sum is the sum of its components. -/
theorem sum_lof_apply (x : ⨁ i, X i) :
    ∃ s : Finset ι, x = ∑ i ∈ s, DirectSum.lof R ι X i (x i) := by
  classical
  exact ⟨DFinsupp.support x, (DirectSum.sum_support_of x).symm⟩

/-- An element of a summand lies in `componentwise S` exactly when it lies in its `S i`. -/
theorem lof_mem_componentwise_iff {S : ∀ i, Submodule R (X i)} {i : ι} {y : X i} :
    DirectSum.lof R ι X i y ∈ componentwise S ↔ y ∈ S i := by
  rw [mem_componentwise]
  constructor
  · intro h
    have := h i
    rwa [DirectSum.lof_apply] at this
  · intro hy j
    by_cases hij : j = i
    · subst hij
      rwa [DirectSum.lof_apply]
    · rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ hij]
      exact zero_mem _

/-- If the maps `δ` carry `S i` into `S (nxt i)`, the total differential carries the submodule
`componentwise S` into itself. -/
theorem map_totalDiff_componentwise_le (nxt : ι → ι) (δ : ∀ i, X i →ₗ[R] X (nxt i))
    {S : ∀ i, Submodule R (X i)} (h : ∀ i, (S i).map (δ i) ≤ S (nxt i)) :
    (componentwise S).map (totalDiff nxt δ) ≤ componentwise S := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨s, hs⟩ := sum_lof_apply (R := R) x
  rw [hs, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [totalDiff_lof, lof_mem_componentwise_iff]
  exact h i (Submodule.mem_map_of_mem (mem_componentwise.mp hx i))

/-- A submodule of the direct sum that contains the components of its elements is given
componentwise, by its traces on the summands. -/
theorem eq_componentwise_of_graded (N : Submodule R (⨁ i, X i))
    (hN : ∀ x ∈ N, ∀ i, DirectSum.lof R ι X i (x i) ∈ N) :
    N = componentwise fun i => N.comap (DirectSum.lof R ι X i) := by
  ext x
  rw [mem_componentwise]
  constructor
  · exact fun hx i => hN x hx i
  · intro hx
    obtain ⟨s, hs⟩ := sum_lof_apply (R := R) x
    rw [hs]
    exact Submodule.sum_mem _ fun i _ => hx i

/-- The submodules `S i` are determined by `componentwise S`. -/
theorem componentwise_injective :
    Function.Injective (componentwise : (∀ i, Submodule R (X i)) → Submodule R (⨁ i, X i)) := by
  intro S S' h
  funext i
  ext y
  rw [← lof_mem_componentwise_iff (S := S), ← lof_mem_componentwise_iff (S := S'), h]

end FilteredComplex
