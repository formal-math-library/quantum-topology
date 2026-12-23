import Canon.KnotResurgence.OneLoopTorsion.Proofs.Invariance.Chains
import Mathlib.LinearAlgebra.Finsupp.Supported

/-!
# Small singular chains with coefficients

The chains on simplices inside members of a family of sets are kept by the boundary, by
subdivision and by its homotopy; when the interiors of the family cover the space, every chain
becomes small after enough subdivisions, and iterated subdivision is homotopic to the identity.

## Main results

* `SpineCalculus.Singular.LocalSystem.eventually_iterate_subdiv_mem`
* `SpineCalculus.Singular.LocalSystem.bdry_iterHomotopy`
-/

noncomputable section

namespace SpineCalculus.Singular

open Finsupp SingularSubdivision TupleComplex Filter

variable (R : Type*) [CommRing R] (V : Type*) [AddCommGroup V] [Module R V] {X : Type*}
  [TopologicalSpace X]

/-- The chains on simplices that lie in a member of `𝒰`. -/
def chainsIn (𝒰 : Set (Set X)) (k : ℕ) : Submodule R (Chains X V k) :=
  Finsupp.supported V R {σ | IsSmall 𝒰 σ}

variable {R V} {𝒰 : Set (Set X)} {k m n : ℕ}

/-- A simplex in a member of `𝒰` gives small chains. -/
theorem single_mem_chainsIn {σ : C(Splx k, X)} (hσ : IsSmall 𝒰 σ) (u : V) :
    single σ u ∈ chainsIn R V 𝒰 k :=
  Finsupp.single_mem_supported R u hσ

namespace LocalSystem

variable (ℒ : LocalSystem R V X) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E}
  (hs : Convex ℝ s)

/-- A realisation is small when the simplices of its tuples are. -/
theorem realize_mem_chainsIn {σ : C(s, X)} {b : s} {c : Chain s (k + 1)}
    (h : ∀ w ∈ c.support, IsSmall 𝒰 (σ.comp (affineIn hs w))) (u : V) :
    ℒ.realize hs σ b k c u ∈ chainsIn R V 𝒰 k := by
  rw [← sum_single c, Finsupp.sum, map_sum, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun w hw => ?_
  rw [← smul_single_one, map_zsmul, LinearMap.smul_apply, realize_single]
  exact zsmul_mem (single_mem_chainsIn (h w hw) _) _

/-- An extension keeps small chains small. -/
theorem extend_mem_chainsIn (c : Chain (Splx k) (m + 1)) {x : Chains X V k}
    (hx : x ∈ chainsIn R V 𝒰 k) : ℒ.extend c x ∈ chainsIn R V 𝒰 m := by
  rw [← sum_single x, Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun σ hσ => ?_
  rw [extend_single]
  exact ℒ.realize_mem_chainsIn _ (fun w _ => (hx hσ).comp _) _

/-- The boundary keeps small chains small. -/
theorem bdry_mem_chainsIn {x : Chains X V (k + 1)} (hx : x ∈ chainsIn R V 𝒰 (k + 1)) :
    ℒ.bdry k x ∈ chainsIn R V 𝒰 k := by
  rw [← sum_single x, Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun σ hσ => ?_
  rw [bdry_single]
  exact Submodule.sum_mem _ fun i _ => zsmul_mem (single_mem_chainsIn ((hx hσ).comp _) _) _

/-- Subdivision keeps small chains small. -/
theorem subdiv_mem_chainsIn {x : Chains X V k} (hx : x ∈ chainsIn R V 𝒰 k) :
    ℒ.subdiv k x ∈ chainsIn R V 𝒰 k :=
  ℒ.extend_mem_chainsIn _ hx

/-- The subdivision homotopy keeps small chains small. -/
theorem subdivHomotopy_mem_chainsIn {x : Chains X V k} (hx : x ∈ chainsIn R V 𝒰 k) :
    ℒ.subdivHomotopy k x ∈ chainsIn R V 𝒰 (k + 1) :=
  ℒ.extend_mem_chainsIn _ hx

/-- Iterated subdivision keeps small chains small. -/
theorem iterate_subdiv_mem_chainsIn (N : ℕ) {x : Chains X V k} (hx : x ∈ chainsIn R V 𝒰 k) :
    (ℒ.subdiv k ^ N) x ∈ chainsIn R V 𝒰 k := by
  induction N with
  | zero => simpa
  | succ N ih => rw [pow_succ', Module.End.mul_apply]; exact ℒ.subdiv_mem_chainsIn ih

/-- Iterated subdivision is a chain map. -/
theorem bdry_iterate_subdiv (N : ℕ) (x : Chains X V (k + 1)) :
    ℒ.bdry k ((ℒ.subdiv (k + 1) ^ N) x) = (ℒ.subdiv k ^ N) (ℒ.bdry k x) := by
  induction N with
  | zero => simp
  | succ N ih => simp only [pow_succ', Module.End.mul_apply, bdry_subdiv, ih]

/-- The homotopy from the identity to iterated subdivision. -/
def iterHomotopy (k N : ℕ) : Chains X V k →ₗ[R] Chains X V (k + 1) :=
  ∑ j ∈ Finset.range N, ℒ.subdivHomotopy k ∘ₗ ℒ.subdiv k ^ j

/-- The iterated homotopy in degree zero. -/
theorem bdry_iterHomotopy_zero (N : ℕ) (x : Chains X V 0) :
    ℒ.bdry 0 (ℒ.iterHomotopy 0 N x) = x - (ℒ.subdiv 0 ^ N) x := by
  induction N with
  | zero => simp [iterHomotopy]
  | succ N ih =>
    simp only [iterHomotopy, LinearMap.sum_apply] at ih ⊢
    simp only [Finset.sum_range_succ, map_add, LinearMap.comp_apply, pow_succ',
      Module.End.mul_apply] at ih ⊢
    rw [ih, ℒ.subdiv_zero]
    abel

/-- `∂T + T∂ = 1 - Sd^N`. -/
theorem bdry_iterHomotopy (N : ℕ) (x : Chains X V (k + 1)) :
    ℒ.bdry (k + 1) (ℒ.iterHomotopy (k + 1) N x) + ℒ.iterHomotopy k N (ℒ.bdry k x) =
      x - (ℒ.subdiv (k + 1) ^ N) x := by
  induction N with
  | zero => simp [iterHomotopy]
  | succ N ih =>
    simp only [iterHomotopy, LinearMap.sum_apply] at ih ⊢
    simp only [Finset.sum_range_succ, map_add, LinearMap.comp_apply, pow_succ',
      Module.End.mul_apply, ← bdry_iterate_subdiv] at ih ⊢
    rw [add_add_add_comm, ih, ℒ.bdry_subdivHomotopy]
    abel

/-- The iterated homotopy keeps small chains small. -/
theorem iterHomotopy_mem_chainsIn (N : ℕ) {x : Chains X V k} (hx : x ∈ chainsIn R V 𝒰 k) :
    ℒ.iterHomotopy k N x ∈ chainsIn R V 𝒰 (k + 1) := by
  simp only [iterHomotopy, LinearMap.sum_apply, LinearMap.comp_apply]
  exact Submodule.sum_mem _ fun j _ =>
    ℒ.subdivHomotopy_mem_chainsIn (ℒ.iterate_subdiv_mem_chainsIn j hx)

/-- Iterated subdivision of one simplex is the realised iterated subdivision of its vertices. -/
theorem iterate_subdiv_single (σ : C(Splx n, X)) (u : V) (N : ℕ) :
    (ℒ.subdiv n ^ N) (single σ u) = ℒ.realize (convex_splx n) σ (vertices n 0) n
      ((sd bary (n + 1))^[N] (single (vertices n) 1)) u := by
  induction N with
  | zero => simp [realize_vertices]
  | succ N ih =>
    rw [pow_succ', Module.End.mul_apply, ih, subdiv_realize, Function.iterate_succ_apply',
      show centre (convex_splx n) = fun k => bary k from funext fun l => funext fun v =>
        centre_splx l v]

/-- Enough subdivision makes one simplex small, whatever its coefficient. -/
theorem eventually_forall_iterate_subdiv_single_mem (h𝒰 : ⋃ U ∈ 𝒰, interior U = Set.univ)
    (σ : C(Splx k, X)) :
    ∀ᶠ N in atTop, ∀ u : V, (ℒ.subdiv k ^ N) (single σ u) ∈ chainsIn R V 𝒰 k := by
  filter_upwards [eventually_ge_atTop (depth 𝒰 σ)] with N hN u
  rw [iterate_subdiv_single]
  refine ℒ.realize_mem_chainsIn _ (fun w hw => ?_) _
  rw [affineIn_splx]
  exact fine_of_depth_le h𝒰 σ hN k w (chainMeshLE_sd_iterate_vertices k N w hw)

/-- Enough subdivision makes every chain small. -/
theorem eventually_iterate_subdiv_mem (h𝒰 : ⋃ U ∈ 𝒰, interior U = Set.univ) (x : Chains X V k) :
    ∀ᶠ N in atTop, (ℒ.subdiv k ^ N) x ∈ chainsIn R V 𝒰 k := by
  filter_upwards [x.support.eventually_all.2 fun σ _ =>
    ℒ.eventually_forall_iterate_subdiv_single_mem h𝒰 σ] with N hN
  rw [← sum_single x, Finsupp.sum, map_sum]
  exact Submodule.sum_mem _ fun σ hσ => hN σ hσ (x σ)

end LocalSystem

end SpineCalculus.Singular
