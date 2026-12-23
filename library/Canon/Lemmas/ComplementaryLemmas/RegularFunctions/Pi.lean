/-
Algebraic representations on tuples.
-/
import Canon.Lemmas.ComplementaryLemmas.RegularFunctions.Derivative

/-!
# Algebraic representations on tuples

An algebraic representation on a vector space is algebraic on tuples of vectors, coordinatewise.
-/

open HopfAlgebra

namespace ComplementaryLemmas.RegularFunctions

variable {k K V ι : Type*} [Field k] [Group K] {S : RegularFunctions k K} [AddCommGroup V]
  [Module k V] [Finite ι] {ρ : Representation k K V} {a : PointDerivation k S.Ring → Module.End k V}

/-- The coordinatewise representation on tuples is algebraic, with the coordinatewise derivative. -/
theorem IsAlgebraic.pi (h : S.IsAlgebraic ρ a) {τ : Representation k K (ι → V)}
    {b : PointDerivation k S.Ring → Module.End k (ι → V)} (hτ : ∀ x v i, τ x v i = ρ x (v i))
    (hb : ∀ ξ v i, b ξ v i = a ξ (v i)) : S.IsAlgebraic τ b := by
  classical
  have := Fintype.ofFinite ι
  refine isAlgebraic_of_forall_exists fun v ↦ ?_
  change v ∈ expandable (S := S) τ b
  rw [← Finset.univ_sum_single v]
  refine sum_mem fun i _ ↦ ?_
  obtain ⟨t, ht⟩ := h.exists_isExpansion (v i)
  refine ⟨_, ht.map (σ := τ) (LinearMap.single k (fun _ ↦ V) i) (fun x w ↦ funext fun j ↦ ?_)
    fun ξ w ↦ funext fun j ↦ ?_⟩
  · rw [hτ, LinearMap.single_apply, LinearMap.single_apply]
    exact (Pi.apply_single (fun _ ↦ ρ x) (fun _ ↦ map_zero _) i w j).symm
  · rw [hb, LinearMap.single_apply, LinearMap.single_apply]
    exact (Pi.apply_single (fun _ ↦ a ξ) (fun _ ↦ map_zero _) i w j).symm

end ComplementaryLemmas.RegularFunctions
