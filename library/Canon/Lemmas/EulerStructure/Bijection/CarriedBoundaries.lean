/-
The boundaries of the singular two-chains carried by a subset.
-/
import Canon.Lemmas.EulerStructure.Correspondence.Carried

/-!
# Boundaries of carried chains

The singular one-chains which bound in a subset of a space.  The quotient of the chains carried by
the subset by this group contains its first homology.

## Main definitions

* `AlgebraicTopology.carriedBoundaries`: the boundaries of the two-chains carried by a subset.

## Main results

* `AlgebraicTopology.exists_isCompact_mem_carriedChains`: chains have compact carriers.
* `AlgebraicTopology.mem_carriedBoundaries_of_contractibleSpace`: the cycles of a contractible
  subset.
-/

universe u

open Set

noncomputable section

namespace AlgebraicTopology

variable {X : Type u} [TopologicalSpace X] {V W : Set X} {n : ℕ}

/-- A chain carried by a subset is carried by a compact part of it. -/
theorem exists_isCompact_mem_carriedChains {c : (intChains X).X n} (hc : c ∈ carriedChains V n) :
    ∃ K ⊆ V, IsCompact K ∧ c ∈ carriedChains K n := by
  let N : Submodule ℤ ((intChains X).X n) :=
    { carrier := {c | ∃ K ⊆ V, IsCompact K ∧ c ∈ carriedChains K n}
      zero_mem' := ⟨∅, empty_subset _, isCompact_empty, zero_mem _⟩
      add_mem' := by
        rintro a b ⟨K, hK, hKc, ha⟩ ⟨L, hL, hLc, hb⟩
        exact ⟨K ∪ L, union_subset hK hL, hKc.union hLc,
          add_mem (carriedChains_mono subset_union_left ha)
            (carriedChains_mono subset_union_right hb)⟩
      smul_mem' := fun r a ⟨K, hK, hKc, ha⟩ => ⟨K, hK, hKc, Submodule.smul_mem _ r ha⟩ }
  exact carriedChains_le (N := N) (fun σ hσ => ⟨range σ, hσ, isCompact_range σ.continuous,
    simplexChain_mem_carriedChains subset_rfl⟩) hc

/-- The boundary of a carried chain is carried. -/
theorem d_mem_carriedChains {c : (intChains X).X (n + 1)} (h : c ∈ carriedChains V (n + 1)) :
    ((intChains X).d (n + 1) n).hom c ∈ carriedChains V n := by
  obtain ⟨b, rfl⟩ := h
  exact ⟨((intChains V).d (n + 1) n).hom b, congrArg (fun f => f.hom b)
    ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).map
      (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(↥V, X)))).comm (n + 1) n).symm⟩

variable {c : (intChains X).X 1}

/-- The boundaries of the two-chains carried by the subset `V`. -/
def carriedBoundaries (V : Set X) : Submodule ℤ ((intChains X).X 1) :=
  (carriedChains V 2).map ((intChains X).d 2 1).hom

/-- The boundaries in a subset are boundaries in every larger subset. -/
theorem carriedBoundaries_mono (h : V ⊆ W) : carriedBoundaries V ≤ carriedBoundaries W :=
  Submodule.map_mono (carriedChains_mono h)

/-- The boundaries in a subset are boundaries. -/
theorem carriedBoundaries_le_range :
    carriedBoundaries V ≤ LinearMap.range ((intChains X).d 2 1).hom := by
  rintro _ ⟨w, -, rfl⟩
  exact ⟨w, rfl⟩

/-- The boundaries in a subset are cycles. -/
theorem d_eq_zero_of_mem_carriedBoundaries (h : c ∈ carriedBoundaries V) :
    ((intChains X).d 1 0).hom c = 0 := by
  obtain ⟨w, -, rfl⟩ := h
  exact congrArg (fun f => f.hom w) ((intChains X).d_comp_d 2 1 0)

/-- The boundaries in a subset are carried by it. -/
theorem carriedBoundaries_le_carriedChains : carriedBoundaries V ≤ carriedChains V 1 := by
  rintro _ ⟨w, hw, rfl⟩
  exact d_mem_carriedChains hw

/-- In a contractible subset every cycle bounds. -/
theorem mem_carriedBoundaries_of_contractibleSpace [ContractibleSpace V]
    (h : c ∈ carriedChains V 1) (hc : ((intChains X).d 1 0).hom c = 0) :
    c ∈ carriedBoundaries V := by
  obtain ⟨ζ, rfl⟩ := h
  have h1 (n : ℕ) := (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥V, X)))).comm (n + 1) n
  have h2 : ((intChains ↥V).d 1 0).hom ζ = 0 := carriedChains_map_injective V 0 (by
    rw [map_zero]
    exact (congrArg (fun f => f.hom ζ) (h1 0)).symm.trans hc)
  obtain ⟨w, hw⟩ := exists_d_eq_map_of_contractibleSpace (ContinuousMap.id ↥V) ζ h2
  have h3 : ((intChains ↥V).d 2 1).hom w = ζ := hw.trans (congrArg (fun f => (f.f 1).hom ζ)
    (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).map_id (TopCat.of ↥V)))
  rw [← h3]
  exact ⟨_, ⟨w, rfl⟩, congrArg (fun f => f.hom w) (h1 1)⟩

end AlgebraicTopology
