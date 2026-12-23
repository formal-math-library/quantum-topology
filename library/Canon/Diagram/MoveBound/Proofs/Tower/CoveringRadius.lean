/-
Straightened simplices of a cycle with moved vertices cover.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.MovedVertices
import Canon.Lemmas.Hyperbolic.CuspModel
import Canon.Lemmas.SingularHomology.RelativeChainClass

/-!
# The cover by a straightened cycle

Let a chain of `X ≃ H³/Γ` have a nonzero class at every point off `U`, let `φ` move the points of
hyperbolic space commuting with `Γ`, and let every boundary simplex lift into a straight convex set
over `U` that also holds the images of its vertices.  Straightening to the images of the vertices
changes the chain by a boundary and a chain in `U`, so every point over the complement of `U` lies
in a translate of a straightened simplex.

## Main results

* `LowDimensionalTopology.Tower.exists_mem_straightened`: the straightened simplices cover.
-/

open Finsupp Hyperbolic SingularSubdivision Manifold3.Straighten Set

noncomputable section

universe u

namespace LowDimensionalTopology.Tower

variable {X : Type u} [TopologicalSpace X] (S : CompleteStructure X) {U : Set X}
  (φ : UpperHalfSpace → UpperHalfSpace)

/-- **The straightened simplices cover.**  A chain with nonzero classes off `U` whose boundary
simplices lift into convex sets over `U` with the images of their vertices has, moved to these
images, a simplex through every point off `U`. -/
theorem exists_mem_straightened (hφ : ∀ g ∈ S.Γ, ∀ p, φ (g p) = g (φ p))
    (c : SChain X 3)
    (hbd : ∀ τ ∈ (sbdry X 2 c).support, ∃ K, IsStraightConvex K ∧ MapsTo S.proj K U ∧
      ∃ F : C(Splx 2, UpperHalfSpace), range F ⊆ K ∧
        (∀ i, φ (F (stdSimplex.vertex i)) ∈ K) ∧ (projMap S).comp F = τ)
    {p : X} (hp : p ∉ U) (hne : relativeClass ({p}ᶜ : Set X) c ≠ 0) :
    ∃ σ ∈ c.support, ∃ t, S.proj (straightenTo φ (simplexLift S σ) t) = p := by
  classical
  by_contra hno
  push Not at hno
  refine hne ((relativeClass_eq_zero_iff c fun τ hτ => ?_).2 ?_)
  · obtain ⟨K, -, hKU, F, hF, -, rfl⟩ := hbd τ hτ
    exact range_subset_iff.2 fun t h => hp (h ▸ hKU (hF (mem_range_self t)))
  obtain ⟨P, hP⟩ : ∃ P, P = descend S (homotopyTo φ 3) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = descend S (homotopyTo φ 2) := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = descend S (straightenToChain φ 3) := ⟨_, rfl⟩
  have hg : ∀ g ∈ S.Γ, ∀ q, φ (g q) = g (φ q) := hφ
  have hid : sbdry X 3 (P c) + Q (sbdry X 2 c) = L c - c := by
    obtain ⟨d, rfl⟩ := exists_push_projMap_eq S c
    rw [hP, hQ, hL, descend_push S (fun g h => push_straightenToChain φ (hg g h)),
      descend_push S (fun g h => push_homotopyTo φ (hg g h)), ← push_sbdry, ← push_sbdry,
      descend_push S (fun g h => push_homotopyTo φ (hg g h)), ← map_add, sbdry_homotopyTo, map_sub]
  -- both remainders miss the point
  have hLc : L c ∈ chainsIn ({p}ᶜ : Set X) 3 := by
    rw [← c.sum_single, Finsupp.sum, map_sum]
    refine Submodule.sum_mem _ fun σ hσ => ?_
    rw [← smul_single_one, map_zsmul]
    refine Submodule.smul_mem _ _ ?_
    rw [hL, descend, LinearMap.comp_apply, LinearMap.comp_apply, lmapDomain_apply,
      mapDomain_single, straightenToChain_single, push_single]
    exact single_mem_chainsIn (n := 3) (A := ({p}ᶜ : Set X))
      (range_subset_iff.2 fun t => hno σ hσ t) 1
  have hQc : Q (sbdry X 2 c) ∈ chainsIn ({p}ᶜ : Set X) 3 := by
    rw [← (sbdry X 2 c).sum_single, Finsupp.sum, map_sum]
    refine Submodule.sum_mem _ fun τ hτ => ?_
    rw [← smul_single_one, map_zsmul]
    refine Submodule.smul_mem _ _ ?_
    obtain ⟨K, hK, hKU, F, hF, hFv, rfl⟩ := hbd τ hτ
    rw [← push_single, hQ, descend_push S (fun g h => push_homotopyTo φ (hg g h))]
    refine map_mem_of_mem_chainsIn (fun ρ hρ => ?_) (homotopyTo_single_mem φ hK hF hFv)
    rw [push_single]
    refine single_mem_chainsIn ?_ 1
    rintro _ ⟨t, rfl⟩ h
    have h' : S.proj (ρ t) = p := h
    exact hp (h' ▸ hKU (hρ (mem_range_self t)))
  refine ⟨-P c, L c - Q (sbdry X 2 c), ?_, ?_⟩
  · rw [map_neg, eq_sub_of_add_eq hid]
    abel
  · exact fun τ hτ => (Finsupp.mem_supported ℤ _).1 (Submodule.sub_mem _ hLc hQc) hτ

end LowDimensionalTopology.Tower

end
