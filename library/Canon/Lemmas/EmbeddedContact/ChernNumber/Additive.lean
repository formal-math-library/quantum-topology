/-
The relative first Chern number is additive.
-/
import Canon.Lemmas.EmbeddedContact.DisjointUnion
import Canon.Lemmas.EmbeddedContact.Intersection.Ends
import Canon.Lemmas.Manifold.Orientation.Sum

/-!
# Additivity of the relative first Chern number

## Main results

* `EmbeddedContact.HasRelativeChernNumber.sum`: the relative first Chern number of a disjoint union
  is the sum of those of its parts.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace EmbeddedContact

universe u

open Parametrisation

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {ψ : (x : M) → TangentSpace (𝓡 3) x} {u v : Parametrisation M}

/-- The sign of a zero in the first part of a disjoint union. -/
theorem zeroSign_inl {D D' : Type*} [TopologicalSpace D] [ChartedSpace ℂ D]
    [TopologicalSpace D'] [ChartedSpace ℂ D'] (f : D ⊕ D' → M)
    (s : D ⊕ D' → EuclideanSpace ℝ (Fin 3)) (z : D) :
    zeroSign α f s (Sum.inl z) = zeroSign α (f ∘ Sum.inl) (s ∘ Sum.inl) z := by
  have h1 : sectionDeriv f s (Sum.inl z) = sectionDeriv (f ∘ Sum.inl) (s ∘ Sum.inl) z :=
    (Manifold.mfderiv_comp_inl _ z).symm
  rw [zeroSign, h1]
  rfl

/-- The sign of a zero in the second part of a disjoint union. -/
theorem zeroSign_inr {D D' : Type*} [TopologicalSpace D] [ChartedSpace ℂ D]
    [TopologicalSpace D'] [ChartedSpace ℂ D'] (f : D ⊕ D' → M)
    (s : D ⊕ D' → EuclideanSpace ℝ (Fin 3)) (z : D') :
    zeroSign α f s (Sum.inr z) = zeroSign α (f ∘ Sum.inr) (s ∘ Sum.inr) z := by
  have h1 : sectionDeriv f s (Sum.inr z) = sectionDeriv (f ∘ Sum.inr) (s ∘ Sum.inr) z :=
    (Manifold.mfderiv_comp_inr _ z).symm
  rw [zeroSign, h1]
  rfl

/-- **Additivity**: the relative first Chern number of a disjoint union is the sum of those of its
parts. -/
theorem HasRelativeChernNumber.sum {c d : ℤ} (h : HasRelativeChernNumber α ψ u c)
    (h' : HasRelativeChernNumber α ψ v d) : HasRelativeChernNumber α ψ (u.sum v) (c + d) := by
  obtain ⟨hu, s, K, hK, hKu, hs, hk, hψ, Z, hZ, ht, rfl⟩ := h
  obtain ⟨hv, s', K', hK', hKu', hs', hk', hψ', Z', hZ', ht', rfl⟩ := h'
  obtain ⟨-, -, hT, -⟩ := id hu
  obtain ⟨-, -, hT', -⟩ := id hv
  have h1 : ∀ z : u.Domain, zeroSign α (fun z => ((u.sum v).map z).2)
      (show (u.sum v).Domain → _ from Sum.elim s s') (Sum.inl z : u.Domain ⊕ v.Domain) =
      zeroSign α (fun z => (u.map z).2) s z := fun z => zeroSign_inl _ _ z
  have h2 : ∀ z : v.Domain, zeroSign α (fun z => ((u.sum v).map z).2)
      (show (u.sum v).Domain → _ from Sum.elim s s') (Sum.inr z : u.Domain ⊕ v.Domain) =
      zeroSign α (fun z => (v.map z).2) s' z := fun z => zeroSign_inr _ _ z
  refine ⟨hu.sum hv, (Sum.elim s s' : u.Domain ⊕ v.Domain → _), Sum.inl '' K ∪ Sum.inr '' K',
    (hK.image continuous_inl).union (hK'.image continuous_inr), ?_, ?_, ?_, ?_, Z.disjSum Z',
    ?_, ?_, ?_⟩
  · rintro _ (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
    exacts [inl_mem_interior.2 (hKu hz), inr_mem_interior.2 (hKu' hz)]
  · rintro (z | z) hz
    · have h3 := inl_mem_interior.1 hz
      exact (Manifold.contMDiffAt_sum_inl_iff.2
        ((hs z h3).contMDiffAt (u.isOpen_compl_punctures.mem_nhds h3))).contMDiffWithinAt
    · have h3 := inr_mem_interior.1 hz
      exact (Manifold.contMDiffAt_sum_inr_iff.2
        ((hs' z h3).contMDiffAt (v.isOpen_compl_punctures.mem_nhds h3))).contMDiffWithinAt
  · rintro (z | z) hz
    exacts [hk z (inl_mem_interior.1 hz), hk' z (inr_mem_interior.1 hz)]
  · rintro (z | z) ⟨hz, hzK⟩
    · exact hψ z ⟨inl_mem_interior.1 hz, fun h => hzK (.inl ⟨z, h, rfl⟩)⟩
    · exact hψ' z ⟨inr_mem_interior.1 hz, fun h => hzK (.inr ⟨z, h, rfl⟩)⟩
  · ext (z | z)
    · exact Finset.inl_mem_disjSum.trans
        ((Set.ext_iff.1 hZ z).trans (and_congr_left' inl_mem_interior.symm))
    · exact Finset.inr_mem_disjSum.trans
        ((Set.ext_iff.1 hZ' z).trans (and_congr_left' inr_mem_interior.symm))
  · rintro (z | z) hz
    · exact (h1 z).trans_ne (ht z (Finset.inl_mem_disjSum.1 hz))
    · exact (h2 z).trans_ne (ht' z (Finset.inr_mem_disjSum.1 hz))
  · refine (Finset.sum_disjSum _ _ _).trans ?_
    exact congrArg₂ _ (Finset.sum_congr rfl fun z _ => h1 z) (Finset.sum_congr rfl fun z _ => h2 z)

end EmbeddedContact
