/-
Crystallographic symmetry groups as groups with a discrete cocompact action by isometries.
-/
import Canon.AltlandZirnbauer.Crystalline
import Canon.Lemmas.AltlandZirnbauer.DiscreteIsometries

/-!
# Crystallographic symmetry groups by discrete cocompact actions

The conditions on the image of a crystallographic symmetry group in the isometries of space are the
topological ones: it is discrete in the topology of pointwise convergence, and the translates of a
compact set cover space.

## Main results

* `AltlandZirnbauer.exists_crystallographicSymmetry_iff`
-/

open Set

namespace AltlandZirnbauer

variable {d : ℕ}

/-- **Crystallographic symmetry groups.**  A homomorphism from the group of a lattice symmetry to
the isometries of Euclidean space is a crystallographic symmetry exactly if its kernel is finite,
its image is discrete and cocompact, and the translations of the lattice act by the vectors of a
lattice of space that holds every translation in the image by an element with `φ = c = 1`. -/
theorem exists_crystallographicSymmetry_iff (L : LatticeSymmetry d)
    (ρ : L.sym →* (EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d))) :
    (∃ C : CrystallographicSymmetry d, (⟨C.lattice, C.isometry⟩ : Σ L : LatticeSymmetry d,
        L.sym →* (EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d))) = ⟨L, ρ⟩) ↔
      Finite ρ.ker ∧
        IsDiscrete ((fun (f : EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d)) x => f x) ''
          ρ.range) ∧
        (∃ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K ∧ ⋃ g, ρ g '' K = univ) ∧
        ∃ v : L.translations → EuclideanSpace ℝ (Fin d),
          (∀ (n : L.translations) x, ρ n x = x + v n) ∧
          (LinearIndependent ℝ fun j : Fin d =>
            v (L.basis (Multiplicative.ofAdd (Pi.single j 1)))) ∧
          ∀ g w, (∀ x, ρ g x = x + w) → L.antiunitary g = 1 → L.hamiltonian g = 1 →
            ∃ n, v n = w := by
  constructor
  · rintro ⟨C, h⟩
    cases h
    refine ⟨C.finite_ker, (Subgroup.isDiscrete_isometries_iff _ 0).2 C.discrete_range, ?_,
      C.vector, C.isometry_translation, C.linearIndependent_vector, C.exists_vector_eq⟩
    obtain ⟨R, hR⟩ := C.cocompact_range
    refine ⟨Metric.closedBall 0 R, isCompact_closedBall 0 R, eq_univ_of_forall fun x => ?_⟩
    obtain ⟨g, hg⟩ := hR x
    refine mem_iUnion.2 ⟨g, (C.isometry g).symm x, ?_, (C.isometry g).apply_symm_apply x⟩
    rwa [Metric.mem_closedBall, ← (C.isometry g).dist_eq, (C.isometry g).apply_symm_apply]
  · rintro ⟨hk, hd, ⟨K, hK, hKu⟩, v, hv, hl, he⟩
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    refine ⟨⟨L, ρ, hk, (Subgroup.isDiscrete_isometries_iff ρ.range 0).1 hd, ⟨R, fun x => ?_⟩, v,
      hv, hl, he⟩, rfl⟩
    obtain ⟨g, y, hy, rfl⟩ := mem_iUnion.1 (hKu.symm.subset (mem_univ x))
    exact ⟨g, ((ρ g).dist_eq y 0).trans_le (hR hy)⟩

end AltlandZirnbauer
