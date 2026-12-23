/-
Isometries of Euclidean space for a lattice symmetry.
-/
import Canon.AltlandZirnbauer.BandInsulator
import Canon.Lemmas.AltlandZirnbauer.DiscreteIsometries
import Canon.Lemmas.AltlandZirnbauer.LatticeIsometry

/-!
# Every lattice symmetry acts on Euclidean space

A crystallographic symmetry group comes with isometries of Euclidean space.  They are no datum: the
group of every lattice symmetry has a homomorphism to them with finite kernel and discrete cocompact
image, by which the translations act as a lattice of space.

## Main results

* `AltlandZirnbauer.LatticeSymmetry.exists_isometries`
-/

open Set FurtherTheory

namespace AltlandZirnbauer

/-- **Every lattice symmetry acts on Euclidean space**: its group has a homomorphism to the
isometries with finite kernel and discrete cocompact image, and the translations act by the vectors
of a lattice of space. -/
theorem LatticeSymmetry.exists_isometries {d : ℕ} (L : LatticeSymmetry d) :
    ∃ (ρ : L.sym →* (EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d)))
      (v : L.translations → EuclideanSpace ℝ (Fin d)),
      Finite ρ.ker ∧
        IsDiscrete ((fun (f : EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d)) x => f x) ''
          ρ.range) ∧
        (∃ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K ∧ ⋃ g, ρ g '' K = univ) ∧
        (∀ (n : L.translations) x, ρ n x = x + v n) ∧
        LinearIndependent ℝ fun j : Fin d =>
          v (L.basis (Multiplicative.ofAdd (Pi.single j 1))) := by
  have := L.normal
  have := L.finiteIndex
  obtain ⟨ρ, v, hv, hb⟩ := LatticeAction.exists_isometry L.basis
  obtain ⟨R, hR⟩ := LatticeAction.exists_near hv hb
  refine ⟨ρ, v, LatticeAction.finite_ker hv hb,
    (Subgroup.isDiscrete_isometries_iff ρ.range 0).2 (LatticeAction.finite_range hv hb),
    ⟨Metric.closedBall 0 R, isCompact_closedBall 0 R, eq_univ_of_forall fun x => ?_⟩, hv, hb⟩
  obtain ⟨g, hg⟩ := hR x
  refine mem_iUnion.2 ⟨g, (ρ g).symm x, ?_, (ρ g).apply_symm_apply x⟩
  rwa [Metric.mem_closedBall, ← (ρ g).dist_eq, (ρ g).apply_symm_apply]

end AltlandZirnbauer
