/-
A cell structure and a copy of it on a space of the lowest universe.
-/
import Canon.Bridge.Proofs.CGP.Torsion.EulerClasses
import Canon.Lemmas.CWComplex.CellularBasis
import Canon.Lemmas.Topology.SimplexToClosedBall

/-!
# Copies of a cell structure

The characteristic maps of two cell structures correspond along a homeomorphism and a bijection
of the cells.  Skeleta then correspond, and the simplex of a lifted cell is a relative cycle.

## Main definitions

* `Topology.CWComplex.IsCellCopy`: corresponding characteristic maps.

## Main results

* `Topology.CWComplex.mapsTo_skeletonLT`: skeleta correspond.
* `Topology.CWComplex.isPairCycle_liftedSimplex`: the simplex of a lifted cell is a relative cycle.
-/

open AlgebraicTopology Set Metric

noncomputable section

namespace Topology.CWComplex

universe u

section Simplex

variable {X : Type u} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]
  {E : Type u} [TopologicalSpace E] {p : E → X}

/-- The simplex of a lift of a characteristic map is a cycle of the pair of consecutive
skeleta. -/
theorem isPairCycle_liftedSimplex (R : Type) [CommRing R] {n : ℕ} (i : cell (univ : Set X) n)
    (g : C(closedBall (0 : Fin n → ℝ) 1, E)) (hg : ∀ v, p (g v) = map n i v) :
    IsPairCycle R (RelCWComplex.liftedSkeletonLT p (univ : Set X) (n + 1))
      (RelCWComplex.liftedSkeletonLT p (univ : Set X) n) n
      (singularChainComplexB.ofSimplex R n (g.comp (stdSimplex.toClosedBall n))) := by
  have hA : singularChainComplexB.ofSimplex R n (g.comp (stdSimplex.toClosedBall n)) ∈
      supportedChains R (RelCWComplex.liftedSkeletonLT p (univ : Set X) (n + 1)) n :=
    ofSimplex_mem_supportedChains R fun x => by
      show p (g _) ∈ (skeletonLT (univ : Set X) ((n + 1 : ℕ) : ℕ∞) : Set X)
      rw [hg]
      exact closedCell_subset_skeletonLT n i ⟨_, (stdSimplex.toClosedBall n x).2, rfl⟩
  cases n with
  | zero => exact IsPairCycle.of_zero hA
  | succ m =>
    refine IsPairCycle.of_succ hA ?_
    rw [singularChainComplexB.d_ofSimplex]
    refine sum_mem fun k _ => zsmul_mem (ofSimplex_mem_supportedChains R fun x => ?_) _
    show p (g _) ∈ (skeletonLT (univ : Set X) ((m + 1 : ℕ) : ℕ∞) : Set X)
    rw [hg]
    refine cellFrontier_subset_skeletonLT (m + 1) i ⟨_, ?_, rfl⟩
    exact stdSimplex.toClosedBall_mem_sphere (m + 1) (stdFace k x) k
      (stdFace_apply_self k x)

end Simplex

variable {N : Type} [TopologicalSpace N] [T2Space N] [CWComplex (univ : Set N)]
  {M : Type u} [TopologicalSpace M] [T2Space M] [CWComplex (univ : Set M)]
  (h : N ≃ₜ M) (κ : ∀ n, cell (univ : Set N) n ≃ cell (univ : Set M) n)

/-- The characteristic maps correspond along the homeomorphism and the bijection of cells. -/
def IsCellCopy : Prop :=
  ∀ (n : ℕ) (i : cell (univ : Set N) n) (v : closedBall (0 : Fin n → ℝ) 1),
    h (map n i v) = map n (κ n i) v

variable {h κ}

/-- The homeomorphism carries skeleta into skeleta. -/
theorem mapsTo_skeletonLT (hκ : IsCellCopy h κ) (n : ℕ) :
    MapsTo h (skeletonLT (univ : Set N) (n : ℕ∞) : Set N)
      (skeletonLT (univ : Set M) (n : ℕ∞) : Set M) := by
  intro x hx
  obtain ⟨m, hm, j, v, hv, rfl⟩ := mem_skeletonLT_iff.1 hx
  refine mem_skeletonLT_iff.2 ⟨m, hm, κ m j, v, hv, ?_⟩
  exact (hκ m j ⟨v, ball_subset_closedBall hv⟩).symm

end Topology.CWComplex
