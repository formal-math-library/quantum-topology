import Canon.CobordismProgram.CobordismCategory.Proofs.Topological.StringClass
import Canon.Lemmas.FurtherTheorems.TangentialFibration.StructureMaps

/-!
# Families of strings with free lifts

A family of strings of embedded bordisms with lifts of their Gauss maps through a tangential
structure: the manifolds come from long manifolds that are collared at the cuts, and the lifts are
continuous on the whole family, without a condition near the cuts.

## Main definitions

* `ComparisonTheorems.StringFamilies.planeGraph η Gr`: the manifold of a graph with its tangent planes.
* `ComparisonTheorems.StringFamilies.freeClass η p`: the families of strings with `p + 1` cuts.
-/

open Set CobordismProgram.Submanifolds CobordismProgram.Topological
open FurtherTheorems.TangentialFibration TopCat

noncomputable section

namespace ComparisonTheorems.StringFamilies

variable {d : ℕ} {Y : Type} [TopologicalSpace Y] (η : C(Y, infiniteGrassmannian d))

/-- The manifold of a graph, with its tangent planes as structure. -/
def planeGraph (Gr : Set ((ℕ →₀ ℝ) × Y)) :
    Set ((ℕ →₀ ℝ) × FrameSpace (ContinuousMap.id (infiniteGrassmannian d))) :=
  mapGraph ((toFrames (ContinuousMap.id _)).comp η) Gr

/-- Families of times and graphs whose manifolds come from long manifolds collared at the cuts and
whose lifts are functions, continuous on the whole family. -/
def freeClass (p : ℕ) : FamilyClass ((Fin (p + 1) → ℝ) × Set ((ℕ →₀ ℝ) × Y)) where
  IsMember {P} _ x :=
    (stringClass (ContinuousMap.id (infiniteGrassmannian d)) p).IsMember
      (fun s ↦ ((x s).1, planeGraph η (x s).2)) ∧
    (∀ s, InjOn Prod.fst (x s).2) ∧ ∀ (N : ℕ) (C : Set Y), IsClosed C →
      IsClosed {q : EuclideanSpace ℝ (Fin N) × P |
        ∃ y ∈ C, (finiteCoordinates N q.1, y) ∈ (x q.2).2}
  comp hx φ := ⟨FamilyClass.comp _ hx.1 φ, fun s ↦ hx.2.1 (φ s), fun N C hC ↦
    (hx.2.2 N C hC).preimage (continuous_fst.prodMk (φ.continuous.comp continuous_snd))⟩
  glue {P ι _ _ x} K hK hcov hx := by
    refine ⟨FamilyClass.glue _ K hK hcov fun j ↦ (hx j).1, fun s ↦ ?_, fun N C hC ↦ ?_⟩
    · obtain ⟨j, hj⟩ := hcov s
      exact (hx j).2.1 ⟨s, hj⟩
    · have e : {q : EuclideanSpace ℝ (Fin N) × P |
          ∃ y ∈ C, (finiteCoordinates N q.1, y) ∈ (x q.2).2} = ⋃ j, Prod.map id Subtype.val ''
            {q : EuclideanSpace ℝ (Fin N) × K j |
              ∃ y ∈ C, (finiteCoordinates N q.1, y) ∈ (x q.2).2} := by
        ext q
        simp only [mem_iUnion]
        constructor
        · intro hq
          obtain ⟨j, hj⟩ := hcov q.2
          exact ⟨j, (q.1, ⟨q.2, hj⟩), hq, rfl⟩
        · rintro ⟨j, q, hq, rfl⟩
          exact hq
      rw [e]
      exact isClosed_iUnion_of_finite fun j ↦ ((Topology.IsClosedEmbedding.id.prodMap
        (hK j).isClosedEmbedding_subtypeVal).isClosedMap) _ ((hx j).2.2 N C hC)

end ComparisonTheorems.StringFamilies
