import Canon.AlgebraicTopology.TQFT.ModularFunctor.StateSum


open Set Topology

noncomputable section

namespace StateSum

def removedChamber : Set (Fin 4 → ℝ) := {y | ∑ i, y i = 1 ∧ ∀ j ≠ 0, y 0 < y j}

def caltropAt (b : Bool) : Set (Fin 4 → ℝ) := {y ∈ caltrop | b → y ∈ halfModel}

def caltropFrontierAt (b : Bool) : Set (Fin 4 → ℝ) := {y ∈ caltropSphere | b → ∃ j ≠ 0, y j = 0}

end StateSum

namespace Topology.CWComplex

open StateSum

structure BoundaryCaltropDecomposition (X : Type*) [TopologicalSpace X]
    [CWComplex (univ : Set X)] where
  embed : RelCWComplex.cell (univ : Set X) 0 → (Fin 4 → ℝ) → X
  ends : RelCWComplex.cell (univ : Set X) 0 × Fin 4 ≃ RelCWComplex.cell (univ : Set X) 1 × Fin 2
  atBoundary : RelCWComplex.cell (univ : Set X) 0 → Bool
  continuousOn_embed : ∀ v, ContinuousOn (embed v) (caltropAt (atBoundary v))
  injOn_embed : ∀ v, InjOn (embed v) (caltropAt (atBoundary v) \ ⋃ i, caltropCap i)
  embed_eq_embed : ∀ v w, ∀ y ∈ caltropAt (atBoundary v), ∀ y' ∈ caltropAt (atBoundary w),
    embed v y = embed w y' →
    (v = w ∧ y = y') ∨ ∃ i j, y ∈ caltropCap i ∧ y' ∈ caltropCap j ∧ (v, i) ≠ (w, j) ∧
      (ends (v, i)).1 = (ends (w, j)).1
  embed_stratum : ∀ v, ∀ y ∈ caltropAt (atBoundary v), ∀ n,
    embed v y ∈ ⋃ i : RelCWComplex.cell (univ : Set X) n, RelCWComplex.openCell (C := univ) n i ↔
      modelStratum y = n
  embed_vertex : ∀ v, embed v (fun _ => 1 / 4) ∈ RelCWComplex.openCell (C := univ) 0 v
  embed_edge : ∀ v i, ∀ y ∈ caltropCap i ∩ caltropAt (atBoundary v), modelStratum y = 1 →
    embed v y ∈ RelCWComplex.openCell (C := univ) 1 (ends (v, i)).1
  glue : ∀ v i w j, (ends (v, i)).1 = (ends (w, j)).1 →
    embed v '' (caltropCap i ∩ caltropAt (atBoundary v)) =
        embed w '' (caltropCap j ∩ caltropAt (atBoundary w)) ∧
      embed v '' (capRim i ∩ caltropAt (atBoundary v)) =
        embed w '' (capRim j ∩ caltropAt (atBoundary w))
  oneSkeleton_subset : ∀ n ≤ 1, ∀ e : RelCWComplex.cell (univ : Set X) n,
    RelCWComplex.openCell (C := univ) n e ⊆ ⋃ v, embed v '' caltropAt (atBoundary v)
  frontier_neighborhood : frontier (⋃ v, embed v '' caltropAt (atBoundary v)) =
    ⋃ v, embed v '' caltropFrontierAt (atBoundary v)

end Topology.CWComplex
