import Canon.CobordismLow.DimensionTwo.Proofs.OrbitStage.Existence
import Canon.CobordismLow.DimensionTwo.Proofs.Framed.CriticalSet

/-!
# Covering the critical points by boxes away from the boundary of the parameters

When the points near the critical points over the boundary of the simplex of parameters are good,
finitely many boxes of orbits over parameters inside the simplex cover the critical points outside
a compact set of good points.

## Main results

* `CobordismLow.DimensionTwo.Framed.exists_orbitCover`.
-/

open Set Filter Canon.Bordism
open scoped Topology

noncomputable section

namespace CobordismLow.DimensionTwo.Framed

variable {N m : ℕ} {k : Fin 2 → ℕ} {b : SimplexCategory}
  {x : StructuredFamily (fieldStructure labelType) m k b}
  {W : Set (Coords N × Canon.TopologicalSimplex b.len)}
  {f : Coords N × Canon.TopologicalSimplex b.len → Fin 2 → Coords N}

/-- **The cover.** When the critical points over the boundary of the parameters lie in the interior
of a set of good points, finitely many boxes over parameters inside and a compact set of good
points cover all critical points. -/
theorem exists_orbitCover (hN : Generic.IsChartBound x.family N) (hf : IsFrameExtension x W f)
    (hW : criticalSet x N ⊆ W) {good : Set (Coords N × Canon.TopologicalSimplex b.len)}
    (hgood : ∀ q ∈ criticalSet x N, (∃ i, q.2 i = 0) → ∀ᶠ p in 𝓝 q, p ∈ good) :
    ∃ (S : Set (Coords N × Canon.TopologicalSimplex b.len)) (n : ℕ) (B : Fin n → OrbitBox x W f),
      IsCompact S ∧ S ⊆ good ∧ (∀ i, ∀ s ∈ (B i).params, ∀ j, s j ≠ 0) ∧
      criticalSet x N ⊆ interior S ∪ ⋃ i, (B i).core := by
  classical
  let U : Set (Canon.TopologicalSimplex b.len) := {s | ∀ j, s j ≠ 0}
  have hU : IsOpen U := by
    simp only [U, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun j ↦
      isOpen_ne_fun ((continuous_apply j).comp continuous_subtype_val) continuous_const
  have hbox : ∀ q : ↥(criticalSet x N \ interior good), ∃ B : OrbitBox x W f,
      B.params ⊆ U ∧ q.1 ∈ B.core := fun q ↦
    exists_orbitBox hN hf q.2.1.1 (hW q.2.1) hU fun j hj ↦
      q.2.2 (mem_interior_iff_mem_nhds.2 (hgood _ q.2.1 ⟨j, hj⟩))
  choose B hBU hB using hbox
  obtain ⟨t, ht⟩ := ((isCompact_criticalSet hN).diff isOpen_interior).elim_finite_subcover
    (fun q ↦ (B q).core) (fun q ↦ (B q).isOpen_core) fun q hq ↦ mem_iUnion.2 ⟨⟨q, hq⟩, hB ⟨q, hq⟩⟩
  have hsub : criticalSet x N \ ⋃ i : Fin t.card, (B (t.equivFin.symm i)).core ⊆ interior good :=
    fun q hq ↦ by_contra fun hg ↦ hq.2 (by
      obtain ⟨p, hp, hqp⟩ := mem_iUnion₂.1 (ht ⟨hq.1, hg⟩)
      exact mem_iUnion.2 ⟨t.equivFin ⟨p, hp⟩, by simpa using hqp⟩)
  obtain ⟨S, hS, hKS, hSg⟩ := exists_compact_between ((isCompact_criticalSet hN).diff
    (isOpen_iUnion fun i ↦ (B (t.equivFin.symm i)).isOpen_core)) isOpen_interior hsub
  refine ⟨S, t.card, fun i ↦ B (t.equivFin.symm i), hS, hSg.trans interior_subset,
    fun i s hs ↦ hBU _ hs, fun q hq ↦ ?_⟩
  by_cases h : q ∈ ⋃ i : Fin t.card, (B (t.equivFin.symm i)).core
  exacts [.inr h, .inl (hKS ⟨hq, h⟩)]

end CobordismLow.DimensionTwo.Framed
