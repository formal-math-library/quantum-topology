/-
Framed surgery on a link with renumbered components.
-/
import Canon.Clasper.FramedSurgery

/-!
# Framed surgery on a link with renumbered components
-/

open Set Filter Topology
open scoped Manifold ContDiff

namespace Clasper

section Reindex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' 1 M'] {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'}

/-- Surgery along framed solid tori does not depend on the indexing of the solid tori. -/
theorem IsFramedSurgery.reindex {ι ι' : Type*} (e : ι' ≃ ι) {κ : ι → ℝ × ℂ → M} {f : M → M'}
    {ν : ι → ℝ × ℂ → M'} (h : IsFramedSurgery o κ o' f ν) :
    IsFramedSurgery o (fun x => κ (e x)) o' f (fun x => ν (e x)) := by
  obtain ⟨⟨hfin, hκs, hκo, hκinj⟩, hsm, hinj, hor, hνs, hνo, hνinj, hcore, hcov, hglue⟩ := h
  have hc : GraphClasper.tubeCores (fun x => κ (e x)) = GraphClasper.tubeCores κ := by
    ext y
    simp only [GraphClasper.tubeCores, mem_iUnion]
    exact ⟨fun ⟨x, hx⟩ => ⟨e x, hx⟩, fun ⟨x, hx⟩ => ⟨e.symm x, by simpa using hx⟩⟩
  have key : ∀ x x', x = x' ↔ e x = e x' := fun x x' => e.injective.eq_iff.symm
  refine ⟨⟨Finite.of_equiv ι e.symm, fun x => hκs _, fun x => hκo _, ?_⟩, hc ▸ hsm, hc ▸ hinj,
    hc ▸ hor, fun x => hνs _, fun x => hνo _, ?_, ?_, ?_, fun x => hglue (e x)⟩
  · intro x x' q hq q' hq'
    rw [key]
    exact hκinj _ _ q hq q' hq'
  · intro x x' q hq q' hq'
    rw [key]
    exact hνinj _ _ q hq q' hq'
  · rw [hc]
    exact fun x => hcore (e x)
  · rw [hc, ← hcov]
    congr 1
    ext y
    simp only [mem_iUnion]
    exact ⟨fun ⟨x, hx⟩ => ⟨e x, hx⟩, fun ⟨x, hx⟩ => ⟨e.symm x, by simpa using hx⟩⟩

end Reindex

end Clasper
