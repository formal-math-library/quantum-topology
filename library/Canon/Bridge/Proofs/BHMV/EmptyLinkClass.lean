/-
A link without components thickens to the empty link.
-/
import Canon.Bridge.Proofs.Skein.ModuleHom

/-!
# A link without components thickens to the empty link
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Skein.OtherBridge

/-- A link without components thickens to the empty link. -/
theorem linkClass_eq_empty {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    [BoundarylessManifold I M] (L : Canon.FramedLink I M) (h : L.numComponents = 0) :
    linkClass L = Quotient.mk (FramedLink.isotopySetoid I M) ∅ := by
  have : IsEmpty (Fin L.numComponents) := h ▸ Fin.isEmpty'
  obtain ⟨b, hb⟩ := exists_isGermOf (isInterior_of_boundarylessManifold L)
  obtain ⟨η, hη, hB⟩ := exists_pos_forall_isBandFamily hb.1
  rw [linkClass_eq_germClass hb]
  refine germClass_eq hb.1 hη (hB η hη le_rfl) ∅ ?_
  ext x
  simp only [FramedLink.coe_empty, mem_empty_iff_false, bandSet, mem_ofPred_eq, false_iff]
  rintro ⟨i, -⟩
  exact isEmptyElim i

end Skein.OtherBridge

end
