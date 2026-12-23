/-
The circles of a pointed diagram on an abstract surface are two crossing families of curves.
-/
import Canon.FloerAnalysis.Diagram
import Canon.Lemmas.FloerAnalysis.HAT.Generators
import Canon.Lemmas.HeegaardFloer.SmoothCircle
import Canon.Lemmas.HeegaardFloer.SmoothEmbedding

/-!
# The curves of a pointed diagram

The smoothly embedded, pairwise disjoint circles of each family of a pointed diagram form a
family of closed curves with non-vanishing velocity, the two families cross, the basepoints lie
off them, and so the two tori meet in finitely many points.

## Main results

* `FloerAnalysis.PointedDiagram.isCurveFamily_lower`, `isCurveFamily_upper`, `crosses`.
* `FloerAnalysis.PointedDiagram.finite_generator`: there are finitely many generators.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer

namespace FloerAnalysis.PointedDiagram

variable (D : PointedDiagram)

/-- A family of smoothly embedded pairwise disjoint circles of the surface is a curve family. -/
theorem isCurveFamily_of_isSmoothEmbedding {c : Fin D.d → Circle → D.Surface}
    (hc : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c i))
    (hd : Pairwise fun i j => Disjoint (range (c i)) (range (c j))) :
    CurveFamily.IsCurveFamily c := by
  have := SmoothEmbedding.isManifold_real D.Surface
  have hs := fun i => SmoothEmbedding.contMDiff_and_deriv_ne_zero_of_isSmoothEmbedding_comp
    (ι := (id : D.Surface → D.Surface)) Topology.IsEmbedding.id contMDiff_id
    (fun x => by rw [mfderiv_id]; exact Function.injective_id) (α := c i) (fun _ => rfl) (hc i)
  exact ⟨fun i => (hc i).isEmbedding.injective, hd,
    fun i => (hs i).1.of_le (WithTop.coe_le_coe.2 le_top), fun i => (hs i).2⟩

/-- The lower circles form a curve family. -/
theorem isCurveFamily_lower : CurveFamily.IsCurveFamily D.lower :=
  D.isCurveFamily_of_isSmoothEmbedding D.lower_isSmoothEmbedding D.lower_disjoint

/-- The upper circles form a curve family. -/
theorem isCurveFamily_upper : CurveFamily.IsCurveFamily D.upper :=
  D.isCurveFamily_of_isSmoothEmbedding D.upper_isSmoothEmbedding D.upper_disjoint

/-- The lower and the upper circles cross. -/
theorem crosses : CurveFamily.Crosses D.lower D.upper :=
  D.transverse

/-- The basepoints lie off every circle. -/
theorem w_notMem_circle (m : Fin D.k) (i : Fin D.d) :
    D.w m ∉ range (D.lower i) ∧ D.w m ∉ range (D.upper i) :=
  ⟨fun h => D.w_notMem m (Or.inl (mem_iUnion.2 ⟨i, h⟩)),
    fun h => D.w_notMem m (Or.inr (mem_iUnion.2 ⟨i, h⟩))⟩

/-- Each lower and each upper circle is closed. -/
theorem isClosed_circles (i : Fin D.d) :
    IsClosed (range (D.lower i)) ∧ IsClosed (range (D.upper i)) :=
  ⟨(isCompact_range (D.isCurveFamily_lower.continuous i)).isClosed,
    (isCompact_range (D.isCurveFamily_upper.continuous i)).isClosed⟩

/-- There are finitely many generators. -/
theorem finite_generator : Finite D.Generator :=
  (FloerAnalysis.finite_generators D.isCurveFamily_lower D.isCurveFamily_upper
    D.crosses).to_subtype

end FloerAnalysis.PointedDiagram
