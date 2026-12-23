/-
How many product discs span the interval bundles of the cut exterior of a diagram.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Assembly.AllSurfaces
import Canon.Knot.StateSurfaceGuts.Proofs.Assembly.SurfaceUniqueness
import Canon.Knot.StateSurfaceGuts.Proofs.Model.BundleModel
import Canon.Knot.StateSurfaceGuts.Proofs.Spanning.Least
import Canon.Knot.StateSurfaceGuts.Proofs.Spanning.Transport

/-!
# The discs that span the interval bundles of a diagram

Let a connected `A`-adequate diagram have `c` crossings, and let its reduced state graph have `e'`
edges and not be a tree.  In every exterior cut along an all-`A` state surface, `c - e' + ‖E_c‖`
essential product discs, and no fewer, cut the interval bundles into prisms and solid tori.  So the
number `‖E_c‖`, found in the upper polyhedron alone, is what cutting the bundles asks for.

Route: Futer–Kalfagianni–Purcell, Theorem 5.14.

## Main result

* `StatementNotions.StateSurfaceGuts.isLeast_card_spans`
-/

open scoped Manifold
open Metric Set AlgebraicTopology Manifold3 Knot SkeinStructure.Guts

noncomputable section

-- so that the charts of `EuclideanSpace` are the model space itself, as in the statements
attribute [local instance 2000] chartedSpaceSelf

namespace StatementNotions.StateSurfaceGuts

variable {n : ℕ} {P : Diagram.PD} {o : P.Orientation} {D : Diagram.PlaneDiagram n}

/-- **The least number of product discs that span the interval bundles** of the cut exterior of a
connected `A`-adequate diagram is `c - e' + ‖E_c‖`. -/
theorem isLeast_card_spans (hD : P.Presents o D) (hc : P.IsConnected) (hA : P.IsAAdequate)
    (hle : Nat.card (P.Circle fun _ : Fin P.numCrossings => false) ≤
      (P.reducedStateGraph fun _ : Fin P.numCrossings => false).edgeSet.ncard)
    {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {F : Set (EuclideanSpace ℝ (Fin 3))} (hF : D.IsAllAStateSurface L F)
    {E : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hE : L.toSphere.IsExteriorAdaptedTo (stereoInv '' F) E) {X : Type} [TopologicalSpace X]
    {π : X → E} (hπ : IsCutAlongSurface (Subtype.val ⁻¹' (stereoInv '' F)) π) {C : Set X}
    (hC : IsCharacteristicSubmanifold (π ⁻¹' (Subtype.val ⁻¹' (stereoInv '' F))) C) :
    IsLeast {k | ∃ 𝓔 : Finset (Set X), Spans (π ⁻¹' (Subtype.val ⁻¹' (stereoInv '' F)))
        (intervalBundlePart (π ⁻¹' (Subtype.val ⁻¹' (stereoInv '' F))) C) 𝓔 ∧ 𝓔.card = k}
      (P.numCrossings - (P.reducedStateGraph fun _ : Fin P.numCrossings => false).edgeSet.ncard +
        FurtherTheory.complexDiscNumber P) := by
  have hec := (SkeinStructure.StateGraph.ncard_edgeSet_reducedStateGraph P).trans_le
    (Finset.card_image_le.trans_eq (Fintype.card_fin _))
  have hvc := hle.trans hec
  obtain ⟨L₀, F₀, hF₀, hU⟩ := FurtherTheory.exists_whiteModel P o hc hA D hD hvc
  obtain ⟨E₀, hE₀, -, ⟨X₀, _, π₀, hπ₀⟩, hall⟩ := hU univ isOpen_univ (subset_univ _)
  obtain ⟨hX, hP, hχ, W, -⟩ := hall X₀ π₀ hπ₀
  have : T2Space X₀ := hπ₀.2.1.2.1
  obtain ⟨h, hhF, hhL⟩ := exists_homeomorph_allAStateSurface hF hF₀
  obtain ⟨e, he⟩ := exists_homeomorph_cut_of_homeomorph hF₀ h hhF hhL hE hE₀ hπ hπ₀
  have hC₀ := isCharacteristicSubmanifold_image e he hP hC
  have hV := P.toLinkDiagram_isPlanar o
  have h := SkeinStructure.Guts.isLeast_card_spans hX hP W.numDiscs_pos W.isPrime W.hasTwoSides
    (fun _ hc' _ => W.isFacial_of_not_subsingleton hV ((P.isAAdequate_toLinkDiagram_iff o).2 hA)
      hc') (by omega) hC₀
    (k := P.numCrossings - (P.reducedStateGraph fun _ : Fin P.numCrossings => false).edgeSet.ncard +
      FurtherTheory.complexDiscNumber P) (by
      rw [W.neg_eulerCharacteristic_intervalBundlePart hX hP hc
        (FurtherTheory.numCrossings_ne_zero hc hvc) hV hA hle hC₀, Nat.cast_add, Nat.cast_sub hec])
  rw [image_intervalBundlePart e he] at h
  simpa only [exists_spans_card_iff e he] using h

end StatementNotions.StateSurfaceGuts

end
