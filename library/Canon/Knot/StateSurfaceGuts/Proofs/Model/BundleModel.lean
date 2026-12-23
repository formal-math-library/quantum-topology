/-
The model of a diagram and the bundle part of its cut exterior.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.BundleCount.WhiteFaces
import Canon.Knot.StateSurfaceGuts.Proofs.Model.DrawingChi
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Plane.Labels
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Plane.Setting
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Plane.SystemExists

/-!
# The model of a diagram

Over a connected adequate diagram there is a drawing of the all-`A` state surface whose cut exterior
is cut into balls by the white faces of the diagram.  So the exterior has a characteristic
submanifold, whose bundle part counts the complex discs of the diagram.

## Main results

* `FurtherTheory.exists_whiteModel`
* `FurtherTheory.exists_bundleModel`
-/

open scoped Manifold
open Set Metric AlgebraicTopology Manifold3 Knot Diagram
open SkeinStructure.Guts SkeinStructure.StateSurface SkeinStructure.StateSurface.BoxSystem

noncomputable section

attribute [local instance 2000] chartedSpaceSelf

namespace FurtherTheory

/-- A connected code with at least as many crossings as circles has a crossing. -/
theorem numCrossings_ne_zero {P : PD} (hc : P.IsConnected)
    (hle : Nat.card (P.Circle fun _ : Fin P.numCrossings => false) ≤ P.numCrossings) :
    P.numCrossings ≠ 0 := fun h0 => by
  rcases hc with ⟨-, hl⟩ | ⟨-, hc⟩
  · have : 0 < Nat.card (P.Circle fun _ : Fin P.numCrossings => false) :=
      Nat.card_pos_iff.2 ⟨⟨P.loopCircle _ ⟨0, by omega⟩⟩, inferInstance⟩
    omega
  · exact Fin.elim0 (h0 ▸ hc.nonempty.some)

/-- **The white faces of the model.**  Over a connected adequate diagram with at least as many
crossings as circles there is a drawing of the all-`A` state surface whose cut exteriors are pared
and have white systems, with their lower balls in the lower polyhedra. -/
theorem exists_whiteModel {n : ℕ} (P : PD) (o : P.Orientation) (hc : P.IsConnected)
    (hA : P.IsAAdequate) (D : PlaneDiagram n) (hD : P.Presents o D)
    (hle : Nat.card (P.Circle fun _ : Fin P.numCrossings => false) ≤ P.numCrossings) :
    ∃ (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
      (F : Set (EuclideanSpace ℝ (Fin 3))) (hF : D.IsAllAStateSurface L F),
      ∀ U : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        IsOpen U → L.toSphere.carrier ⊆ U →
        ∃ (E : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
          (hE : L.toSphere.IsExteriorAdaptedTo (stereoInv '' F) E), Eᶜ ⊆ U ∧
          (∃ (X : Type) (_ : TopologicalSpace X) (π : X → E),
            IsCutAlongSurface (Subtype.val ⁻¹' (stereoInv '' F)) π) ∧
          ∀ (X : Type) [TopologicalSpace X] (π : X → E)
            (hπ : IsCutAlongSurface (Subtype.val ⁻¹' (stereoInv '' F)) π),
            let A := π ⁻¹' (Subtype.val ⁻¹' (stereoInv '' F))
            IsPared A ∧ IsIncompressiblePair A ∧
            eulerCharacteristic X =
              (Nat.card (P.Circle fun _ : Fin P.numCrossings => false) : ℤ) - P.numCrossings ∧
            ∃ W : WhiteSystem P o A, ∀ i, ∃ Lp ∈ Knot.lowerPolyhedra hF hE hπ,
              W.discs.sideBall i (W.down i) ⊆ Lp := by
  obtain ⟨B, S, L, hF, hflat, hbox, hU⟩ := exists_planeSetting D
  refine ⟨L, _, hF, fun U hUo hLU => ?_⟩
  obtain ⟨C⟩ := nonempty_slotCollars S hD hc
  have hn := numCrossings_ne_zero hc hle
  obtain ⟨r, R, E, hr, hE, hEU, hclear, hclear', -, hround, hR, hR', hcol, hcut⟩ := hU U hUo hLU
  refine ⟨E, hE, hEU, hcut, fun X _ π hπ => ?_⟩
  intro A
  have : T2Space X := hπ.2.1.2.1
  have hX := isPared_preimage_exterior hD hc hA hF hE hle hπ
  have hP := isIncompressiblePair_preimage_exterior hD hc hA hF hE hπ
  have hχ := eulerCharacteristic_cut_exterior hD hc hA hF hE hπ
  obtain ⟨-, -, hχ'⟩ := exists_eulerCharacteristic_preimage_exterior hD hc hA hF hE hπ
  obtain ⟨m₀, D₀, face, -, hPS⟩ :=
    B.exists_planeSystem S hD hc hF hE hclear hround hπ hX hr hR hR'
  have hV : (slotCode P o).IsPlanar := P.toLinkDiagram_isPlanar o
  obtain ⟨ν, hν⟩ := C.exists_node hV hn
  obtain ⟨m₁, D₁, slot₁, up₁, -, hL, hup, hsep, hone, hN, hlow, -⟩ :=
    hPS.exists_labels_of_slotCollars hF hE hπ hX hr hR hR' hclear' hclear hround
      (B.frontier_underBody_subset S hr hR (show (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 by norm_num)) hcol hflat
      hbox hD hc hV ((P.isAAdequate_toLinkDiagram_iff o).2 hA) C hν
  obtain ⟨W, hW⟩ := exists_whiteSystem hX hP hc hn hV hA hle hχ hχ' hN hL
    (fun x y h => SimpleGraph.ConnectedComponent.eq.2 (hup x y h)) hsep hone
  exact ⟨hX, hP, hχ, W, fun i => let ⟨l, hl⟩ := hW i; (hlow l).imp fun _ h => ⟨h.1, hl.trans h.2⟩⟩

/-- **The model of a diagram.**  Over a connected adequate diagram with at least as many crossings
as circles there is a drawing of the all-`A` state surface whose cut exterior has a characteristic
submanifold.  When the reduced state graph is no tree, its bundle part counts the complex discs of
the diagram. -/
theorem exists_bundleModel {n : ℕ} (P : PD) (o : P.Orientation) (hc : P.IsConnected)
    (hA : P.IsAAdequate) (D : PlaneDiagram n) (hD : P.Presents o D)
    (hle : Nat.card (P.Circle fun _ : Fin P.numCrossings => false) ≤ P.numCrossings) :
    ∃ (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
      (F : Set (EuclideanSpace ℝ (Fin 3))), D.IsAllAStateSurface L F ∧
      ∀ U : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        IsOpen U → L.toSphere.carrier ⊆ U →
        ∃ E : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
          L.toSphere.IsExteriorAdaptedTo (stereoInv '' F) E ∧ Eᶜ ⊆ U ∧
          (∃ (X : Type) (_ : TopologicalSpace X) (π : X → E),
            IsCutAlongSurface (Subtype.val ⁻¹' (stereoInv '' F)) π) ∧
          ∀ (X : Type) [TopologicalSpace X] (π : X → E),
            IsCutAlongSurface (Subtype.val ⁻¹' (stereoInv '' F)) π →
            let A := π ⁻¹' (Subtype.val ⁻¹' (stereoInv '' F))
            IsPared A ∧ (∃ (m : ℕ) (D : DiscSystem A m), ∀ i, D.sides i ≠ 0) ∧
            eulerCharacteristic X =
              (Nat.card (P.Circle fun _ : Fin P.numCrossings => false) : ℤ) - P.numCrossings ∧
            (∃ C, IsCharacteristicSubmanifold A C) ∧
            (Nat.card (P.Circle fun _ : Fin P.numCrossings => false) ≤
                (P.reducedStateGraph fun _ : Fin P.numCrossings => false).edgeSet.ncard →
              ∀ C, IsCharacteristicSubmanifold A C →
                -eulerCharacteristic ↥(intervalBundlePart A C) =
                  (P.numCrossings : ℤ) -
                      (P.reducedStateGraph fun _ : Fin P.numCrossings => false).edgeSet.ncard +
                    complexDiscNumber P) := by
  obtain ⟨L, F, hF, hU⟩ := exists_whiteModel P o hc hA D hD hle
  refine ⟨L, F, hF, fun U hUo hLU => ?_⟩
  obtain ⟨E, hE, hEU, hcut, hall⟩ := hU U hUo hLU
  refine ⟨E, hE, hEU, hcut, fun X _ π hπ => ?_⟩
  have : T2Space X := hπ.2.1.2.1
  obtain ⟨hX, hP, hχ, W, -⟩ := hall X π hπ
  exact ⟨hX, ⟨_, W.discs, fun i => (two_pos.trans_le (W.isPrime.two_le_sides i)).ne'⟩, hχ,
    W.exists_isCharacteristicSubmanifold hX hP, fun hle' C hC =>
      W.neg_eulerCharacteristic_intervalBundlePart hX hP hc (numCrossings_ne_zero hc hle)
        (P.toLinkDiagram_isPlanar o) hA hle' hC⟩

end FurtherTheory

end
