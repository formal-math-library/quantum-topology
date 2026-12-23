/-
The guts of every cut exterior of an adequate diagram.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Assembly.AllSurfaces
import Canon.Knot.StateSurfaceGuts.Proofs.Assembly.BoundaryLoops
import Canon.Knot.StateSurfaceGuts.Proofs.Assembly.Crossingless
import Canon.Knot.StateSurfaceGuts.Proofs.Assembly.SurfaceUniqueness
import Canon.Knot.StateSurfaceGuts.Proofs.Model.BundleModel

/-!
# The guts of every cut exterior of a diagram

Let a connected `A`-adequate diagram have `v` all-`A` state circles and `e'` edges in the reduced
state graph, `v ≤ e'`.  In one drawing the interval bundle part of the characteristic submanifold is
counted by the upper polyhedron, which gives the guts.  Homeomorphisms of space and of the cut
exteriors carry the result to every all-`A` state surface and every exterior adapted to it.

## Main result

* `StatementNotions.StateSurfaceGuts.negEulerCharacteristic_guts_add_eq`: `χ₋(guts) + ‖E_c‖ = e' - v`.
-/

open scoped Manifold
open Metric Set AlgebraicTopology Manifold3 Knot SkeinStructure.Guts

noncomputable section

-- so that the charts of `EuclideanSpace` are the model space itself, as in the statements
attribute [local instance 2000] chartedSpaceSelf

namespace StatementNotions.StateSurfaceGuts

variable {n : ℕ} {P : Diagram.PD} {o : P.Orientation} {D : Diagram.PlaneDiagram n}

/-- Every all-`A` state surface has adapted exteriors in each neighbourhood of its link. -/
theorem exists_isExteriorAdaptedTo_of_isAllAStateSurface
    {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {F : Set (EuclideanSpace ℝ (Fin 3))} (hF : D.IsAllAStateSurface L F)
    (U : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (hU : IsOpen U)
    (hLU : L.toSphere.carrier ⊆ U) :
    ∃ E, L.toSphere.IsExteriorAdaptedTo (stereoInv '' F) E ∧ Eᶜ ⊆ U := by
  obtain ⟨L₀, F₀, hF₀, hall⟩ := SkeinStructure.StateSurface.exists_adapted_surface D
  obtain ⟨E₀, hE₀, -⟩ := hall univ isOpen_univ (subset_univ _)
  obtain ⟨h, hhF, hhL⟩ := exists_homeomorph_allAStateSurface hF₀ hF
  obtain ⟨Ψ, hΨ, -⟩ := exists_homeomorph_sphere_stereoInv h
  have himg : ∀ s, Ψ '' (stereoInv '' s) = stereoInv '' (h '' s) := fun s => by
    simp only [image_image, hΨ]
  have hE := isExteriorAdaptedTo_image (L' := L.toSphere) Ψ
    (by rw [Link.carrier_toSphere, Link.carrier_toSphere, himg, hhL]) hE₀
  rw [himg, hhF] at hE
  exact SkeinStructure.StateSurface.exists_isExteriorAdaptedTo_compl_subset hE hU hLU

/-- **The guts of every cut exterior of a diagram.** Every exterior adapted to an all-`A` state
surface of the diagram can be cut, the cut exterior has a characteristic submanifold, and
`χ₋(guts) + ‖E_c‖ = e' - v` if `v ≤ e'`. -/
theorem negEulerCharacteristic_guts_add_eq (hD : P.Presents o D) (hc : P.IsConnected)
    (hA : P.IsAAdequate)
    (hvc : P.numCrossings = 0 ∨
      Nat.card (P.Circle fun _ : Fin P.numCrossings => false) ≤ P.numCrossings)
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (F : Set (EuclideanSpace ℝ (Fin 3))) (E : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (hF : D.IsAllAStateSurface L F) (hE : L.toSphere.IsExteriorAdaptedTo (stereoInv '' F) E) :
    (∃ (X : Type) (_ : TopologicalSpace X) (π : X → E),
      IsCutAlongSurface (Subtype.val ⁻¹' (stereoInv '' F)) π) ∧
    ∀ (X : Type) [TopologicalSpace X] (π : X → E),
      IsCutAlongSurface (Subtype.val ⁻¹' (stereoInv '' F)) π →
        (∃ C, IsCharacteristicSubmanifold (π ⁻¹' (Subtype.val ⁻¹' (stereoInv '' F))) C) ∧
        ∀ (C : Set X)
          (hC : IsCharacteristicSubmanifold (π ⁻¹' (Subtype.val ⁻¹' (stereoInv '' F))) C),
          Nat.card (P.Circle fun _ : Fin P.numCrossings => false) ≤
              (P.reducedStateGraph fun _ : Fin P.numCrossings => false).edgeSet.ncard →
            (negEulerCharacteristic ↥(guts hC) : ℤ) + FurtherTheory.complexDiscNumber P =
              (P.reducedStateGraph fun _ : Fin P.numCrossings => false).edgeSet.ncard -
                Nat.card (P.Circle fun _ : Fin P.numCrossings => false) := by
  set v := Nat.card (P.Circle fun _ : Fin P.numCrossings => false)
  set e := (P.reducedStateGraph fun _ : Fin P.numCrossings => false).edgeSet.ncard with he
  rcases hvc with h0 | hvc
  · obtain ⟨L₀, F₀, hF₀, hU⟩ := exists_drawing_of_crossingless hD hc hA h0
    obtain ⟨E₀, hE₀, -, ⟨X₀, _, π₀, hπ₀⟩, hall⟩ := hU univ isOpen_univ (subset_univ _)
    obtain ⟨hpair, hprism⟩ := hall X₀ π₀ hπ₀
    refine guts_of_guts hD hc hA hF₀ (fun L' F' hF' => exists_homeomorph_allAStateSurface hF₀ hF')
      hE₀ hπ₀ (Q := fun m => v ≤ e → (m : ℤ) + FurtherTheory.complexDiscNumber P = e - v)
      (exists_isCharacteristicSubmanifold_of_isPrism hpair hprism) (fun C hC hle => ?_) L F E hF hE
    -- without crossings the reduced state graph has no edge
    have hv := LinkPoly.one_le_numCircles P hc.crossing_or_loop fun _ => false
    have hn : v = P.numCircles fun _ : P.Crossing => false := P.natCard_circle_eq_numCircles _
    have h : (P.reducedStateGraph fun _ : Fin P.numCrossings => false).edgeSet = ∅ :=
      eq_empty_of_forall_notMem fun a ha => by
        obtain ⟨-, -, -, c, -⟩ := Graph.exists_isLink_of_mem_edgeSet ha
        exact (Fin.cast h0 c).elim0
    rw [he, h, ncard_empty] at hle
    omega
  obtain ⟨L₀, F₀, hF₀, hU⟩ := FurtherTheory.exists_bundleModel P o hc hA D hD hvc
  obtain ⟨E₀, hE₀, -, ⟨X₀, _, π₀, hπ₀⟩, hall⟩ := hU univ isOpen_univ (subset_univ _)
  obtain ⟨hX, ⟨m, Ds, hDs⟩, hχ, hex, hb⟩ := hall X₀ π₀ hπ₀
  refine guts_of_guts hD hc hA hF₀ (fun L' F' hF' => exists_homeomorph_allAStateSurface hF₀ hF')
    hE₀ hπ₀ (Q := fun m => v ≤ e → (m : ℤ) + FurtherTheory.complexDiscNumber P = e - v)
    hex (fun C hC hle => ?_) L F E hF hE
  have : T2Space X₀ := hπ₀.2.1.2.1
  have := hX.connectedSpace
  have hm := Ds.zero_lt_of_eulerCharacteristic_nonpos (by omega)
  have h := hb hle C hC
  rw [negEulerCharacteristic_guts_eq hC (Ds.exists_loop_boundary hX hDs hm), hχ]
  linarith

end StatementNotions.StateSurfaceGuts

end
