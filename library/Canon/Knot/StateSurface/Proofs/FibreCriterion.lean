/-
The fibre criterion for all-A state surfaces.
-/
import Canon.Knot.StateSurface.Proofs.CodeBridge
import Canon.Knot.StateSurface.Proofs.Exterior
import Canon.Knot.StateSurface.Proofs.FibreCrossingless
import Canon.Knot.StateSurface.Proofs.FibreFromSides
import Canon.Knot.StateSurface.Proofs.FibrePush
import Canon.Knot.StateSurface.Proofs.FibreSides
import Canon.Knot.StateSurface.Proofs.FibreTracks
import Canon.Knot.StateSurface.Proofs.FibreTree
import Canon.Knot.StateSurface.Proofs.Flat
import Canon.Knot.StateSurface.Proofs.Injective.Space
import Canon.Knot.StateSurface.Proofs.Model.Exterior
import Canon.Knot.StateSurface.Proofs.SurfaceConnected
import Canon.Knot.StateSurface.Statements
import Canon.Lemmas.SkeinStructure.StateSurface.ExteriorManifold
import Canon.Lemmas.SkeinStructure.StateSurface.ExteriorTransfer
import Canon.Lemmas.SkeinStructure.StateSurface.ComplementConnected
import Canon.Lemmas.SkeinStructure.StateSurface.JonesCoefficient
import Canon.Lemmas.SkeinStructure.StateSurface.SphereTransfer

/-!
# The state surface is a fibre exactly when the penultimate Jones coefficient vanishes

The coefficient vanishes exactly when the reduced state graph is a tree.  For a tree the exterior
fibres with the surface for a fibre; for a graph with a cycle the loops round the bands show that
the surface is none.

## Main results

* `SkeinStructure.Fibre.exists_fibration_of_isTree`
* `Knot.jones_coeff_eq_zero_iff_allAStateSurface_fibre_proved`
-/

noncomputable section

open scoped Manifold
open Metric Set Topology

namespace SkeinStructure.Fibre

variable {n : ℕ} {P : Diagram.PD} {o : P.Orientation} {D : Diagram.PlaneDiagram n}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {F : Set (EuclideanSpace ℝ (Fin 3))} {E : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}

/-- The surface meets the boundary of an exterior adapted to it. -/
theorem inter_boundary_nonempty {M : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {A E : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} [Nonempty (Fin n)]
    (h : M.IsExteriorAdaptedTo A E) :
    ((Subtype.val ⁻¹' A : Set E) ∩ TopManifold.boundary 3 E).Nonempty := by
  obtain ⟨ν, u, T, hν, -, hdisj, hu, hE, hrest⟩ := exists_boundaryTori h
  obtain ⟨i⟩ := ‹Nonempty (Fin n)›
  have hmem : ν i (1, (u i 1 : ℂ)) ∈ E :=
    (Tubes.mem_exterior_iff hν hdisj hE i _).2 (Circle.norm_coe _).ge
  refine ⟨⟨_, hmem⟩, (hu i 1 _ (Circle.norm_coe _).le).2
    (by rw [Circle.norm_coe, Complex.ofReal_one, one_mul]), ?_⟩
  rw [Tubes.boundary_exterior hν hdisj hE]
  exact ⟨i, _, Circle.norm_coe _, rfl⟩

/-- Two sides of a surface of space are two sides of its image in the 3-sphere. -/
theorem sides_toSphere {U : Bool → Set (EuclideanSpace ℝ (Fin 3))} (hU : ∀ κ, IsOpen (U κ))
    (hdis : Disjoint (U true) (U false))
    (hN : ∀ x ∈ F \ L.carrier, ∃ N ∈ 𝓝 x, N \ F ⊆ U true ∪ U false)
    (hboth : ∀ x ∈ F \ L.carrier, ∀ κ, x ∈ closure (U κ)) :
    (∀ κ, IsOpen (Knot.stereoInv '' U κ)) ∧
      Disjoint (Knot.stereoInv '' U true) (Knot.stereoInv '' U false) ∧
      (∀ x ∈ Knot.stereoInv '' F \ L.toSphere.carrier, ∃ N ∈ 𝓝 x,
        N \ Knot.stereoInv '' F ⊆ Knot.stereoInv '' U true ∪ Knot.stereoInv '' U false) ∧
      ∀ x ∈ Knot.stereoInv '' F \ L.toSphere.carrier,
        x ∈ closure (Knot.stereoInv '' U true) ∧ x ∈ closure (Knot.stereoInv '' U false) := by
  have hf := Knot.isOpenEmbedding_stereoInv
  have hpre : ∀ x ∈ Knot.stereoInv '' F \ L.toSphere.carrier,
      ∃ y ∈ F \ L.carrier, Knot.stereoInv y = x := by
    rw [Knot.Link.carrier_toSphere, ← image_sdiff Knot.stereoInv_injective]
    exact fun x hx => hx
  refine ⟨fun κ => hf.isOpenMap _ (hU κ), disjoint_image_of_injective hf.injective hdis,
    fun x hx => ?_, fun x hx => ?_⟩ <;> obtain ⟨y, hy, rfl⟩ := hpre x hx
  · obtain ⟨N, hN', hNU⟩ := hN y hy
    refine ⟨_, hf.isOpenMap.image_mem_nhds hN', ?_⟩
    rw [← image_sdiff Knot.stereoInv_injective, ← image_union]
    exact image_mono hNU
  · exact ⟨image_closure_subset_closure_image hf.continuous ⟨y, hboth y hy true, rfl⟩,
      image_closure_subset_closure_image hf.continuous ⟨y, hboth y hy false, rfl⟩⟩

/-- For a tree the exterior fibres over the circle with the surface for a fibre. -/
theorem exists_fibration_of_isTree (hc : P.IsConnected) (hA : P.IsAAdequate)
    (hP : P.Presents o D) (hF : D.IsAllAStateSurface L F)
    (hE : L.toSphere.IsExteriorAdaptedTo (Knot.stereoInv '' F) E)
    (hT : (SkeinStructure.StateGraph.circleGraph P fun _ => false).IsTree) :
    ∃ p : C(E, Circle), (∀ z, ∃ e : Bundle.Trivialization (p ⁻¹' {z}) p, z ∈ e.baseSet) ∧
      p ⁻¹' {1} = (Subtype.val ⁻¹' (Knot.stereoInv '' F) : Set E) := by
  have hflat := StateSurface.exists_sideChart_allAStateSurface hF hE
  by_cases hn : P.numCrossings = 0
  · exact exists_fibration_of_crossingless hP hc hn hF hE hflat
  have := StateSurface.nonempty_fin_of_presents hP hc
  have hclosed : IsClosed (Knot.stereoInv '' F) :=
    ((StateSurface.isCompact_allAStateSurface hF).image
      Knot.contMDiff_stereoInv.continuous).isClosed
  obtain ⟨U, hU, hdis, hN, hboth, hsurj⟩ : ∃ U : Bool → Set (EuclideanSpace ℝ (Fin 3)),
      (∀ κ, IsOpen (U κ)) ∧ Disjoint (U true) (U false) ∧
      (∀ x ∈ F \ L.carrier, ∃ N ∈ 𝓝 x, N \ F ⊆ U true ∪ U false) ∧
      (∀ x ∈ F \ L.carrier, ∀ κ, x ∈ closure (U κ)) ∧
      ∀ κ, ∃ z₀ : StateSurface.Track (Knot.stereoInv '' F) L.toSphere.carrier
          (Knot.stereoInv '' U κ),
        Function.Surjective (FundamentalGroup.map (StateSurface.Track.top _ _ _) z₀) := by
    obtain ⟨V, ⟨d⟩⟩ := StateSurface.nonempty_drawing hP hF
    obtain ⟨k, U, hk, hb, hs, hU, hdis, hN, hboth, hband⟩ :=
      d.exists_surfaceSides hP hc hn hA hT hF
    exact ⟨U, hU, hdis, hN, hboth,
      d.exists_surjective_map_top hc hn hA hT hF hk hb hs hU hdis hN hband⟩
  obtain ⟨hU', hdis', hN', hboth'⟩ := sides_toSphere hU hdis hN hboth
  refine exists_fibration_of_sides hE (isTopologicalManifold_exterior hE) hclosed hflat
    (inter_boundary_nonempty hE) (StateSurface.isPathConnected_diff_carrier hP hc hF).2
    (StateSurface.injective_map_toSphere L
      (StateSurface.injective_map_diff_carrier hP hc hn hA hF)) (hU' true) (hU' false) hdis' hN'
    hboth' (StateSurface.isPathConnected_compl_stereoInv_surface hF) ?_
  rintro _ (rfl | rfl)
  · obtain ⟨z₀, hz₀⟩ := hsurj true
    exact StateSurface.exists_pushedLoops_of_surjective (hU' true) (hU' false) hdis' hN' z₀ hz₀
  · obtain ⟨z₀, hz₀⟩ := hsurj false
    exact StateSurface.exists_pushedLoops_of_surjective (hU' false) (hU' true) hdis'.symm
      (fun x hx => (hN' x hx).imp fun N h => ⟨h.1, h.2.trans (union_comm _ _).subset⟩) z₀ hz₀

end SkeinStructure.Fibre

-- The statement is elaborated with `ℝ³` charted over itself, as without `TopCat.of.chartedSpace`.
attribute [local instance 2000] chartedSpaceSelf

namespace Knot

/-- **The vanishing of the next-to-lowest Jones coefficient detects the state surface as a
fibre**, proved.

Route: Futer, Kalfagianni and Purcell, from two results.  The lemma on stable coefficients
(Lickorish, Dasbach and Lin) is, for the Jones polynomial,
`SkeinStructure.StateGraph.exists_jones_coefficients` and
`SkeinStructure.StateGraph.coeff_jones_add_two_eq_zero_iff`, read off the bracket state sum.  The
theorem that the surface is a fibre exactly when the reduced graph is a tree is
`SkeinStructure.Fibre.exists_fibration_of_isTree` and
`SkeinStructure.StateSurface.isTree_reducedStateGraph_of_fibre`.  It uses that the surface over a
tree has two sides, `SkeinStructure.StateSurface.Drawing.exists_surfaceSides`, and that state
surfaces are essential, here injectivity on fundamental groups,
`SkeinStructure.StateSurface.injective_map_diff_carrier`.

Departures: there is no polyhedral decomposition.  For a tree, both push-offs are shown to be onto
the fundamental group of the complement
(`SkeinStructure.StateSurface.Drawing.exists_surjective_map_top`), in place of the lemma on
spanning discs, and `SkeinStructure.Fibre.exists_fibration_of_adapted` recognises the fibre.  For a
fibre, linked bands replace the lemma on rectangles in white faces: a cycle of the graph would give
a loop off the surface whose Dehn labels are not those of a loop of the surface, against the exact
sequence of the fibration.  The drawing with an adapted exterior is
`SkeinStructure.StateSurface.exists_adapted_drawing`. -/
theorem jones_coeff_eq_zero_iff_allAStateSurface_fibre_proved {n : ℕ}
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (P : Diagram.PD) (o : P.Orientation) (hK : P.IsDiagramOfSphere o K) (hc : P.IsConnected)
    (hA : P.IsAAdequate) :
    (∃ k : ℤ, IsLeast {j | (LinkPoly.jones P o).coeff j ≠ 0} k) ∧
    (∃ (D : Diagram.PlaneDiagram n)
        (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
        (F : Set (EuclideanSpace ℝ (Fin 3)))
        (E : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
      K.IsotopicB L.toSphere ∧ P.Presents o D ∧ D.IsAllAStateSurface L F ∧
        L.toSphere.IsExteriorAdaptedTo (stereoInv '' F) E) ∧
    ∀ (k : ℤ), IsLeast {j | (LinkPoly.jones P o).coeff j ≠ 0} k →
      ∀ (D : Diagram.PlaneDiagram n)
        (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
        (F : Set (EuclideanSpace ℝ (Fin 3))) (E : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
        P.Presents o D → D.IsAllAStateSurface L F →
          L.toSphere.IsExteriorAdaptedTo (stereoInv '' F) E →
            ((LinkPoly.jones P o).coeff (k + 2) = 0 ↔
              ∃ p : C(E, Circle),
                (∀ z : Circle, ∃ e : Bundle.Trivialization (p ⁻¹' {z}) p, z ∈ e.baseSet) ∧
                ∃ z : Circle,
                  AmbientIsotopic (Subtype.val ⁻¹' (stereoInv '' F) : Set E) (p ⁻¹' {z})) := by
  obtain ⟨ε, k₀, -, hk₀, -⟩ := SkeinStructure.StateGraph.exists_jones_coefficients o hc hA
  refine ⟨⟨k₀, hk₀⟩, SkeinStructure.StateSurface.exists_adapted_drawing K hK,
    fun k hk D L F E hP hF hE => ?_⟩
  rw [SkeinStructure.StateGraph.coeff_jones_add_two_eq_zero_iff o hc hA hk]
  constructor
  · intro hT
    obtain ⟨p, hp, hp1⟩ := SkeinStructure.Fibre.exists_fibration_of_isTree hc hA hP hF hE hT
    exact ⟨p, hp, 1, hp1 ▸ AmbientIsotopic.refl _⟩
  · rintro ⟨p, hp, z, hz⟩
    exact SkeinStructure.StateSurface.isTree_reducedStateGraph_of_fibre hP hF hc hA hE hp hz

end Knot
