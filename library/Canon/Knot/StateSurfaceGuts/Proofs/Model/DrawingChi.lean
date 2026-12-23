/-
The Euler characteristic of the exterior of an adequate diagram cut along its all-A surface.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Model.DrawingPared
import Canon.Lemmas.Covering.PullbackAlong
import Canon.Lemmas.SkeinStructure.Guts.EulerAnnuli
import Canon.Lemmas.TopManifold.EulerBoundary

/-!
# The Euler characteristic of the cut-open exterior

The part over the surface is a double covering of it and so has twice the Euler characteristic of
the state graph. With the annuli of the parabolic locus it makes the boundary, whose Euler
characteristic is twice that of the cut-open exterior.

## Main results

* `SkeinStructure.StateSurface.exists_eulerCharacteristic_preimage_exterior`
* `SkeinStructure.StateSurface.eulerCharacteristic_cut_exterior`
-/

open scoped Manifold unitInterval
open Set Metric Topology AlgebraicTopology

noncomputable section

namespace SkeinStructure.StateSurface

variable {n : ℕ} {P : Diagram.PD} {o : P.Orientation} {D : Diagram.PlaneDiagram n}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {F : Set (EuclideanSpace ℝ (Fin 3))} {E : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {X : Type} [TopologicalSpace X] {π : X → E}

/-- The part of the cut-open exterior over the surface has twice the Euler characteristic of the
state graph. -/
theorem exists_eulerCharacteristic_preimage_exterior (hD : P.Presents o D) (hc : P.IsConnected)
    (hA : P.IsAAdequate) (hF : D.IsAllAStateSurface L F)
    (hE : L.toSphere.IsExteriorAdaptedTo (Knot.stereoInv '' F) E)
    (hπ : Manifold3.IsCutAlongSurface (Subtype.val ⁻¹' (Knot.stereoInv '' F)) π) :
    ∃ M, IsHomologyFinite ↥(π ⁻¹' (Subtype.val ⁻¹' (Knot.stereoInv '' F))) M ∧
      eulerCharacteristic ↥(π ⁻¹' (Subtype.val ⁻¹' (Knot.stereoInv '' F))) =
        2 * ((Nat.card (P.Circle fun _ : Fin P.numCrossings => false) : ℤ) - P.numCrossings) := by
  have := (isTopologicalManifold_exterior hE).t2Space
  set S : Set E := Subtype.val ⁻¹' (Knot.stereoInv '' F)
  have hq := Manifold3.IsCutAlongSurface.isCoveringMap_preimage
    (isClosed_exterior_allAStateSurface hF) hπ
  obtain ⟨r, j, K, hrj, h0, h1, hfix⟩ := exists_deformation_exterior hE
  obtain ⟨e⟩ := GraphEuler.nonempty_homotopyEquiv_pullback hq r j K hrj h0 h1 hfix
  have hfib : ∀ y, Nat.card ((fun z : {z : _ × ↥(π ⁻¹' S) // r z.1 = S.restrictPreimage π z.2} =>
      z.1.1) ⁻¹' {y}) = 2 := fun y => by
    rw [← hπ.2.2.2.2.2.2.1 _ (r y).2, ← Nat.card_coe_set_eq]
    exact Nat.card_congr
      { toFun := fun z => ⟨z.1.1.2, congrArg Subtype.val
          (z.1.2.symm.trans (congrArg r (show z.1.1.1 = y from z.2)))⟩
        invFun := fun x => ⟨⟨(y, ⟨x, by
          show π x ∈ S
          rw [show π x = ↑(r y) from x.2]
          exact (r y).2⟩), Subtype.ext x.2.symm⟩, rfl⟩
        left_inv := fun z => Subtype.ext (Subtype.ext (Prod.ext z.2.symm rfl))
        right_inv := fun x => rfl }
  obtain ⟨M, h2, h3⟩ := exists_eulerCharacteristic_covering_surface hD hc hA hF
    (hq.pullback_fst r.continuous) hfib two_ne_zero
  exact ⟨M, h2.of_homotopyEquiv e.symm,
    (eulerCharacteristic_eq_of_homotopyEquiv e.symm).trans (h3.trans (by norm_num))⟩

/-- **The Euler characteristic of the cut-open exterior** is the number of circles of the all-`A`
state less the number of crossings. -/
theorem eulerCharacteristic_cut_exterior (hD : P.Presents o D) (hc : P.IsConnected)
    (hA : P.IsAAdequate) (hF : D.IsAllAStateSurface L F)
    (hE : L.toSphere.IsExteriorAdaptedTo (Knot.stereoInv '' F) E)
    (hπ : Manifold3.IsCutAlongSurface (Subtype.val ⁻¹' (Knot.stereoInv '' F)) π) :
    eulerCharacteristic X =
      (Nat.card (P.Circle fun _ : Fin P.numCrossings => false) : ℤ) - P.numCrossings := by
  obtain ⟨M, hfin, hχ⟩ := exists_eulerCharacteristic_preimage_exterior hD hc hA hF hE hπ
  obtain ⟨ν, u, T, hν, -, hdisj, -, hEeq, hT, hTinj, hgraph⟩ := exists_boundaryTori hE
  have hM := isTopologicalManifold_exterior hE
  have := hM.t2Space
  have := compactSpace_exterior hE
  have := nonempty_fin_of_presents hD hc
  have hB : TopManifold.boundary 3 E = ⋃ i, range (T i) :=
    Tubes.boundary_eq_iUnion_range hν hdisj hEeq hT
  set S : Set E := Subtype.val ⁻¹' (Knot.stereoInv '' F)
  have hS : IsClosed S := isClosed_exterior_allAStateSurface hF
  have hflat := exists_sideChart_allAStateSurface hF hE
  obtain ⟨A, hA', hAr, hAd, -, hAP⟩ :=
    Guts.exists_parabolicAnnuli hM hS hflat hπ T u hTinj hB hgraph
  obtain ⟨hcpt, hX, hcont, -, -, -, -, -⟩ := id hπ
  have := hX.2.1
  have hbd : TopManifold.boundary 3 X = π ⁻¹' S ∪ ⋃ i, range (A i) := by
    simp only [boundary_eq_of_isCutAlongSurface hM hS hflat hπ, hB, preimage_iUnion, hAr]
  let B : Fin n → C(Circle × I, ↥(TopManifold.boundary 3 X)) := fun i =>
    ⟨fun p => ⟨A i p, hbd.ge (Or.inr (mem_iUnion.2 ⟨i, p, rfl⟩))⟩,
      (hA' i).continuous.subtype_mk _⟩
  let Q : Set ↥(TopManifold.boundary 3 X) := Subtype.val ⁻¹' (π ⁻¹' S)
  let e : ↥Q ≃ₜ ↥(π ⁻¹' S) :=
    (IsEmbedding.subtypeVal.homeomorphImage Q).trans (Homeomorph.setCongr (by
      rw [image_preimage_eq_inter_range, Subtype.range_coe]
      exact inter_eq_left.2 (hbd.ge.trans' subset_union_left)))
  have h := Guts.eulerCharacteristic_eq_of_annuli
    ((hS.preimage hcont).preimage continuous_subtype_val) B (fun i => (hA' i).codRestrict _ _)
    (fun i j hij => disjoint_left.2 fun x ⟨p, hp⟩ ⟨q, hq⟩ => disjoint_left.1 (hAd hij)
      ⟨p, congrArg Subtype.val hp⟩ ⟨q, congrArg Subtype.val hq⟩)
    (eq_univ_of_forall fun x => (hbd.le x.2).imp id fun hx => by
      obtain ⟨i, p, hp⟩ := mem_iUnion.1 hx
      exact mem_iUnion.2 ⟨i, p, Subtype.ext hp⟩)
    (fun i p => hAP i p) (hfin.of_homeomorph e.symm)
  obtain ⟨μ⟩ := TopManifold.Orientation.nonempty_rOrientation
    (nonempty_orientation_of_isCutAlongSurface hE hπ).some
  have h2 := TopManifold.eulerCharacteristic_boundary_eq_two_mul (d := 2) (by decide) hX μ
  rw [h, eulerCharacteristic_eq_of_homeomorph e, hχ] at h2
  linarith

end SkeinStructure.StateSurface

end
