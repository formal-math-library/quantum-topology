/-
Isotopies of the plane between drawn links, seen in the mirror.
-/
import Canon.Bridge.Proofs.KhRTwo.PlanarArcs
import Canon.Bridge.Proofs.Knot.Movie.PlanarStretch
import Canon.FoamCategories.Ball.Proofs.LocalMaps
import Canon.Lemmas.FloerLinks.EventValues.Proofs.Traced
import Canon.Lemmas.FloerLinks.TraceMatching.Proofs.Unique

/-!
# Isotopies of the plane between drawn links, seen in the mirror

A cobordism traced by links that one diagram draws under an isotopy of the plane is, in the mirror,
in general position at all times.  So it relabels the record of the mirror image, and the crossings
and the arcs go where the isotopy carries them.

## Main results

* `KhRTwo.exists_relabelling`: the relabelling.
-/

noncomputable section

open Set FoamCat
open scoped Manifold ContDiff
open FurtherProofs.LasagnaAlgebra (mirrorCobordism)

namespace KhRTwo

variable {X Y : DrawnLink} {E : Knot.LinkCobordism X.link Y.link}
  {Φ : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) X.numComponents}

/-- The mirror image of a traced cobordism is traced by the mirrored links. -/
theorem mem_mirrorCobordism_iff (hE : IsTracedBy X Y E Φ) {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1)
    (x : EuclideanSpace ℝ (Fin 3)) :
    (x, σ) ∈ (mirrorCobordism E).carrier ↔ x ∈ (Φ σ).mirror.carrier := by
  rw [FurtherProofs.LasagnaAlgebra.mem_mirrorCobordism, hE.2 σ hσ]
  exact (FurtherProofs.LasagnaAlgebra.mem_carrier_mirror _ _).symm

/-- Where the links have regular projections the mirrored picture is in general position. -/
theorem isGenericOver_mirrorCobordism (hE : IsTracedBy X Y E Φ) {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1)
    {P : Diagram.PlaneDiagram X.numComponents} (hP : P.IsProjectionOf (Φ σ)) :
    (mirrorCobordism E).toSlab.IsGenericOver σ univ := by
  obtain ⟨Q, hQ⟩ := X.draws.2.1
  obtain ⟨R, hR⟩ := Y.draws.2.1
  obtain ⟨D, h, hD, hA, hd⟩ := FloerLinks.Picture.exists_drawnLink_of_isProjectionOf hQ.mirror
  obtain ⟨D', h', hD', hA', hd'⟩ :=
    FloerLinks.Picture.exists_drawnLink_of_isProjectionOf hR.mirror
  exact FloerLinks.EventValues.isGenericOver_of_isProjectionOf (X := ⟨D, hD, hA, _, _, h, hd⟩)
    (Y := ⟨D', hD', hA', _, _, h', hd'⟩) (E := mirrorCobordism E) (Φ := fun t => (Φ t).mirror)
    ⟨fun i => Knot.mirrorMap.contDiff.comp (hE.1 i), fun t ht x => mem_mirrorCobordism_iff hE ht x⟩
    hσ hP.mirror

variable {H : ℝ → (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}

/-- A relabelling of the records of the mirror images along an isotopy of the plane. -/
theorem exists_relabelling (hE : IsTracedBy X Y E Φ)
    (hH : Continuous fun p : ℝ × (ℝ × ℝ) => H p.1 p.2)
    (hdraw : ∀ t ∈ Icc (0 : ℝ) 1, Draws X.diagram (Φ t) (H t))
    (h0 : EqOn (H 0) X.chart (diagramSupport X.diagram)) :
    ∃ M : (mirrorDrawn X).diagram.Relabelling (mirrorDrawn Y).diagram,
      (mirrorCobordism E).toSlab.IsPlanarIsotopyPiece 0 1 (mirrorDrawn X).drawing
        (mirrorDrawn Y).drawing M ∧
      (∀ c p, Placement.IsCrossPoint X.diagram c p → ∀ x,
        (mirrorDrawn X).drawing.crossingPoint x = X.chart p →
          (mirrorDrawn Y).drawing.crossingPoint (M.crossing x) = H 1 p) ∧
      ∀ p ∈ plainSupport X.diagram, ∀ q, IsOver (mirrorDrawn X) q (X.chart p) →
        IsOver (mirrorDrawn Y) (M.point q) (H 1 p) := by
  obtain ⟨M, hM⟩ := Canon.LinkCobordism.exists_isPlanarIsotopyPiece_of_isGenericOver one_pos
    subset_rfl (fun τ hτ => isGenericOver_mirrorCobordism hE hτ (hdraw τ hτ).2.1.choose_spec)
    (mirrorDrawn X).drawing (mirrorDrawn Y).drawing (mirrorCobordism E).toSlab.slice_zero
    (mirrorCobordism E).toSlab.slice_one
  have hpath : ∀ p, ContinuousOn (fun t => H t p) (Icc 0 1) := fun p =>
    (hH.comp (continuous_id.prodMk continuous_const)).continuousOn
  have hmem : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ x, (x, σ) ∈ (mirrorCobordism E).toSlab.carrier ↔
      Knot.mirrorMap x ∈ (Φ σ).carrier := fun σ hσ x =>
    (⟨fun h => h.1, fun h => ⟨h, hσ.1, hσ.2⟩⟩ : _ ↔ (x, σ) ∈ (mirrorCobordism E).carrier).trans
      (hE.2 σ hσ _)
  refine ⟨M, hM, fun c p hp x hx => ?_, fun p hp q hq => ?_⟩
  · refine crossingPoint_of_path hM (hpath p) (fun σ hσ => ?_)
      (hx.trans (h0 (mem_iUnion.2 ⟨_, hp.1⟩)).symm)
    obtain ⟨y, hy, z, hz, hne, ey, ez⟩ := Placement.isDouble_crossPoint (hdraw σ hσ) hp
    refine ⟨Knot.mirrorMap y, Knot.mirrorMap z, (hmem σ hσ _).2 ?_, (hmem σ hσ _).2 ?_,
      fun h => hne (Knot.mirrorMap.injective h), ey, ez⟩
    · rwa [FurtherProofs.LasagnaAlgebra.mirrorMap_mirrorMap]
    · rwa [FurtherProofs.LasagnaAlgebra.mirrorMap_mirrorMap]
  · refine isOver_of_path hM (hpath p) (fun σ hσ => ?_) ?_
    · obtain ⟨hp', hfree⟩ := FloerLinks.TraceMatching.plainSupport_subset_freeSupport hp
      obtain ⟨y, hy, ey⟩ := (Placement.image_support (hdraw σ hσ)).subset (mem_image_of_mem _ hp')
      refine ⟨Knot.mirrorMap y, ⟨(hmem σ hσ _).2 ?_, ey⟩, fun z ⟨hz, ez⟩ => ?_⟩
      · rwa [FurtherProofs.LasagnaAlgebra.mirrorMap_mirrorMap]
      by_contra hne
      obtain ⟨c, hc⟩ := Placement.exists_crossPoint_of_double (hdraw σ hσ) hy ((hmem σ hσ z).1 hz)
        (fun h => hne (by rw [h, FurtherProofs.LasagnaAlgebra.mirrorMap_mirrorMap]))
        (ey.trans ez.symm)
      rw [ey, Homeomorph.symm_apply_apply] at hc
      exact hfree c hc
    · show IsOver _ q (H 0 p)
      rwa [h0 (FloerLinks.TraceMatching.plainSupport_subset_freeSupport hp).1]

end KhRTwo

end
