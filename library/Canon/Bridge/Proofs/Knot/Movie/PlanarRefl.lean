/-
The product cobordism is a planar isotopy from a frame to itself.
-/
import Canon.Bridge.Proofs.Knot.Movie.Isotopy
import Canon.Bridge.Proofs.Knot.Movie.Exist.SameFrames
import Canon.Lemmas.Knot.Cobordism.Isotopy

/-!
# Products as planar isotopies

The constant family of links carries every dart of a frame to itself only, so the product
cobordism is a planar isotopy of the frame to itself and an elementary cobordism of a step shows
the step.

## Main results

* `Knot.Frame.carriesDart_self_iff`, `Knot.Frame.isPlanarIsotopy_cylinder_self`,
  `Knot.MovieStep.isShownBy_of_isRealizedBy`.
-/

noncomputable section

open scoped Manifold ContDiff
open Real Set Function Diagram

namespace Knot

variable {X Y : Σ P : PD, P.Orientation}

/-- The constant family of links carries every dart of a frame to itself only. -/
theorem Frame.carriesDart_self_iff (F : Frame X) (d d' : X.1.Dart) :
    CarriesDart F F (fun _ => F.link) (Equiv.refl _) d d' ↔ d = d' := by
  symm
  have htr : IsTrace F F (LinkCobordism.cylinder F.link) (fun _ => F.link) (Equiv.refl _) :=
    ⟨fun i => (F.link.contDiff i).comp contDiff_snd, rfl, fun _ _ => rfl, fun _ _ _ => Iff.rfl⟩
  have hgen : ∀ t ∈ Icc (0 : ℝ) 1, ∃ D : PlaneDiagram F.n, D.IsProjectionOf F.link :=
    fun _ _ => ⟨F.diagram, F.isProjectionOf⟩
  obtain ⟨W, hWc, hW₀, -⟩ := htr.exists_drawingPath hgen
  let M : (X.1.toLinkDiagram X.2).Relabelling (X.1.toLinkDiagram X.2) :=
    ⟨Equiv.refl _, Equiv.refl _, fun _ => rfl, fun x => rfl⟩
  have hM : ∀ c, F.toDrawing.crossingPoint (M.crossing c) = (W 1).crossingPoint c := fun c => by
    refine (IsTrace.eq_crossingPoint (Φ := fun _ => F.link) (W := W) hWc (q := fun _ =>
        F.toDrawing.crossingPoint c)
      continuousOn_const (fun τ hτ => ?_) (hW₀ c)).symm
    set d := X.1.slotDart X.2 (c, 0) with hd
    have hpt : vertProj (F.link (F.comp d) (F.par d)) =
        vertProj (F.link (F.comp (X.1.rot d)) (F.par (X.1.rot d))) := by
      rw [← F.isProjectionOf.1, ← F.isProjectionOf.1]
      exact coordPairL_injective
        ((F.crossingPoint_toDrawing d).symm.trans (F.crossingPoint_toDrawing (X.1.rot d)))
    have hne : ¬ SameParam (F.comp d) (F.comp (X.1.rot d)) (F.par d) (F.par (X.1.rot d)) :=
      fun h => F.not_sameParam_dartParam d (by
        obtain ⟨hi, k, hk⟩ := h
        refine ⟨hi, -k, ?_⟩
        show F.par (X.1.rot d) / (2 * π) = F.par d / (2 * π) + ((-k : ℤ) : ℝ)
        rw [div_eq_iff (by positivity), add_mul, div_mul_cancel₀ _ (by positivity)]
        push_cast
        linarith)
    obtain ⟨c', hc'⟩ := IsTrace.exists_crossingPoint_eq (Φ := fun _ => F.link) (W := W) hτ hpt hne
    refine ⟨c', hc'.trans ?_⟩
    refine Eq.trans ?_ (F.crossingPoint_toDrawing d).symm
    show _ = coordPairL (F.diagram (F.comp d) (F.par d))
    rw [F.isProjectionOf.1]
    simp [vertProj]
  obtain ⟨x, rfl⟩ := (X.1.slotDart X.2).surjective d
  obtain ⟨x', rfl⟩ := (X.1.slotDart X.2).surjective d'
  have hx : Prod.map M.crossing id x = x := rfl
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain rfl := (X.1.slotDart X.2).injective h
    have := htr.carriesDart_slot hgen hWc hW₀ hM x
    exact hx ▸ this
  · exact congrArg _ ((htr.eq_slot_of_carriesDart hWc hW₀ hM h).trans hx).symm

/-- The product cobordism of a frame is a planar isotopy from the frame to itself. -/
theorem Frame.isPlanarIsotopy_cylinder_self (F : Frame X) :
    IsPlanarIsotopy F F (LinkCobordism.cylinder F.link) := by
  refine ⟨fun _ => F.link, Equiv.refl _, ⟨fun i => (F.link.contDiff i).comp contDiff_snd, rfl,
      fun _ _ => rfl, fun _ _ _ => Iff.rfl⟩, fun _ _ => ⟨F.diagram, F.isProjectionOf⟩,
    fun d d' => (F.carriesDart_self_iff d d').symm, fun j j' => ?_,
    fun j d' => ⟨False.elim, fun h => ?_⟩, fun d j' => ⟨False.elim, fun h => ?_⟩⟩
  · exact ⟨fun h => by rw [h]; rfl, fun h => (F.loop.injective (Subtype.ext h)).symm⟩
  · exact (F.toDrawing.freeCircle j).2 (d'.1, X.1.isOver d') ((F.strand_fst d').trans h)
  · exact (F.toDrawing.freeCircle j').2 (d.1, X.1.isOver d) ((F.strand_fst d).trans h.symm)

/-- An elementary cobordism of a step shows the step. -/
theorem MovieStep.isShownBy_of_isRealizedBy {s : MovieStep X Y} {F : Frame X} {G : Frame Y}
    {E : LinkCobordism F.link G.link} (h : s.IsRealizedBy F G E) : s.IsShownBy F G E :=
  ⟨F, G, LinkCobordism.cylinder F.link, E, LinkCobordism.cylinder G.link,
    F.isPlanarIsotopy_cylinder_self, h, G.isPlanarIsotopy_cylinder_self,
    LinkCobordism.IsotopicB.comp (LinkCobordism.isotopic_cylinder_stack E)
      (LinkCobordism.isotopic_stack_cylinder _)⟩

end Knot
