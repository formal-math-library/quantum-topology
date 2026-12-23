/-
Existence of gluing cobordisms.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CapQuotient.Figure

/-!
# Gluing cobordisms exist

A map that closes pairs of caps gives the bordism with the projection of the cylinder, the drawing
of vertical strands and arches gives its graph, and with weight zero this is a gluing cobordism.

## Main results

* `DefectTQFT.FRS.exists_isFoldedCobordism`: gluing cobordisms exist.
-/

open CategoryTheory MonoidalCategory BordismB DGGPR RibbonGraphB Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

universe v u

namespace DefectTQFT.FRS

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S T : DecoratedSurface C} {P : ArcPairs S} {glue : S.surface.carrier → T.surface.carrier}

/-- The marked point at a centre with the length of its framing. -/
theorem ArcPairs.exists_mark_scale (P : ArcPairs S) (i : Fin P.num) (b : Bool) :
    ∃ m ∈ S.marks, m.pt = P.cap i b (pole b) ∧ m.positive = false ∧ m.colour = P.colour i b ∧
      ∃ a > (0 : ℝ), (m.vec : EuclideanSpace ℝ (Fin 2)) = a •
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) (P.cap i b) (pole b) (0, 1, 0) :
          EuclideanSpace ℝ (Fin 2)) := by
  obtain ⟨m, h, hm, hpos, hcol, a, ha, hvec⟩ := P.mark i b
  have hcast : ∀ {x y : S.surface.carrier} (e : x = y) (v : TangentSpace (𝓡 2) x),
      ((e ▸ v : TangentSpace (𝓡 2) y) : EuclideanSpace ℝ (Fin 2)) = v := by
    rintro x y rfl v
    rfl
  exact ⟨m, hm, h, hpos, hcol, a, ha, (hcast h m.vec).symm.trans hvec⟩

/-- **Gluing cobordisms exist.** -/
theorem exists_isFoldedCobordism (h : IsFolded P glue) : ∃ N, IsFoldedCobordism P glue N := by
  obtain ⟨n, ⟨D⟩⟩ := exists_markTubes S
  obtain ⟨G⟩ := h.nonempty_capProjection
  choose m hm hpt hpos hcol a ha hvec using fun jb : Fin P.num × Bool =>
    P.exists_mark_scale jb.1 jb.2
  choose col hcol' using fun j => D.exists_mark (m (j, false)) (hm (j, false))
  obtain ⟨w, ⟨hw0, hw1⟩, hw⟩ : ∃ w : ℝ, (0 < w ∧ w < 1) ∧ ∀ j, w < archRadius n (col j) := by
    have h0 : ∀ᶠ w in 𝓝[>] (0 : ℝ), 0 < w ∧ w < 1 :=
      Filter.Eventually.and self_mem_nhdsWithin
        (eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds one_pos))
    exact (h0.and (eventually_all.2 fun j => eventually_nhdsWithin_of_eventually_nhds
      (Iio_mem_nhds (archCoord_spec n (col j)).2.1))).exists
  let L : CapLayout P D :=
    { col := col
      mark_col := fun j => by rw [hcol']; exact hpt (j, false)
      scale := fun j b => a (j, b)
      scale_pos := fun j b => ha (j, b)
      width := w
      width_pos := hw0
      width_lt_one := hw1 }
  have hL : L.IsFitted := ⟨fun j b => ⟨m (j, b), hm (j, b), hpt (j, b), hpos (j, b),
    hcol (j, b), hvec (j, b)⟩, hw⟩
  refine ⟨⟨G.space, G.graph h hL, 0⟩, rfl, G.proj, G.continuous_proj, G.surjective_proj,
    G.proj_eq_iff, fun s => ?_, G.proj_top, h.surj, G.smooth, G.figure_graph_fst h hL, w,
    ⟨hw0, hw1⟩, G.figure_graph_snd h hL⟩
  show _ = G.space.inEnd s
  rw [show G.space.inEnd s = G.space.inCollar (Manifold.halfLineMk 0, s) from rfl, G.inCollar_eq,
    cylinderInCollar, Manifold.halfLineCoord_mk_of_nonneg le_rfl, collarProfile_zero]
  exact congrArg G.proj (Prod.ext (Subtype.ext (by simp)) rfl)

end DefectTQFT.FRS

end
