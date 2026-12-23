/-
A ribbon graph in a bordism with another drawing in the same chart.
-/
import Canon.Lemmas.DGGPR.GraphPoints
import Canon.Lemmas.DGGPR.LawsHold.Support
import Canon.Lemmas.RibbonGraph.InManifold

/-!
# A graph with another drawing in the same chart

A drawing with the same ends inside the domain of the chart of a graph gives a graph with this
chart.  When it is the image of the drawing under a map of space that lifts a map of the bordism,
its figure is the image of the figure.

## Main definitions

* `DGGPR.CobordismGraph.redraw`.

## Main results

* `DGGPR.CobordismGraph.figure_redraw_map`.
-/

open scoped Manifold ContDiff Topology
open CategoryTheory MonoidalCategory RibbonGraphB Set Filter

noncomputable section

universe v u

namespace DGGPR.CobordismGraph

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S' : DecoratedSurface C} {W : BordismB S.surface S'.surface}
  (T : CobordismGraph (S := S) (S' := S') W)

/-- The points of a drawing in the open cube are those of its figure. -/
theorem support_inter_subset {A B : Boundary C} (D : Diagram A B) {N : Set (ℝ × ℝ × ℝ)}
    (h₁ : ∀ z ∈ D.figure.1, z.1 ∈ openCube → z.1 ∈ N) (h₂ : ∀ w ∈ D.figure.2, ∀ q, w.1 q ∈ N) :
    D.support ∩ openCube ⊆ N := by
  rintro x ⟨hx, hc⟩
  rcases hx with hx | hx
  · obtain ⟨r, s, hs, rfl⟩ := mem_iUnion.1 hx
    exact h₁ (D.strand r s, (1 * outward (D.graph.dir r)) • deriv (D.strand r) s,
      (1 : ℝ) • D.framing r s + (0 : ℝ) • deriv (D.strand r) s, D.colouring.ribbon r)
      ⟨r, s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩ hc
  · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hx
    exact h₂ _ ⟨c, rfl⟩ ⟨q, hq⟩

/-- A point of a coupon of a drawing is a point of the drawing. -/
theorem mem_nhd_of_mem_coupon {w : (unitSquare → ℝ × ℝ × ℝ) × Arrow C}
    (hw : w ∈ T.diagram.figure.2) (q : unitSquare) : w.1 q ∈ T.nhd := by
  obtain ⟨c, rfl⟩ := hw
  exact T.support_subset_nhd
    ⟨T.diagram.plaque_mem_support c q.2, T.diagram.plaque_mem_openCube c q q.2⟩

/-- The graph with another drawing in the same chart. -/
def redraw (D : Diagram T.bottom T.top) (hD : D.support ∩ openCube ⊆ T.nhd) :
    CobordismGraph (S := S) (S' := S') W :=
  { T with diagram := D, support_subset_nhd := hD }

/-- Pushed points are equal only for equal points. -/
theorem pushPoint_inj (h : T.nhd.Nonempty)
    {z z' : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z.1 ∈ T.nhd) (hz' : z'.1 ∈ T.nhd)
    (e : pushPoint (T.chart h) z = pushPoint (T.chart h) z') : z = z' := by
  obtain ⟨x, u, v, c⟩ := z
  obtain ⟨x', u', v', c'⟩ := z'
  obtain rfl : x = x' := T.injOn_chart h hz hz' (congrArg Sigma.fst e)
  have e' := eq_of_heq (Sigma.mk.inj_iff.1 e).2
  simp only [Prod.mk.injEq] at e'
  obtain ⟨e1, e2, rfl⟩ := e'
  rw [(T.bijective_mfderiv_chart h hz).1 e1, (T.bijective_mfderiv_chart h hz).1 e2]

/-- **The figure of a moved drawing in the same chart.** -/
theorem figure_redraw_map (D : Diagram T.bottom T.top) (hD : D.support ∩ openCube ⊆ T.nhd)
    {Θ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hf : D.figure = T.diagram.figure.map Θ)
    (hΘ : Differentiable ℝ Θ) (hcube : ∀ x, Θ x ∈ openCube ↔ x ∈ openCube)
    (hN : ∀ x ∈ T.nhd, Θ x ∈ T.nhd) (H : W.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W.carrier)
    (hH : ∀ h, ∀ x ∈ T.nhd, H (T.chart h x) = T.chart h (Θ x)) :
    (T.redraw D hD).figure = T.figure.map H := by
  refine Prod.ext (Set.ext fun z => ?_) (Set.ext fun z => ?_)
  · rw [(T.redraw D hD).mem_figure_fst_iff]
    have key : ∀ (h : T.nhd.Nonempty) (w : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C),
        w.1 ∈ T.nhd →
        pushPoint (T.chart h) (Θ w.1, fderiv ℝ Θ w.1 w.2.1, fderiv ℝ Θ w.1 w.2.2.1, w.2.2.2) =
          pushPoint (H ∘ T.chart h) w := by
      intro h w hw
      have e : (H ∘ T.chart h) =ᶠ[𝓝 w.1] (T.chart h ∘ Θ) :=
        eventually_of_mem (T.isOpen_nhd.mem_nhds hw) fun x hx => hH h x hx
      have e' : mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (H ∘ T.chart h) w.1 =
          (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T.chart h) (Θ w.1)).comp (fderiv ℝ Θ w.1) := by
        refine e.mfderiv_eq.trans ?_
        rw [mfderiv_comp w.1 (T.mdifferentiableAt_chart h (hN _ hw)) (hΘ w.1).mdifferentiableAt,
          mfderiv_eq_fderiv]
        rfl
      exact (figurePoint_ext e.self_of_nhds (congrArg (fun L => L w.2.1) e')
        (congrArg (fun L => L w.2.2.1) e') _).symm
    have key' : ∀ (h : T.nhd.Nonempty) (w : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C),
        w.1 ∈ T.nhd → (⟨H (T.chart h w.1),
          mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) H (T.chart h w.1)
            (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T.chart h) w.1 w.2.1),
          mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) H (T.chart h w.1)
            (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T.chart h) w.1 w.2.2.1), w.2.2.2⟩ :
          Σ x : W.carrier, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C) =
          pushPoint (T.chart h) (Θ w.1, fderiv ℝ Θ w.1 w.2.1, fderiv ℝ Θ w.1 w.2.2.1, w.2.2.2) :=
      fun h w hw => (map_pushPoint w (H.contMDiff.mdifferentiableAt (by simp))
        (T.mdifferentiableAt_chart h hw)).trans (key h w hw).symm
    constructor
    · rintro ⟨h, w, hw, hc, rfl⟩
      rw [show (T.redraw D hD).diagram.figure = T.diagram.figure.map Θ from hf] at hw
      obtain ⟨w₀, hw₀, rfl⟩ := hw
      have hc₀ := (hcube _).1 hc
      exact ⟨_, (T.mem_figure_fst_iff _).2 ⟨h, w₀, hw₀, hc₀, rfl⟩,
        key' h w₀ (T.mem_nhd_of_mem_figure hw₀ hc₀)⟩
    · rintro ⟨z₀, hz₀, rfl⟩
      obtain ⟨h, w₀, hw₀, hc₀, rfl⟩ := (T.mem_figure_fst_iff z₀).1 hz₀
      exact ⟨h, _, hf.ge.1 (mem_image_of_mem _ hw₀), (hcube _).2 hc₀,
        (key' h w₀ (T.mem_nhd_of_mem_figure hw₀ hc₀)).symm⟩
  · rw [(T.redraw D hD).mem_figure_snd_iff, T.mem_figure_map_snd_iff]
    have hco : ∀ (h : T.nhd.Nonempty), ∀ w₀ ∈ T.diagram.figure.2,
        (T.chart h ∘ Θ ∘ w₀.1 : unitSquare → W.carrier) = H ∘ T.chart h ∘ w₀.1 := fun h w₀ hw₀ =>
      funext fun q => (hH h _ (T.mem_nhd_of_mem_coupon hw₀ q)).symm
    constructor
    · rintro ⟨h, w, hw, he, hs⟩
      rw [show (T.redraw D hD).diagram.figure = T.diagram.figure.map Θ from hf] at hw
      obtain ⟨w₀, hw₀, rfl⟩ := hw
      exact ⟨h, w₀, hw₀, he, hco h w₀ hw₀ ▸ hs⟩
    · rintro ⟨h, w₀, hw₀, he, hs⟩
      exact ⟨h, _, hf.ge.2 (mem_image_of_mem _ hw₀), he, (hco h w₀ hw₀).symm ▸ hs⟩

end DGGPR.CobordismGraph

end
