/-
The figure of a ribbon graph coloured by a category in a bordism.
-/
import Canon.DGGPR.CobordismOperations
import Canon.Lemmas.CGP.GraphCollar
import Canon.Lemmas.CGP.Union.Figure
import Canon.Lemmas.RibbonGraph.InManifold

/-!
# Figures of ribbon graphs coloured by a category

The coloured points and the coupons of the figure of a ribbon graph in a bordism, their images
under maps, and admissibility read off the figure.

## Main results

* `DGGPR.CobordismGraph.mem_figure_fst_iff`, `DGGPR.CobordismGraph.mem_figure_map_snd_iff`.
* `DGGPR.DecoratedCobordism.isAdmissible_iff`: admissibility in terms of the figure.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set Filter Manifold

noncomputable section

universe v u

namespace DGGPR

variable {C : Type u}

/-- The image of a coloured point of space with two vectors under a map into a manifold. -/
def pushPoint {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]
    (φ : ℝ × ℝ × ℝ → X) (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :
    Σ x : X, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C :=
  ⟨φ z.1, mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ z.1 z.2.1,
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ z.1 z.2.2.1, z.2.2.2⟩

/-- Two coloured points with two vectors are equal when points, vectors and colours are. -/
theorem figurePoint_ext {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] {x x' : X} (h : x = x')
    {v v' w w' : EuclideanSpace ℝ (Fin (2 + 1))} (hv : v = v') (hw : w = w') (c : C) :
    (⟨x, (v, w, c)⟩ : Σ x : X, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C) =
      ⟨x', (v', w', c)⟩ := by
  subst h hv hw
  rfl

/-- The image of a pushed point is the point pushed by the composition. -/
theorem map_pushPoint {Y Z : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) Y] [TopologicalSpace Z]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) Z] {j : Y → Z} {φ : ℝ × ℝ × ℝ → Y}
    (w : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C)
    (hj : MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j (φ w.1))
    (hφ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ w.1) :
    (⟨j (φ w.1),
      mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j (φ w.1)
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ w.1 w.2.1),
      mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j (φ w.1)
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ w.1 w.2.2.1), w.2.2.2⟩ :
      Σ x : Z, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C) =
      pushPoint (j ∘ φ) w := by
  unfold pushPoint
  rw [mfderiv_comp w.1 hj hφ]
  rfl

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A point of a diagram is in the open cube or is a point of a face. -/
theorem mem_openCube_or_face {A B : Boundary C} (D : Diagram A B)
    {y : ℝ × ℝ × ℝ} (hy : y ∈ D.support) :
    y ∈ openCube ∨ ∃ top, ∃ a ∈ (if top then B else A).pts, y = (a.1.1, a.1.2, level top) := by
  rcases hy with hy | hy
  · obtain ⟨ρ, s, hs, rfl⟩ := mem_iUnion.1 hy
    by_cases h : ∀ e, D.graph.IsFree (ρ, e) → s ≠ level e
    · exact Or.inl (D.strand_mem_openCube ρ s hs h)
    · push Not at h
      obtain ⟨e, he, rfl⟩ := h
      obtain ⟨top, a, ha, -, -, hv, -⟩ := D.free_end (ρ, e) he
      exact Or.inr ⟨top, a, ha, hv⟩
  · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hy
    exact Or.inl (D.plaque_mem_openCube c q hq)

namespace CobordismGraph

variable {S S' : DecoratedSurface C} {W : BordismB S.surface S'.surface}
  (T : CobordismGraph (S := S) (S' := S') W)

/-- The points of the figure of a ribbon graph in a bordism. -/
theorem mem_figure_fst_iff
    (z : Σ x : W.carrier, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C) :
    z ∈ T.figure.1 ↔ ∃ h, ∃ w ∈ T.diagram.figure.1, w.1 ∈ openCube ∧
      pushPoint (T.chart h) w = z := by
  simp only [figure, Prod.fst_iSup, iSup_eq_iUnion, mem_iUnion, Figure.image, mem_image,
    mem_ofPred_eq, and_assoc]
  rfl

/-- The coupons of the figure of a ribbon graph in a bordism. -/
theorem mem_figure_snd_iff (z : (unitSquare → W.carrier) × Arrow C) :
    z ∈ T.figure.2 ↔ ∃ h, ∃ w ∈ T.diagram.figure.2,
      z.2 = w.2 ∧ IsSameCoupon (T.chart h ∘ w.1) z.1 := by
  simp only [figure, Prod.snd_iSup, iSup_eq_iUnion, mem_iUnion, Figure.image, mem_ofPred_eq]

/-- The coupons of the image of the figure of a ribbon graph. -/
theorem mem_figure_map_snd_iff {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) Y] (j : W.carrier → Y)
    (z : (unitSquare → Y) × Arrow C) :
    z ∈ (T.figure.map j).2 ↔ ∃ h, ∃ w ∈ T.diagram.figure.2,
      z.2 = w.2 ∧ IsSameCoupon (j ∘ T.chart h ∘ w.1) z.1 := by
  constructor
  · rintro ⟨z₀, hz₀, rfl⟩
    obtain ⟨h, w, hw, e, hs⟩ := (T.mem_figure_snd_iff z₀).1 hz₀
    exact ⟨h, w, hw, e, hs.comp_left j⟩
  · rintro ⟨h, w, hw, e, ρ, hρ, hb⟩
    exact ⟨(T.chart h ∘ w.1 ∘ ρ, z.2), (T.mem_figure_snd_iff _).2
      ⟨h, w, hw, e, ρ, fun _ => rfl, hb⟩, Prod.ext (funext fun q => (hρ q).symm) rfl⟩

/-- The embedding of a graph is differentiable on the neighbourhood of the drawing. -/
theorem mdifferentiableAt_chart (h : T.nhd.Nonempty) {z : ℝ × ℝ × ℝ} (hz : z ∈ T.nhd) :
    MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T.chart h) z :=
  ((T.contMDiffOn_chart h).contMDiffAt (T.isOpen_nhd.mem_nhds hz)).mdifferentiableAt (by simp)

/-- The differential of the embedding of a graph is bijective on the neighbourhood of the
drawing. -/
theorem bijective_mfderiv_chart (h : T.nhd.Nonempty) {z : ℝ × ℝ × ℝ} (hz : z ∈ T.nhd) :
    Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T.chart h) z) := by
  obtain ⟨A, hA, -⟩ := T.preservesAt_chart h z hz
  have e : (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T.chart h) z : ℝ × ℝ × ℝ → _) = A :=
    funext fun v => (hA v).symm
  rw [e]
  exact A.bijective

/-- The embedding of a graph avoids the boundary of the bordism. -/
theorem chart_ne_boundaryMap (h : T.nhd.Nonempty) {z : ℝ × ℝ × ℝ} (hz : z ∈ T.nhd)
    (y : S.surface.carrier ⊕ S'.surface.carrier) : T.chart h z ≠ W.boundaryMap y := by
  intro heq
  have hint : (𝓡∂ (2 + 1)).IsInteriorPoint (T.chart h z) :=
    MDifferentiableAt.isInteriorPoint_of_surjective_mfderiv (T.mdifferentiableAt_chart h hz)
      (T.bijective_mfderiv_chart h hz).surjective BoundarylessManifold.isInteriorPoint
  have hbd : T.chart h z ∈ (𝓡∂ (2 + 1)).boundary W.carrier := by
    rw [← W.range_boundaryMap]
    exact ⟨y, heq.symm⟩
  exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 hint hbd

/-- The embedding of a graph avoids the incoming end. -/
theorem chart_ne_inEnd (h : T.nhd.Nonempty) {z : ℝ × ℝ × ℝ} (hz : z ∈ T.nhd)
    (y : S.surface.carrier) : T.chart h z ≠ W.inCollar (halfLineMk 0, y) :=
  T.chart_ne_boundaryMap h hz (Sum.inl y)

/-- The embedding of a graph avoids the outgoing end. -/
theorem chart_ne_outEnd (h : T.nhd.Nonempty) {z : ℝ × ℝ × ℝ} (hz : z ∈ T.nhd)
    (y : S'.surface.carrier) : T.chart h z ≠ W.outCollar (halfLineMk 0, y) :=
  T.chart_ne_boundaryMap h hz (Sum.inr y)

/-- A point of the figure has beside it, in its component, an inner point of a ribbon of its
colour. -/
theorem exists_strand_of_mem_figure
    {z : Σ x : W.carrier, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C}
    (hz : z ∈ T.figure.1) :
    ∃ (h : T.nhd.Nonempty) (ρ : Fin T.diagram.graph.ribbons) (s : ℝ), s ∈ Ioo (0 : ℝ) 1 ∧
      T.chart h (T.diagram.strand ρ s) ∈ connectedComponent z.1 ∧
      T.diagram.colouring.ribbon ρ = z.2.2.2 := by
  obtain ⟨h, w, ⟨ρ, s, hs, a, -, b, -, c, rfl⟩, hcube, rfl⟩ := (T.mem_figure_fst_iff z).1 hz
  have hsN : T.diagram.strand ρ s ∈ T.nhd :=
    T.support_subset_nhd ⟨T.diagram.strand_mem_support ρ hs, hcube⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1
    (T.isOpen_nhd.preimage (T.diagram.strand_contDiff ρ).continuous) s hsN
  obtain ⟨s', hs', hs'ε⟩ : ∃ s' ∈ Ioo (0 : ℝ) 1, s' ∈ Metric.ball s ε := by
    have hcl : s ∈ closure (Ioo (0 : ℝ) 1) := by rwa [closure_Ioo zero_ne_one]
    obtain ⟨s', h1, h2⟩ := mem_closure_iff.1 hcl (Metric.ball s ε) Metric.isOpen_ball
      (Metric.mem_ball_self hε)
    exact ⟨s', h2, h1⟩
  refine ⟨h, ρ, s', hs', ?_, rfl⟩
  exact ((convex_ball s ε).isPreconnected.image (T.chart h ∘ T.diagram.strand ρ)
    ((T.contMDiffOn_chart h).continuousOn.comp
      (T.diagram.strand_contDiff ρ).continuous.continuousOn hball)).subset_connectedComponent
    (mem_image_of_mem _ (Metric.mem_ball_self hε)) (mem_image_of_mem _ hs'ε)

end CobordismGraph

/-- **Admissibility read off the figure**: every component disjoint from the incoming end
contains a point of the figure with a projective colour. -/
theorem DecoratedCobordism.isAdmissible_iff {S S' : DecoratedSurface C}
    (M : DecoratedCobordism S S') :
    M.IsAdmissible ↔ ∀ x, Disjoint (connectedComponent x) (range M.toBordismB.inEnd) →
      ∃ z ∈ M.graph.figure.1, z.1 ∈ connectedComponent x ∧ Projective z.2.2.2 := by
  constructor
  · intro hM x hx
    obtain ⟨h, ρ, s, hs, hc, hP⟩ := hM x hx
    have hcube : M.graph.diagram.strand ρ s ∈ openCube :=
      M.graph.diagram.strand_mem_openCube ρ s (Ioo_subset_Icc_self hs) fun e _ => by
        cases e <;> simp [level, hs.1.ne', hs.2.ne]
    exact ⟨_, (M.graph.mem_figure_fst_iff _).2 ⟨h, _,
      ⟨ρ, s, Ioo_subset_Icc_self hs, 1, one_pos, 1, one_pos, 0, rfl⟩, hcube, rfl⟩, hc, hP⟩
  · intro hM x hx
    obtain ⟨z, hz, hc, hP⟩ := hM x hx
    obtain ⟨h, ρ, s, hs, hs', hcol⟩ := M.graph.exists_strand_of_mem_figure hz
    exact ⟨h, ρ, s, hs, connectedComponent_eq hc ▸ hs', hcol ▸ hP⟩

end DGGPR

end
