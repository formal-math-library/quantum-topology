/-
The pants of space with its two incoming spheres exchanged.
-/
import Canon.Lemmas.CGP.Pants.Cobordism
import Canon.Lemmas.CGP.RelabelIn

/-!
# The pants with its two incoming spheres exchanged

Reading the incoming end of the pants of space through the exchange of the two spheres gives a
decorated cobordism from `Ŝ_0 ⊔ Ŝ_0` to `Ŝ_0` with the same manifold, graph, class and weight,
whose first incoming sphere is the sphere around `(2, 0, 0)`.  No map of its manifold into
space is radial on the collars in the order of the pants and sends the graph to the first
axis: the cap, which joins the two incoming spheres, would have to cross from the segment
between `-4` and `-3` to the segment between `3` and `4`.

## Main definitions

* `CGP.Pants.Model.swapCobordism r n`: the pants with its incoming spheres exchanged.
* `CGP.Pants.Model.not_radial_swap`: the obstruction.
-/

open scoped Manifold ContDiff Topology
open AlgebraicTopology BordismB QuantumGroup.UnrolledSl2 RibbonGraphB CategoryTheory
  MonoidalCategory Set Filter

noncomputable section

namespace CGP.Pants.Model

variable {r : ℕ} [NeZero r] (B : Model)

/-! ### The exchanged pants -/

variable (r) in
/-- The **pants with its two incoming spheres exchanged**, with weight `n`: the decorated
cobordism `CGP.Pants.Model.cobordism` with its incoming end read through the exchange of the
two spheres. -/
def swapCobordism (n : ℤ) : DecoratedCobordism ((sphere r 0).sum (sphere r 0)) (sphere r 0) :=
  (B.cobordism r n).relabelIn
    (ClosedOrientedManifold.sumComm (sphere r 0).surface (sphere r 0).surface)
    (ClosedOrientedManifold.preserves_sumComm _ _)
    (DecoratedSurface.map_sumComm_image_marks (sphere r 0) (sphere r 0))
    (DecoratedSurface.sumComm_base_mem_range (sphere r 0) (sphere r 0))
    (DecoratedSurface.isPullbackOn_sumComm (sphere r 0) (sphere r 0))

/-- The map `ι` identifies the manifold of the exchanged pants with the region of the pants. -/
theorem isSpaceModel_swapCobordism (n : ℤ) :
    ContMDiff (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
        (B.ι : (B.swapCobordism r n).toBordismB.carrier → ℝ × ℝ × ℝ) ∧
      Function.Injective (B.ι : (B.swapCobordism r n).toBordismB.carrier → ℝ × ℝ × ℝ) ∧
      range (B.ι : (B.swapCobordism r n).toBordismB.carrier → ℝ × ℝ × ℝ) =
        {p | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ 4 ^ 2 ∧
          1 ≤ (p.1 + 2) ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ∧
          1 ≤ (p.1 - 2) ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2} ∧
      (B.swapCobordism r n).toBordismB.orientation.Preserves
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation)
        (B.ι : (B.swapCobordism r n).toBordismB.carrier → ℝ × ℝ × ℝ) :=
  B.isSpaceModel

/-- The image in space of the figure of the graph of the exchanged pants is that of the
pants. -/
theorem image_figure_swapCobordism (n : ℤ) :
    ((fun z => ((B.ι : (B.swapCobordism r n).toBordismB.carrier → ℝ × ℝ × ℝ) z.1,
        mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ)
          (B.ι : (B.swapCobordism r n).toBordismB.carrier → ℝ × ℝ × ℝ) z.1 z.2.1,
        mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ)
          (B.ι : (B.swapCobordism r n).toBordismB.carrier → ℝ × ℝ × ℝ) z.1 z.2.2.1, z.2.2.2)) ''
          (B.swapCobordism r n).graph.figure.1,
      (fun w => ((B.ι : (B.swapCobordism r n).toBordismB.carrier → ℝ × ℝ × ℝ) ∘ w.1, w.2)) ''
        (B.swapCobordism r n).graph.figure.2) =
      ({z | ∃ s ∈ Ioo (0 : ℝ) 1, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
          z = (((-3 - s, 0, 0) : ℝ × ℝ × ℝ),
            a • deriv (fun s : ℝ => ((-3 - s, 0, 0) : ℝ × ℝ × ℝ)) s,
            b • ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) +
              c • deriv (fun s : ℝ => ((-3 - s, 0, 0) : ℝ × ℝ × ℝ)) s,
            typicalModule r 0)} ∪
        {z | ∃ s ∈ Ioo (0 : ℝ) 1, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
          z = (((1 - 2 * s, 0, 0) : ℝ × ℝ × ℝ),
            a • deriv (fun s : ℝ => ((1 - 2 * s, 0, 0) : ℝ × ℝ × ℝ)) s,
            b • ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) +
              c • deriv (fun s : ℝ => ((1 - 2 * s, 0, 0) : ℝ × ℝ × ℝ)) s,
            typicalModule r 0)} ∪
        {z | ∃ s ∈ Ioo (0 : ℝ) 1, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
          z = (((4 - s, 0, 0) : ℝ × ℝ × ℝ),
            a • deriv (fun s : ℝ => ((4 - s, 0, 0) : ℝ × ℝ × ℝ)) s,
            b • ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) +
              c • deriv (fun s : ℝ => ((4 - s, 0, 0) : ℝ × ℝ × ℝ)) s,
            typicalModule r 0)},
        {(unitSquare.domRestrict fun q : ℝ × ℝ => ((-1 + 2 * q.1, 0, 2 + q.2) : ℝ × ℝ × ℝ),
          Arrow.mk (𝟙 (𝟙_ (WeightModuleB r))))}) :=
  B.image_figure_graph

/-- The class of the exchanged pants vanishes on every path between base points which stays in
the part of negative third coordinate. -/
theorem evalPath_swapCobordism (n : ℤ) (y₀ y₁ : ↥((B.swapCobordism r n).graph.support)ᶜ)
    (h₀ : y₀ ∈ (B.swapCobordism r n).graph.basePoints)
    (h₁ : y₁ ∈ (B.swapCobordism r n).graph.basePoints) (γ : Path y₀ y₁)
    (hγ : ∀ t, (B.ι (γ t).1).2.2 < 0) :
    relativeCohomology.evalPath ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ h₀ h₁ γ
      (B.swapCobordism r n).cohomologyClass = 0 :=
  (DecoratedCobordism.evalPath_relabelIn (B.cobordism r n) _ _ _ _ _ y₀ y₁ h₀ h₁ γ).trans
    (B.evalPath_cohomologyClass _ _ _ _ _ fun t => hγ t)

/-- Every point of the cap, between its ends, is a point of the figure of the graph of the
exchanged pants. -/
theorem exists_mem_figure_swapCobordism (n : ℤ) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    ∃ z ∈ (B.swapCobordism r n).graph.figure.1, z.1 = B.chart (capArc s) := by
  have hne : (B.graph r).nhd.Nonempty := ⟨capArc s, capArc_mem_nhd hs⟩
  have h2 : (B.graph r).figure = ManifoldFigure.ofChart ((B.graph r).chart hne)
      ({z ∈ (B.graph r).diagram.figure.1 | z.1 ∈ openCube}, (B.graph r).diagram.figure.2) :=
    iSup_pos (f := fun h' => ManifoldFigure.ofChart ((B.graph r).chart h')
      ({z ∈ (B.graph r).diagram.figure.1 | z.1 ∈ openCube}, (B.graph r).diagram.figure.2)) hne
  show ∃ z ∈ (B.graph r).figure.1, z.1 = B.chart (capArc s)
  rw [h2]
  exact ⟨_, ⟨_, ⟨⟨(1 : Fin 3), s, ⟨hs.1.le, hs.2.le⟩, 1, one_pos, 1, one_pos, 0, rfl⟩,
    strand_mem_openCube_of_mem_Ioo hs 1⟩, rfl⟩, rfl⟩

/-! ### The obstruction -/

/-- The embedding of the drawing carries the open cap into the segment between `(-1, 0, 0)`
and `(1, 0, 0)`, read backwards. -/
theorem chart_capArc {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    B.chart (capArc s) = B.σ (1 - 2 * s, 0, 0) := by
  show B.σ (spaceChart (capArc s)) = _
  rw [spaceChart_capArc hs]

/-- Near its first end the cap runs along the collar of the second incoming sphere over its
left point. -/
theorem chart_capArc_of_lt {s : ℝ} (hs0 : 0 < s) (hs : 2 * s < 1 / 32) :
    B.chart (capArc s) = B.W.inCollar (Manifold.halfLineMk (2 * s), Sum.inr leftPole) := by
  have hcoord : (Manifold.halfLineMk (2 * s)).1 0 = 2 * s :=
    Manifold.halfLineCoord_mk_of_nonneg (by linarith)
  have h0 : leftPole.1 0 = -1 := by simp [leftPole]
  have h2 : leftPole.1 2 = 0 := by simp [leftPole]
  have h := (B.ι_collar (Manifold.halfLineMk (2 * s)) (by rw [hcoord]; exact hs) leftPole).2.1
  rw [hcoord, h0, leftPole_one, h2] at h
  have hσ := B.σ_ι (B.W.inCollar (Manifold.halfLineMk (2 * s), Sum.inr leftPole))
  rw [h] at hσ
  rw [B.chart_capArc ⟨hs0, by linarith⟩, ← hσ]
  congr 1
  ext <;> simp
  ring

/-- Near its second end the cap runs along the collar of the first incoming sphere over its
right point. -/
theorem chart_capArc_of_gt {s : ℝ} (hs1 : s < 1) (hs : 2 - 2 * s < 1 / 32) :
    B.chart (capArc s) =
      B.W.inCollar (Manifold.halfLineMk (2 - 2 * s), Sum.inl rightPole) := by
  have hcoord : (Manifold.halfLineMk (2 - 2 * s)).1 0 = 2 - 2 * s :=
    Manifold.halfLineCoord_mk_of_nonneg (by linarith)
  have h0 : rightPole.1 0 = 1 := by simp [rightPole]
  have h2 : rightPole.1 2 = 0 := by simp [rightPole]
  have h := (B.ι_collar (Manifold.halfLineMk (2 - 2 * s)) (by rw [hcoord]; exact hs)
    rightPole).1
  rw [hcoord, h0, rightPole_one, h2] at h
  have hσ := B.σ_ι (B.W.inCollar (Manifold.halfLineMk (2 - 2 * s), Sum.inl rightPole))
  rw [h] at hσ
  rw [B.chart_capArc ⟨by linarith, hs1⟩, ← hσ]
  congr 1
  ext <;> simp
  ring

/-- The open cap is a continuous path in the pants. -/
theorem continuousOn_chart_capArc :
    ContinuousOn (fun s : ℝ => B.chart (capArc s)) (Ioo (0 : ℝ) 1) :=
  B.contMDiffOn_chart.continuousOn.comp contDiff_capArc.continuous.continuousOn
    fun _ hs => capArc_mem_nhd hs

/-- No continuous map of the pants into space sends the collar of the second incoming sphere
over its left point to the points `(-3 - u, 0, 0)`, the collar of the first incoming sphere
over its right point to the points `(3 + u, 0, 0)`, and the cap into the three segments of the
first axis between `-4` and `-3`, between `-1` and `1` and between `3` and `4`: the cap joins
these two collars, and its image would be connected. -/
theorem not_radial_swap (ι' : B.W.carrier → ℝ × ℝ × ℝ) (hι' : Continuous ι') {ε : ℝ}
    (hε : 0 < ε)
    (hl : ∀ u : EuclideanHalfSpace 1, u.1 0 < ε →
      ι' (B.W.inCollar (u, Sum.inr leftPole)) = (-3 - u.1 0, 0, 0))
    (hr : ∀ u : EuclideanHalfSpace 1, u.1 0 < ε →
      ι' (B.W.inCollar (u, Sum.inl rightPole)) = (3 + u.1 0, 0, 0))
    (hcap : ∀ s ∈ Ioo (0 : ℝ) 1,
      (ι' (B.chart (capArc s))).1 ∈ Ioo (-4 : ℝ) (-3) ∪ Ioo (-1) 1 ∪ Ioo 3 4) : False := by
  obtain ⟨δ, hδ0, hδε, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < ε ∧ δ < 1 / 32 :=
    ⟨min ε (1 / 32) / 2, by positivity,
      (half_lt_self (by positivity)).trans_le (min_le_left _ _),
      (half_lt_self (by positivity)).trans_le (min_le_right _ _)⟩
  have hcont : ContinuousOn (fun s : ℝ => (ι' (B.chart (capArc s))).1) (Icc (δ / 2) (1 - δ / 2)) :=
    continuous_fst.comp_continuousOn
      ((hι'.comp_continuousOn B.continuousOn_chart_capArc).mono fun s hs =>
        ⟨by linarith [hs.1], by linarith [hs.2]⟩)
  have hc0 : (Manifold.halfLineMk (2 * (δ / 2))).1 0 = 2 * (δ / 2) :=
    Manifold.halfLineCoord_mk_of_nonneg (by linarith)
  have hc1 : (Manifold.halfLineMk (2 - 2 * (1 - δ / 2))).1 0 = 2 - 2 * (1 - δ / 2) :=
    Manifold.halfLineCoord_mk_of_nonneg (by linarith)
  have h0 : (ι' (B.chart (capArc (δ / 2)))).1 = -3 - 2 * (δ / 2) := by
    rw [B.chart_capArc_of_lt (by linarith) (by linarith),
      hl (Manifold.halfLineMk (2 * (δ / 2))) (by rw [hc0]; linarith), hc0]
  have h1 : (ι' (B.chart (capArc (1 - δ / 2)))).1 = 3 + (2 - 2 * (1 - δ / 2)) := by
    rw [B.chart_capArc_of_gt (by linarith) (by linarith),
      hr (Manifold.halfLineMk (2 - 2 * (1 - δ / 2))) (by rw [hc1]; linarith), hc1]
  obtain ⟨s, hs, hs2⟩ := intermediate_value_Icc (by linarith) hcont
    (show (2 : ℝ) ∈ Icc ((ι' (B.chart (capArc (δ / 2)))).1)
      ((ι' (B.chart (capArc (1 - δ / 2)))).1) by
      rw [h0, h1]
      exact ⟨by linarith, by linarith⟩)
  have hmem := hcap s ⟨by linarith [hs.1], by linarith [hs.2]⟩
  simp only at hs2
  rw [hs2] at hmem
  rcases hmem with (h | h) | h
  · linarith [h.2]
  · linarith [h.2]
  · linarith [h.1]

end CGP.Pants.Model
