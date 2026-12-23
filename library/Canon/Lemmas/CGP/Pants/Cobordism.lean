/-
The pants of space as a decorated cobordism from `Ŝ_0 ⊔ Ŝ_0` to `Ŝ_0`.
-/
import Canon.CGP.Sphere
import Canon.CGP.DecoratedCobordism
import Canon.Lemmas.AlgebraicTopology.WindingClassOn
import Canon.Lemmas.CGP.Pants.Bordism
import Canon.Lemmas.CGP.Pants.Chart
import Canon.Lemmas.CGP.UnitBall.Cobordism

/-!
# The pants of space as a decorated cobordism

Over a model of the region of the pants, the closed ball of radius `4` minus the open unit
balls around `(-2, 0, 0)` and `(2, 0, 0)`, the three ribbons coloured by `V_0` on the first
axis and the square `[-1, 1] × {0} × [2, 3]` coloured by the identity of the unit object, with
the class of the longitude around the first axis, form a decorated cobordism from `Ŝ_0 ⊔ Ŝ_0`
to `Ŝ_0`.

## Main definitions and results

* `CGP.Pants.Model`: a model of the region, with radial collars; `CGP.Pants.nonempty_model`.
* `CGP.Pants.Model.graph`: the graph, `CGP.Pants.Model.cohomologyClass`: the class, and
  `CGP.Pants.Model.cobordism r n`: the decorated cobordism with weight `n`.
* `CGP.Pants.Model.image_figure_graph`: the figure of the graph in space.
* `CGP.Pants.Model.evalPath_cohomologyClass`: the class vanishes on the paths between base
  points in the part of negative third coordinate.
-/

open scoped Manifold ContDiff Topology
open AlgebraicTopology BordismB QuantumGroup.UnrolledSl2 RibbonGraphB CategoryTheory
  MonoidalCategory Set Filter

noncomputable section

namespace CGP.Pants

variable {r : ℕ} [NeZero r]

/-! ### A model of the pants and the embedding of the drawing -/

/-- A model of the pants: a bordism `W` from two spheres to the sphere, with a map `ι` of `W`
onto the closed ball of radius `4` of space minus the open unit balls around `(-2, 0, 0)` and
`(2, 0, 0)`, radial on the three collars, and its inverse `σ`, smooth and
orientation-preserving in the interior of the region. -/
structure Model where
  /-- The bordism. -/
  W : BordismB ((ClosedOrientedManifold.sphere 2).sum (ClosedOrientedManifold.sphere 2))
    (ClosedOrientedManifold.sphere 2)
  /-- The map onto the region of the pants. -/
  ι : W.carrier → ℝ × ℝ × ℝ
  /-- The inverse of `ι`. -/
  σ : ℝ × ℝ × ℝ → W.carrier
  /-- The map `ι` is smooth and injective, its image is the region of the pants, and it
  carries the orientation of `W` to the standard orientation of space. -/
  isSpaceModel : ContMDiff (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ ι ∧ Function.Injective ι ∧
    range ι = {p | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ 4 ^ 2 ∧
      1 ≤ (p.1 + 2) ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ∧ 1 ≤ (p.1 - 2) ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2} ∧
    W.orientation.Preserves (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) ι
  /-- The three collars are radial. -/
  ι_collar : ∀ u : EuclideanHalfSpace 1, u.1 0 < 1 / 32 →
    ∀ x : (ClosedOrientedManifold.sphere 2).carrier,
      ι (W.inCollar (u, Sum.inl x)) =
        (-2 + (1 + u.1 0) * x.1 0, (1 + u.1 0) * x.1 1, (1 + u.1 0) * x.1 2) ∧
      ι (W.inCollar (u, Sum.inr x)) =
        (2 + (1 + u.1 0) * x.1 0, (1 + u.1 0) * x.1 1, (1 + u.1 0) * x.1 2) ∧
      ι (W.outCollar (u, x)) =
        ((4 - u.1 0) * x.1 0, (4 - u.1 0) * x.1 1, (4 - u.1 0) * x.1 2)
  σ_ι : ∀ w, σ (ι w) = w
  contMDiffOn_σ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ σ
    {p | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 < 4 ^ 2 ∧
      1 < (p.1 + 2) ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ∧ 1 < (p.1 - 2) ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2}
  preservesAt_σ : ∀ p : ℝ × ℝ × ℝ, p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 < 4 ^ 2 →
    1 < (p.1 + 2) ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 → 1 < (p.1 - 2) ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 →
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      W.orientation σ p

/-- There is a model of the pants. -/
theorem nonempty_model : Nonempty Model := by
  obtain ⟨W, ι, σ, h1, h2, h3, h4, h5, h6, h7, h8⟩ := exists_pantsBordism
  exact ⟨⟨W, ι, σ, ⟨h1, h2, h3, h4⟩, h5, h6, h7, h8⟩⟩

namespace Model

variable (B : Model)

/-- The map `ι` undoes `σ` on the region of the pants. -/
theorem ι_σ {p : ℝ × ℝ × ℝ} (h4 : p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ 4 ^ 2)
    (hl : 1 ≤ (p.1 + 2) ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2)
    (hr : 1 ≤ (p.1 - 2) ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2) : B.ι (B.σ p) = p := by
  obtain ⟨-, -, hrange, -⟩ := B.isSpaceModel
  have hp' : p ∈ range B.ι := by
    rw [hrange]
    exact ⟨h4, hl, hr⟩
  obtain ⟨w, rfl⟩ := hp'
  rw [B.σ_ι]

/-- The map `ι` sends the first incoming end to the unit sphere around `(-2, 0, 0)`. -/
theorem ι_inEnd_inl (x : (ClosedOrientedManifold.sphere 2).carrier) :
    B.ι (B.W.inEnd (Sum.inl x)) = (-2 + x.1 0, x.1 1, x.1 2) := by
  have h0 : (Manifold.halfLineMk 0).1 0 = 0 := by
    simp [Manifold.halfLineMk]
  have h := (B.ι_collar (Manifold.halfLineMk 0) (by rw [h0]; norm_num) x).1
  change B.ι (B.W.inCollar (Manifold.halfLineMk 0, Sum.inl x)) = _
  rw [h, h0]
  simp

/-- The map `ι` sends the second incoming end to the unit sphere around `(2, 0, 0)`. -/
theorem ι_inEnd_inr (x : (ClosedOrientedManifold.sphere 2).carrier) :
    B.ι (B.W.inEnd (Sum.inr x)) = (2 + x.1 0, x.1 1, x.1 2) := by
  have h0 : (Manifold.halfLineMk 0).1 0 = 0 := by
    simp [Manifold.halfLineMk]
  have h := (B.ι_collar (Manifold.halfLineMk 0) (by rw [h0]; norm_num) x).2.1
  change B.ι (B.W.inCollar (Manifold.halfLineMk 0, Sum.inr x)) = _
  rw [h, h0]
  simp

/-- The map `ι` sends the outgoing end to the sphere of radius `4`. -/
theorem ι_outEnd (x : (ClosedOrientedManifold.sphere 2).carrier) :
    B.ι (B.W.outEnd x) = (4 * x.1 0, 4 * x.1 1, 4 * x.1 2) := by
  have h0 : (Manifold.halfLineMk 0).1 0 = 0 := by
    simp [Manifold.halfLineMk]
  have h := (B.ι_collar (Manifold.halfLineMk 0) (by rw [h0]; norm_num) x).2.2
  change B.ι (B.W.outCollar (Manifold.halfLineMk 0, x)) = _
  rw [h, h0]
  simp

/-- The embedding of the neighbourhood of the drawing into the pants. -/
def chart (p : ℝ × ℝ × ℝ) : B.W.carrier :=
  B.σ (spaceChart p)

/-- On the neighbourhood of the drawing, `ι` reads the embedding as the chart in space. -/
theorem ι_chart {p : ℝ × ℝ × ℝ} (hp : p ∈ nhd) : B.ι (B.chart p) = spaceChart p :=
  B.ι_σ (spaceChart_mem hp).1.le (spaceChart_mem hp).2.1.le (spaceChart_mem hp).2.2.le

/-- The embedding of the drawing is smooth. -/
theorem contMDiffOn_chart : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ B.chart nhd :=
  B.contMDiffOn_σ.comp (contMDiffOn_iff_contDiffOn.2 contDiffOn_spaceChart)
    fun _ hq => spaceChart_mem hq

/-- The embedding of the drawing is injective. -/
theorem injOn_chart : InjOn B.chart nhd := by
  intro p hp q hq h
  have h' := congrArg B.ι h
  rw [B.ι_chart hp, B.ι_chart hq] at h'
  exact injOn_spaceChart hp hq h'

/-- The interior of the region of the pants is open. -/
theorem isOpen_interior :
    IsOpen {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 < 4 ^ 2 ∧
      1 < (p.1 + 2) ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ∧ 1 < (p.1 - 2) ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2} := by
  have h1 : IsOpen {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 < 4 ^ 2} :=
    isOpen_lt (by fun_prop) continuous_const
  have h2 : IsOpen {p : ℝ × ℝ × ℝ | 1 < (p.1 + 2) ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2} :=
    isOpen_lt continuous_const (by fun_prop)
  have h3 : IsOpen {p : ℝ × ℝ × ℝ | 1 < (p.1 - 2) ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2} :=
    isOpen_lt continuous_const (by fun_prop)
  exact h1.inter (h2.inter h3)

/-- The embedding of the drawing preserves orientation. -/
theorem preservesAt_chart {p : ℝ × ℝ × ℝ} (hp : p ∈ nhd) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      B.W.orientation B.chart p := by
  have hmem := spaceChart_mem hp
  have hσ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) B.σ (spaceChart p) :=
    (B.contMDiffOn_σ.contMDiffAt (isOpen_interior.mem_nhds hmem)).mdifferentiableAt
      (by simp)
  have hc : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) spaceChart p :=
    ((contDiffOn_spaceChart.contDiffAt (isOpen_nhd.mem_nhds hp)).differentiableAt
      (by simp)).mdifferentiableAt
  exact Manifold.Orientation.PreservesAt.comp
    (B.preservesAt_σ (spaceChart p) hmem.1 hmem.2.1 hmem.2.2) (preservesAt_spaceChart hp) hσ hc

/-- The differential of `ι` after that of the embedding is that of the chart in space. -/
theorem mfderiv_ι_chart {x : ℝ × ℝ × ℝ} (hx : x ∈ nhd) (w : ℝ × ℝ × ℝ) :
    mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) B.ι (B.chart x)
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) B.chart x w) = fderiv ℝ spaceChart x w := by
  have h1 : MDifferentiableAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) B.ι (B.chart x) :=
    (B.isSpaceModel.1 (B.chart x)).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) B.chart x :=
    ((B.contMDiffOn_chart x hx).contMDiffAt
      (isOpen_nhd.mem_nhds hx)).mdifferentiableAt (by simp)
  have h3 : (B.ι ∘ B.chart) =ᶠ[𝓝 x] spaceChart := by
    filter_upwards [isOpen_nhd.mem_nhds hx] with y hy
    exact B.ι_chart hy
  have h4 := mfderiv_comp x h1 h2
  rw [h3.mfderiv_eq, mfderiv_eq_fderiv] at h4
  rw [h4]
  rfl

/-- The region of the pants is preconnected: half-lines join it to the sphere of radius `4`. -/
theorem isPreconnected_region :
    _root_.IsPreconnected {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ 4 ^ 2 ∧
      1 ≤ (p.1 + 2) ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ∧ 1 ≤ (p.1 - 2) ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2} := by
  set f : EuclideanSpace ℝ (Fin 3) → ℝ × ℝ × ℝ := fun v => (v 0, v 1, v 2) with hf
  have hfc : Continuous f := by fun_prop
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  have hS : _root_.IsPreconnected (f '' Metric.sphere 0 4) :=
    (isPreconnected_sphere hrank 0 4).image f hfc.continuousOn
  have hS16 : ∀ q ∈ f '' Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 4,
      q.1 ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2 = 16 := by
    rintro _ ⟨v, hv, rfl⟩
    have h := Knot.norm_sq_eq_sum_three v
    rw [mem_sphere_zero_iff_norm.1 hv] at h
    simp only [hf]
    linarith
  have hmemS : ∀ q : ℝ × ℝ × ℝ, q.1 ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2 = 16 →
      q ∈ f '' Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 4 := by
    intro q hq
    refine ⟨!₂[q.1, q.2.1, q.2.2], ?_, ?_⟩
    · rw [mem_sphere_zero_iff_norm]
      have h' : ‖(!₂[q.1, q.2.1, q.2.2] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 4 ^ 2 := by
        rw [Knot.norm_sq_eq_sum_three]
        simp
        linarith
      exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).1 h'
    · simp [hf]
  refine isPreconnected_of_forall ((0, 0, 4) : ℝ × ℝ × ℝ) fun p hp => ?_
  obtain ⟨h4, hl, hr⟩ := hp
  set σ := Real.sqrt (p.2.1 ^ 2 + p.2.2 ^ 2) with hσ
  set ρ := Real.sqrt (16 - p.1 ^ 2) with hρ
  have hσ2 : σ ^ 2 = p.2.1 ^ 2 + p.2.2 ^ 2 := Real.sq_sqrt (by positivity)
  have hρ2 : ρ ^ 2 = 16 - p.1 ^ 2 :=
    Real.sq_sqrt (by nlinarith [sq_nonneg p.2.1, sq_nonneg p.2.2])
  have hσ0 : 0 ≤ σ := Real.sqrt_nonneg _
  have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
  have hσρ : σ ≤ ρ := Real.sqrt_le_sqrt (by linarith)
  obtain ⟨d₁, d₂, hd, h1, h2⟩ :
      ∃ d₁ d₂ : ℝ, d₁ ^ 2 + d₂ ^ 2 = 1 ∧ p.2.1 = σ * d₁ ∧ p.2.2 = σ * d₂ := by
    by_cases h0 : σ = 0
    · have hsum : p.2.1 ^ 2 + p.2.2 ^ 2 = 0 := by rw [← hσ2, h0]; norm_num
      have ha : p.2.1 = 0 := by nlinarith [sq_nonneg p.2.1, sq_nonneg p.2.2]
      have hb : p.2.2 = 0 := by nlinarith [sq_nonneg p.2.1, sq_nonneg p.2.2]
      exact ⟨0, 1, by norm_num, by rw [ha, h0, zero_mul], by rw [hb, h0, zero_mul]⟩
    · refine ⟨p.2.1 / σ, p.2.2 / σ, ?_, ?_, ?_⟩
      · field_simp
        linarith
      · field_simp
      · field_simp
  set γ : ℝ → ℝ × ℝ × ℝ := fun m => (p.1, m * d₁, m * d₂) with hγ
  have hγc : Continuous γ := by fun_prop
  have hsq : ∀ m : ℝ, (m * d₁) ^ 2 + (m * d₂) ^ 2 = m ^ 2 := fun m => by
    have h : (m * d₁) ^ 2 + (m * d₂) ^ 2 = m ^ 2 * (d₁ ^ 2 + d₂ ^ 2) := by ring
    rw [h, hd, mul_one]
  refine ⟨γ '' Icc σ ρ ∪ f '' Metric.sphere 0 4, ?_, ?_, ?_, ?_⟩
  · rintro q (⟨m, ⟨hm1, hm2⟩, rfl⟩ | hq)
    · have hm0 : 0 ≤ m := hσ0.trans hm1
      have hmσ : σ ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ hσ0 hm1 2
      have hmρ : m ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ hm0 hm2 2
      have e := hsq m
      refine ⟨?_, ?_, ?_⟩
      · show p.1 ^ 2 + (m * d₁) ^ 2 + (m * d₂) ^ 2 ≤ 4 ^ 2
        linarith
      · show 1 ≤ (p.1 + 2) ^ 2 + (m * d₁) ^ 2 + (m * d₂) ^ 2
        linarith
      · show 1 ≤ (p.1 - 2) ^ 2 + (m * d₁) ^ 2 + (m * d₂) ^ 2
        linarith
    · have h16 := hS16 q hq
      refine ⟨by linarith, ?_, ?_⟩
      · nlinarith [sq_nonneg (q.1 + 4), sq_nonneg q.2.1, sq_nonneg q.2.2]
      · nlinarith [sq_nonneg (q.1 - 4), sq_nonneg q.2.1, sq_nonneg q.2.2]
  · exact Or.inr (hmemS _ (by norm_num))
  · refine Or.inl ⟨σ, ⟨le_rfl, hσρ⟩, ?_⟩
    simp only [hγ]
    rw [← h1, ← h2]
  · refine IsPreconnected.union' ⟨γ ρ, ⟨ρ, ⟨hσρ, le_rfl⟩, rfl⟩, hmemS _ ?_⟩
      (isPreconnected_Icc.image γ hγc.continuousOn) hS
    show p.1 ^ 2 + (ρ * d₁) ^ 2 + (ρ * d₂) ^ 2 = 16
    linarith [hsq ρ]

/-- The manifold of a model of the pants is connected. -/
theorem connectedSpace : ConnectedSpace B.W.carrier := by
  obtain ⟨hsmooth, hinj, hrange, -⟩ := B.isSpaceModel
  have hemb : Topology.IsClosedEmbedding B.ι := hsmooth.continuous.isClosedEmbedding hinj
  have hpre : _root_.IsPreconnected (univ : Set B.W.carrier) := by
    rw [← hemb.isInducing.isPreconnected_image, image_univ, hrange]
    exact isPreconnected_region
  exact { isPreconnected_univ := hpre, toNonempty := ⟨B.σ 0⟩ }

/-! ### The six ends of the ribbons, and the graph -/

omit [NeZero r] in
/-- The map `endMap ε x₀` sends `(x₀, 1/2)` to a marked point of the sphere at `(ε, 0, 0)`. -/
theorem endMap_base {ε : ℝ} (hε : ε ^ 2 = 1) (x₀ : ℝ)
    (p : MarkedPoint r (ClosedOrientedManifold.sphere 2))
    (hpt : (p.pt.1 : EuclideanSpace ℝ (Fin 3)) = EuclideanSpace.single 0 ε) :
    UnitBall.Model.endMap ε x₀ (x₀, 1 / 2) = p.pt := by
  apply Subtype.ext
  rw [UnitBall.Model.coe_endMap hε (by simp), hpt]
  ext i
  fin_cases i <;> simp [UnitBall.Model.endVector]

omit [NeZero r] in
/-- The differential of `endMap ε x₀` at `(x₀, 1/2)` sends `(0, -1)` to minus the tangent
vector of a marked point of the sphere at `(ε, 0, 0)` framed by `(0, 1, 0)`. -/
theorem mfderiv_endMap_base {ε : ℝ} (hε : ε ^ 2 = 1) (x₀ : ℝ)
    (p : MarkedPoint r (ClosedOrientedManifold.sphere 2))
    (hpt : (p.pt.1 : EuclideanSpace ℝ (Fin 3)) = EuclideanSpace.single 0 ε)
    (hvec : spaceVector p.pt p.vec = EuclideanSpace.single 1 1) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (UnitBall.Model.endMap ε x₀) (x₀, 1 / 2) (0, -1) =
      -p.vec := by
  have hU : IsOpen {q : ℝ × ℝ | (q.2 - 1 / 2) ^ 2 + (x₀ - q.1) ^ 2 < (1 / 16) ^ 2} :=
    isOpen_lt (by fun_prop) continuous_const
  have haU : ((x₀, 1 / 2) : ℝ × ℝ) ∈
      {q : ℝ × ℝ | (q.2 - 1 / 2) ^ 2 + (x₀ - q.1) ^ 2 < (1 / 16) ^ 2} := by
    simp
  have hg : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (UnitBall.Model.endMap ε x₀)
      (x₀, 1 / 2) :=
    UnitBall.Model.mdifferentiableAt_endMap hε (by simp)
  have key := UnitBall.Model.spaceVector_mfderiv hg (0, -1)
  rw [endMap_base hε x₀ p hpt] at key
  have hev : (fun q => ((UnitBall.Model.endMap ε x₀ q).1 : EuclideanSpace ℝ (Fin 3)))
      =ᶠ[𝓝 (x₀, 1 / 2)] UnitBall.Model.endVector ε x₀ := by
    filter_upwards [hU.mem_nhds haU] with q hq
    exact UnitBall.Model.coe_endMap hε (le_of_lt (lt_trans hq (by norm_num)))
  rw [hev.fderiv_eq, UnitBall.Model.fderiv_endVector] at key
  apply spaceVector_injective p.pt
  rw [map_neg, hvec]
  exact key

omit [NeZero r] in
/-- The coordinates in space of the point `endMap ε x₀ q` of the sphere, for `q` near
`(x₀, 1/2)`. -/
theorem endMap_coords {ε : ℝ} (hε : ε ^ 2 = 1) {x₀ : ℝ} {q : ℝ × ℝ}
    (hq : (q.2 - 1 / 2) ^ 2 + (x₀ - q.1) ^ 2 < (1 / 16) ^ 2) :
    (UnitBall.Model.endMap ε x₀ q).1 0 =
        ε * Real.sqrt (1 - (q.2 - 1 / 2) ^ 2 - (x₀ - q.1) ^ 2) ∧
      (UnitBall.Model.endMap ε x₀ q).1 1 = q.2 - 1 / 2 ∧
      (UnitBall.Model.endMap ε x₀ q).1 2 = ε * (x₀ - q.1) := by
  rw [UnitBall.Model.coe_endMap hε (le_of_lt (lt_trans hq (by norm_num)))]
  simp [UnitBall.Model.endVector]

omit [NeZero r] in
/-- If near `(x₀, 1/2)` the chart in space at the height `k u` over `q` is the image under `ι`
of the point of the collar `c` at depth `u` over `g q`, then at `(x₀, 1/2)` the embedding is a
product with the collar `c` over a marked point at `g (x₀, 1/2)` framed by `g`. -/
theorem isProductEnd_of_spaceChart {F : ClosedOrientedManifold 2}
    (c : EuclideanHalfSpace 1 × F.carrier → B.W.carrier) (top : Bool) {k : ℝ → ℝ}
    (hk : Continuous k) (hk01 : ∀ u ∈ Ioo (0 : ℝ) (1 / 32), k u ∈ Ioo (0 : ℝ) 1)
    (hk0 : k 0 = level top) (x₀ : ℝ) (d : Bool) (P : MarkedPoint r F) (g : ℝ × ℝ → F.carrier)
    (hc : typicalModule r 0 = P.colour) (hd : d = P.positive) (hg : g (x₀, 1 / 2) = P.pt)
    (hdg : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g (x₀, 1 / 2) (0, -1) = -P.vec)
    (hform : ∀ q : ℝ × ℝ, (q.2 - 1 / 2) ^ 2 + (x₀ - q.1) ^ 2 < (1 / 16) ^ 2 →
      ∀ u ∈ Ioo (0 : ℝ) (1 / 32), ((q.1, q.2, k u) : ℝ × ℝ × ℝ) ∈ nhd ∧
        spaceChart (q.1, q.2, k u) = B.ι (c (Manifold.halfLineMk u, g q))) :
    IsProductEnd c nhd B.chart top ((x₀, 1 / 2), (0, -1), typicalModule r 0, d) P := by
  refine ⟨hc, hd, g, k, {q | (q.2 - 1 / 2) ^ 2 + (x₀ - q.1) ^ 2 < (1 / 16) ^ 2}, 1 / 32,
    isOpen_lt (by fun_prop) continuous_const, by simp, by norm_num, hk.continuousOn, hk01, ?_,
    hg, hdg, ?_⟩
  · have h : Tendsto k (𝓝 0) (𝓝 (k 0)) := hk.continuousAt.tendsto
    rw [hk0] at h
    exact tendsto_nhdsWithin_of_tendsto_nhds h
  · intro q hq u hu
    obtain ⟨h1, h2⟩ := hform q hq u hu
    refine ⟨h1, ?_⟩
    change B.σ (spaceChart (q.1, q.2, k u)) = _
    rw [h2, B.σ_ι]

omit [NeZero r] in
/-- At the point `(1/8, 1/2)` of the bottom face the embedding is a product with the collar
over the positive marked point of the first incoming sphere. -/
theorem isProductEnd_bottom_one :
    IsProductEnd B.W.inCollar nhd B.chart false
      ((1 / 8, 1 / 2), (0, -1), typicalModule r 0, true)
      (MarkedPoint.inl (S' := ClosedOrientedManifold.sphere 2) (sphereLeftMark r)) := by
  have hε : (-1 : ℝ) ^ 2 = 1 := by norm_num
  refine B.isProductEnd_of_spaceChart B.W.inCollar false (k := fun u => u) continuous_id
    (fun u hu => ⟨hu.1, by linarith [hu.2]⟩) (by simp [level]) (1 / 8) true _
    (Sum.inl ∘ UnitBall.Model.endMap (-1) (1 / 8)) rfl rfl ?_ ?_ ?_
  · exact congrArg Sum.inl (endMap_base hε (1 / 8) (sphereLeftMark r) rfl)
  · have h := Manifold.mfderiv_inl_comp (I := 𝓡 2) (I₂ := 𝓘(ℝ, ℝ × ℝ))
      (M' := (ClosedOrientedManifold.sphere 2).carrier) (UnitBall.Model.endMap (-1) (1 / 8))
      (1 / 8, 1 / 2)
    exact (congrArg (fun L => L (0, -1)) h).trans
      (mfderiv_endMap_base hε (1 / 8) (sphereLeftMark r) rfl
        (spaceVector_sphereTangent leftPole _ (inner_single_one leftPole_one)))
  · intro q hq u hu
    have hmem : ((q.1, q.2, u) : ℝ × ℝ × ℝ) ∈ leftNhd := by
      refine ⟨?_, hu.1, by linarith [hu.2]⟩
      simp only
      nlinarith [hq]
    have hcoord : (Manifold.halfLineMk u).1 0 = u := Manifold.halfLineCoord_mk_of_nonneg hu.1.le
    obtain ⟨h0, h1, h2⟩ := endMap_coords hε hq
    have hι := (B.ι_collar (Manifold.halfLineMk u) (by rw [hcoord]; exact hu.2)
      (UnitBall.Model.endMap (-1) (1 / 8) q)).1
    rw [hcoord, h0, h1, h2] at hι
    refine ⟨Or.inl (Or.inl (Or.inl hmem)), ?_⟩
    rw [spaceChart_of_mem_leftNhd hmem, lineTube_of_le (by simp only; linarith [hu.2])]
    refine Eq.trans ?_ hι.symm
    have e : (1 : ℝ) - (q.1 - 1 / 8) ^ 2 - (q.2 - 1 / 2) ^ 2 =
        1 - (q.2 - 1 / 2) ^ 2 - (1 / 8 - q.1) ^ 2 := by ring
    simp only [e]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> ring

omit [NeZero r] in
/-- At the point `(3/8, 1/2)` of the bottom face the embedding is a product with the collar
over the negative marked point of the first incoming sphere. -/
theorem isProductEnd_bottom_two :
    IsProductEnd B.W.inCollar nhd B.chart false
      ((3 / 8, 1 / 2), (0, -1), typicalModule r 0, false)
      (MarkedPoint.inl (S' := ClosedOrientedManifold.sphere 2) (sphereRightMark r)) := by
  have hε : (1 : ℝ) ^ 2 = 1 := by norm_num
  refine B.isProductEnd_of_spaceChart B.W.inCollar false (k := fun u => (1 - (1 - u) ^ 2) / 4)
    (by fun_prop) (fun u hu => ⟨by nlinarith [hu.1, hu.2], by nlinarith [hu.1, hu.2]⟩)
    (by simp [level]) (3 / 8) false _ (Sum.inl ∘ UnitBall.Model.endMap 1 (3 / 8)) rfl rfl
    ?_ ?_ ?_
  · exact congrArg Sum.inl (endMap_base hε (3 / 8) (sphereRightMark r) rfl)
  · have h := Manifold.mfderiv_inl_comp (I := 𝓡 2) (I₂ := 𝓘(ℝ, ℝ × ℝ))
      (M' := (ClosedOrientedManifold.sphere 2).carrier) (UnitBall.Model.endMap 1 (3 / 8))
      (3 / 8, 1 / 2)
    exact (congrArg (fun L => L (0, -1)) h).trans
      (mfderiv_endMap_base hε (3 / 8) (sphereRightMark r) rfl
        (spaceVector_sphereTangent rightPole _ (inner_single_one rightPole_one)))
  · intro q hq u hu
    have hdom : ((-(1 - u), 2 * (q.2 - 1 / 2), 2 * (3 / 8 - q.1)) : ℝ × ℝ × ℝ) ∈
        UnitBall.tubeDomain := by
      refine ⟨?_, ?_⟩
      · change |-(1 - u)| < 1
        rw [abs_lt]
        constructor <;> linarith [hu.1, hu.2]
      · change (2 * (q.2 - 1 / 2)) ^ 2 + (2 * (3 / 8 - q.1)) ^ 2 < (1 / 8) ^ 2
        nlinarith [hq]
    have hcube : capMap (UnitBall.cubeTube (-(1 - u), 2 * (q.2 - 1 / 2), 2 * (3 / 8 - q.1))) =
        (q.1, q.2, (1 - (1 - u) ^ 2) / 4) := by
      have hs : UnitBall.bendSide (-(1 - u)) = -1 :=
        UnitBall.bendSide_of_le (by linarith [hu.2])
      have hc : UnitBall.bendCap (-(1 - u)) = 0 :=
        UnitBall.bendCap_of_le_abs (by rw [abs_neg, abs_of_pos] <;> linarith [hu.2])
      simp only [capMap, UnitBall.cubeTube, hs, hc, Prod.mk.injEq]
      exact ⟨by ring, by ring, by ring⟩
    have hmem : ((q.1, q.2, (1 - (1 - u) ^ 2) / 4) : ℝ × ℝ × ℝ) ∈ capNhd :=
      ⟨_, ⟨_, hdom, rfl⟩, hcube⟩
    have hcoord : (Manifold.halfLineMk u).1 0 = u := Manifold.halfLineCoord_mk_of_nonneg hu.1.le
    obtain ⟨h0, h1, h2⟩ := endMap_coords hε hq
    have hι := (B.ι_collar (Manifold.halfLineMk u) (by rw [hcoord]; exact hu.2)
      (UnitBall.Model.endMap 1 (3 / 8) q)).1
    rw [hcoord, h0, h1, h2] at hι
    refine ⟨Or.inl (Or.inl (Or.inr hmem)), ?_⟩
    rw [spaceChart_of_mem_capNhd hmem, ← hcube, capChart_capMap_cubeTube hdom,
      segTube_of_le (by simp only; linarith [hu.2])]
    refine Eq.trans ?_ hι.symm
    have e : (1 : ℝ) - ((2 * (q.2 - 1 / 2)) ^ 2 + (2 * (3 / 8 - q.1)) ^ 2) / 4 =
        1 - (q.2 - 1 / 2) ^ 2 - (3 / 8 - q.1) ^ 2 := by ring
    simp only [e]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> ring

omit [NeZero r] in
/-- At the point `(5/8, 1/2)` of the bottom face the embedding is a product with the collar
over the positive marked point of the second incoming sphere. -/
theorem isProductEnd_bottom_three :
    IsProductEnd B.W.inCollar nhd B.chart false
      ((5 / 8, 1 / 2), (0, -1), typicalModule r 0, true)
      (MarkedPoint.inr (S := ClosedOrientedManifold.sphere 2) (sphereLeftMark r)) := by
  have hε : (-1 : ℝ) ^ 2 = 1 := by norm_num
  refine B.isProductEnd_of_spaceChart B.W.inCollar false (k := fun u => (1 - (1 - u) ^ 2) / 4)
    (by fun_prop) (fun u hu => ⟨by nlinarith [hu.1, hu.2], by nlinarith [hu.1, hu.2]⟩)
    (by simp [level]) (5 / 8) true _ (Sum.inr ∘ UnitBall.Model.endMap (-1) (5 / 8)) rfl rfl
    ?_ ?_ ?_
  · exact congrArg Sum.inr (endMap_base hε (5 / 8) (sphereLeftMark r) rfl)
  · have h := Manifold.mfderiv_inr_comp (I := 𝓡 2) (I₂ := 𝓘(ℝ, ℝ × ℝ))
      (M := (ClosedOrientedManifold.sphere 2).carrier) (UnitBall.Model.endMap (-1) (5 / 8))
      (5 / 8, 1 / 2)
    exact (congrArg (fun L => L (0, -1)) h).trans
      (mfderiv_endMap_base hε (5 / 8) (sphereLeftMark r) rfl
        (spaceVector_sphereTangent leftPole _ (inner_single_one leftPole_one)))
  · intro q hq u hu
    have hdom : ((1 - u, 2 * (q.2 - 1 / 2), 2 * (q.1 - 5 / 8)) : ℝ × ℝ × ℝ) ∈
        UnitBall.tubeDomain := by
      refine ⟨?_, ?_⟩
      · change |1 - u| < 1
        rw [abs_lt]
        constructor <;> linarith [hu.1, hu.2]
      · change (2 * (q.2 - 1 / 2)) ^ 2 + (2 * (q.1 - 5 / 8)) ^ 2 < (1 / 8) ^ 2
        nlinarith [hq]
    have hcube : capMap (UnitBall.cubeTube (1 - u, 2 * (q.2 - 1 / 2), 2 * (q.1 - 5 / 8))) =
        (q.1, q.2, (1 - (1 - u) ^ 2) / 4) := by
      have hs : UnitBall.bendSide (1 - u) = 1 :=
        UnitBall.bendSide_of_ge (by linarith [hu.2])
      have hc : UnitBall.bendCap (1 - u) = 0 :=
        UnitBall.bendCap_of_le_abs (by rw [abs_of_pos] <;> linarith [hu.2])
      simp only [capMap, UnitBall.cubeTube, hs, hc, Prod.mk.injEq]
      exact ⟨by ring, by ring, by ring⟩
    have hmem : ((q.1, q.2, (1 - (1 - u) ^ 2) / 4) : ℝ × ℝ × ℝ) ∈ capNhd :=
      ⟨_, ⟨_, hdom, rfl⟩, hcube⟩
    have hcoord : (Manifold.halfLineMk u).1 0 = u := Manifold.halfLineCoord_mk_of_nonneg hu.1.le
    obtain ⟨h0, h1, h2⟩ := endMap_coords hε hq
    have hι := (B.ι_collar (Manifold.halfLineMk u) (by rw [hcoord]; exact hu.2)
      (UnitBall.Model.endMap (-1) (5 / 8) q)).2.1
    rw [hcoord, h0, h1, h2] at hι
    refine ⟨Or.inl (Or.inl (Or.inr hmem)), ?_⟩
    rw [spaceChart_of_mem_capNhd hmem, ← hcube, capChart_capMap_cubeTube hdom,
      segTube_of_ge (by simp only; linarith [hu.2])]
    refine Eq.trans ?_ hι.symm
    have e : (1 : ℝ) - ((2 * (q.2 - 1 / 2)) ^ 2 + (2 * (q.1 - 5 / 8)) ^ 2) / 4 =
        1 - (q.2 - 1 / 2) ^ 2 - (5 / 8 - q.1) ^ 2 := by ring
    simp only [e]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> ring

omit [NeZero r] in
/-- At the point `(7/8, 1/2)` of the bottom face the embedding is a product with the collar
over the negative marked point of the second incoming sphere. -/
theorem isProductEnd_bottom_four :
    IsProductEnd B.W.inCollar nhd B.chart false
      ((7 / 8, 1 / 2), (0, -1), typicalModule r 0, false)
      (MarkedPoint.inr (S := ClosedOrientedManifold.sphere 2) (sphereRightMark r)) := by
  have hε : (1 : ℝ) ^ 2 = 1 := by norm_num
  refine B.isProductEnd_of_spaceChart B.W.inCollar false (k := fun u => u) continuous_id
    (fun u hu => ⟨hu.1, by linarith [hu.2]⟩) (by simp [level]) (7 / 8) false _
    (Sum.inr ∘ UnitBall.Model.endMap 1 (7 / 8)) rfl rfl ?_ ?_ ?_
  · exact congrArg Sum.inr (endMap_base hε (7 / 8) (sphereRightMark r) rfl)
  · have h := Manifold.mfderiv_inr_comp (I := 𝓡 2) (I₂ := 𝓘(ℝ, ℝ × ℝ))
      (M := (ClosedOrientedManifold.sphere 2).carrier) (UnitBall.Model.endMap 1 (7 / 8))
      (7 / 8, 1 / 2)
    exact (congrArg (fun L => L (0, -1)) h).trans
      (mfderiv_endMap_base hε (7 / 8) (sphereRightMark r) rfl
        (spaceVector_sphereTangent rightPole _ (inner_single_one rightPole_one)))
  · intro q hq u hu
    have hmem : ((q.1, q.2, u) : ℝ × ℝ × ℝ) ∈ rightNhd := by
      refine ⟨?_, hu.1, by linarith [hu.2]⟩
      simp only
      nlinarith [hq]
    have hcoord : (Manifold.halfLineMk u).1 0 = u := Manifold.halfLineCoord_mk_of_nonneg hu.1.le
    obtain ⟨h0, h1, h2⟩ := endMap_coords hε hq
    have hι := (B.ι_collar (Manifold.halfLineMk u) (by rw [hcoord]; exact hu.2)
      (UnitBall.Model.endMap 1 (7 / 8) q)).2.1
    rw [hcoord, h0, h1, h2] at hι
    refine ⟨Or.inl (Or.inr hmem), ?_⟩
    rw [spaceChart_of_mem_rightNhd hmem, lineTubeR_of_le (by simp only; linarith [hu.2])]
    refine Eq.trans ?_ hι.symm
    have e : (1 : ℝ) - (q.1 - 7 / 8) ^ 2 - (q.2 - 1 / 2) ^ 2 =
        1 - (q.2 - 1 / 2) ^ 2 - (7 / 8 - q.1) ^ 2 := by ring
    simp only [e]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> ring

omit [NeZero r] in
/-- At the point `(1/8, 1/2)` of the top face the embedding is a product with the collar over
the positive marked point of the outgoing sphere. -/
theorem isProductEnd_top_one :
    IsProductEnd B.W.outCollar nhd B.chart true
      ((1 / 8, 1 / 2), (0, -1), typicalModule r 0, true) (sphereLeftMark r) := by
  have hε : (-1 : ℝ) ^ 2 = 1 := by norm_num
  refine B.isProductEnd_of_spaceChart B.W.outCollar true (k := fun u => 1 - u)
    (by fun_prop) (fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩) (by simp [level])
    (1 / 8) true _ (UnitBall.Model.endMap (-1) (1 / 8)) rfl rfl ?_ ?_ ?_
  · exact endMap_base hε (1 / 8) (sphereLeftMark r) rfl
  · exact mfderiv_endMap_base hε (1 / 8) (sphereLeftMark r) rfl
      (spaceVector_sphereTangent leftPole _ (inner_single_one leftPole_one))
  · intro q hq u hu
    have hmem : ((q.1, q.2, 1 - u) : ℝ × ℝ × ℝ) ∈ leftNhd := by
      refine ⟨?_, by linarith [hu.2], by linarith [hu.1]⟩
      simp only
      nlinarith [hq]
    have hcoord : (Manifold.halfLineMk u).1 0 = u := Manifold.halfLineCoord_mk_of_nonneg hu.1.le
    obtain ⟨h0, h1, h2⟩ := endMap_coords hε hq
    refine ⟨Or.inl (Or.inl (Or.inl hmem)), ?_⟩
    rw [spaceChart_of_mem_leftNhd hmem, lineTube_of_ge (by simp only; linarith [hu.2]),
      (B.ι_collar (Manifold.halfLineMk u) (by rw [hcoord]; exact hu.2) _).2.2, hcoord, h0, h1,
      h2]
    have e : (1 : ℝ) - (q.1 - 1 / 8) ^ 2 - (q.2 - 1 / 2) ^ 2 =
        1 - (q.2 - 1 / 2) ^ 2 - (1 / 8 - q.1) ^ 2 := by ring
    simp only [e]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> ring

omit [NeZero r] in
/-- At the point `(7/8, 1/2)` of the top face the embedding is a product with the collar over
the negative marked point of the outgoing sphere. -/
theorem isProductEnd_top_four :
    IsProductEnd B.W.outCollar nhd B.chart true
      ((7 / 8, 1 / 2), (0, -1), typicalModule r 0, false) (sphereRightMark r) := by
  have hε : (1 : ℝ) ^ 2 = 1 := by norm_num
  refine B.isProductEnd_of_spaceChart B.W.outCollar true (k := fun u => 1 - u)
    (by fun_prop) (fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩) (by simp [level])
    (7 / 8) false _ (UnitBall.Model.endMap 1 (7 / 8)) rfl rfl ?_ ?_ ?_
  · exact endMap_base hε (7 / 8) (sphereRightMark r) rfl
  · exact mfderiv_endMap_base hε (7 / 8) (sphereRightMark r) rfl
      (spaceVector_sphereTangent rightPole _ (inner_single_one rightPole_one))
  · intro q hq u hu
    have hmem : ((q.1, q.2, 1 - u) : ℝ × ℝ × ℝ) ∈ rightNhd := by
      refine ⟨?_, by linarith [hu.2], by linarith [hu.1]⟩
      simp only
      nlinarith [hq]
    have hcoord : (Manifold.halfLineMk u).1 0 = u := Manifold.halfLineCoord_mk_of_nonneg hu.1.le
    obtain ⟨h0, h1, h2⟩ := endMap_coords hε hq
    refine ⟨Or.inl (Or.inr hmem), ?_⟩
    rw [spaceChart_of_mem_rightNhd hmem, lineTubeR_of_ge (by simp only; linarith [hu.2]),
      (B.ι_collar (Manifold.halfLineMk u) (by rw [hcoord]; exact hu.2) _).2.2, hcoord, h0, h1,
      h2]
    have e : (1 : ℝ) - (q.1 - 7 / 8) ^ 2 - (q.2 - 1 / 2) ^ 2 =
        1 - (q.2 - 1 / 2) ^ 2 - (7 / 8 - q.1) ^ 2 := by ring
    simp only [e]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> ring

variable (r) in
/-- The ribbon graph of the pants: the drawing of the cube, carried into the pants by the
embedding. -/
def graph : CobordismGraph (S := (sphere r 0).sum (sphere r 0)) (S' := sphere r 0) B.W where
  bottom := bottomBoundary r
  top := topBoundary r
  diagram := diagram r
  nhd := nhd
  chart _ := B.chart
  isOpen_nhd := isOpen_nhd
  support_subset_nhd := support_diagram_subset
  contMDiffOn_chart _ := B.contMDiffOn_chart
  injOn_chart _ := B.injOn_chart
  preservesAt_chart _ _ hp := B.preservesAt_chart hp
  bottom_end := by
    have hne : nhd.Nonempty :=
      ⟨_, Or.inl (Or.inl (Or.inl (strand_zero_mem_leftNhd (s := 1 / 2) (by norm_num))))⟩
    rintro a (rfl | rfl | rfl | rfl)
    · exact ⟨MarkedPoint.inl (sphereLeftMark r), Or.inl ⟨_, Or.inl (Or.inl rfl), rfl⟩, hne,
        B.isProductEnd_bottom_one⟩
    · exact ⟨MarkedPoint.inl (sphereRightMark r), Or.inl ⟨_, Or.inl (Or.inr rfl), rfl⟩, hne,
        B.isProductEnd_bottom_two⟩
    · exact ⟨MarkedPoint.inr (sphereLeftMark r), Or.inr ⟨_, Or.inl (Or.inl rfl), rfl⟩, hne,
        B.isProductEnd_bottom_three⟩
    · exact ⟨MarkedPoint.inr (sphereRightMark r), Or.inr ⟨_, Or.inl (Or.inr rfl), rfl⟩, hne,
        B.isProductEnd_bottom_four⟩
  marks_bottom := by
    have hne : nhd.Nonempty :=
      ⟨_, Or.inl (Or.inl (Or.inl (strand_zero_mem_leftNhd (s := 1 / 2) (by norm_num))))⟩
    rintro p (⟨m, (rfl | rfl) | ⟨h, -⟩, rfl⟩ | ⟨m, (rfl | rfl) | ⟨h, -⟩, rfl⟩)
    · exact ⟨_, Or.inl rfl, hne, B.isProductEnd_bottom_one⟩
    · exact ⟨_, Or.inr (Or.inl rfl), hne, B.isProductEnd_bottom_two⟩
    · exact (h rfl).elim
    · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), hne, B.isProductEnd_bottom_three⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inr rfl)), hne, B.isProductEnd_bottom_four⟩
    · exact (h rfl).elim
  top_end := by
    have hne : nhd.Nonempty :=
      ⟨_, Or.inl (Or.inl (Or.inl (strand_zero_mem_leftNhd (s := 1 / 2) (by norm_num))))⟩
    rintro a (rfl | rfl)
    · exact ⟨sphereLeftMark r, Or.inl (Or.inl rfl), hne, B.isProductEnd_top_one⟩
    · exact ⟨sphereRightMark r, Or.inl (Or.inr rfl), hne, B.isProductEnd_top_four⟩
  marks_top := by
    have hne : nhd.Nonempty :=
      ⟨_, Or.inl (Or.inl (Or.inl (strand_zero_mem_leftNhd (s := 1 / 2) (by norm_num))))⟩
    rintro p ((rfl | rfl) | ⟨h, -⟩)
    · exact ⟨_, Or.inl rfl, hne, B.isProductEnd_top_one⟩
    · exact ⟨_, Or.inr rfl, hne, B.isProductEnd_top_four⟩
    · exact (h rfl).elim

/-! ### The points of the graph and the base points -/

/-- The left pole of the first incoming sphere is the point `(-3, 0, 0)` of space. -/
theorem ι_inEnd_inl_leftPole : B.ι (B.W.inEnd (Sum.inl leftPole)) = (-3, 0, 0) := by
  have h0 : leftPole.1 0 = -1 := by simp [leftPole]
  have h2 : leftPole.1 2 = 0 := by simp [leftPole]
  rw [B.ι_inEnd_inl, h0, leftPole_one, h2]
  norm_num

/-- The right pole of the first incoming sphere is the point `(-1, 0, 0)` of space. -/
theorem ι_inEnd_inl_rightPole : B.ι (B.W.inEnd (Sum.inl rightPole)) = (-1, 0, 0) := by
  have h0 : rightPole.1 0 = 1 := by simp [rightPole]
  have h2 : rightPole.1 2 = 0 := by simp [rightPole]
  rw [B.ι_inEnd_inl, h0, rightPole_one, h2]
  norm_num

/-- The left pole of the second incoming sphere is the point `(1, 0, 0)` of space. -/
theorem ι_inEnd_inr_leftPole : B.ι (B.W.inEnd (Sum.inr leftPole)) = (1, 0, 0) := by
  have h0 : leftPole.1 0 = -1 := by simp [leftPole]
  have h2 : leftPole.1 2 = 0 := by simp [leftPole]
  rw [B.ι_inEnd_inr, h0, leftPole_one, h2]
  norm_num

/-- The right pole of the second incoming sphere is the point `(3, 0, 0)` of space. -/
theorem ι_inEnd_inr_rightPole : B.ι (B.W.inEnd (Sum.inr rightPole)) = (3, 0, 0) := by
  have h0 : rightPole.1 0 = 1 := by simp [rightPole]
  have h2 : rightPole.1 2 = 0 := by simp [rightPole]
  rw [B.ι_inEnd_inr, h0, rightPole_one, h2]
  norm_num

/-- The left pole of the outgoing sphere is the point `(-4, 0, 0)` of space. -/
theorem ι_outEnd_leftPole : B.ι (B.W.outEnd leftPole) = (-4, 0, 0) := by
  rw [B.ι_outEnd]
  simp [leftPole]

/-- The right pole of the outgoing sphere is the point `(4, 0, 0)` of space. -/
theorem ι_outEnd_rightPole : B.ι (B.W.outEnd rightPole) = (4, 0, 0) := by
  rw [B.ι_outEnd]
  simp [rightPole]

/-- On the drawing in the open cube, `ι` reads the embedding as the chart in space. -/
theorem ι_chart_of_mem_support {p : ℝ × ℝ × ℝ} (hp : p ∈ (diagram r).support ∩ openCube) :
    B.ι (B.chart p) = spaceChart p :=
  B.ι_chart (support_diagram_subset hp)

/-- The points of the graph are the points of the pants on the first axis and the points of
the square `[-1, 1] × {0} × [2, 3]`. -/
theorem mem_support_graph_iff (w : B.W.carrier) :
    w ∈ (B.graph r).support ↔ ((B.ι w).2.1 = 0 ∧ (B.ι w).2.2 = 0) ∨
      (|(B.ι w).1| ≤ 1 ∧ (B.ι w).2.1 = 0 ∧ 2 ≤ (B.ι w).2.2 ∧ (B.ι w).2.2 ≤ 3) := by
  have hsupp : (B.graph r).support =
      (⋃ _ : nhd.Nonempty, B.chart '' ((diagram r).support ∩ openCube)) ∪
        B.W.inEnd '' (MarkedPoint.pt '' ((sphere r 0).sum (sphere r 0)).marks) ∪
        B.W.outEnd '' (MarkedPoint.pt '' (sphere r 0).marks) := rfl
  have hD := support_diagram_inter_openCube (r := r)
  have hzero : ∀ s ∈ Ioo (0 : ℝ) 1,
      ((1 / 8, 1 / 2, s) : ℝ × ℝ × ℝ) ∈ (diagram r).support ∩ openCube := fun s hs => by
    rw [hD]
    exact Or.inl (Or.inl (Or.inl ⟨s, hs, rfl⟩))
  have hcap : ∀ s ∈ Ioo (0 : ℝ) 1, capArc s ∈ (diagram r).support ∩ openCube := fun s hs => by
    rw [hD]
    exact Or.inl (Or.inl (Or.inr ⟨s, hs, rfl⟩))
  have htwo : ∀ s ∈ Ioo (0 : ℝ) 1,
      ((7 / 8, 1 / 2, s) : ℝ × ℝ × ℝ) ∈ (diagram r).support ∩ openCube := fun s hs => by
    rw [hD]
    exact Or.inl (Or.inr ⟨s, hs, rfl⟩)
  have hplaque : ∀ q ∈ unitSquare, plaque q ∈ (diagram r).support ∩ openCube := fun q hq => by
    rw [hD]
    exact Or.inr ⟨q, hq, rfl⟩
  have haxis : ∀ {x : B.W.carrier} {a : ℝ}, B.ι x = (a, 0, 0) →
      ((B.ι x).2.1 = 0 ∧ (B.ι x).2.2 = 0) ∨
        (|(B.ι x).1| ≤ 1 ∧ (B.ι x).2.1 = 0 ∧ 2 ≤ (B.ι x).2.2 ∧ (B.ι x).2.2 ≤ 3) :=
    fun h => Or.inl ⟨by rw [h], by rw [h]⟩
  rw [hsupp]
  constructor
  · rintro ((hw | hw) | hw)
    · obtain ⟨-, ⟨-, rfl⟩, p, hp, rfl⟩ := hw
      rw [B.ι_chart_of_mem_support hp]
      rw [hD] at hp
      rcases hp with ((⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩) | ⟨s, hs, rfl⟩) | ⟨q, hq, rfl⟩
      · rw [spaceChart_strand_zero hs]
        exact Or.inl ⟨rfl, rfl⟩
      · rw [spaceChart_capArc hs]
        exact Or.inl ⟨rfl, rfl⟩
      · rw [spaceChart_strand_two hs]
        exact Or.inl ⟨rfl, rfl⟩
      · rw [spaceChart_plaque hq]
        obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hq
        refine Or.inr ⟨abs_le.2 ⟨?_, ?_⟩, rfl, ?_, ?_⟩
        · change -1 ≤ -1 + 2 * q.1
          linarith
        · change -1 + 2 * q.1 ≤ 1
          linarith
        · change 2 ≤ 2 + q.2
          linarith
        · change 2 + q.2 ≤ 3
          linarith
    · obtain ⟨-, ⟨m, hm, rfl⟩, rfl⟩ := hw
      rcases hm with ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩
      · rcases hm with (rfl | rfl) | ⟨h, -⟩
        · exact haxis B.ι_inEnd_inl_leftPole
        · exact haxis B.ι_inEnd_inl_rightPole
        · exact (h rfl).elim
      · rcases hm with (rfl | rfl) | ⟨h, -⟩
        · exact haxis B.ι_inEnd_inr_leftPole
        · exact haxis B.ι_inEnd_inr_rightPole
        · exact (h rfl).elim
    · obtain ⟨-, ⟨m, hm, rfl⟩, rfl⟩ := hw
      rcases hm with (rfl | rfl) | ⟨h, -⟩
      · exact haxis B.ι_outEnd_leftPole
      · exact haxis B.ι_outEnd_rightPole
      · exact (h rfl).elim
  · have hinj : Function.Injective B.ι := B.isSpaceModel.2.1
    have hreg : B.ι w ∈ {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ 4 ^ 2 ∧
        1 ≤ (p.1 + 2) ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ∧
        1 ≤ (p.1 - 2) ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2} := by
      rw [← B.isSpaceModel.2.2.1]
      exact mem_range_self w
    have hchart : ∀ p ∈ (diagram r).support ∩ openCube, spaceChart p = B.ι w →
        w ∈ (⋃ _ : nhd.Nonempty, B.chart '' ((diagram r).support ∩ openCube)) ∪
          B.W.inEnd '' (MarkedPoint.pt '' ((sphere r 0).sum (sphere r 0)).marks) ∪
          B.W.outEnd '' (MarkedPoint.pt '' (sphere r 0).marks) := fun p hp h =>
      Or.inl (Or.inl (mem_iUnion.2 ⟨⟨p, support_diagram_subset hp⟩, p, hp,
        hinj ((B.ι_chart_of_mem_support hp).trans h)⟩))
    have hin : ∀ m ∈ ((sphere r 0).sum (sphere r 0)).marks, B.ι (B.W.inEnd m.pt) = B.ι w →
        w ∈ (⋃ _ : nhd.Nonempty, B.chart '' ((diagram r).support ∩ openCube)) ∪
          B.W.inEnd '' (MarkedPoint.pt '' ((sphere r 0).sum (sphere r 0)).marks) ∪
          B.W.outEnd '' (MarkedPoint.pt '' (sphere r 0).marks) := fun m hm h =>
      Or.inl (Or.inr ⟨m.pt, ⟨m, hm, rfl⟩, hinj h⟩)
    have hout : ∀ m ∈ (sphere r 0).marks, B.ι (B.W.outEnd m.pt) = B.ι w →
        w ∈ (⋃ _ : nhd.Nonempty, B.chart '' ((diagram r).support ∩ openCube)) ∪
          B.W.inEnd '' (MarkedPoint.pt '' ((sphere r 0).sum (sphere r 0)).marks) ∪
          B.W.outEnd '' (MarkedPoint.pt '' (sphere r 0).marks) := fun m hm h =>
      Or.inr ⟨m.pt, ⟨m, hm, rfl⟩, hinj h⟩
    have hL : sphereLeftMark r ∈ (sphere r 0).marks := Or.inl (Or.inl rfl)
    have hR : sphereRightMark r ∈ (sphere r 0).marks := Or.inl (Or.inr rfl)
    obtain ⟨h4, hl, hr⟩ := hreg
    rintro (⟨h1, h2⟩ | ⟨h0, h1, h2, h3⟩)
    · have hw : B.ι w = ((B.ι w).1, 0, 0) := Prod.ext rfl (Prod.ext h1 h2)
      rw [h1, h2] at h4 hl hr
      have hx4 : (B.ι w).1 ≤ 4 := by nlinarith
      have hx4' : -4 ≤ (B.ι w).1 := by nlinarith
      rcases le_or_gt (B.ι w).1 (-3) with hx | hx
      · rcases eq_or_lt_of_le hx4' with h5 | h5
        · refine hout _ hL ?_
          change B.ι (B.W.outEnd leftPole) = _
          rw [B.ι_outEnd_leftPole, hw, ← h5]
        rcases eq_or_lt_of_le hx with h6 | h6
        · refine hin _ (Or.inl ⟨_, hL, rfl⟩) ?_
          change B.ι (B.W.inEnd (Sum.inl leftPole)) = _
          rw [B.ι_inEnd_inl_leftPole, hw, h6]
        · have hs : -3 - (B.ι w).1 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
          refine hchart _ (hzero _ hs) ?_
          rw [spaceChart_strand_zero hs, hw]
          simp only [Prod.mk.injEq, and_true]
          ring
      have hx1 : -1 ≤ (B.ι w).1 := by nlinarith
      rcases le_or_gt (B.ι w).1 1 with hx' | hx'
      · rcases eq_or_lt_of_le hx1 with h5 | h5
        · refine hin _ (Or.inl ⟨_, hR, rfl⟩) ?_
          change B.ι (B.W.inEnd (Sum.inl rightPole)) = _
          rw [B.ι_inEnd_inl_rightPole, hw, ← h5]
        rcases eq_or_lt_of_le hx' with h6 | h6
        · refine hin _ (Or.inr ⟨_, hL, rfl⟩) ?_
          change B.ι (B.W.inEnd (Sum.inr leftPole)) = _
          rw [B.ι_inEnd_inr_leftPole, hw, h6]
        · have hs : (1 - (B.ι w).1) / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
          refine hchart _ (hcap _ hs) ?_
          rw [spaceChart_capArc hs, hw]
          simp only [Prod.mk.injEq, and_true]
          ring
      have hx3 : 3 ≤ (B.ι w).1 := by nlinarith
      rcases eq_or_lt_of_le hx3 with h5 | h5
      · refine hin _ (Or.inr ⟨_, hR, rfl⟩) ?_
        change B.ι (B.W.inEnd (Sum.inr rightPole)) = _
        rw [B.ι_inEnd_inr_rightPole, hw, ← h5]
      rcases eq_or_lt_of_le hx4 with h6 | h6
      · refine hout _ hR ?_
        change B.ι (B.W.outEnd rightPole) = _
        rw [B.ι_outEnd_rightPole, hw, h6]
      · have hs : (B.ι w).1 - 3 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
        refine hchart _ (htwo _ hs) ?_
        rw [spaceChart_strand_two hs, hw]
        simp only [Prod.mk.injEq, and_true]
        ring
    · obtain ⟨h5, h6⟩ := abs_le.1 h0
      have hq : (((B.ι w).1 + 1) / 2, (B.ι w).2.2 - 2) ∈ unitSquare :=
        ⟨⟨by change (0 : ℝ) ≤ ((B.ι w).1 + 1) / 2; linarith,
          by change ((B.ι w).1 + 1) / 2 ≤ (1 : ℝ); linarith⟩,
          ⟨by change (0 : ℝ) ≤ (B.ι w).2.2 - 2; linarith,
            by change (B.ι w).2.2 - 2 ≤ (1 : ℝ); linarith⟩⟩
      refine hchart _ (hplaque _ hq) ?_
      rw [spaceChart_plaque hq]
      refine Prod.ext ?_ (Prod.ext h1.symm ?_)
      · change -1 + 2 * (((B.ι w).1 + 1) / 2) = (B.ι w).1
        ring
      · change 2 + ((B.ι w).2.2 - 2) = (B.ι w).2.2
        ring

/-- The base points of the graph are the lowest points of the three spheres: they have second
coordinate `0` and negative third coordinate. -/
theorem ι_basePoint {y : ↥((B.graph r).support)ᶜ} (hy : y ∈ (B.graph r).basePoints) :
    (B.ι y.1).2.1 = 0 ∧ (B.ι y.1).2.2 < 0 := by
  rcases hy with ⟨x, hx, hxy⟩ | ⟨x, ⟨i, rfl⟩, hxy⟩
  · rcases x with x | x
    · obtain ⟨i, rfl⟩ := ((sphere r 0).inl_mem_range_sumBase (sphere r 0) x).1 hx
      rw [← hxy]
      change (B.ι (B.W.inEnd (Sum.inl bottomPole))).2.1 = 0 ∧
        (B.ι (B.W.inEnd (Sum.inl bottomPole))).2.2 < 0
      rw [B.ι_inEnd_inl]
      simp [bottomPole]
    · obtain ⟨i, rfl⟩ := ((sphere r 0).inr_mem_range_sumBase (sphere r 0) x).1 hx
      rw [← hxy]
      change (B.ι (B.W.inEnd (Sum.inr bottomPole))).2.1 = 0 ∧
        (B.ι (B.W.inEnd (Sum.inr bottomPole))).2.2 < 0
      rw [B.ι_inEnd_inr]
      simp [bottomPole]
  · rw [← hxy]
    change (B.ι (B.W.outEnd bottomPole)).2.1 = 0 ∧ (B.ι (B.W.outEnd bottomPole)).2.2 < 0
    rw [B.ι_outEnd]
    simp [bottomPole]

/-- The base points of the graph form a totally disconnected set: there are three of them. -/
theorem isTotallyDisconnected_basePoints :
    IsTotallyDisconnected ((B.graph r).basePoints) := by
  have hfin : ((B.graph r).basePoints).Finite :=
    Set.Finite.preimage Subtype.val_injective.injOn
      (((Set.finite_range _).image _).union ((Set.finite_range _).image _))
  intro t ht hpre
  by_contra hne
  exact hpre.infinite_of_nontrivial (Set.not_subsingleton_iff.1 hne) (hfin.subset ht)

/-- The part of a point of the pants across the first axis depends continuously on the
point. -/
theorem continuous_transverse :
    Continuous (fun w : B.W.carrier => (⟨(B.ι w).2.1, (B.ι w).2.2⟩ : ℂ)) :=
  Complex.equivRealProdCLM.symm.continuous.comp B.isSpaceModel.1.continuous.snd

/-- Off the graph, the part of a point of the pants across the first axis does not vanish. -/
theorem transverse_ne_zero (y : ↥((B.graph r).support)ᶜ) :
    (⟨(B.ι y.1).2.1, (B.ι y.1).2.2⟩ : ℂ) ≠ 0 := fun h =>
  y.2 ((B.mem_support_graph_iff y.1).2 (Or.inl ⟨congrArg Complex.re h, congrArg Complex.im h⟩))

variable (r) in
/-- The longitude around the first axis, on the complement of the graph: the direction of the
part `(x₁, x₂)` of a point `(x₀, x₁, x₂)` of the pants. -/
def longitude : C(↥((B.graph r).support)ᶜ, Circle) :=
  Circle.unitVectorMap (fun y : ↥((B.graph r).support)ᶜ => (⟨(B.ι y.1).2.1, (B.ι y.1).2.2⟩ : ℂ))
    (B.continuous_transverse.comp continuous_subtype_val) B.transverse_ne_zero

variable (r) in
/-- The class of the pants: the pull-back along the longitude of the class of the circle with
the value of the degree of `V_0`. -/
def cohomologyClass : relativeCohomology ℤ ↥((B.graph r).support)ᶜ
    (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (B.graph r).basePoints 1 :=
  windingClassOn ℤ (B.longitude r) (B.graph r).basePoints B.isTotallyDisconnected_basePoints
    (sphereRightMark r).degree

/-- The longitude of a point with second coordinate `0` and negative third one is `-i`. -/
theorem longitude_eq_of_neg {y : ↥((B.graph r).support)ᶜ} (h1 : (B.ι y.1).2.1 = 0)
    (h2 : (B.ι y.1).2.2 < 0) :
    B.longitude r y = Circle.unitVector (-Complex.I) (neg_ne_zero.2 Complex.I_ne_zero) := by
  have hu : ((Circle.unitVector (-Complex.I) (neg_ne_zero.2 Complex.I_ne_zero) : Circle) : ℂ) =
      -Complex.I := by
    rw [Circle.coe_unitVector]
    simp
  obtain ⟨hv, h⟩ := Circle.eq_unitVector
    (u := Circle.unitVector (-Complex.I) (neg_ne_zero.2 Complex.I_ne_zero))
    (v := (⟨(B.ι y.1).2.1, (B.ι y.1).2.2⟩ : ℂ)) (c := -(B.ι y.1).2.2) (by linarith)
    (by rw [hu]; apply Complex.ext <;> simp [h1])
  exact h.symm

/-- The longitude of a point with negative third coordinate has negative imaginary part. -/
theorem longitude_im_neg {y : ↥((B.graph r).support)ᶜ} (h2 : (B.ι y.1).2.2 < 0) :
    ((B.longitude r y : Circle) : ℂ).im < 0 := by
  change ((⟨(B.ι y.1).2.1, (B.ι y.1).2.2⟩ : ℂ) /
    ((‖(⟨(B.ι y.1).2.1, (B.ι y.1).2.2⟩ : ℂ)‖ : ℝ) : ℂ)).im < 0
  rw [Complex.div_ofReal_im]
  exact div_neg_of_neg_of_pos h2 (norm_pos_iff.2 (B.transverse_ne_zero y))

/-- The class of the pants vanishes on every path between base points which stays in the part
of negative third coordinate. -/
theorem evalPath_cohomologyClass (y₀ y₁ : ↥((B.graph r).support)ᶜ)
    (h₀ : y₀ ∈ (B.graph r).basePoints) (h₁ : y₁ ∈ (B.graph r).basePoints) (γ : Path y₀ y₁)
    (hγ : ∀ t, (B.ι (γ t : B.W.carrier)).2.2 < 0) :
    relativeCohomology.evalPath ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ h₀ h₁ γ
      (B.cohomologyClass r) = 0 := by
  have e₀ := B.longitude_eq_of_neg (B.ι_basePoint h₀).1 (B.ι_basePoint h₀).2
  have e₁ := B.longitude_eq_of_neg (B.ι_basePoint h₁).1 (B.ι_basePoint h₁).2
  refine evalPath_windingClassOn_eq_zero ℤ (B.longitude r) _ _ _ h₀ h₁ γ (e₀.trans e₁.symm)
    (z₀ := Circle.unitVector Complex.I Complex.I_ne_zero) fun t h => ?_
  have h3 := B.longitude_im_neg (y := γ t) (hγ t)
  rw [h, Circle.coe_unitVector] at h3
  norm_num at h3

/-! ### The restrictions of the class to the three spheres -/

/-- The outgoing end sends a point of the sphere other than the marked points to a point of
the pants away from the graph. -/
theorem outEnd_notMem_support {x : (ClosedOrientedManifold.sphere 2).carrier}
    (hx : x ∉ MarkedPoint.pt '' sphereMarks r 0) : B.W.outEnd x ∉ (B.graph r).support := by
  intro h
  rw [B.mem_support_graph_iff, B.ι_outEnd] at h
  dsimp only at h
  have hs := sphere_sq x
  rcases h with h | h
  · refine UnitBall.Model.transverse_ne_zero_of_notMem hx ?_
    have h1 : x.1 1 = 0 := by linarith [h.1]
    have h2 : x.1 2 = 0 := by linarith [h.2]
    rw [transverse_apply]
    exact Complex.ext h1 h2
  · obtain ⟨h0, h1, h2, h3⟩ := h
    have h0' := abs_le.1 h0
    nlinarith

variable (r) in
/-- The outgoing end, as a map from the complement of the marked points of the sphere to the
complement of the graph in the pants. -/
def outEndCompl : C(↥(MarkedPoint.pt '' sphereMarks r 0)ᶜ, ↥((B.graph r).support)ᶜ) :=
  ⟨fun x => ⟨B.W.outEnd x.1, B.outEnd_notMem_support x.2⟩,
    (B.W.outEnd.continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- The restricted outgoing end sends the base point of the sphere to a base point of the
graph. -/
theorem mapsTo_outEndCompl :
    MapsTo (B.outEndCompl r) (Subtype.val ⁻¹' range (fun _ : Fin 1 => bottomPole))
      (B.graph r).basePoints :=
  fun x hx => Or.inr ⟨x.1, hx, rfl⟩

/-- The longitude of the pants restricts, on the outgoing end, to the longitude of the
sphere. -/
theorem longitude_comp_outEndCompl :
    (B.longitude r).comp (B.outEndCompl r) =
      CGP.longitude (MarkedPoint.pt '' sphereMarks r 0) (rightPole_mem_sphereMarks r 0)
        (leftPole_mem_sphereMarks r 0) := by
  ext1 x
  have ht : transverse x.1.1 ≠ 0 := UnitBall.Model.transverse_ne_zero_of_notMem x.2
  have h : (⟨(B.ι (B.W.outEnd x.1)).2.1, (B.ι (B.W.outEnd x.1)).2.2⟩ : ℂ) =
      ((4 * ‖transverse x.1.1‖ : ℝ) : ℂ) * (Circle.unitVector (transverse x.1.1) ht : ℂ) := by
    rw [B.ι_outEnd, Complex.ofReal_mul, mul_assoc, ← Circle.norm_mul_unitVector,
      transverse_apply]
    apply Complex.ext <;> simp
  obtain ⟨hv, hu⟩ := Circle.eq_unitVector (mul_pos four_pos (norm_pos_iff.2 ht)) h
  exact hu.symm

/-- The restriction of the class of the pants to the outgoing sphere is the class of `Ŝ_0`. -/
theorem restrict_out :
    relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 B.W.outEnd
      (sphere r 0).cohomologyClass (B.cohomologyClass r) := by
  refine ⟨B.outEndCompl r, B.mapsTo_outEndCompl, fun x => rfl, ?_⟩
  have hS : (Subtype.val ⁻¹' range (fun _ : Fin 1 => bottomPole) :
      Set ↥(MarkedPoint.pt '' sphereMarks r 0)ᶜ).Subsingleton :=
    subsingleton_preimage_range_const bottomPole
  have h := relativeCohomology.map_windingClassOn ℤ (B.outEndCompl r) B.mapsTo_outEndCompl
    (B.longitude r) B.isTotallyDisconnected_basePoints (fun t ht _ => hS.anti ht)
    (sphereRightMark r).degree
  rw [B.longitude_comp_outEndCompl] at h
  exact h.trans (windingClassOn_eq_windingClass ℤ _ _ hS _ _)

/-- The incoming end sends a point of the two spheres other than the marked points to a point
of the pants away from the graph. -/
theorem inEnd_notMem_support
    {z : ((ClosedOrientedManifold.sphere 2).sum (ClosedOrientedManifold.sphere 2)).carrier}
    (hz : z ∉ MarkedPoint.pt '' (sphere r 0).sumMarks (sphere r 0)) :
    B.W.inEnd z ∉ (B.graph r).support := by
  intro h
  rw [B.mem_support_graph_iff] at h
  rcases z with x | x
  · have hx : x ∉ MarkedPoint.pt '' sphereMarks r 0 := fun hx =>
      hz (((sphere r 0).inl_mem_pt_sumMarks (sphere r 0) x).2 hx)
    rw [B.ι_inEnd_inl] at h
    dsimp only at h
    have hs := sphere_sq x
    rcases h with h | h
    · refine UnitBall.Model.transverse_ne_zero_of_notMem hx ?_
      rw [transverse_apply]
      exact Complex.ext h.1 h.2
    · nlinarith [h.2.2.1, sq_nonneg (x.1 0), sq_nonneg (x.1 1)]
  · have hx : x ∉ MarkedPoint.pt '' sphereMarks r 0 := fun hx =>
      hz (((sphere r 0).inr_mem_pt_sumMarks (sphere r 0) x).2 hx)
    rw [B.ι_inEnd_inr] at h
    dsimp only at h
    have hs := sphere_sq x
    rcases h with h | h
    · refine UnitBall.Model.transverse_ne_zero_of_notMem hx ?_
      rw [transverse_apply]
      exact Complex.ext h.1 h.2
    · nlinarith [h.2.2.1, sq_nonneg (x.1 0), sq_nonneg (x.1 1)]

variable (r) in
/-- The incoming end, as a map from the complement of the marked points of the two spheres to
the complement of the graph in the pants. -/
def inEndCompl : C(↥(MarkedPoint.pt '' (sphere r 0).sumMarks (sphere r 0))ᶜ,
    ↥((B.graph r).support)ᶜ) :=
  ⟨fun z => ⟨B.W.inEnd z.1, B.inEnd_notMem_support z.2⟩,
    (B.W.inEnd.continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- The restricted incoming end sends the base points of the two spheres to base points of the
graph. -/
theorem mapsTo_inEndCompl :
    MapsTo (B.inEndCompl r) (Subtype.val ⁻¹' range ((sphere r 0).sumBase (sphere r 0)))
      (B.graph r).basePoints :=
  fun z hz => Or.inl ⟨z.1, hz, rfl⟩

/-- The base points of the two incoming spheres form a totally disconnected set: there are two
of them. -/
theorem isTotallyDisconnected_sumBase :
    IsTotallyDisconnected (Subtype.val ⁻¹' range ((sphere r 0).sumBase (sphere r 0)) :
      Set ↥(MarkedPoint.pt '' (sphere r 0).sumMarks (sphere r 0))ᶜ) := by
  intro t ht hp
  by_contra hns
  rw [Set.not_subsingleton_iff] at hns
  exact hp.infinite_of_nontrivial hns
    (((Set.finite_range _).preimage Subtype.val_injective.injOn).subset ht)

/-- The part across the first axis of the image of a point of the first incoming sphere is
that of the point. -/
theorem transverse_ι_inEnd_inl (x : (ClosedOrientedManifold.sphere 2).carrier) :
    (⟨(B.ι (B.W.inEnd (Sum.inl x))).2.1, (B.ι (B.W.inEnd (Sum.inl x))).2.2⟩ : ℂ) =
      transverse x.1 := by
  rw [B.ι_inEnd_inl, transverse_apply]

/-- The part across the first axis of the image of a point of the second incoming sphere is
that of the point. -/
theorem transverse_ι_inEnd_inr (x : (ClosedOrientedManifold.sphere 2).carrier) :
    (⟨(B.ι (B.W.inEnd (Sum.inr x))).2.1, (B.ι (B.W.inEnd (Sum.inr x))).2.2⟩ : ℂ) =
      transverse x.1 := by
  rw [B.ι_inEnd_inr, transverse_apply]

/-- The longitude of the pants restricts, on the first incoming sphere, to the longitude of
the sphere. -/
theorem longitude_comp_inEndCompl_sumInl :
    ((B.longitude r).comp (B.inEndCompl r)).comp ((sphere r 0).sumInl (sphere r 0)) =
      CGP.longitude (MarkedPoint.pt '' sphereMarks r 0) (rightPole_mem_sphereMarks r 0)
        (leftPole_mem_sphereMarks r 0) := by
  ext1 x
  have h := B.transverse_ι_inEnd_inl x.1
  exact Circle.unitVector_congr h (h ▸ UnitBall.Model.transverse_ne_zero_of_notMem x.2)
    (UnitBall.Model.transverse_ne_zero_of_notMem x.2)

/-- The longitude of the pants restricts, on the second incoming sphere, to the longitude of
the sphere. -/
theorem longitude_comp_inEndCompl_sumInr :
    ((B.longitude r).comp (B.inEndCompl r)).comp ((sphere r 0).sumInr (sphere r 0)) =
      CGP.longitude (MarkedPoint.pt '' sphereMarks r 0) (rightPole_mem_sphereMarks r 0)
        (leftPole_mem_sphereMarks r 0) := by
  ext1 x
  have h := B.transverse_ι_inEnd_inr x.1
  exact Circle.unitVector_congr h (h ▸ UnitBall.Model.transverse_ne_zero_of_notMem x.2)
    (UnitBall.Model.transverse_ne_zero_of_notMem x.2)

/-- On a space covered by two disjoint open and closed pieces, the class of a map to the
circle is the sum of the extensions by zero of the classes of its restrictions to the pieces. -/
theorem windingClassOn_eq_extend_add_extend {X₁ X₂ Y : Type} [TopologicalSpace X₁]
    [TopologicalSpace X₂] [TopologicalSpace Y] {A : Type*} [AddCommGroup A] (f₁ : C(X₁, Y))
    (f₂ : C(X₂, Y)) (hf₁ : Topology.IsEmbedding f₁) (hf₂ : Topology.IsEmbedding f₂)
    (hcl₁ : IsClopen (range f₁)) (hcl₂ : IsClopen (range f₂))
    (hcov : ∀ y, y ∈ range f₁ ∨ y ∈ range f₂) (hdisj : Disjoint (range f₁) (range f₂))
    (ℓ : C(Y, Circle)) {T : Set Y} (hT : IsTotallyDisconnected T) {S₁ : Set X₁} {S₂ : Set X₂}
    (hS₁ : S₁.Subsingleton) (hS₂ : S₂.Subsingleton) (h₁ : f₁ ⁻¹' T ⊆ S₁) (h₂ : f₂ ⁻¹' T ⊆ S₂)
    (a : A) :
    windingClassOn ℤ ℓ T hT a =
      relativeCohomology.extend ℤ A 1 f₁ hf₁ hcl₁ h₁ (windingClass ℤ (ℓ.comp f₁) S₁ hS₁ a) +
        relativeCohomology.extend ℤ A 1 f₂ hf₂ hcl₂ h₂ (windingClass ℤ (ℓ.comp f₂) S₂ hS₂ a) := by
  have e₁ : relativeCohomology.extend ℤ A 1 f₁ hf₁ hcl₁ h₁ (windingClass ℤ (ℓ.comp f₁) S₁ hS₁ a) =
      Submodule.Quotient.mk (relativeCocycleExtend ℤ A 1 f₁ hf₁ hcl₁ h₁
        ⟨singularCochainMap ℤ A 1 (ℓ.comp f₁) (circleCochain A a),
          singularCochainMap_circleCochain_mem_relativeCocycles ℤ (ℓ.comp f₁) hS₁ a⟩) := rfl
  have e₂ : relativeCohomology.extend ℤ A 1 f₂ hf₂ hcl₂ h₂ (windingClass ℤ (ℓ.comp f₂) S₂ hS₂ a) =
      Submodule.Quotient.mk (relativeCocycleExtend ℤ A 1 f₂ hf₂ hcl₂ h₂
        ⟨singularCochainMap ℤ A 1 (ℓ.comp f₂) (circleCochain A a),
          singularCochainMap_circleCochain_mem_relativeCocycles ℤ (ℓ.comp f₂) hS₂ a⟩) := rfl
  rw [e₁, e₂, ← Submodule.Quotient.mk_add, windingClassOn]
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  change singularCochainMap ℤ A 1 ℓ (circleCochain A a) =
    singularCochainExtend ℤ A 1 f₁ (singularCochainMap ℤ A 1 (ℓ.comp f₁) (circleCochain A a)) +
      singularCochainExtend ℤ A 1 f₂ (singularCochainMap ℤ A 1 (ℓ.comp f₂) (circleCochain A a))
  funext σ
  rw [Pi.add_apply]
  obtain ⟨s₀⟩ : Nonempty (stdSimplex ℝ (Fin (1 + 1))) := inferInstance
  rcases hcov (SingularSimplex.toMap σ s₀) with h | h
  · obtain ⟨τ, rfl⟩ := exists_toSSet_map_eq_of_mem_range f₁ hf₁ hcl₁ σ ⟨s₀, h⟩
    rw [singularCochainExtend_apply_map 1 f₁ hf₁.injective,
      singularCochainExtend_apply_of_not_exists 1 f₂, add_zero, singularCochainMap_comp,
      LinearMap.comp_apply, singularCochainMap_apply ℤ A 1 f₁]
    rintro ⟨τ', hτ'⟩
    have h' := congrArg (fun ρ => SingularSimplex.toMap ρ s₀) hτ'
    simp only [toMap_toSSet_map] at h'
    exact Set.disjoint_left.1 hdisj ⟨_, rfl⟩ ⟨_, h'⟩
  · obtain ⟨τ, rfl⟩ := exists_toSSet_map_eq_of_mem_range f₂ hf₂ hcl₂ σ ⟨s₀, h⟩
    rw [singularCochainExtend_apply_map 1 f₂ hf₂.injective,
      singularCochainExtend_apply_of_not_exists 1 f₁, zero_add, singularCochainMap_comp,
      LinearMap.comp_apply, singularCochainMap_apply ℤ A 1 f₂]
    rintro ⟨τ', hτ'⟩
    have h' := congrArg (fun ρ => SingularSimplex.toMap ρ s₀) hτ'
    simp only [toMap_toSSet_map] at h'
    exact Set.disjoint_left.1 hdisj ⟨_, h'⟩ ⟨_, rfl⟩

/-- The restriction of the class of the pants to the two incoming spheres is the class of
`Ŝ_0 ⊔ Ŝ_0`. -/
theorem restrict_in :
    relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 B.W.inEnd
      ((sphere r 0).sum (sphere r 0)).cohomologyClass (B.cohomologyClass r) := by
  refine ⟨B.inEndCompl r, B.mapsTo_inEndCompl, fun x => rfl, ?_⟩
  have hS : (Subtype.val ⁻¹' range (fun _ : Fin 1 => bottomPole) :
      Set ↥(MarkedPoint.pt '' sphereMarks r 0)ᶜ).Subsingleton :=
    subsingleton_preimage_range_const bottomPole
  have hcov : ∀ y, y ∈ range ((sphere r 0).sumInl (sphere r 0)) ∨
      y ∈ range ((sphere r 0).sumInr (sphere r 0)) := by
    intro y
    rw [DecoratedSurface.range_sumInl, DecoratedSurface.range_sumInr]
    rcases hy : y.1 with a | b
    · exact Or.inl ⟨a, hy.symm⟩
    · exact Or.inr ⟨b, hy.symm⟩
  have hdisj : Disjoint (range ((sphere r 0).sumInl (sphere r 0)))
      (range ((sphere r 0).sumInr (sphere r 0))) := by
    rw [DecoratedSurface.range_sumInl, DecoratedSurface.range_sumInr]
    exact Set.disjoint_left.2 fun y ⟨a, ha⟩ ⟨b, hb⟩ => Sum.inl_ne_inr (ha.trans hb.symm)
  have h := relativeCohomology.map_windingClassOn ℤ (B.inEndCompl r) B.mapsTo_inEndCompl
    (B.longitude r) B.isTotallyDisconnected_basePoints isTotallyDisconnected_sumBase
    (sphereRightMark r).degree
  have key := windingClassOn_eq_extend_add_extend ((sphere r 0).sumInl (sphere r 0))
    ((sphere r 0).sumInr (sphere r 0)) ((sphere r 0).isEmbedding_sumInl (sphere r 0))
    ((sphere r 0).isEmbedding_sumInr (sphere r 0)) ((sphere r 0).isClopen_range_sumInl (sphere r 0))
    ((sphere r 0).isClopen_range_sumInr (sphere r 0)) hcov hdisj
    ((B.longitude r).comp (B.inEndCompl r)) isTotallyDisconnected_sumBase hS hS
    ((sphere r 0).sumInl_preimage_subset (sphere r 0))
    ((sphere r 0).sumInr_preimage_subset (sphere r 0)) (sphereRightMark r).degree
  rw [B.longitude_comp_inEndCompl_sumInl, B.longitude_comp_inEndCompl_sumInr] at key
  exact h.trans key

/-! ### The meridians, and the decorated cobordism -/

/-- The part across the first axis of the image in the pants of a point of a flat disc, read
off from the chart in space. -/
theorem ι_chart_disc {p u v : ℝ × ℝ × ℝ} {c : ℝ}
    (H : ∀ a b : ℝ, a ^ 2 + b ^ 2 ≤ 1 → p + a • u + b • v ∈ nhd ∧
      (spaceChart (p + a • u + b • v)).2 = (-c * b, -c * a))
    {a b : ℝ} (h : a ^ 2 + b ^ 2 ≤ 1) :
    (B.ι (B.chart (p + a • u + b • v))).2 = (-c * b, -c * a) := by
  rw [B.ι_chart (H a b h).1, (H a b h).2]

/-- The boundary of a flat disc across the first axis, of radius less than `2` in space,
carried into the pants, misses the graph. -/
theorem chart_circle_notMem {p u v : ℝ × ℝ × ℝ} {c : ℝ} (hc : 0 < c) (hc2 : c < 2)
    (H : ∀ a b : ℝ, a ^ 2 + b ^ 2 ≤ 1 → p + a • u + b • v ∈ nhd ∧
      (spaceChart (p + a • u + b • v)).2 = (-c * b, -c * a)) (t : ℝ) :
    B.chart (p + Real.cos (2 * Real.pi * t) • u + Real.sin (2 * Real.pi * t) • v) ∈
      ((B.graph r).support)ᶜ := by
  intro hmem
  have h1 : Real.cos (2 * Real.pi * t) ^ 2 + Real.sin (2 * Real.pi * t) ^ 2 ≤ 1 :=
    (Real.cos_sq_add_sin_sq _).le
  have h4 := B.ι_chart_disc H h1
  rw [Prod.ext_iff] at h4
  have h7 := Real.cos_sq_add_sin_sq (2 * Real.pi * t)
  rcases (B.mem_support_graph_iff _).1 hmem with ⟨h2, h3⟩ | ⟨-, -, h3, -⟩
  · have h5 : Real.sin (2 * Real.pi * t) = 0 :=
      (mul_eq_zero.1 (h4.1.symm.trans h2)).resolve_left (neg_ne_zero.2 hc.ne')
    have h6 : Real.cos (2 * Real.pi * t) = 0 :=
      (mul_eq_zero.1 (h4.2.symm.trans h3)).resolve_left (neg_ne_zero.2 hc.ne')
    rw [h5, h6] at h7
    norm_num at h7
  · have h6 : 2 ≤ -c * Real.cos (2 * Real.pi * t) := h3.trans_eq h4.2
    have h8 : 0 ≤ c * (1 + Real.cos (2 * Real.pi * t)) :=
      mul_nonneg hc.le (by linarith [Real.neg_one_le_cos (2 * Real.pi * t)])
    linarith

/-- The boundary of a flat disc across the first axis gives a loop of the complement of the
graph. -/
theorem exists_circleLoop {p u v : ℝ × ℝ × ℝ} {c : ℝ} (hc : 0 < c) (hc2 : c < 2)
    (H : ∀ a b : ℝ, a ^ 2 + b ^ 2 ≤ 1 → p + a • u + b • v ∈ nhd ∧
      (spaceChart (p + a • u + b • v)).2 = (-c * b, -c * a)) :
    ∃ (y : ↥((B.graph r).support)ᶜ) (γ : Path y y), ∀ t : unitInterval,
      (γ t : B.W.carrier) =
        B.chart (p + Real.cos (2 * Real.pi * t) • u + Real.sin (2 * Real.pi * t) • v) := by
  refine ⟨⟨_, B.chart_circle_notMem hc hc2 H 0⟩,
    ⟨⟨fun t => ⟨_, B.chart_circle_notMem hc hc2 H (t : ℝ)⟩, ?_⟩, rfl, ?_⟩, fun t => rfl⟩
  · refine Continuous.subtype_mk ?_ _
    refine B.contMDiffOn_chart.continuousOn.comp_continuous (by fun_prop) fun t => ?_
    exact (H _ _ (Real.cos_sq_add_sin_sq _).le).1
  · refine Subtype.ext ?_
    show B.chart _ = B.chart _
    simp

/-- A loop along the boundary of a flat disc across the first axis winds once clockwise in
longitude. -/
theorem winding_longitude_of_circle {p u v : ℝ × ℝ × ℝ} {c : ℝ} (hc : 0 < c)
    (H : ∀ a b : ℝ, a ^ 2 + b ^ 2 ≤ 1 → p + a • u + b • v ∈ nhd ∧
      (spaceChart (p + a • u + b • v)).2 = (-c * b, -c * a))
    {y : ↥((B.graph r).support)ᶜ} (γ : Path y y)
    (hγ : ∀ t : unitInterval, (γ t : B.W.carrier) =
      B.chart (p + Real.cos (2 * Real.pi * t) • u + Real.sin (2 * Real.pi * t) • v)) :
    Circle.fundamentalGroupEquiv _ (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (γ.map (B.longitude r).continuous))) =
        Multiplicative.ofAdd (-1) := by
  have hc0 : (⟨0, -c⟩ : ℂ) ≠ 0 := fun h => by
    have := congrArg Complex.im h
    simp only [Complex.zero_im] at this
    linarith
  have hA : HasFDerivAt (fun w : ℂ => (⟨0, -c⟩ : ℂ) * (starRingEnd ℂ) w)
      ((⟨0, -c⟩ : ℂ) • (Complex.conjCLE : ℂ →L[ℝ] ℂ)) 0 :=
    (Complex.conjCLE.hasFDerivAt (x := (0 : ℂ))).const_mul _
  refine Circle.winding_of_hasFDerivAt_neg (h := fun w : ℂ =>
    (⟨0, -c⟩ : ℂ) * (starRingEnd ℂ) w) (by fun_prop) (by simp) ?_ hA ?_ _ ?_
  · intro w hw _
    exact mul_ne_zero hc0 ((map_ne_zero _).2 hw)
  · simpa using hc.ne'
  · intro s
    have h1 : Real.cos (2 * Real.pi * s) ^ 2 + Real.sin (2 * Real.pi * s) ^ 2 ≤ 1 :=
      (Real.cos_sq_add_sin_sq _).le
    have h2 := B.ι_chart_disc H h1
    rw [← hγ s, Prod.ext_iff] at h2
    have hk : (⟨0, -c⟩ : ℂ) *
        (starRingEnd ℂ) (Complex.exp (2 * Real.pi * s * Complex.I)) =
        (⟨(B.ι (γ s).1).2.1, (B.ι (γ s).1).2.2⟩ : ℂ) := by
      have h3 : (2 * Real.pi * s * Complex.I : ℂ) = ((2 * Real.pi * s : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [h3]
      refine Complex.ext ?_ ?_
      · refine Eq.trans ?_ h2.1.symm
        rw [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.exp_ofReal_mul_I_im]
        ring
      · refine Eq.trans ?_ h2.2.symm
        rw [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.exp_ofReal_mul_I_re]
        ring
    have hne : (⟨(B.ι (γ s).1).2.1, (B.ι (γ s).1).2.2⟩ : ℂ) ≠ 0 := by
      rw [← hk]
      exact mul_ne_zero hc0 ((map_ne_zero _).2 (Complex.exp_ne_zero _))
    refine ⟨‖(⟨(B.ι (γ s).1).2.1, (B.ι (γ s).1).2.2⟩ : ℂ)‖, norm_pos_iff.2 hne, ?_⟩
    exact hk.trans (Circle.norm_mul_unitVector _ hne)

/-- Minus the value of the class of the pants on the boundary of a flat disc across the first
axis, run by the right-hand rule, is the degree of `V_0`. -/
theorem exists_circleLoop_hasDegree {p u v : ℝ × ℝ × ℝ} {c : ℝ} (hc : 0 < c) (hc2 : c < 2)
    (H : ∀ a b : ℝ, a ^ 2 + b ^ 2 ≤ 1 → p + a • u + b • v ∈ nhd ∧
      (spaceChart (p + a • u + b • v)).2 = (-c * b, -c * a)) :
    ∃ (y : ↥((B.graph r).support)ᶜ) (γ : Path y y),
      (∀ t : unitInterval, (γ t : B.W.carrier) =
        B.chart (p + Real.cos (2 * Real.pi * t) • u + Real.sin (2 * Real.pi * t) • v)) ∧
      WeightModuleB.hasDegree r
        (-relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ γ
          (B.cohomologyClass r))
        (typicalModule r 0) := by
  obtain ⟨y, γ, hγ⟩ := B.exists_circleLoop (r := r) hc hc2 H
  refine ⟨y, γ, hγ, ?_⟩
  rw [cohomologyClass, evalLoop_windingClassOn, B.winding_longitude_of_circle hc H γ hγ,
    toAdd_ofAdd, neg_smul, one_smul, neg_neg]
  exact (sphereRightMark r).hasDegree

/-- The colour `V_0` of each ribbon is compatible with the class: minus the value of the class
on a right-hand meridian is the degree of `V_0`. -/
theorem compatible (ρ : Fin 3) :
    ∃ (p u v : ℝ × ℝ × ℝ) (y : ↥((B.graph r).support)ᶜ) (γ : Path y y),
      (diagram r).IsMeridianDisc ρ p u v ∧
      (∀ a b : ℝ, a ^ 2 + b ^ 2 ≤ 1 → p + a • u + b • v ∈ nhd) ∧
      (∀ t : unitInterval, (γ t : B.W.carrier) =
        B.chart (p + Real.cos (2 * Real.pi * t) • u + Real.sin (2 * Real.pi * t) • v)) ∧
      WeightModuleB.hasDegree r
        (-relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ γ
          (B.cohomologyClass r))
        (typicalModule r 0) := by
  have hc : 0 < (3 / 2 + 2 * lineStep (1 / 2)) / 32 := by
    have := lineStep_nonneg (1 / 2)
    linarith
  have hc2 : (3 / 2 + 2 * lineStep (1 / 2)) / 32 < 2 := by
    have := lineStep_le_one (1 / 2)
    linarith
  fin_cases ρ
  · obtain ⟨y, γ, hγ, hd⟩ := B.exists_circleLoop_hasDegree (r := r) hc hc2
      fun a b h => spaceChart_meridianDisc_zero h
    exact ⟨_, _, _, y, γ, isMeridianDisc_zero,
      fun a b h => (spaceChart_meridianDisc_zero h).1, hγ, hd⟩
  · obtain ⟨y, γ, hγ, hd⟩ := B.exists_circleLoop_hasDegree (r := r) (c := 5 / 128)
      (by norm_num) (by norm_num) fun a b h => spaceChart_meridianDisc_one h
    exact ⟨_, _, _, y, γ, isMeridianDisc_one,
      fun a b h => (spaceChart_meridianDisc_one h).1, hγ, hd⟩
  · obtain ⟨y, γ, hγ, hd⟩ := B.exists_circleLoop_hasDegree (r := r) hc hc2
      fun a b h => spaceChart_meridianDisc_two h
    exact ⟨_, _, _, y, γ, isMeridianDisc_two,
      fun a b h => (spaceChart_meridianDisc_two h).1, hγ, hd⟩

variable (r) in
/-- The **pants with weight `n`** from `Ŝ_0 ⊔ Ŝ_0` to `Ŝ_0`: the region of space between the
three spheres, with the three ribbons coloured by `V_0` on the first axis and the coupon, the
class of the longitude and the weight `n`. -/
def cobordism (n : ℤ) : DecoratedCobordism ((sphere r 0).sum (sphere r 0)) (sphere r 0) where
  toBordismB := B.W
  graph := B.graph r
  cohomologyClass := B.cohomologyClass r
  restrict_in := B.restrict_in
  restrict_out := B.restrict_out
  compatible ρ := by
    obtain ⟨p, u, v, y, γ, h1, h2, h3, h4⟩ := B.compatible (r := r) ρ
    have hp : p ∈ nhd := by simpa using h2 0 0 (by norm_num)
    exact ⟨⟨p, hp⟩, p, u, v, y, γ, h1, h2, h3, h4⟩
  weight := n
  admissible x hx := by
    have := B.connectedSpace
    rw [PreconnectedSpace.connectedComponent_eq_univ] at hx
    exact absurd (mem_range_self (f := B.W.inEnd) (Sum.inl bottomPole))
      (disjoint_left.1 hx (mem_univ _))

/-! ### The figure -/

/-- The velocity of the straight run from `(-3, 0, 0)` to `(-4, 0, 0)`. -/
theorem deriv_leftRun (s : ℝ) :
    deriv (fun s : ℝ => ((-3 - s, 0, 0) : ℝ × ℝ × ℝ)) s = (-1, 0, 0) := by
  have h1 : HasDerivAt (fun s : ℝ => ((-3 - s, 0, 0) : ℝ × ℝ × ℝ)) ((-1 : ℝ), 0, 0) s := by
    refine HasDerivAt.prodMk ?_ (hasDerivAt_const s _)
    simpa using (hasDerivAt_id s).const_sub (-3)
  exact h1.deriv

/-- The velocity of the straight run from `(4, 0, 0)` to `(3, 0, 0)`. -/
theorem deriv_rightRun (s : ℝ) :
    deriv (fun s : ℝ => ((4 - s, 0, 0) : ℝ × ℝ × ℝ)) s = (-1, 0, 0) := by
  have h1 : HasDerivAt (fun s : ℝ => ((4 - s, 0, 0) : ℝ × ℝ × ℝ)) ((-1 : ℝ), 0, 0) s := by
    refine HasDerivAt.prodMk ?_ (hasDerivAt_const s _)
    simpa using (hasDerivAt_id s).const_sub 4
  exact h1.deriv

/-- The open first strand lies in the neighbourhood of the drawing. -/
theorem strand_zero_mem_nhd {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    ((1 / 8, 1 / 2, s) : ℝ × ℝ × ℝ) ∈ nhd :=
  support_diagram_subset (r := 1) (by
    rw [support_diagram_inter_openCube]
    exact Or.inl (Or.inl (Or.inl ⟨s, hs, rfl⟩)))

/-- The open cap lies in the neighbourhood of the drawing. -/
theorem capArc_mem_nhd {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : capArc s ∈ nhd :=
  support_diagram_subset (r := 1) (by
    rw [support_diagram_inter_openCube]
    exact Or.inl (Or.inl (Or.inr ⟨s, hs, rfl⟩)))

/-- The open third strand lies in the neighbourhood of the drawing. -/
theorem strand_two_mem_nhd {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    ((7 / 8, 1 / 2, s) : ℝ × ℝ × ℝ) ∈ nhd :=
  support_diagram_subset (r := 1) (by
    rw [support_diagram_inter_openCube]
    exact Or.inl (Or.inr ⟨s, hs, rfl⟩))

/-- The square of the coupon lies in the neighbourhood of the drawing. -/
theorem plaque_mem_nhd {q : ℝ × ℝ} (hq : q ∈ unitSquare) : plaque q ∈ nhd :=
  support_diagram_subset (r := 1) (by
    rw [support_diagram_inter_openCube]
    exact Or.inr ⟨q, hq, rfl⟩)

omit [NeZero r] in
/-- The image in space of a decorated point of the first strand is a point of the left ribbon. -/
theorem image_strand_zero_point {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (a b c : ℝ)
    (V : WeightModuleB r) :
    (B.ι (B.chart (1 / 8, 1 / 2, s)),
      mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) B.ι (B.chart (1 / 8, 1 / 2, s))
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) B.chart (1 / 8, 1 / 2, s)
          (a • ((0, 0, 1) : ℝ × ℝ × ℝ))),
      mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) B.ι (B.chart (1 / 8, 1 / 2, s))
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) B.chart (1 / 8, 1 / 2, s)
          (b • ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) + c • ((0, 0, 1) : ℝ × ℝ × ℝ))), V) =
      (((-3 - s, 0, 0) : ℝ × ℝ × ℝ), a • (((-1 : ℝ), 0, 0) : ℝ × ℝ × ℝ),
        (b * (1 + s + 2 * lineStep s)) • ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) +
          c • (((-1 : ℝ), 0, 0) : ℝ × ℝ × ℝ), V) := by
  have hx := strand_zero_mem_nhd hs
  rw [B.mfderiv_ι_chart hx, B.mfderiv_ι_chart hx, B.ι_chart hx, spaceChart_strand_zero hs,
    map_smul, map_add, map_smul, map_smul, (fderiv_spaceChart_strand_zero hs).1,
    (fderiv_spaceChart_strand_zero hs).2, smul_smul]
  rfl

omit [NeZero r] in
/-- The image in space of a decorated point of the cap is a point of the middle ribbon. -/
theorem image_cap_point {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (a b c : ℝ) (V : WeightModuleB r) :
    (B.ι (B.chart (capArc s)),
      mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) B.ι (B.chart (capArc s))
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) B.chart (capArc s) (a • deriv capArc s)),
      mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) B.ι (B.chart (capArc s))
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) B.chart (capArc s)
          (b • ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) + c • deriv capArc s)), V) =
      (((1 - 2 * s, 0, 0) : ℝ × ℝ × ℝ), a • (((-2 : ℝ), 0, 0) : ℝ × ℝ × ℝ),
        (b * (2 - UnitBall.ballScale (1 - 2 * s))) • ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) +
          c • (((-2 : ℝ), 0, 0) : ℝ × ℝ × ℝ), V) := by
  have hx := capArc_mem_nhd hs
  rw [B.mfderiv_ι_chart hx, B.mfderiv_ι_chart hx, B.ι_chart hx, spaceChart_capArc hs,
    map_smul, map_add, map_smul, map_smul, (fderiv_spaceChart_capArc hs).1,
    (fderiv_spaceChart_capArc hs).2, smul_smul]
  rfl

omit [NeZero r] in
/-- The image in space of a decorated point of the third strand is a point of the right ribbon. -/
theorem image_strand_two_point {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (a b c : ℝ)
    (V : WeightModuleB r) :
    (B.ι (B.chart (7 / 8, 1 / 2, s)),
      mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) B.ι (B.chart (7 / 8, 1 / 2, s))
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) B.chart (7 / 8, 1 / 2, s)
          (a • ((0, 0, -1) : ℝ × ℝ × ℝ))),
      mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) B.ι (B.chart (7 / 8, 1 / 2, s))
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) B.chart (7 / 8, 1 / 2, s)
          (b • ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) + c • ((0, 0, -1) : ℝ × ℝ × ℝ))), V) =
      (((4 - (1 - s), 0, 0) : ℝ × ℝ × ℝ), a • (((-1 : ℝ), 0, 0) : ℝ × ℝ × ℝ),
        (b * (1 + s + 2 * lineStep s)) • ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) +
          c • (((-1 : ℝ), 0, 0) : ℝ × ℝ × ℝ), V) := by
  have hx := strand_two_mem_nhd hs
  have h3 : fderiv ℝ spaceChart (7 / 8, 1 / 2, s) ((0, 0, -1) : ℝ × ℝ × ℝ) = (-1, 0, 0) := by
    have e : ((0, 0, -1) : ℝ × ℝ × ℝ) = -((0, 0, 1) : ℝ × ℝ × ℝ) := by simp
    rw [e, map_neg, (fderiv_spaceChart_strand_two hs).1]
    simp
  have h4 : (3 + s : ℝ) = 4 - (1 - s) := by ring
  rw [B.mfderiv_ι_chart hx, B.mfderiv_ι_chart hx, B.ι_chart hx, spaceChart_strand_two hs,
    map_smul, map_add, map_smul, map_smul, h3, (fderiv_spaceChart_strand_two hs).2, smul_smul,
    h4]
  rfl

/-- The image in space of the figure of the graph, under the map `ι` and its differential: the
three straight ribbons on the first axis, from `(-3, 0, 0)` to `(-4, 0, 0)`, from `(1, 0, 0)`
to `(-1, 0, 0)` and from `(4, 0, 0)` to `(3, 0, 0)`, coloured by `V_0` and framed by the vector
`(0, -1, 0)`, and the square `[-1, 1] × {0} × [2, 3]` coloured by the identity of the unit
object. -/
theorem image_figure_graph :
    ((fun z => (B.ι z.1, mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) B.ι z.1 z.2.1,
        mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) B.ι z.1 z.2.2.1, z.2.2.2)) '' (B.graph r).figure.1,
      (fun w => (B.ι ∘ w.1, w.2)) '' (B.graph r).figure.2) =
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
          Arrow.mk (𝟙 (𝟙_ (WeightModuleB r))))}) := by
  have hne : nhd.Nonempty := ⟨_, strand_zero_mem_nhd (s := 1 / 2) (by norm_num)⟩
  have hfig : (B.graph r).figure = ManifoldFigure.ofChart B.chart
      ({z ∈ (diagram r).figure.1 | z.1 ∈ openCube}, (diagram r).figure.2) :=
    iSup_pos (f := fun h' => ManifoldFigure.ofChart ((B.graph r).chart h')
      ({z ∈ (diagram r).figure.1 | z.1 ∈ openCube}, (diagram r).figure.2)) hne
  have hpos₁ : ∀ s : ℝ, s ∈ Ioo (0 : ℝ) 1 → 0 < 1 + s + 2 * lineStep s := fun s hs =>
    lineRadius_pos hs.1
  have hpos₂ : ∀ s : ℝ, s ∈ Ioo (0 : ℝ) 1 → 0 < 2 - UnitBall.ballScale (1 - 2 * s) := by
    intro s hs
    have h := ballScale_lt_one (t := 1 - 2 * s)
      (abs_lt.2 ⟨by linarith [hs.2], by linarith [hs.1]⟩)
    linarith
  have hflip : ∀ s : ℝ, s ∈ Ioo (0 : ℝ) 1 → 1 - s ∈ Ioo (0 : ℝ) 1 := fun s hs =>
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  rw [hfig, strandFigure_diagram_inter_openCube, couponFigure_diagram]
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) ?_
  · rintro ⟨_, ⟨_, ((⟨s, hs, a, ha, b, hb, c, rfl⟩ | ⟨s, hs, a, ha, b, hb, c, rfl⟩) |
      ⟨s, hs, a, ha, b, hb, c, rfl⟩), rfl⟩, rfl⟩
    · refine Or.inl (Or.inl ⟨s, hs, a, ha, b * (1 + s + 2 * lineStep s),
        mul_pos hb (hpos₁ s hs), c, ?_⟩)
      rw [deriv_leftRun]
      exact B.image_strand_zero_point hs a b c _
    · refine Or.inl (Or.inr ⟨s, hs, a, ha, b * (2 - UnitBall.ballScale (1 - 2 * s)),
        mul_pos hb (hpos₂ s hs), c, ?_⟩)
      rw [UnitBall.deriv_diameter]
      exact B.image_cap_point hs a b c _
    · refine Or.inr ⟨1 - s, hflip s hs, a, ha, b * (1 + s + 2 * lineStep s),
        mul_pos hb (hpos₁ s hs), c, ?_⟩
      rw [deriv_rightRun]
      exact B.image_strand_two_point hs a b c _
  · rintro ((⟨s, hs, a, ha, b, hb, c, rfl⟩ | ⟨s, hs, a, ha, b, hb, c, rfl⟩) |
      ⟨s, hs, a, ha, b, hb, c, rfl⟩)
    · have h := B.image_strand_zero_point hs a (b / (1 + s + 2 * lineStep s)) c
        (typicalModule r 0)
      rw [div_mul_cancel₀ b (hpos₁ s hs).ne'] at h
      refine ⟨_, ⟨(((1 / 8, 1 / 2, s) : ℝ × ℝ × ℝ), a • ((0, 0, 1) : ℝ × ℝ × ℝ),
        (b / (1 + s + 2 * lineStep s)) • ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) +
          c • ((0, 0, 1) : ℝ × ℝ × ℝ), typicalModule r 0),
        Or.inl (Or.inl ⟨s, hs, a, ha, _, div_pos hb (hpos₁ s hs), c, rfl⟩), rfl⟩, ?_⟩
      rw [deriv_leftRun]
      exact h
    · have h := B.image_cap_point hs a (b / (2 - UnitBall.ballScale (1 - 2 * s))) c
        (typicalModule r 0)
      rw [div_mul_cancel₀ b (hpos₂ s hs).ne'] at h
      refine ⟨_, ⟨(capArc s, a • deriv capArc s,
        (b / (2 - UnitBall.ballScale (1 - 2 * s))) • ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) +
          c • deriv capArc s, typicalModule r 0),
        Or.inl (Or.inr ⟨s, hs, a, ha, _, div_pos hb (hpos₂ s hs), c, rfl⟩), rfl⟩, ?_⟩
      rw [UnitBall.deriv_diameter]
      exact h
    · have hs' := hflip s hs
      have h := B.image_strand_two_point hs' a (b / (1 + (1 - s) + 2 * lineStep (1 - s))) c
        (typicalModule r 0)
      rw [div_mul_cancel₀ b (hpos₁ (1 - s) hs').ne', sub_sub_cancel] at h
      refine ⟨_, ⟨(((7 / 8, 1 / 2, 1 - s) : ℝ × ℝ × ℝ), a • ((0, 0, -1) : ℝ × ℝ × ℝ),
        (b / (1 + (1 - s) + 2 * lineStep (1 - s))) • ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) +
          c • ((0, 0, -1) : ℝ × ℝ × ℝ), typicalModule r 0),
        Or.inr ⟨1 - s, hs', a, ha, _, div_pos hb (hpos₁ (1 - s) hs'), c, rfl⟩, rfl⟩, ?_⟩
      rw [deriv_rightRun]
      exact h
  · simp only [ManifoldFigure.ofChart, image_singleton]
    refine congrArg _ (Prod.ext (funext fun q => ?_) rfl)
    change B.ι (B.chart (plaque q.1)) = _
    rw [B.ι_chart (plaque_mem_nhd q.2), spaceChart_plaque q.2]
    rfl

end Model

end CGP.Pants
