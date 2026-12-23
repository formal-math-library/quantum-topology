/-
Discs around a point of the sphere and of the torus, for diagrams of genus zero and one.
-/
import Canon.Lemmas.Manifold3.Handlebody
import Canon.Lemmas.RiemannSurface.AngleTorusSquare
import Canon.Lemmas.RiemannSurface.AngleTorusSurface
import Canon.Lemmas.RiemannSurface.SphereCharts
import Canon.Lemmas.Surface.Marked.Closed
import Canon.Lemmas.FundamentalGroup.Sphere

/-!
# Models for bordered diagrams of genus zero and one

The chart of a surface cut down to the unit disc, the connectedness of the sphere and of the torus
with a point removed, and the surfaces of the handlebodies of genus zero and one.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer

namespace BorderedFloer.DiagramModels

section DiscChart

variable {S : Type*} [TopologicalSpace S]

/-- A chart cut down to the preimage of the unit disc. -/
noncomputable def discChart (e : OpenPartialHomeomorph S ℂ) : OpenPartialHomeomorph S ℂ :=
  e.trans (OpenPartialHomeomorph.ofSet (Metric.ball (0 : ℂ) 1) Metric.isOpen_ball)

/-- A holomorphic chart centred at `p` whose image contains the unit disc, cut down to it, is a
holomorphic chart centred at `p` onto the unit disc. -/
theorem discChart_spec [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] (e : OpenPartialHomeomorph S ℂ)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) {p : S} (hp : p ∈ e.source) (h0 : e p = 0)
    (hball : Metric.ball (0 : ℂ) 1 ⊆ e.target) :
    p ∈ (discChart e).source ∧ discChart e p = 0 ∧ (discChart e).target = Metric.ball 0 1 ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (discChart e) (discChart e).source ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (discChart e).symm (discChart e).target := by
  have ht : (discChart e).target = Metric.ball 0 1 := by
    ext z
    simp only [discChart, OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.ofSet_target,
      OpenPartialHomeomorph.ofSet_symm, OpenPartialHomeomorph.ofSet_apply, mem_inter_iff,
      mem_preimage, id_eq]
    exact ⟨And.left, fun h => ⟨h, hball h⟩⟩
  refine ⟨⟨hp, ?_⟩, h0, ht, ?_, ?_⟩
  · change e p ∈ Metric.ball (0 : ℂ) 1
    simp [h0]
  · exact ((contMDiffOn_of_mem_maximalAtlas he).mdifferentiableOn (by simp)).mono fun q hq => hq.1
  · rw [ht]
    exact ((contMDiffOn_symm_of_mem_maximalAtlas he).mdifferentiableOn (by simp)).mono hball

end DiscChart

section Sphere

open Canon.Models.RiemannSphereOnePoint
open scoped OnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold

/-- The chart `1 / z` of the sphere at infinity, cut down to the unit disc. -/
theorem sphere_endChart_spec :
    (OnePoint.infty : OnePoint ℂ) ∈ (discChart chartInfty).source ∧
      discChart chartInfty OnePoint.infty = 0 ∧
      (discChart chartInfty).target = Metric.ball 0 1 ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (discChart chartInfty) (discChart chartInfty).source ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (discChart chartInfty).symm (discChart chartInfty).target :=
  discChart_spec chartInfty (IsManifold.subset_maximalAtlas chartInfty_mem_atlas)
    (by rw [chartInfty_source]; exact ⟨0, sphereInv_infty.symm⟩)
    (by rw [chartInfty_apply, sphereInv_infty]; exact chartZero_coe 0)
    (by rw [chartInfty_target]; exact subset_univ _)

/-- The sphere without infinity is connected. -/
theorem isConnected_compl_infty : IsConnected ({OnePoint.infty}ᶜ : Set (OnePoint ℂ)) := by
  rw [OnePoint.compl_infty]
  exact isConnected_range OnePoint.continuous_coe

/-- The sphere bounds the handlebody of genus zero. -/
theorem sphere_genus_zero : Nonempty (OnePoint ℂ ≃ₜ frontier (Manifold3.handlebody 0)) :=
  Manifold3.nonempty_homeomorph_frontier_handlebody_zero.map fun e =>
    (onePointEquivSphereOfFinrankEq (by simp [Complex.finrank_real_complex])).trans e.symm

end Sphere

section Torus

/-- The chart of the torus at a point, cut down to the unit disc. -/
theorem torus_endChart_spec (p : AngleTorus) :
    p ∈ (discChart (AngleTorus.chart p)).source ∧ discChart (AngleTorus.chart p) p = 0 ∧
      (discChart (AngleTorus.chart p)).target = Metric.ball 0 1 ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (discChart (AngleTorus.chart p))
        (discChart (AngleTorus.chart p)).source ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (discChart (AngleTorus.chart p)).symm
        (discChart (AngleTorus.chart p)).target := by
  refine discChart_spec (AngleTorus.chart p) (IsManifold.chart_mem_maximalAtlas (x := p))
    ⟨AngleTorus.self_mem_angleChart_source p.1, AngleTorus.self_mem_angleChart_source p.2⟩
    (by simp [AngleTorus.chart_apply, AngleTorus.angleChart_apply]) fun z hz => ?_
  have hz' : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
  have h1 := (Complex.abs_re_le_norm z).trans_lt hz'
  have h2 := (Complex.abs_im_le_norm z).trans_lt hz'
  rw [abs_lt] at h1 h2
  have := Real.pi_gt_three
  exact ⟨⟨by change -Real.pi < z.re; linarith, by change z.re < Real.pi; linarith⟩,
    ⟨by change -Real.pi < z.im; linarith, by change z.im < Real.pi; linarith⟩⟩

/-- The torus without a point is connected. -/
theorem isConnected_compl_torus_point (p : AngleTorus) :
    IsConnected ({p}ᶜ : Set AngleTorus) := by
  have hc := fun z : Circle => (Circle.isPathConnected_compl_singleton z).isConnected
  obtain ⟨a, ha⟩ := (hc p.1).nonempty
  obtain ⟨b, hb⟩ := (hc p.2).nonempty
  have h := IsConnected.union (s := ({p.1}ᶜ : Set Circle) ×ˢ univ)
    (t := univ ×ˢ ({p.2}ᶜ : Set Circle)) ⟨(a, b), ⟨ha, trivial⟩, ⟨trivial, hb⟩⟩
    ((hc p.1).prod isConnected_univ) (isConnected_univ.prod (hc p.2))
  convert h.image (fun q : Circle × Circle => AngleTorus.mk q.1 q.2)
    (AngleTorus.continuous_mk continuous_fst continuous_snd).continuousOn using 1
  ext q
  constructor
  · intro hq
    refine ⟨(q.1, q.2), ?_, rfl⟩
    by_cases h1 : q.1 = p.1
    · exact Or.inr ⟨trivial, fun h2 => hq (Prod.ext h1 h2)⟩
    · exact Or.inl ⟨h1, trivial⟩
  · rintro ⟨r, hr, rfl⟩ h
    rcases hr with hr | hr
    · exact hr.1 (congrArg Prod.fst h)
    · exact hr.2 (congrArg Prod.snd h)

/-- The torus is not homeomorphic to the sphere. -/
theorem not_homeomorph_torus_sphere :
    ¬ Nonempty (AngleTorus ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  rintro ⟨e⟩
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  let t : AngleTorus ≃ₜ Circle × Circle :=
    { toFun := fun q => (q.1, q.2)
      invFun := fun q => AngleTorus.mk q.1 q.2
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := AngleTorus.continuous_fst.prodMk AngleTorus.continuous_snd
      continuous_invFun := AngleTorus.continuous_mk continuous_fst continuous_snd }
  exact MarkedModel.not_simplyConnectedSpace_torus
    ((t.symm.trans e).toHomotopyEquiv.simplyConnectedSpace)

end Torus

end BorderedFloer.DiagramModels
