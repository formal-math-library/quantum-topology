/-
The carried verticals and the new core as one graph.
-/
import Canon.DGGPR.Proofs.Local.UnionInBordism
import Canon.DGGPR.Proofs.Spanning.Compression.CarriedGraph
import Canon.DGGPR.Proofs.Spanning.Compression.CircleChart

/-!
# The graph of the surgered cylinder before the trade

The standing circle, drawn along the new core, and the carried vertical ribbons are one graph of
the surgered cylinder.

## Main results

* `DGGPR.Spanning.BandSurgery.coreFigure_upTube`: the core as a ribbon in the coordinates.
* `DGGPR.Spanning.BandSurgery.exists_coreGraph`, `DGGPR.Spanning.BandSurgery.exists_startGraph`.
-/

open scoped Manifold ContDiff Topology Real
open CategoryTheory MonoidalCategory RibbonGraphB Set Function BordismB Filter
open CGP.GluingExists (mfderiv_velocity)
open CGP.StandingUnknot (angleCurve circle circleDiagram velocity)

noncomputable section

universe v u

namespace DGGPR.Spanning.BandSurgery

variable {C : Type u} {S : DecoratedSurface C} (B : BandSurgery S)

/-- The direction along the core at an angle. -/
def coreTangent (θ : ℝ) : EuclideanSpace ℝ (Fin (2 + 1)) :=
  mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) B.coreMap (θ, 0, 0) ((1 : ℝ), (0 : ℝ), (0 : ℝ))

/-- The framing of the core at an angle. -/
def coreNormal (θ : ℝ) : EuclideanSpace ℝ (Fin (2 + 1)) :=
  mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) B.coreMap (θ, 0, 0) ((0 : ℝ), (1 : ℝ), (0 : ℝ))

theorem upTube_comp_tubeCover :
    B.upTube ∘ Canon.Link.tubeCover =
      B.coreMap ∘ fun q : ℝ × ℂ => (2 * π * q.1, q.2.re, q.2.im) :=
  funext fun q => B.upTube_exp _ q.2

theorem mfderiv_upTube_fst (s : ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ (2 + 1)) (B.upTube ∘ Canon.Link.tubeCover) (s, 0)
      ((1 : ℝ), (0 : ℂ)) : EuclideanSpace ℝ (Fin (2 + 1))) =
        (2 * π) • B.coreTangent (2 * π * s) ∧
    (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ (2 + 1)) (B.upTube ∘ Canon.Link.tubeCover) (s, 0)
      ((0 : ℝ), (1 : ℂ)) : EuclideanSpace ℝ (Fin (2 + 1))) = B.coreNormal (2 * π * s) := by
  let A : ℝ × ℂ →L[ℝ] ℝ × ℝ × ℝ := ((2 * π) • ContinuousLinearMap.fst ℝ ℝ ℂ).prod
    ((Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).prod
      (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)))
  have hA : (fun q : ℝ × ℂ => (2 * π * q.1, q.2.re, q.2.im)) = A := funext fun q => rfl
  rw [B.upTube_comp_tubeCover, hA]
  have hpt : A (s, 0) = (2 * π * s, 0, 0) := by simp [A]
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) B.coreMap (A (s, 0)) :=
    B.contMDiff_coreMap.mdifferentiableAt (by simp)
  rw [mfderiv_comp (s, (0 : ℂ)) hd A.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv,
    A.fderiv]
  set L : ℝ × ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) B.coreMap (A (s, 0)) with hL
  have hL' : L = mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) B.coreMap (2 * π * s, 0, 0) := by
    rw [hL, hpt]
  constructor
  · show L (A (1, 0)) = _
    rw [show A (1, 0) = (2 * π) • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) by simp [A], map_smul, hL']
    rfl
  · show L (A (0, 1)) = _
    rw [show A (0, 1) = ((0 : ℝ), (1 : ℝ), (0 : ℝ)) by simp [A], hL']
    rfl

/-- The ribbon of the core in the coordinates, by angle. -/
def coreRibbon (G : C) :
    Set (Σ x : B.manifold.carrier,
      TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C) :=
  {z | ∃ θ : ℝ, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
    z = ⟨B.coreMap (θ, 0, 0), a • B.coreTangent θ, b • B.coreNormal θ + c • B.coreTangent θ, G⟩}

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The core as a ribbon, in the coordinates. -/
theorem coreFigure_upTube (G : C) :
    Spanning.coreFigure B.upTube G = (B.coreRibbon G, ∅) := by
  refine Prod.ext (Set.ext fun z => ?_) rfl
  have hpt : ∀ s : ℝ, B.upTube (Canon.Link.tubeCover (s, 0)) = B.coreMap (2 * π * s, 0, 0) :=
    fun s => congrFun B.upTube_comp_tubeCover (s, 0)
  constructor
  · rintro ⟨s, a, ha, b, hb, c, rfl⟩
    obtain ⟨h1, h2⟩ := B.mfderiv_upTube_fst s
    refine ⟨2 * π * s, a * (2 * π), mul_pos ha Real.two_pi_pos, b, hb, c * (2 * π),
      figurePoint_ext (hpt s) ?_ ?_ _⟩
    · rw [← smul_smul, ← h1]
      rfl
    · rw [← smul_smul, ← h1, ← h2]
      rfl
  · rintro ⟨θ, a, ha, b, hb, c, rfl⟩
    obtain ⟨h1, h2⟩ := B.mfderiv_upTube_fst (θ / (2 * π))
    have hθ : 2 * π * (θ / (2 * π)) = θ := mul_div_cancel₀ _ Real.two_pi_pos.ne'
    rw [hθ] at h1 h2
    have hs : ∀ (r : ℝ) (v : EuclideanSpace ℝ (Fin (2 + 1))),
        (r / (2 * π)) • (2 * π) • v = r • v := fun r v => by
      rw [smul_smul, div_mul_cancel₀ _ Real.two_pi_pos.ne']
    refine ⟨θ / (2 * π), a / (2 * π), div_pos ha Real.two_pi_pos, b, hb, c / (2 * π),
      figurePoint_ext (by rw [hpt, hθ]) ?_ ?_ _⟩
    · exact (hs a _).symm.trans (congrArg (fun w => (a / (2 * π)) • w) h1).symm
    · exact (congrArg (fun w => b • B.coreNormal θ + w) (hs c _).symm).trans
        (congrArg₂ (fun u w => b • u + (c / (2 * π)) • w) h2 h1).symm

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The chart of the circle carries velocity and framing to those of the core. -/
theorem mfderiv_circleChart (θ : ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) B.circleChart (angleCurve θ)
      (velocity 0 (angleCurve θ)) : EuclideanSpace ℝ (Fin (2 + 1))) = B.coreTangent θ ∧
    (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) B.circleChart (angleCurve θ)
      ((1 : ℝ), (0 : ℝ), (0 : ℝ)) : EuclideanSpace ℝ (Fin (2 + 1))) = B.coreNormal θ := by
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) B.circleChart (angleCurve θ) :=
    (B.contMDiffAt_circleChart (circle_subset_circleNhd
      (CGP.StandingUnknot.angleCurve_mem_circle θ))).mdifferentiableAt (by simp)
  have hm : ∀ p, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) B.coreMap p :=
    fun p => B.contMDiff_coreMap.mdifferentiableAt (by simp)
  constructor
  · have hl : HasDerivAt (fun t : ℝ => ((t, 0, 0) : ℝ × ℝ × ℝ)) ((1 : ℝ), (0 : ℝ), (0 : ℝ)) θ :=
      (hasDerivAt_id θ).prodMk ((hasDerivAt_const θ (0 : ℝ)).prodMk (hasDerivAt_const θ (0 : ℝ)))
    have he : B.circleChart ∘ angleCurve = B.coreMap ∘ fun t : ℝ => ((t, 0, 0) : ℝ × ℝ × ℝ) := by
      funext t
      have h := B.circleChart_angleCurve t 0
      rwa [show ((0 : ℝ), (0 : ℝ), (0 : ℝ)) = 0 from rfl, add_zero] at h
    refine ((mfderiv_velocity hd (CGP.StandingUnknot.hasDerivAt_angleCurve θ)).trans ?_)
    rw [he]
    exact (mfderiv_velocity (hm _) hl).symm
  · have hl : HasDerivAt (fun t : ℝ => ((θ, t, 0) : ℝ × ℝ × ℝ)) ((0 : ℝ), (1 : ℝ), (0 : ℝ)) 0 :=
      (hasDerivAt_const (0 : ℝ) θ).prodMk
        ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ)))
    have hc : HasDerivAt (fun t : ℝ => angleCurve θ + (t, 0, 0))
        ((1 : ℝ), (0 : ℝ), (0 : ℝ)) 0 :=
      ((hasDerivAt_id (0 : ℝ)).prodMk
        ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk
          (hasDerivAt_const (0 : ℝ) (0 : ℝ)))).const_add (angleCurve θ)
    have he : B.circleChart ∘ (fun t : ℝ => angleCurve θ + (t, 0, 0)) =
        B.coreMap ∘ fun t : ℝ => ((θ, t, 0) : ℝ × ℝ × ℝ) :=
      funext fun t => B.circleChart_angleCurve θ t
    have e0 : angleCurve θ + ((0 : ℝ), (0 : ℝ), (0 : ℝ)) = angleCurve θ := by
      rw [show ((0 : ℝ), (0 : ℝ), (0 : ℝ)) = 0 from rfl, add_zero]
    refine (congrArg (fun y => (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) B.circleChart y
      ((1 : ℝ), (0 : ℝ), (0 : ℝ)) : EuclideanSpace ℝ (Fin (2 + 1)))) e0.symm).trans ?_
    refine ((mfderiv_velocity (by rw [e0]; exact hd) hc).trans ?_)
    rw [he]
    exact (mfderiv_velocity (hm _) hl).symm

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The image of the band of the circle is the ribbon of the core. -/
theorem image_circleFigure (G : C) :
    pushPoint B.circleChart '' RibbonGraphB.bandFigure CGP.StandingUnknot.circle (velocity 0) G =
      B.coreRibbon G := by
  have key : ∀ (θ a b c : ℝ), pushPoint B.circleChart
      (angleCurve θ, a • velocity 0 (angleCurve θ),
        b • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + c • velocity 0 (angleCurve θ), G) =
      ⟨B.coreMap (θ, 0, 0), a • B.coreTangent θ, b • B.coreNormal θ + c • B.coreTangent θ, G⟩ := by
    intro θ a b c
    obtain ⟨h1, h2⟩ := B.mfderiv_circleChart θ
    set L : ℝ × ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) B.circleChart (angleCurve θ)
    have h1' : L (velocity 0 (angleCurve θ)) = B.coreTangent θ := h1
    have h2' : L ((1 : ℝ), (0 : ℝ), (0 : ℝ)) = B.coreNormal θ := h2
    have hp := B.circleChart_angleCurve θ 0
    rw [show ((0 : ℝ), (0 : ℝ), (0 : ℝ)) = 0 from rfl, add_zero] at hp
    refine figurePoint_ext hp ?_ ?_ _
    · show L (a • velocity 0 (angleCurve θ)) = _
      rw [map_smul, h1']
    · show L (b • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + c • velocity 0 (angleCurve θ)) = _
      rw [map_add, map_smul, map_smul, h1', h2']
  ext z
  constructor
  · rintro ⟨_, ⟨p, hp, a, ha, b, hb, c, rfl⟩, rfl⟩
    obtain ⟨θ, -, rfl⟩ := CGP.StandingUnknot.exists_angle hp
    exact ⟨θ, a, ha, b, hb, c, key θ a b c⟩
  · rintro ⟨θ, a, ha, b, hb, c, rfl⟩
    exact ⟨_, ⟨_, CGP.StandingUnknot.angleCurve_mem_circle θ, a, ha, b, hb, c, rfl⟩, key θ a b c⟩

/-- **The core as a graph without free ends.** -/
theorem exists_coreGraph (G : C) :
    ∃ T : CobordismGraph (S := S.unmarked) (S' := S.unmarked) B.manifold,
      T.figure = (B.coreRibbon G, ∅) ∧ ∀ h, ∀ p ∈ T.nhd, T.chart h p ∈ B.thinTube := by
  let T : CobordismGraph (S := S.unmarked) (S' := S.unmarked) B.manifold :=
    { bottom := Boundary.empty
      top := Boundary.empty
      diagram := circleDiagram G
      nhd := circleNhd
      chart := fun _ => B.circleChart
      isOpen_nhd := isOpen_circleNhd
      support_subset_nhd := fun p hp =>
        circle_subset_circleNhd ((CGP.StandingUnknot.circleDiagram_support G).le hp.1)
      contMDiffOn_chart := fun _ p hp => (B.contMDiffAt_circleChart hp).contMDiffWithinAt
      injOn_chart := fun _ => B.injOn_circleChart
      preservesAt_chart := fun _ p hp => B.preservesAt_circleChart hp
      bottom_end := fun a ha => (notMem_empty a ha).elim
      marks_bottom := fun p hp => (notMem_empty p hp).elim
      top_end := fun a ha => (notMem_empty a ha).elim
      marks_top := fun p hp => (notMem_empty p hp).elim }
  have hne : circleNhd.Nonempty :=
    ⟨_, circle_subset_circleNhd (CGP.StandingUnknot.angleCurve_mem_circle 0)⟩
  refine ⟨T, Prod.ext (Set.ext fun z => ?_) (eq_empty_iff_forall_notMem.2 fun z hz => ?_),
    fun _ p hp => B.circleChart_mem_thinTube hp⟩
  · rw [CobordismGraph.mem_figure_fst_iff]
    show _ ↔ z ∈ B.coreRibbon G
    rw [← B.image_circleFigure G]
    constructor
    · rintro ⟨-, w, hw, -, rfl⟩
      exact ⟨w, (congrArg Prod.fst (CGP.StandingUnknot.circleDiagram_figure G)).le hw, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      have hw' : w.1 ∈ CGP.StandingUnknot.circle := by
        obtain ⟨p, hp, a, -, b, -, c, rfl⟩ := hw
        exact hp
      exact ⟨hne, w, (congrArg Prod.fst (CGP.StandingUnknot.circleDiagram_figure G)).ge hw,
        CGP.StandingUnknot.circle_subset_openCube hw', rfl⟩
  · obtain ⟨-, w, ⟨c, rfl⟩, -⟩ := (T.mem_figure_snd_iff z).1 hz
    exact c.elim0

/-- **The carried verticals with the core**, as one graph. -/
theorem exists_startGraph (G : C) :
    ∃ T : CobordismGraph (S := S) (S' := S) B.manifold,
      T.figure = verticalFigure S (fun t x => B.carry (swapPoint S.surface t x)) ⊔
        Spanning.coreFigure B.upTube G := by
  obtain ⟨T₁, h₁, hd₁⟩ := B.exists_carriedGraph
  obtain ⟨T₂, h₂, hd₂⟩ := B.exists_coreGraph G
  obtain ⟨T, e₁, e₂⟩ := CobordismGraph.exists_union T₁ T₂
    fun h h' a ha b hb e => hd₁ h a ha (e ▸ hd₂ h' b hb)
  exact ⟨T, by rw [B.coreFigure_upTube, ← h₁, ← h₂]; exact Prod.ext e₁ e₂⟩

end DGGPR.Spanning.BandSurgery

end
