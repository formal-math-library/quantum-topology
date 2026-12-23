/-
The surgered cylinder as the composite of its two halves.
-/
import Canon.Lemmas.DGGPR.LawsHold.Support
import Canon.DGGPR.Proofs.Spanning.Compression.Level.Split.Reach
import Canon.DGGPR.Proofs.Spanning.Compression.Level.Split.Seam

/-!
# The surgered cylinder as a composite

A graph in the surgered cylinder which is the start graph up to the middle level is glued from
a graph in the half below which shows the start graph there and a graph in the half above which
shows the given graph there, with the Maslov correction of the weight.

## Main results

* `DGGPR.Spanning.BandSurgery.LevelCut.exists_isGluing`.
-/

open scoped Manifold ContDiff Topology Real
open Set Function BordismB CategoryTheory MonoidalCategory

noncomputable section

universe v u

namespace DGGPR.Spanning.BandSurgery

variable {C : Type u} [Category.{v} C] {S : DecoratedSurface C} {B : BandSurgery S}
  {γ : Canon.SimpleClosedCurve (𝓡 2) S.surface.toOther.carrier} {c : γ.CutAndCap}

/-- The start figure has no coupons. -/
theorem startFigure_snd (G : C) :
    (B.verticals ⊔ Spanning.coreFigure B.upTube G).2 = ∅ := by
  rw [B.coreFigure_upTube]
  exact union_empty _

variable [MonoidalCategory C] [RightRigidCategory C]

/-- **A graph which is the start graph up to the level is a composite of the halves.** -/
theorem LevelCut.exists_isGluing (K : LevelCut B c) (hc : c.band = B.band) {G : C}
    {T₁ : CobordismGraph (S := S) (S' := K.middle hc G) K.lower}
    {T₂ : CobordismGraph (S := K.middle hc G) (S' := S) K.upper}
    {T : CobordismGraph (S := S) (S' := S) B.manifold}
    (h₁ : T₁.figure.map K.lowerMap = K.below (B.verticals ⊔ Spanning.coreFigure B.upTube G))
    (h₂ : T₂.figure.map K.upperMap = K.above T.figure)
    (hT : {z ∈ T.figure.1 | z.1 ∈ range K.lowerMap} =
      {z ∈ (B.verticals ⊔ Spanning.coreFigure B.upTube G).1 | z.1 ∈ range K.lowerMap})
    (hTc : ∀ w ∈ T.figure.2, ∀ q, w.1 q ∉ range K.lowerMap) (n : ℤ) :
    ∃ n₂ : ℤ, DecoratedCobordism.IsGluing
      (⟨K.lower, T₁, 0⟩ : DecoratedCobordism S (K.middle hc G))
      (⟨K.upper, T₂, n₂⟩ : DecoratedCobordism (K.middle hc G) S)
      (⟨B.manifold, T, n⟩ : DecoratedCobordism S S) := by
  obtain ⟨β, hβ, -⟩ := (K.middle hc G).isLagrangian
  set F := B.verticals ⊔ Spanning.coreFigure B.upTube G
  have e₁ : (T₁.figure.map K.lowerMap).2 = ∅ := by
    rw [h₁]
    exact Set.eq_empty_of_forall_notMem fun w hw => (startFigure_snd G).le hw.1
  have e₂ : (T₂.figure.map K.upperMap).2 = T.figure.2 := by
    rw [h₂]
    exact Set.ext fun w => ⟨And.left, fun hw => ⟨hw, hTc w hw⟩⟩
  have hlvl : range (K.lowerMap ∘ K.lower.outEnd) = range K.lowerMap ∩ range K.upperMap :=
    Set.ext fun x => (K.mem_range_inter_iff x).symm
  refine ⟨n + β.maslovIndexB (K.lower.pushLagrangian S.lagrangian) (K.middle hc G).lagrangian
    (K.upper.pullLagrangian S.lagrangian), K.lowerMap, K.upperMap, K.isGluing, ?_, ?_, ?_,
    β, hβ, by simp⟩
  · have i₁ : ∀ x, x ∈ K.lowerMap '' (⋃ h, T₁.chart h '' (T₁.diagram.support ∩
        RibbonGraphB.openCube)) ↔ ∃ z ∈ F.1, z.1 = x ∧ x ∉ range K.upperMap := by
      intro x
      rw [T₁.iUnion_chart_image_support_eq, image_union]
      constructor
      · rintro (⟨_, ⟨z, hz, rfl⟩, rfl⟩ | ⟨_, hy, rfl⟩)
        · have := h₁.le.1 (mem_image_of_mem _ hz)
          exact ⟨_, this.1, rfl, this.2⟩
        · obtain ⟨w, hw, -⟩ := mem_iUnion₂.1 hy
          exact (e₁.le (mem_image_of_mem _ hw)).elim
      · rintro ⟨z, hz, rfl, hu⟩
        obtain ⟨z', hz', e⟩ := h₁.ge.1 (show z ∈ (K.below F).1 from ⟨hz, hu⟩)
        exact Or.inl ⟨z'.1, ⟨z', hz', rfl⟩, congrArg Sigma.fst e⟩
    have i₂ : ∀ x, x ∈ K.upperMap '' (⋃ h, T₂.chart h '' (T₂.diagram.support ∩
        RibbonGraphB.openCube)) ↔ (∃ z ∈ T.figure.1, z.1 = x ∧ x ∉ range K.lowerMap) ∨
          ∃ w ∈ T.figure.2, x ∈ range w.1 := by
      intro x
      rw [T₂.iUnion_chart_image_support_eq, image_union]
      constructor
      · rintro (⟨_, ⟨z, hz, rfl⟩, rfl⟩ | ⟨_, hy, rfl⟩)
        · have := h₂.le.1 (mem_image_of_mem _ hz)
          exact Or.inl ⟨_, this.1, rfl, this.2⟩
        · obtain ⟨w, hw, q, rfl⟩ := mem_iUnion₂.1 hy
          exact Or.inr ⟨_, e₂.le (mem_image_of_mem _ hw), q, rfl⟩
      · rintro (⟨z, hz, rfl, hl⟩ | ⟨w, hw, q, rfl⟩)
        · obtain ⟨z', hz', e⟩ := h₂.ge.1 (show z ∈ (K.above T.figure).1 from ⟨hz, hl⟩)
          exact Or.inl ⟨z'.1, ⟨z', hz', rfl⟩, congrArg Sigma.fst e⟩
        · obtain ⟨w', hw', e⟩ := e₂.ge hw
          exact Or.inr ⟨w'.1 q, mem_iUnion₂.2 ⟨w', hw', q, rfl⟩,
            congrFun (congrArg Prod.fst e) q⟩
    have iT : (⋃ h, T.chart h '' (T.diagram.support ∩ RibbonGraphB.openCube)) =
        K.lowerMap '' (⋃ h, T₁.chart h '' (T₁.diagram.support ∩ RibbonGraphB.openCube)) ∪
        K.upperMap '' (⋃ h, T₂.chart h '' (T₂.diagram.support ∩ RibbonGraphB.openCube)) ∪
        (K.lowerMap ∘ K.lower.outEnd) '' (MarkedPoint.pt '' (K.middle hc G).marks) := by
      rw [T.iUnion_chart_image_support_eq, ← K.image_startFigure_level hc G]
      ext x
      simp only [mem_union, i₁, i₂]
      constructor
      · rintro (⟨z, hz, rfl⟩ | hx)
        · by_cases hl : z.1 ∈ range K.lowerMap
          · have hzF := (hT.le ⟨hz, hl⟩).1
            by_cases hu : z.1 ∈ range K.upperMap
            · exact Or.inr ⟨z, ⟨hzF, hl, hu⟩, rfl⟩
            · exact Or.inl (Or.inl ⟨z, hzF, rfl, hu⟩)
          · exact Or.inl (Or.inr (Or.inl ⟨z, hz, rfl, hl⟩))
        · obtain ⟨w, hw, hq⟩ := mem_iUnion₂.1 hx
          exact Or.inl (Or.inr (Or.inr ⟨w, hw, hq⟩))
      · rintro ((⟨z, hz, rfl, hu⟩ | ⟨z, hz, rfl, -⟩ | ⟨w, hw, hq⟩) | ⟨z, ⟨hz, hl, -⟩, rfl⟩)
        · exact Or.inl ⟨z, (hT.ge ⟨hz, K.mem_range_of_notMem_upperMap hu⟩).1, rfl⟩
        · exact Or.inl ⟨z, hz, rfl⟩
        · exact Or.inr (mem_iUnion₂.2 ⟨w, hw, hq⟩)
        · exact Or.inl ⟨z, (hT.ge ⟨hz, hl⟩).1, rfl⟩
    have a₁ : ∀ A, K.lowerMap '' (K.lower.inEnd '' A) = B.manifold.inEnd '' A := fun A =>
      (image_image ..).trans (image_congr fun y _ => K.isGluing.apply_inEnd y)
    have a₂ : ∀ A, K.upperMap '' (K.upper.outEnd '' A) = B.manifold.outEnd '' A := fun A =>
      (image_image ..).trans (image_congr fun y _ => K.isGluing.apply_outEnd y)
    have a₃ : ∀ A, K.upperMap '' (K.upper.inEnd '' A) = (K.lowerMap ∘ K.lower.outEnd) '' A :=
      fun A => (image_image ..).trans (image_congr fun y _ => (K.lowerMap_outEnd y).symm)
    simp only [CobordismGraph.support]
    rw [iT]
    simp only [image_union, a₁, a₂, a₃, image_image K.lowerMap K.lower.outEnd]
    ext x
    simp only [mem_union, Function.comp_def]
    tauto
  · rw [hlvl, h₁, h₂]
    ext z
    constructor
    · rintro ⟨hz, hn⟩
      by_cases hl : z.1 ∈ range K.lowerMap
      · exact Or.inl ⟨(hT.le ⟨hz, hl⟩).1, fun hu => hn ⟨hl, hu⟩⟩
      · exact Or.inr ⟨hz, hl⟩
    · rintro (⟨hz, hu⟩ | ⟨hz, hl⟩)
      · exact ⟨(hT.ge ⟨hz, K.mem_range_of_notMem_upperMap hu⟩).1, fun h => hu h.2⟩
      · exact ⟨hz, fun h => hl h.1⟩
  · rw [e₁, e₂, empty_union]

end DGGPR.Spanning.BandSurgery

end
