/-
Nice bordered diagrams.
-/
import Canon.Lemmas.BorderedFloer.Gluing.RadialPush
import Canon.Lemmas.Manifold3.CrossingChart
import Canon.Lemmas.Surface.PlaneChartsDomain
import Mathlib.Analysis.Convex.GaugeRescale

/-!
# Nice bordered diagrams

In a nice bordered diagram every region off the basepoint is a bigon or a square inside the
surface, or a rectangle at the puncture: it contains the sector between two consecutive ends of
arcs, which is a side of it, and has two corners.  The rectangle is given by coordinates that
agree with the polar ones near the puncture.

## Main definitions

* `BorderedFloer.Gluing.endPoint`: polar coordinates between two ends.
* `BorderedFloer.Gluing.IsEndRectangle`, `BorderedFloer.Gluing.IsNiceBordered`: the notions.

## Main results

* `BorderedFloer.Gluing.nonempty_homeomorph_rectangle`: an injective image of a rectangle in a
  surface is an open disc.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Metric HeegaardFloer Manifold3

noncomputable section

namespace BorderedFloer.Gluing

/-- A map of an open rectangle, injective and continuous on it, to a surface has as image an open
disc. -/
theorem nonempty_homeomorph_rectangle {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    {F : ℝ × ℝ → Y} {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (hF : ContinuousOn F (Ioo a b ×ˢ Ioo c d)) (hi : InjOn F (Ioo a b ×ˢ Ioo c d)) :
    IsOpen (F '' (Ioo a b ×ˢ Ioo c d)) ∧
      Nonempty (↥(F '' (Ioo a b ×ˢ Ioo c d)) ≃ₜ ball (0 : ℂ) 1) := by
  set D := Ioo a b ×ˢ Ioo c d
  have hD : IsOpen D := isOpen_Ioo.prod isOpen_Ioo
  have hfr : Module.finrank ℝ (ℝ × ℝ) = Module.finrank ℝ ℂ := by simp
  have hopen : ∀ V ⊆ D, IsOpen V → IsOpen (F '' V) := fun V hV hVo =>
    Brouwer.isOpen_image_of_injOn_of_charts hfr
      (fun x => ⟨OpenPartialHomeomorph.refl _, mem_univ x⟩)
      (fun y => ⟨chartAt ℂ y, mem_chart_source ℂ y⟩) hVo (hF.mono hV) (hi.mono hV)
  have hemb : Topology.IsOpenEmbedding (D.domRestrict F) :=
    .of_continuous_injective_isOpenMap hF.domRestrict hi.injective fun U hU => by
      rw [show D.domRestrict F '' U = F '' (Subtype.val '' U) by rw [image_image]; rfl]
      exact hopen _ (Subtype.coe_image_subset D U) (hD.isOpenMap_subtype_val U hU)
  refine ⟨hopen D Subset.rfl hD, ?_⟩
  set D' := (Complex.equivRealProdCLM : ℂ → ℝ × ℝ) ⁻¹' D
  have hD' : IsOpen D' := hD.preimage Complex.equivRealProdCLM.continuous
  obtain ⟨g, hg, -, -⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    ((convex_Ioo a b).prod (convex_Ioo c d) |>.linear_preimage
      Complex.equivRealProdCLM.toLinearMap)
    (show (interior D').Nonempty by
      rw [hD'.interior_eq]
      exact ⟨Complex.equivRealProdCLM.symm ((a + b) / 2, (c + d) / 2), by
        simp only [D', mem_preimage, ContinuousLinearEquiv.apply_symm_apply]
        exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩⟩)
    (Complex.equivRealProdCLM.antilipschitz.isBounded_preimage
      ((Metric.isBounded_Ioo a b).prod (Metric.isBounded_Ioo c d)))
  rw [show interior ((Complex.equivRealProdCLM.toLinearMap : ℂ → ℝ × ℝ) ⁻¹' D) = D' from
    hD'.interior_eq] at hg
  exact ⟨(Homeomorph.setCongr (Set.range_domRestrict F D)).symm.trans
    (hemb.isEmbedding.toHomeomorph.symm.trans
      ((Complex.equivRealProdCLM.toHomeomorph.sets (s := D') rfl).symm.trans
        ((g.image D').trans (Homeomorph.setCongr hg))))⟩

variable {k : ℕ} {Z : PointedMatchedCircle k} (H : AnalyticBorderedDiagram Z)

/-- The point of the chart at the radius `t` whose angle divides the angles of the ends `q`, `q'`
in the proportion `s`. -/
def endPoint (q q' : Fin (4 * k)) (s t : ℝ) : H.Surface :=
  H.endChart.symm ((t : ℂ) *
    Complex.exp ((((1 - s) * H.angle q + s * H.angle q' : ℝ) : ℂ) * Complex.I))

/-- The set is a rectangle at the puncture between the ends `q` and `q'`: an injective image of
the unit square that is polar up to the radius `3/4` and stays outside that radius beyond it. -/
def IsEndRectangle (q q' : Fin (4 * k)) (R : Set H.Surface) : Prop :=
  ∃ h : ℝ × ℝ → H.Surface, ContinuousOn h (Ioo 0 1 ×ˢ Ioo 0 1) ∧
    InjOn h (Ioo 0 1 ×ˢ Ioo 0 1) ∧ h '' (Ioo 0 1 ×ˢ Ioo 0 1) = R ∧
    ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1,
      (t ≤ 3 / 4 → h (s, t) = endPoint H q q' s t) ∧
      (3 / 4 < t → h (s, t) ∉ H.endChart.symm '' closedBall 0 (3 / 4))

/-- The region has `n` corners, in every choice of crossing charts. -/
def HasCorners {X : Type*} [TopologicalSpace X] (A B : Set X) (n : ℕ) (R : Set X) : Prop :=
  ∀ c : (A ∩ B : Set X) → OpenPartialHomeomorph (univ : Set X) ℂ,
    (∀ p : (A ∩ B : Set X), IsCrossingChart univ A B p (c p)) →
      {d : (A ∩ B : Set X) × ZMod 4 | cornerSet (c d.1) d.2 ⊆ R}.encard = n

/-- The diagram is nice: its crossings have crossing charts, and every region that misses the
direction of the basepoint is either off the chart at the puncture and a bigon or a square, or a
rectangle at the puncture between consecutive ends with two corners. -/
def IsNiceBordered : Prop :=
  (∀ p ∈ H.alphaSet ∩ H.betaSet, ∃ c, IsCrossingChart univ H.alphaSet H.betaSet p c) ∧
  ∀ x, x ∉ H.alphaSet ∪ H.betaSet →
    Disjoint (connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ x) H.baseRay →
    (Disjoint (connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ x) H.endChart.source ∧
        Nonempty (connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ x ≃ₜ ball (0 : ℂ) 1) ∧
        (HasCorners H.alphaSet H.betaSet 2 (connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ x) ∨
          HasCorners H.alphaSet H.betaSet 4 (connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ x))) ∨
      ∃ q q' : Fin (4 * k), q'.val = q.val + 1 ∧
        IsEndRectangle H q q' (connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ x) ∧
        HasCorners H.alphaSet H.betaSet 2 (connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ x)

/-- The polar points are in the chart, with the expected coordinate. -/
theorem endPoint_spec (q q' : Fin (4 * k)) (s : ℝ) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    endPoint H q q' s t ∈ H.endChart.source ∧
      H.endChart (endPoint H q q' s t) = (t : ℂ) *
        Complex.exp ((((1 - s) * H.angle q + s * H.angle q' : ℝ) : ℂ) * Complex.I) := by
  have hb : (t : ℂ) * Complex.exp ((((1 - s) * H.angle q + s * H.angle q' : ℝ) : ℂ) * Complex.I) ∈
      H.endChart.target := mem_endChart_target H (by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg ht.1]
        exact ht.2)
  exact ⟨H.endChart.map_target hb, H.endChart.right_inv hb⟩

/-- Coordinates that are polar up to the radius `3/4` and stay outside beyond it keep the upper
part of the square off the disc of radius `1/2`. -/
theorem notMem_of_polar {q q' : Fin (4 * k)} {s t : ℝ} {x : H.Surface}
    (ha : t ≤ 3 / 4 → x = endPoint H q q' s t)
    (hb : 3 / 4 < t → x ∉ H.endChart.symm '' closedBall 0 (3 / 4)) (ht : t ∈ Ico (1 / 2 : ℝ) 1) :
    x ∉ H.endChart.symm '' ball 0 (1 / 2) := by
  rintro ⟨w, hw, hwe⟩
  rw [mem_ball_zero_iff] at hw
  rcases le_or_gt t (3 / 4) with h | h
  · have h1 := (endPoint_spec H q q' s ⟨by linarith [ht.1], ht.2⟩).2
    rw [← ha h, ← hwe, H.endChart.right_inv (by
      rw [H.endChart_spec.2.2.1, mem_ball_zero_iff]
      linarith)] at h1
    rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [ht.1])] at hw
    exact hw.not_ge ht.1
  · exact hb h ⟨w, mem_closedBall_zero_iff.2 (by linarith), hwe⟩

/-- The regions are open. -/
theorem isOpen_region (x : H.Surface) :
    IsOpen (connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ x) := by
  have := ChartedSpace.locallyConnectedSpace ℂ H.Surface
  exact ((DomainFiniteness.isClosed_alphaSet H).union
    (DomainFiniteness.isClosed_betaSet H)).isOpen_compl.connectedComponentIn

/-- A region is closed in the complement of the curves. -/
theorem mem_region_of_mem_closure {x y : H.Surface} (hy : y ∉ H.alphaSet ∪ H.betaSet)
    (h : y ∈ closure (connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ x)) :
    y ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ x := by
  obtain ⟨z, hz, hzx⟩ := mem_closure_iff_nhds.1 h _
    ((isOpen_region H y).mem_nhds (mem_connectedComponentIn hy))
  rw [connectedComponentIn_eq hzx, ← connectedComponentIn_eq hz]
  exact mem_connectedComponentIn hy

end BorderedFloer.Gluing
