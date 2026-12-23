/-
A ribbon graph coloured by a category near an end of its bordism.
-/
import Canon.Lemmas.DGGPR.LawsHold.Ribbons
import Canon.Lemmas.DGGPR.LawsHold.Support
import Canon.Lemmas.DGGPR.Operations.Gluing.Joint
import Canon.Lemmas.Bordism.Collar

/-!
# Graphs near the ends

In a small part of a collar the points of a ribbon graph are the points over the marked points,
its figure consists of the straight ribbons over them and it has no coupon.  Along the outgoing
collar the parameter of the lines is minus the collar parameter, so that it increases upwards.

## Main definitions

* `DGGPR.collarLine`: the lines of a collar, with the parameter increasing upwards.
* `DGGPR.CobordismGraph.IsStraightBelow`: the graph is straight in a part of a collar.

## Main results

* `DGGPR.CobordismGraph.exists_isStraightBelow_outCollar`,
  `DGGPR.CobordismGraph.exists_isStraightBelow_inCollar`: graphs are straight near the two ends.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB RibbonGraphB.Diagram Set Filter Manifold
open CGP (nearLevel)

noncomputable section

universe v u

namespace DGGPR

variable {C : Type u} {F : ClosedOrientedManifold 2} {X : Type}

/-- The lines of a collar at the face `top`, with the parameter increasing upwards. -/
def collarLine (c : EuclideanHalfSpace 1 × F.carrier → X) (top : Bool) (q : ℝ × F.carrier) : X :=
  c (halfLineMk (-outward top * q.1), q.2)

/-- The two signs of a face cancel. -/
theorem outward_mul_self (top : Bool) (x : ℝ) : -outward top * (-outward top * x) = x := by
  cases top <;> simp [outward]

variable [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]

/-- The lines of a collar are differentiable away from the end. -/
theorem mdifferentiableAt_collarLine {c : EuclideanHalfSpace 1 × F.carrier → X}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c) {top : Bool} {v : ℝ}
    (hv : 0 < -outward top * v) (x : F.carrier) :
    MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) (collarLine c top) (v, x) := by
  have h1 : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞ (fun t => halfLineMk (-outward top * t)) v := by
    rw [contMDiffAt_iff_halfLineCoord_comp]
    refine (show ContDiff ℝ ∞ fun t : ℝ => -outward top * t by fun_prop).contMDiff.contMDiffAt
      |>.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const
      (continuous_const.mul continuous_id)).mem_nhds hv] with t ht
    exact halfLineCoord_mk_of_nonneg (le_of_lt ht)
  exact (hc.contMDiff.contMDiffAt.comp (v, x)
    ((h1.comp (v, x) contMDiffAt_fst).prodMk contMDiffAt_snd)).mdifferentiableAt (by simp)

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {S S' : DecoratedSurface C}

namespace CobordismGraph

variable {W : BordismB S.surface S'.surface}

/-- The graph is straight in the part below `ε` of the collar `c` at the face `top`: its points
there are those over the points of `P`, its figure there consists of the straight ribbons over
`P`, and no coupon reaches there. -/
def IsStraightBelow (T : CobordismGraph (S := S) (S' := S') W)
    (c : EuclideanHalfSpace 1 × F.carrier → W.carrier) (top : Bool) (P : Set (MarkedPoint C F))
    (ε : ℝ) : Prop :=
  (∀ q, halfLineCoord q.1 < ε → (c q ∈ T.support ↔ q.2 ∈ MarkedPoint.pt '' P)) ∧
  {z ∈ T.figure.1 | z.1 ∈ c '' {q | halfLineCoord q.1 < ε}} =
    ribbonsOver (collarLine c top) P {v | -outward top * v ∈ Ioo 0 ε} ∧
  ∀ w ∈ T.figure.2, Disjoint (range w.1) (c '' {q | halfLineCoord q.1 < ε})

variable (T : CobordismGraph (S := S) (S' := S') W)

/-- A graph with germs at the points of a face is straight near it. -/
theorem isStraightBelow_of_germs {top : Bool} {c : EuclideanHalfSpace 1 × F.carrier → W.carrier}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c)
    {P : Set (MarkedPoint C F)}
    (hends : ∀ q, c q ∈ W.inEnd '' (MarkedPoint.pt '' S.marks) ∪
        W.outEnd '' (MarkedPoint.pt '' S'.marks) ↔
      halfLineCoord q.1 = 0 ∧ q.2 ∈ MarkedPoint.pt '' P)
    (hne : ∀ h, ∀ z ∈ T.nhd, ∀ y, T.chart h z ≠ c (halfLineMk 0, y)) {ε : ℝ}
    (a : ↥P → (ℝ × ℝ) × (ℝ × ℝ) × C × Bool)
    (ha : ∀ i, a i ∈ (if top then T.top else T.bottom).pts)
    (has : ∀ i, (a i).2.2.1 = i.1.colour ∧ (a i).2.2.2 = i.1.positive)
    (hG : ∀ i, ∃ (h : T.nhd.Nonempty) (G : Gluing.FaceGerm c T.nhd (T.chart h) top (a i) i.1),
      Gluing.IsGoodGerm T.diagram G ε)
    (hnear : ∀ h, ∀ x ∈ T.diagram.support ∩ openCube, ∀ q, halfLineCoord q.1 ≤ ε →
      T.chart h x = c q → ∃ i : ↥P, q.2 = i.1.pt) :
    T.IsStraightBelow c top P ε := by
  choose hn G hGood using hG
  -- over a point the germ takes every small height
  have hlevel : ∀ i, ∀ u ∈ Ioo 0 ε, ∃ z ∈ nearLevel top (G i).width, (G i).height z = u ∧
      T.chart (hn i) ((a i).1.1, (a i).1.2, z) = c (halfLineMk u, i.1.pt) := by
    intro i u hu
    obtain ⟨z₁, hz₁, hz₁'⟩ := (hGood i).1
    obtain ⟨z, hz, e⟩ := (G i).exists_height_eq hz₁ hu.1 (hu.2.le.trans hz₁'.le)
    have h := ((G i).product _ (G i).mem_dom z hz).2
    rw [(G i).map_eq, e] at h
    exact ⟨z, hz, e, h⟩
  -- the points of the drawing in the part of the collar
  have key : ∀ h, ∀ x ∈ T.diagram.support ∩ openCube, ∀ q, halfLineCoord q.1 < ε →
      T.chart h x = c q → ∃ i, ∃ z ∈ nearLevel top (G i).width,
        x = ((a i).1.1, (a i).1.2, z) ∧ (G i).height z = halfLineCoord q.1 ∧ q.2 = i.1.pt := by
    intro h x hx q hq e
    obtain ⟨i, hi⟩ := hnear h x hx q hq.le e
    have hu : 0 < halfLineCoord q.1 := by
      refine lt_of_le_of_ne (halfLineCoord_nonneg _) fun h0 => ?_
      refine hne h x (T.support_subset_nhd hx) q.2 (e.trans ?_)
      rw [h0, halfLineMk_coord]
    obtain ⟨z, hz, hzu, hze⟩ := hlevel i _ ⟨hu, hq⟩
    refine ⟨i, z, hz, T.injOn_chart h (T.support_subset_nhd hx)
      ((G i).product _ (G i).mem_dom z hz).1 (e.trans ?_), hzu, hi⟩
    rw [hze, halfLineMk_coord, ← hi]
  -- the figure over a point of the drawing near the face
  have himg : ∀ i, ∀ z ∈ nearLevel top (G i).width,
      pushPoint (T.chart (hn i)) '' {w ∈ T.diagram.figure.1 | w.1 = ((a i).1.1, (a i).1.2, z)} =
        coreFigure (collarLine c top) i.1 (-outward top * (G i).height z) := fun i z hz => by
    refine (G i).image_eq_coreFigure (j := id) (Ψ := collarLine c top) ?_ (hGood i).2.1
      (hGood i).2.2.1 (ha i) (has i).1 (has i).2 hz ?_
      (T.mdifferentiableAt_chart (hn i) ((G i).product _ (G i).mem_dom z hz).1)
    · intro u _ y
      simp only [id_eq, collarLine, outward_mul_self]
    · exact mdifferentiableAt_collarLine hc
        (by rw [outward_mul_self]; exact (G i).height_pos z hz) _
  have hcube : ∀ i, ∀ z ∈ nearLevel top (G i).width,
      ((a i).1.1, (a i).1.2, z) ∈ openCube := fun i z hz =>
    ⟨(if top then T.top else T.bottom).mem_openSquare _ (ha i), hz.1⟩
  refine ⟨fun q hq => ⟨fun hmem => ?_, ?_⟩, ?_, fun w hw => ?_⟩
  · -- the points
    rw [CobordismGraph.support, union_assoc] at hmem
    rcases hmem with hmem | hmem
    · obtain ⟨h, x, hx, e⟩ := mem_iUnion.1 hmem
      obtain ⟨i, z, -, -, -, hi⟩ := key h x hx q hq e
      exact ⟨i.1, i.2, hi.symm⟩
    · exact ((hends q).1 hmem).2
  · rintro ⟨p, hp, hpq⟩
    rcases (halfLineCoord_nonneg q.1).eq_or_lt with h0 | h0
    · rw [CobordismGraph.support, union_assoc]
      exact Or.inr ((hends q).2 ⟨h0.symm, p, hp, hpq⟩)
    · obtain ⟨z, hz, -, hze⟩ := hlevel ⟨p, hp⟩ _ ⟨h0, hq⟩
      obtain ⟨ρ, s, hs, e⟩ := (hGood ⟨p, hp⟩).2.2.1 z hz
      refine Or.inl (Or.inl (mem_iUnion.2 ⟨_, _,
        ⟨Or.inl (mem_iUnion.2 ⟨ρ, s, hs, e⟩), hcube _ z hz⟩, hze.trans ?_⟩))
      rw [halfLineMk_coord]
      exact congrArg c (Prod.ext rfl hpq)
  · -- the figure
    ext z
    rw [mem_ribbonsOver_iff]
    constructor
    · rintro ⟨hz, q, hq, hqz⟩
      obtain ⟨h, w, hw, hwc, rfl⟩ := (T.mem_figure_fst_iff z).1 hz
      obtain ⟨i, z₀, hz₀, e, hu, -⟩ := key h w.1
        ⟨T.diagram.mem_support_of_mem_figure_fst hw, hwc⟩ q hq hqz.symm
      refine ⟨i.1, i.2, _, ?_, (himg i z₀ hz₀).subset ⟨w, ⟨hw, e⟩, rfl⟩⟩
      show -outward top * (-outward top * _) ∈ Ioo 0 ε
      rw [outward_mul_self]
      exact ⟨(G i).height_pos z₀ hz₀, hu ▸ hq⟩
    · rintro ⟨p, hp, t, ht, hz⟩
      have ht' : -outward top * t ∈ Ioo 0 ε := ht
      obtain ⟨z₀, hz₀, hzu, -⟩ := hlevel ⟨p, hp⟩ _ ht'
      have hm := (himg ⟨p, hp⟩ z₀ hz₀).ge
        (show z ∈ coreFigure (collarLine c top) p (-outward top * _) by
          rwa [hzu, outward_mul_self])
      obtain ⟨w, ⟨hw, hw1⟩, rfl⟩ := hm
      refine ⟨(T.mem_figure_fst_iff _).2 ⟨hn ⟨p, hp⟩, w, hw, hw1 ▸ hcube _ z₀ hz₀, rfl⟩, ?_⟩
      rw [fst_of_mem_coreFigure hz]
      refine ⟨(halfLineMk (-outward top * t), p.pt), ?_, rfl⟩
      show halfLineCoord (halfLineMk _) < ε
      rw [halfLineCoord_mk_of_nonneg ht'.1.le]
      exact ht'.2
  · -- the coupons
    obtain ⟨h, w₀, ⟨k, rfl⟩, -, hsame⟩ := (T.mem_figure_snd_iff w).1 hw
    rw [hsame.range_eq]
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨r, rfl⟩ ⟨q, hq, e⟩
    obtain ⟨i, z, hz, e', -⟩ := key h (T.diagram.plaque k r.1)
      ⟨Or.inr (mem_iUnion.2 ⟨k, r.1, r.2, rfl⟩), T.diagram.plaque_mem_openCube k r.1 r.2⟩ q hq
      e.symm
    exact (hGood i).2.2.2 k r.1 r.2 z hz e'

/-- **A graph is straight near the outgoing end.** -/
theorem exists_isStraightBelow_outCollar :
    ∃ ε > (0 : ℝ), T.IsStraightBelow W.outCollar true S'.marks ε := by
  obtain ⟨ε, hε, a, ha, -, has, hG, hnear⟩ := Gluing.exists_topGerms T
  refine ⟨ε, hε, T.isStraightBelow_of_germs W.isLocalDiffeomorph_outCollar
    (fun q => ⟨?_, ?_⟩) (fun h z hz => T.chart_ne_outEnd h hz) a
    (fun i => ha ▸ mem_range_self i) has hG hnear⟩
  · rintro (⟨y, -, hy⟩ | ⟨y, hy, hyq⟩)
    · exact absurd hy (W.inCollar_ne_outCollar _ _)
    · obtain rfl := W.injective_outCollar hyq
      exact ⟨halfLineCoord_mk_of_nonneg le_rfl, hy⟩
  · rintro ⟨h0, hq⟩
    refine Or.inr ⟨q.2, hq, congrArg W.outCollar (Prod.ext ?_ rfl)⟩
    rw [← halfLineMk_coord q.1, h0]

/-- **A graph is straight near the incoming end.** -/
theorem exists_isStraightBelow_inCollar :
    ∃ ε > (0 : ℝ), T.IsStraightBelow W.inCollar false S.marks ε := by
  obtain ⟨ε, hε, a, ha, -, has, hG, hnear⟩ := Gluing.exists_bottomGerms T
  refine ⟨ε, hε, T.isStraightBelow_of_germs W.isLocalDiffeomorph_inCollar
    (fun q => ⟨?_, ?_⟩) (fun h z hz => T.chart_ne_inEnd h hz) a
    (fun i => ha ▸ mem_range_self i) has hG hnear⟩
  · rintro (⟨y, hy, hyq⟩ | ⟨y, -, hy⟩)
    · obtain rfl := W.injective_inCollar hyq
      exact ⟨halfLineCoord_mk_of_nonneg le_rfl, hy⟩
    · exact absurd hy.symm (W.inCollar_ne_outCollar _ _)
  · rintro ⟨h0, hq⟩
    refine Or.inl ⟨q.2, hq, congrArg W.inCollar (Prod.ext ?_ rfl)⟩
    rw [← halfLineMk_coord q.1, h0]

end CobordismGraph

end DGGPR

end
