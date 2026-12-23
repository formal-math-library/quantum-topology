/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Assembly.ClosedFaces
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Assembly.Transport
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Collar.FirstSide
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Collar.Middles
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.ClosingPaths
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.FirstGap

/-!
# The gauge of the cut book moved onto the exterior of a closed filling

When the cut book is moved onto an exterior so that the collars end on the rim, by a motion that
fixes the ends of the slits and moves what ends at a pole along its long side, and the closing
paths on the exterior are those of the rim at the corners, a gauge that is one at the outer
corners gives the two ends of the book the labels of the rows.  The edge from the bottom of a
coupon to its outer end then has the element of the coupon as its degree and the outer edge over
the side before the coupon the degree one.

## Main results

* `FurtherProofs.HQFTComparison.exists_path_bottomEdge`: the edge from the bottom, in the page.
* `FurtherProofs.HQFTComparison.exists_path_gapEdge`: the edge before a coupon, in the page.
* `FurtherProofs.HQFTComparison.exists_gauge_closed`: the gauge.
-/

open Set Function CategoryTheory TensorCat DefectTQFT HQFT
open FieldTheoryResults.SurgeryHQFT FieldTheoryResults.CutExterior HQFTExterior
open DefectTQFT.TetraSystem (edgeCurve)
open DefectTQFT.SurgeryHQFT (PathDegree colourDeg mapDegree)
open DefectTQFT.SurgeryHQFT.OpenBook (CutBook cutQuot page punctured pageFront pageBack
  IsRowLabelledAt vertexPt rowPoint page_subset_punctured pageFront_of_mem)
open FieldTheoryResults.PinchCollar (Segment)
open scoped Manifold unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherProofs.HQFTComparison

/-- An edge from a vertex to itself stands still. -/
theorem edgeCurve_self {n : ℕ} (a : Fin n) (t : I) : edgeCurve a a t = stdSimplex.vertex a := by
  show stdSimplex.map ![a, a] _ = _
  rw [show (![a, a] : Fin 2 → Fin n) = (fun _ : Fin 1 => a) ∘ (fun _ => 0) from
    funext fun i => by fin_cases i <;> rfl, ← stdSimplex.map_comp_apply,
    Subsingleton.elim (stdSimplex.map (fun _ : Fin 2 => (0 : Fin 1)) _)
      (stdSimplex.vertex (0 : Fin 1)), stdSimplex.map_vertex]

/-- An edge has no weight off its ends. -/
theorem edgeCurve_apply_eq_zero {n : ℕ} {a b l : Fin n} (ha : a ≠ l) (hb : b ≠ l) (t : I) :
    edgeCurve a b t l = 0 := by
  show stdSimplex.map ![a, b] _ l = _
  rw [FieldTheoryResults.Orbifold.map_coord, Fin.sum_univ_two]
  simp [ha, hb]

variable {X : Type v'} [TopologicalSpace X] [PathConnectedSpace X] {x : X} {k : Type w} [Field k]
  {G : Type w'} [Group G] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}
  {P : Filling S φ} (Q : SurgeryPresentation P) (D : ExteriorData P)

omit [PathConnectedSpace X] in
/-- **The closing path at a top pole** goes along the top of the coupon to its base. -/
theorem pathClass_cornerPath_top (γ : ∀ z, Path x z) (c : Fin P.graph.coupons) :
    pathClass φ γ (cornerPath P (.inl (c, true))) =
      (mapDegree φ γ P.map).deg (topCurve P.graph c) *
        (pathClass φ γ (P.colouring.couponTrack c))⁻¹ := by
  show pathClass φ γ (Path.trans _ _) = _
  rw [pathClass_trans, ← pathClass_symm, pathClass_eq_mapDegree φ γ P.map
    ((rimCurve P.graph (.inl (c, true))).map P.map.continuous) (topCurve P.graph c)
    fun _ => rfl]
  rfl

omit [PathConnectedSpace X] in
/-- **An end of the side before a coupon is moved onto its long side.** -/
theorem exists_movedPoint_pole (c : Fin P.graph.coupons) (d : Bool)
    (y : {z : page Q.slots //
      (Q.layout.segment c).gauge ((Q.layout.segment c).coord z) ≤ 1})
    (hy : (y : page Q.slots) =
      (Q.layout.segment c).firstSide Q.word (stdSimplex.vertex (bif d then 2 else 0))) :
    ∃ u ∈ Ioo (0 : ℝ) 1,
      ((Q.layout.segment c).movedPoint (y, ⟨1, zero_le_one, le_rfl⟩) : ℂ) =
        edgePoint Q c u (poleBox d).2.2 := by
  obtain ⟨h₁, h₂⟩ := (Q.layout.segment c).movedPoint_firstPole Q.word d y hy
  set z : ℂ := ((Q.layout.segment c).movedPoint (y, ⟨1, zero_le_one, le_rfl⟩) : ℂ)
  have hr : (1 : ℝ) ≤ P.graph.size c := Nat.one_le_cast.2 (P.graph.size_pos c)
  change |z.re - (P.firstSlot Q.segments c : ℝ) - ((P.graph.size c : ℝ) - 1) / 2| ≤ 1 / 8 at h₁
  obtain ⟨a, b⟩ := abs_le.1 h₁
  set u : ℝ := (z.re - (P.firstSlot Q.segments c : ℝ) + 3 / 8) / ((P.graph.size c : ℝ) - 1 / 4)
    with hu
  have hne : (P.graph.size c : ℝ) - 1 / 4 ≠ 0 := by linarith
  refine ⟨u, ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩,
    Complex.ext ?_ ?_⟩
  · simp only [edgePoint, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_im, mul_zero, mul_one, sub_zero]
    rw [hu, div_mul_cancel₀ _ hne]
    ring
  · rw [im_edgePoint, h₂]
    cases d <;> norm_num [poleBox]

omit [PathConnectedSpace X] in
/-- **The edge from the bottom to the outer end of a coupon** is, for every degree on the book, a
path below the slots to a point of the long side of the coupon. -/
theorem exists_path_bottomEdge (c : Fin P.graph.coupons) :
    ∃ u ∈ Ioo (0 : ℝ) 1, ∃ q : punctured Q.slots, (q : ℂ) = edgePoint Q c u 1 ∧
      ∃ p : Path (vertexPt (n := Q.slots) .bottom) q, (∀ t, (p t : ℂ).im < 0) ∧
        ∀ ρ : PathDegree (CutBook Q.word Q.layout.rects) G,
          colourDeg (ρ.comap (couponCollar Q c)) (Q.layout.collarOf c)
              ((Q.layout.segment c).edgePoint Q.word (.inl false)) =
            (ρ.comap (pageFront Q.word Q.layout.rects)).deg p := by
  set s := Q.layout.segment c with hs
  have hR : ∀ y : page Q.slots, s.gauge (s.coord y) ≤ 1 →
      y ∈ Q.layout.rects → s.rect (s.coord y) < 1 := fun y hy => (Q.layout.mem_rects_iff c y hy).1
  let h₀ : s.Half := (⟨0, s.size_pos⟩, false, true)
  let side : stdSimplex ℝ (Fin 3) → {z : page Q.slots // s.gauge (s.coord z) ≤ 1} := fun q =>
    ⟨s.firstSide Q.word q, (s.gauge_coord_tri Q.word _ q).1 (s.index_mem _)⟩
  have hT := (s.doublePattern Q.word).isGlued_collarSystem id
  obtain ⟨u₀, hu₀, hq₀⟩ := exists_movedPoint_pole Q c false (side (stdSimplex.vertex 0)) rfl
  let at1 : stdSimplex ℝ (Fin 3) → punctured Q.slots := fun q =>
    ⟨s.movedPoint (side q, ⟨1, zero_le_one, le_rfl⟩), page_subset_punctured
      (s.movedPoint (side q, ⟨1, zero_le_one, le_rfl⟩)).2⟩
  obtain ⟨hbot, hlow⟩ := s.movedPoint_bottom Q.word (side (stdSimplex.vertex 0)) rfl
  let wt : I → Icc (0 : ℝ) 1 := fun t => ⟨edgeCurve (1 : Fin 4) 0 t 0,
    stdSimplex.zero_le _ _, stdSimplex.le_one _ _⟩
  have hwt : Continuous wt := ((continuous_apply (0 : Fin 4)).comp
    (continuous_subtype_val.comp (edgeCurve (1 : Fin 4) 0).continuous)).subtype_mk _
  have wt₀ : wt 0 = ⟨0, le_rfl, zero_le_one⟩ := Subtype.ext (by
    simp [wt, stdSimplex.vertex_coe])
  have wt₁ : wt 1 = ⟨1, zero_le_one, le_rfl⟩ := Subtype.ext (by
    simp [wt, stdSimplex.vertex_coe])
  let p : Path (vertexPt (n := Q.slots) .bottom) (at1 (stdSimplex.vertex 0)) :=
    { toFun := fun t => ⟨s.movedPoint (side (stdSimplex.vertex 0), wt t),
        page_subset_punctured (s.movedPoint (side (stdSimplex.vertex 0), wt t)).2⟩
      continuous_toFun := ((continuous_subtype_val.comp (s.continuous_movedPoint.comp
        (continuous_const.prodMk hwt)))).subtype_mk _
      source' := Subtype.ext (by
        show (s.movedPoint (_, wt 0) : ℂ) = rowPoint .bottom
        rw [wt₀]
        exact (congrArg Subtype.val (s.movedPoint_zero _)).trans hbot)
      target' := Subtype.ext (by
        show (s.movedPoint (_, wt 1) : ℂ) = _
        rw [wt₁]) }
  refine ⟨u₀, hu₀, at1 (stdSimplex.vertex 0), hq₀, p, fun t => (hlow (wt t)).1, fun ρ => ?_⟩
  simp only [Segment.edgePoint, cond_false]
  rw [DefectTQFT.SurgeryHQFT.colourDeg_edgeCentre _ _ hT (by decide)]
  simp only [PathDegree.comap_deg]
  refine PathDegree.deg_eq_of_apply_eq _ _ _ fun t => ?_
  show couponCollar Q c ((Q.layout.collarOf c).cell _ (edgeCurve 1 0 t)) =
    pageFront Q.word Q.layout.rects ⟨s.movedPoint (side (stdSimplex.vertex 0), wt t), _⟩
  set d : s.Cell × Bool := ((⟨0, s.size_pos⟩, .inr false), true)
  have hmov : (s.doublePattern Q.word).moved (s.doubleTri Q.word d (stdSimplex.vertex 0)) =
      1 := by
    rw [s.moved_doubleTri]
    simp [d, FieldTheoryResults.PinchCollar.Segment.cellCorner, stdSimplex.vertex_coe]
  have hcell : (Q.layout.collarOf c).cell (s.cornerNumber Q.word (s.halfCorner Q.word h₀ false))
      (edgeCurve 1 0 t) =
        s.collarPoint Q.word (s.sheet true (side (stdSimplex.vertex 0)), wt t) := by
    refine Subtype.ext ((s.cell_halfCorner Q.word h₀ false _).trans ?_)
    simp only [cond_false]
    rw [DefectTQFT.TetraSystem.map_edgeCurve, show (0 : Fin 3).predAbove (1 : Fin 4) = 0 from rfl,
      show (0 : Fin 3).predAbove (0 : Fin 4) = 0 from rfl, edgeCurve_self]
    refine Prod.ext rfl ?_
    show _ = (wt t : ℝ) *
      (s.doublePattern Q.word).moved (s.doubleTri Q.word d (stdSimplex.vertex 0))
    rw [hmov, mul_one]
  rw [hcell, show pageFront Q.word Q.layout.rects ⟨_, _⟩ = _ from pageFront_of_mem
    (s.movedPoint (side (stdSimplex.vertex 0), wt t)).2]
  refine (s.collarMap_sheet Q.word hR true _ _).trans ?_
  show cutQuot _ _ _ = _
  simp [(hlow (wt t)).2]
  rfl

omit [PathConnectedSpace X] in
/-- **The outer edge over the side before a coupon** is, for every degree on the book, a path
beside the first slot between points of the two long sides, the outer corners of that side. -/
theorem exists_path_gapEdge (c : Fin P.graph.coupons) :
    ∃ u₀ ∈ Ioo (0 : ℝ) 1, ∃ u₁ ∈ Ioo (0 : ℝ) 1, ∃ q₁ q₀ : punctured Q.slots,
      (q₁ : ℂ) = edgePoint Q c u₁ (-1) ∧ (q₀ : ℂ) = edgePoint Q c u₀ 1 ∧
      pageFront Q.word Q.layout.rects q₁ = couponCollar Q c
        (outerTriangle Q ⟨c, false, ⟨0, P.graph.size_pos c⟩, 0⟩ (stdSimplex.vertex 2)) ∧
      pageFront Q.word Q.layout.rects q₀ = couponCollar Q c
        (outerTriangle Q ⟨c, false, ⟨0, P.graph.size_pos c⟩, 0⟩ (stdSimplex.vertex 0)) ∧
      ∃ p : Path q₁ q₀, (∀ t, (p t : ℂ) ∈ besideSlot (P.firstSlot Q.segments c)) ∧
        ∀ ρ : PathDegree (CutBook Q.word Q.layout.rects) G,
          colourDeg (ρ.comap (couponCollar Q c)) (Q.layout.collarOf c)
              ((Q.layout.segment c).edgePoint Q.word
                (.inr (.inr ((Q.layout.segment c).gapSideOf
                  (⟨0, (Q.layout.segment c).size_pos⟩, false, true), true)))) =
            (ρ.comap (pageFront Q.word Q.layout.rects)).deg p := by
  set s := Q.layout.segment c with hs
  have hR : ∀ y : page Q.slots, s.gauge (s.coord y) ≤ 1 →
      y ∈ Q.layout.rects → s.rect (s.coord y) < 1 := fun y hy => (Q.layout.mem_rects_iff c y hy).1
  let h₀ : s.Half := (⟨0, s.size_pos⟩, false, true)
  let side : stdSimplex ℝ (Fin 3) → {z : page Q.slots // s.gauge (s.coord z) ≤ 1} := fun q =>
    ⟨s.firstSide Q.word q, (s.gauge_coord_tri Q.word _ q).1 (s.index_mem _)⟩
  have hside : Continuous side :=
    (ContinuousMap.continuous _).subtype_mk _
  have hT := (s.doublePattern Q.word).isGlued_collarSystem id
  obtain ⟨u₀, hu₀, hq₀⟩ := exists_movedPoint_pole Q c false (side (stdSimplex.vertex 0)) rfl
  obtain ⟨u₁, hu₁, hq₁⟩ := exists_movedPoint_pole Q c true (side (stdSimplex.vertex 2)) rfl
  let at1 : stdSimplex ℝ (Fin 3) → punctured Q.slots := fun q =>
    ⟨s.movedPoint (side q, ⟨1, zero_le_one, le_rfl⟩), page_subset_punctured
      (s.movedPoint (side q, ⟨1, zero_le_one, le_rfl⟩)).2⟩
  have hout : ∀ q, pageFront Q.word Q.layout.rects (at1 q) =
      couponCollar Q c (outerTriangle Q ⟨c, false, ⟨0, P.graph.size_pos c⟩, 0⟩ q) := fun q => by
    refine (pageFront_of_mem (s.movedPoint (side q, ⟨1, zero_le_one, le_rfl⟩)).2).trans ?_
    have hc := s.collarMap_outer Q.word hR true (side q)
    simp only [cond_true] at hc
    exact hc.symm
  let qp : I → stdSimplex ℝ (Fin 3) := edgeCurve 2 0
  have hqp : ∀ t, qp t 1 = 0 := fun t => edgeCurve_apply_eq_zero (by decide) (by decide) t
  let p : Path (at1 (stdSimplex.vertex 2)) (at1 (stdSimplex.vertex 0)) :=
    (edgeCurve (2 : Fin 3) 0).map (f := at1) ((continuous_subtype_val.comp
      (s.continuous_movedPoint.comp (hside.prodMk continuous_const))).subtype_mk _)
  refine ⟨u₀, hu₀, u₁, hu₁, at1 (stdSimplex.vertex 2), at1 (stdSimplex.vertex 0),
    hq₁.trans (by norm_num [poleBox]), hq₀.trans (by norm_num [poleBox]), hout _, hout _, p,
    fun t => ?_, fun ρ => ?_⟩
  · rcases s.movedPoint_firstSide Q.word (hqp t) (side (qp t)) rfl with h | h
    · exact Or.inl h
    · refine Or.inr ?_
      change (s.movedPoint (side (qp t), ⟨1, zero_le_one, le_rfl⟩) : ℂ).re ∈ Ioo _ _
      rw [h, show (s.first : ℝ) = P.firstSlot Q.segments c from rfl]
      constructor <;> linarith
  · have hg₀ : s.gapHalf (s.gapSideOf h₀) = h₀ := by
      simp [h₀, Segment.gapSideOf, Segment.gapHalf, s.size_pos]
    simp only [Segment.edgePoint]
    rw [show (⟨0, s.size_pos⟩, false, true) = h₀ from rfl, hg₀,
      DefectTQFT.SurgeryHQFT.colourDeg_edgeCentre _ _ hT (by decide)]
    simp only [PathDegree.comap_deg]
    refine PathDegree.deg_eq_of_apply_eq _ _ (p.map (pageFront _ _).continuous) fun t => ?_
    set y := edgeCurve (3 : Fin 4) 0 t
    have h₁₂ : y 1 = 0 ∧ y 2 = 0 :=
      ⟨edgeCurve_apply_eq_zero (by decide) (by decide) t,
        edgeCurve_apply_eq_zero (by decide) (by decide) t⟩
    have hsum : y 0 + y 3 = 1 := by
      have e : y 0 + y 1 + y 2 + y 3 = 1 :=
        (Fin.sum_univ_four fun l => y l).symm.trans y.2.2
      linarith [h₁₂.1, h₁₂.2]
    have hq : stdSimplex.map (2 : Fin 3).predAbove y = qp t := by
      rw [DefectTQFT.TetraSystem.map_edgeCurve]
      rfl
    set d : s.Cell × Bool := ((⟨0, s.size_pos⟩, .inr false), true)
    have hcell : (Q.layout.collarOf c).cell (s.cornerNumber Q.word (s.halfCorner Q.word h₀ true))
        y = (s.doublePattern Q.word).outer (s.sheet true (side (qp t))) := by
      refine Subtype.ext ((s.cell_halfCorner Q.word h₀ true y).trans ?_)
      simp only [cond_true]
      rw [hq]
      refine Prod.ext rfl ?_
      show y 0 + y 3 = (s.doublePattern Q.word).moved (s.doubleTri Q.word d (qp t))
      rw [hsum, s.moved_doubleTri]
      show 1 = qp t 0 + qp t 2
      have e : qp t 0 + qp t 1 + qp t 2 = 1 :=
        (Fin.sum_univ_three fun l => qp t l).symm.trans (qp t).2.2
      linarith [hqp t]
    show couponCollar Q c ((Q.layout.collarOf c).cell _ y) = pageFront _ _ (at1 (qp t))
    rw [hcell, hout]
    rfl

/-- **The gauge on a cut book moved onto a closed exterior.** -/
theorem exists_gauge_closed (g : C(D.cob.W, X)) (η₁ : ∀ p, Path (g p) x)
    (H : (g.restrict (supportFree P D.place)).Homotopy (pulledMap P D.place))
    (hη₁ : ∀ (i : RimIndex P.graph) (l : Fin 3) (p : ↥(supportFree P D.place)),
      D.place p = rimFace P.graph i (stdSimplex.vertex l) →
        (η₁ p).Homotopic ((H.evalAt p).trans (rimPath P ⟨D.place p, p.2⟩)))
    (h : D.cob.W ≃ₜ D.cob.W)
    (F : ContinuousMap.Homotopy (ContinuousMap.id D.cob.W) (h : C(D.cob.W, D.cob.W)))
    (hfix : ∀ t (a : P.graph.Arc) (b : Bool) p, D.place p = rimVertex P.graph (.inr (a, b)) →
      F (t, p) = p)
    (htrack : ∀ (c : Fin P.graph.coupons) (d : Bool) p,
      D.place (h p) = rimVertex P.graph (.inl (c, d)) →
        ∀ t, ∃ u ∈ Ioo (0 : ℝ) 1, D.place (F (t, p)) = P.graph.coupon c (u, (poleBox d).2))
    (e : CutBook Q.word Q.layout.rects ≃ₜ D.cob.W) (he' : ∀ p, e p = h (exteriorBook Q D p))
    (he : ∀ (i : RimIndex P.graph) q,
      D.place (e (couponCollar Q i.1 (outerTriangle Q i q))) = rimFace P.graph i q) :
    ∃ m : CutBook Q.word Q.layout.rects → G,
      let ρ : PathDegree (CutBook Q.word Q.layout.rects) G :=
        (holonomyDegree φ (g.comp (e : C(CutBook Q.word Q.layout.rects, D.cob.W)))
          fun p => η₁ (e p)).gauge m
      IsRowLabelledAt Q.word (ρ.comap (pageFront Q.word Q.layout.rects))
          (fun i => (Q.topAt i).1) Q.slotDegree ∧
        IsRowLabelledAt Q.word (ρ.comap (pageBack Q.word Q.layout.rects))
          (fun i => (Q.bottomAt i).1)
            (fun j => Q.slotDegree ((Braid.strandPerm Q.word).symm j)) ∧
        (∀ i l, m (couponCollar Q i.1 (outerTriangle Q i (stdSimplex.vertex l))) = 1) ∧
        ∀ c : Fin P.graph.coupons,
          colourDeg (ρ.comap (couponCollar Q c)) (Q.layout.collarOf c)
              ((Q.layout.segment c).edgePoint Q.word (.inl false)) = Q.shift c ∧
            colourDeg (ρ.comap (couponCollar Q c)) (Q.layout.collarOf c)
              ((Q.layout.segment c).edgePoint Q.word
                (.inr (.inr ((Q.layout.segment c).gapSideOf
                  (⟨0, (Q.layout.segment c).size_pos⟩, false, true), true)))) = 1 := by
  classical
  let γ : ∀ z, Path x z := fun z =>
    if h : z = x then (Path.refl x).cast rfl h else PathConnectedSpace.somePath x z
  have hγ : γ x = Path.refl x := (dif_pos rfl).trans rfl
  set front := pageFront Q.word Q.layout.rects
  -- the book on the exterior, before and after the motion
  let i : C(CutBook Q.word Q.layout.rects, D.cob.W) :=
    (exteriorBook Q D : C(CutBook Q.word Q.layout.rects, D.cob.W))
  have hplace : ∀ p, D.place (i p) = bookPlace Q p := place_exteriorBook Q D
  let H₂ : (g.comp i).Homotopy (g.comp (e : C(CutBook Q.word Q.layout.rects, D.cob.W))) :=
    { toFun := fun z => g (F (z.1, i z.2))
      continuous_toFun := by fun_prop
      map_zero_left := fun p => by simp
      map_one_left := fun p => by simp [i, he'] }
  let η : ∀ p, Path (g.comp i p) x := fun p => (H₂.evalAt p).trans (η₁ (e p))
  have hmem : ∀ y : supportFree P (bookPlace Q), i y.1 ∈ supportFree P D.place := fun y => by
    show D.place (i y.1) ∈ P.graph.supportᶜ
    rw [hplace]
    exact y.2
  let HB : ((g.comp i).restrict (supportFree P (bookPlace Q))).Homotopy
      (pulledMap P (bookPlace Q)) :=
    { toFun := fun z => H (z.1, ⟨i z.2.1, hmem z.2⟩)
      continuous_toFun := H.continuous.comp (continuous_fst.prodMk
        ((i.continuous.comp (continuous_subtype_val.comp continuous_snd)).subtype_mk _))
      map_zero_left := fun p => H.apply_zero _
      map_one_left := fun p => (H.apply_one _).trans (congrArg P.map (Subtype.ext (hplace p.1))) }
  obtain ⟨r, hr₀, hr₁⟩ := exists_paths_edge P
  let η' : ∀ p, Path (g.comp i p) x := fun p =>
    if hp : p ∈ supportFree P (bookPlace Q) then (HB.evalAt ⟨p, hp⟩).trans (r ⟨bookPlace Q p, hp⟩)
    else η p
  have hη' : ∀ y : supportFree P (bookPlace Q),
      η' y.1 = (HB.evalAt y).trans (r ⟨bookPlace Q y.1, y.2⟩) := fun y => dif_pos y.2
  obtain ⟨m, hfront, hback, hslit, hpole, hshift⟩ := exists_gauge_rim Q (g.comp i) η' HB
    (fun a d p hp => by
      rw [hη']
      exact (Path.Homotopic.refl _).hcomp (hr₀ ⟨bookPlace Q p.1, p.2⟩ a d hp))
    fun c u hu p hp q hq => by
      rw [hη']
      exact (Path.Homotopic.refl _).hcomp (hr₁ c false u hu ⟨bookPlace Q p.1, p.2⟩ hp q hq)
  let M : CutBook Q.word Q.layout.rects → G := fun p =>
    (pathClass φ γ (η p))⁻¹ * pathClass φ γ (η' p) * m p
  have hρ : (holonomyDegree φ (g.comp (e : C(CutBook Q.word Q.layout.rects, D.cob.W)))
      fun p => η₁ (e p)).gauge M = (holonomyDegree φ (g.comp i) η').gauge m := by
    rw [← holonomyDegree_eq_of_homotopy H₂ η _ fun p => Path.Homotopic.refl _]
    exact holonomyDegree_gauge_classes γ hγ _ η η' m
  have hcl : ∀ y : supportFree P (bookPlace Q), pathClass φ γ (η' y.1) =
      pathClass φ γ (HB.evalAt y) * pathClass φ γ (r ⟨bookPlace Q y.1, y.2⟩) := fun y =>
    (congrArg (pathClass φ γ) (hη' y)).trans (pathClass_trans φ γ _ _)
  -- the classes at the corners of the rim
  have hrimPath : ∀ (y : ↥P.graph.supportᶜ) v, (y : P.bare.W) = rimVertex P.graph v →
      pathClass φ γ (rimPath P y) = pathClass φ γ (cornerPath P v) := by
    rintro ⟨_, hy⟩ v rfl
    rw [rimPath_vertex]
  have hr₂ : ∀ c d u (hu : u ∈ Ioo (0 : ℝ) 1) (y : ↥P.graph.supportᶜ)
      (hy : (y : P.bare.W) = P.graph.coupon c (u, (poleBox d).2)),
      pathClass φ γ (r y) =
        (mapDegree φ γ P.map).deg (sideCurve P.graph c (Ioo_subset_Icc_self hu) d hy) *
          pathClass φ γ (cornerPath P (.inl (c, d))) := fun c d u hu y hy =>
    (pathClass_congr φ γ (hr₁ c d u hu y hy (sideCurve P.graph c (Ioo_subset_Icc_self hu) d hy)
      fun _ => rfl)).trans ((pathClass_trans φ γ _ _).trans (congrArg₂ (· * ·)
        (pathClass_eq_mapDegree φ γ P.map _ _ fun _ => rfl) (hrimPath _ _ rfl)))
  have hclass : ∀ v p, D.place (e p) = rimVertex P.graph v →
      pathClass φ γ (η p) = pathClass φ γ (η' p) ∧ m p = 1 := by
    intro v p hv
    have hfree' : e p ∈ supportFree P D.place := by
      show D.place (e p) ∈ P.graph.supportᶜ
      rw [hv]
      exact rimVertex_mem P.graph v
    obtain ⟨t, l, hl⟩ : ∃ (t : RimIndex P.graph) (l : Fin 3),
        rimFace P.graph t (stdSimplex.vertex l) = rimVertex P.graph v := by
      rcases v with ⟨c, _ | _⟩ | ⟨⟨c, j⟩, _ | _⟩
      · exact ⟨⟨c, false, ⟨0, P.graph.size_pos c⟩, 0⟩, 0, rimFace_vertex _ _ _⟩
      · exact ⟨⟨c, false, ⟨0, P.graph.size_pos c⟩, 0⟩, 2, rimFace_vertex _ _ _⟩
      · exact ⟨⟨c, false, j, 0⟩, 1, rimFace_vertex _ _ _⟩
      · exact ⟨⟨c, false, j, 3⟩, 1, rimFace_vertex _ _ _⟩
    have h₁ : pathClass φ γ (η₁ (e p)) = pathClass φ γ (H.evalAt ⟨e p, hfree'⟩) *
        pathClass φ γ (cornerPath P v) :=
      (pathClass_congr φ γ (hη₁ t l ⟨e p, hfree'⟩ (hv.trans hl.symm))).trans
        ((pathClass_trans φ γ _ _).trans (congrArg _ (hrimPath _ v hv)))
    rcases v with ⟨c, d⟩ | ⟨a, d⟩
    · have hhp : D.place (h (i p)) = rimVertex P.graph (.inl (c, d)) := by
        rw [← hv, he']
        rfl
      choose u hu hτ using htrack c d (i p) hhp
      have hp : bookPlace Q p = P.graph.coupon c (u 0, (poleBox d).2) := by
        rw [← hplace, ← hτ 0, F.apply_zero]
        rfl
      refine ⟨?_, hpole c d (u 0) (hu 0) p hp⟩
      have hfree : p ∈ supportFree P (bookPlace Q) := by
        show bookPlace Q p ∈ P.graph.supportᶜ
        rw [hp]
        exact coupon_longSide_notMem P.graph c (longSide_mem (Ioo_subset_Icc_self (hu 0)) d)
      let τ : Path ((⟨i p, hmem ⟨p, hfree⟩⟩ : supportFree P D.place) : D.cob.W)
          ((⟨e p, hfree'⟩ : supportFree P D.place) : D.cob.W) :=
        (F.evalAt (i p)).cast rfl (he' p)
      have hy : D.place (i p) = P.graph.coupon c (u 0, (poleBox d).2) := (hplace p).trans hp
      have key := pathClass_track_longSide γ D.place g H c d (Ioo_subset_Icc_self (hu 0))
        (y := ⟨i p, hmem ⟨p, hfree⟩⟩) (z := ⟨e p, hfree'⟩) hy hv τ
        fun t => ⟨u t, Ioo_subset_Icc_self (hu t), hτ t⟩
      rw [hcl ⟨p, hfree⟩, hr₂ c d (u 0) (hu 0) ⟨bookPlace Q p, hfree⟩ hp,
        PathDegree.deg_eq_of_apply_eq _ (sideCurve P.graph c (Ioo_subset_Icc_self (hu 0)) d
          (v := ⟨bookPlace Q p, hfree⟩) hp)
          (sideCurve P.graph c (Ioo_subset_Icc_self (hu 0)) d
            (v := ⟨D.place (i p), hmem ⟨p, hfree⟩⟩) hy) fun _ => rfl]
      refine (pathClass_trans φ γ _ _).trans ?_
      rw [h₁,
        pathClass_eq_of_apply_eq φ γ (HB.evalAt ⟨p, hfree⟩)
          (H.evalAt ⟨i p, hmem ⟨p, hfree⟩⟩) (fun _ => rfl),
        pathClass_eq_of_apply_eq φ γ (H₂.evalAt p) (τ.map g.continuous) (fun _ => rfl),
        ← mul_assoc, ← mul_assoc, key]
    · have hfe : F (1, e p) = e p := hfix 1 a d (e p) hv
      have hi : e p = i p := h.injective (((F.apply_one (e p)).symm.trans hfe).trans (he' p))
      have hp : bookPlace Q p = rimVertex P.graph (.inr (a, d)) := by
        rw [← hplace, ← hi, hv]
      refine ⟨?_, hslit a d p hp⟩
      have hfree : p ∈ supportFree P (bookPlace Q) := by
        show bookPlace Q p ∈ P.graph.supportᶜ
        rw [hp]
        exact rimVertex_mem P.graph _
      have hH : pathClass φ γ (H₂.evalAt p) = 1 :=
        pathClass_eq_one_of_const φ γ _ fun s =>
          congrArg g (hfix s a d (i p) ((hplace p).trans hp))
      rw [hcl ⟨p, hfree⟩, pathClass_congr φ γ (hr₀ ⟨bookPlace Q p, hfree⟩ a d hp),
        hrimPath _ (.inr (a, d)) hp]
      refine (pathClass_trans φ γ _ _).trans ?_
      rw [hH, one_mul, h₁]
      congr 1
      exact pathClass_eq_of_apply_eq φ γ _ _ fun s =>
        congrArg (fun z => H (s, z)) (Subtype.ext hi)
  have hM : ∀ i l, M (couponCollar Q i.1 (outerTriangle Q i (stdSimplex.vertex l))) = 1 :=
    fun t l => by
      obtain ⟨e₁, e₂⟩ := hclass _ _ ((he t (stdSimplex.vertex l)).trans (rimFace_vertex _ t l))
      simp only [M, e₁, e₂, inv_mul_cancel, mul_one]
  refine ⟨M, ?_⟩
  intro ρ
  have hρ' : ρ = (holonomyDegree φ (g.comp i) η').gauge m := hρ
  rw [hρ']
  refine ⟨hfront, hback, hM, fun c => ⟨?_, ?_⟩⟩
  · -- from the bottom
    obtain ⟨u, hu, q, hq, p, hp, hdeg⟩ := exists_path_bottomEdge Q c (G := G)
    exact (hdeg _).trans (hshift c u hu q hq p hp)
  · -- the side before the coupon
    obtain ⟨u₀, hu₀, u₁, hu₁, q₁, q₀, hq₁, hq₀, hc₁, hc₀, p, hp, hdeg⟩ :=
      exists_path_gapEdge Q c (G := G)
    refine (hdeg _).trans ?_
    have hend₁ : D.place (e (front q₁)) = rimVertex P.graph (.inl (c, true)) := by
      rw [hc₁, he ⟨c, false, ⟨0, P.graph.size_pos c⟩, 0⟩, rimFace_vertex]
      rfl
    have hend₀ : D.place (e (front q₀)) = rimVertex P.graph (.inl (c, false)) := by
      rw [hc₀, he ⟨c, false, ⟨0, P.graph.size_pos c⟩, 0⟩, rimFace_vertex]
      rfl
    have hb₀ : bookPlace Q (front q₀) = P.graph.coupon c (u₀, (poleBox false).2) := by
      rw [bookPlace_pageFront_edge Q c (Ioo_subset_Icc_self hu₀) (by simp) hq₀]
      simp [poleBox]
    have hb₁ : bookPlace Q (front q₁) = P.graph.coupon c (u₁, (poleBox true).2) := by
      rw [bookPlace_pageFront_edge Q c (Ioo_subset_Icc_self hu₁) (by simp) hq₁]
      simp [poleBox]
    let v₁ : ↥P.graph.supportᶜ := ⟨bookPlace Q (front q₁), hb₁ ▸
      coupon_longSide_notMem P.graph c (longSide_mem (Ioo_subset_Icc_self hu₁) true)⟩
    let v₀ : ↥P.graph.supportᶜ := ⟨bookPlace Q (front q₀), hb₀ ▸
      coupon_longSide_notMem P.graph c (longSide_mem (Ioo_subset_Icc_self hu₀) false)⟩
    let l₁ := sideCurve P.graph c (Ioo_subset_Icc_self hu₁) true (v := v₁) hb₁
    let l₀ : Path v₀ (P.graph.couponBase c) :=
      (sideCurve P.graph c (Ioo_subset_Icc_self hu₀) false (v := v₀) hb₀).cast rfl (Subtype.ext rfl)
    obtain ⟨p₂, p', hp₂, hp', hdeg'⟩ := exists_path_roundFirst Q (mapDegree φ γ P.map) c
      (Ioo_subset_Icc_self hu₀) (Ioo_subset_Icc_self hu₁) hq₁ hq₀ (v₁ := v₁) (v₀ := v₀) rfl rfl
      l₁ l₀
      (fun t => by
        obtain ⟨b, ⟨hb, hb'⟩, e⟩ := sideCurve_mem P.graph c (Ioo_subset_Icc_self hu₁) true
          (v := v₁) hb₁ t
        exact ⟨b, ⟨hb, by rw [hb']; norm_num [poleBox]⟩, e⟩)
      (fun t => by
        obtain ⟨b, ⟨hb, hb'⟩, e⟩ := sideCurve_mem P.graph c (Ioo_subset_Icc_self hu₀) false
          (v := v₀) hb₀ t
        exact ⟨b, ⟨hb, by rw [hb']; norm_num [poleBox]⟩, e⟩)
    -- from the edge to the path round the slot
    refine ((((holonomyDegree φ (g.comp i) η').gauge m).comap front).deg_eq_of_starConvex
      (starConvex_besideSlot _) (besideSlot_subset_punctured _ _) p p₂ rfl rfl hp hp₂).trans ?_
    simp only [PathDegree.comap_deg]
    obtain ⟨ea₀, eb₀⟩ := hclass _ _ hend₀
    obtain ⟨ea₁, eb₁⟩ := hclass _ _ hend₁
    have f₀ : front q₀ ∈ supportFree P (bookPlace Q) := v₀.2
    have f₁ : front q₁ ∈ supportFree P (bookPlace Q) := v₁.2
    have key := pathClass_map_mul_evalAt γ (bookPlace Q) (g.comp i) HB (u := ⟨_, f₁⟩)
      (v := ⟨_, f₀⟩) (p₂.map front.continuous) p' hp'
    have k₁ : pathClass φ γ (r v₁) = (mapDegree φ γ P.map).deg l₁ *
        pathClass φ γ (cornerPath P (.inl (c, true))) := hr₂ c true u₁ hu₁ v₁ hb₁
    have k₀ : pathClass φ γ (r v₀) = (mapDegree φ γ P.map).deg l₀ *
        (pathClass φ γ (P.colouring.couponTrack c))⁻¹ :=
      (hr₂ c false u₀ hu₀ v₀ hb₀).trans (congrArg₂ (· * ·)
        (PathDegree.deg_eq_of_apply_eq _ _ l₀ fun _ => rfl) (pathClass_cornerPath_pole γ c))
    have ktop := pathClass_cornerPath_top (P := P) γ c
    rw [PathDegree.gauge_deg, eb₀, eb₁, inv_one, one_mul, mul_one]
    show HQFT.StateSum.holonomy φ (g.comp i) (η' _) (η' _) (p₂.map front.continuous) = 1
    rw [HQFT.StateSum.holonomy, pathClass_of_loop φ γ hγ, pathClass_trans, pathClass_trans,
      pathClass_symm, hcl ⟨_, f₁⟩, hcl ⟨_, f₀⟩,
      show pathClass φ γ (r ⟨_, f₁⟩) = _ from k₁, show pathClass φ γ (r ⟨_, f₀⟩) = _ from k₀,
      ktop, eq_mul_inv_iff_mul_eq.2 key, hdeg']
    group

end FurtherProofs.HQFTComparison

end
