/-
Windows of a sketch without rectangles as lanes.
-/
import Canon.Lemmas.DefectTQFT.FRS.Sketch.Value
import Canon.Lemmas.DefectTQFT.LaneEnds

/-!
# Windows without rectangles

In a window of a sketch without rectangles every ribbon runs from the lower cut to the upper one,
so the diagram of the window is that of lanes.

## Main results

* `DefectTQFT.FRS.GraphSketch.exists_lanes_of_through`: the lanes.
* `DefectTQFT.FRS.GraphSketch.readsAs_of_eval`: lanes drawn like an expression read as its value.
* `DefectTQFT.FRS.GraphSketch.colWord_row`: the word at a cut.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB Autonomous
open DefectTQFT.FrobeniusNetwork (planarValue)
open TangleB.RibbonCat (signedObj)
open scoped ContDiff Topology

noncomputable section

universe v u

namespace DefectTQFT.FRS.GraphSketch

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : GraphSketch C}

/-- **A window without rectangles shows lanes.** -/
theorem exists_lanes_of_through {a b : ℝ} (h : S.IsWindow a b)
    (hc : ∀ c, ¬(a < S.bot c ∧ S.top c < b)) {n : ℕ} (ρ : Fin n → S.Ribbon)
    (hinj : Function.Injective ρ)
    (hall : ∀ r, S.start r < b → a < S.finish r → ∃ i, ρ i = r)
    (hspan : ∀ i, S.start (ρ i) < a ∧ b < S.finish (ρ i)) :
    ∃ L : Lanes n,
      (∀ i t, L.pos i t = (S.depth (ρ i) (a + (b - a) * max 0 (min 1 t)),
        S.path (ρ i) (a + (b - a) * max 0 (min 1 t)))) ∧
      (S.diagram h).figure =
        (L.tracks (fun i => S.colour (ρ i)) fun _ => true).figure ∧
      (S.row a h.low).pts = ((L.tracks (fun i => S.colour (ρ i)) fun _ => true).boundary 0).pts ∧
      (S.row b h.high).pts =
        ((L.tracks (fun i => S.colour (ρ i)) fun _ => true).boundary 1).pts := by
  have hab := h.lt
  have hw : 0 < b - a := sub_pos.2 hab
  -- the point at a time
  set g : Fin n → ℝ → ℝ × ℝ := fun i t =>
    (S.depth (ρ i) (a + (b - a) * t), S.path (ρ i) (a + (b - a) * t)) with hg
  have hgs : ∀ i, ContDiff ℝ ∞ (g i) := fun i =>
    ((S.contDiff_depth _).comp (by fun_prop)).prodMk ((S.contDiff_path _).comp (by fun_prop))
  have hcut : ∀ i, (∀ᶠ t in 𝓝 (0 : ℝ), g i t = g i 0) ∧ ∀ᶠ t in 𝓝 (1 : ℝ), g i t = g i 1 := by
    intro i
    obtain ⟨t1, t2⟩ := hspan i
    have hl := (h.low.vertical (ρ i) t1 (hab.trans t2)).2
    have hu := (h.high.vertical (ρ i) (t1.trans hab) t2).2
    have hc' : Continuous fun t : ℝ => a + (b - a) * t := by fun_prop
    have c0 : Tendsto (fun t => a + (b - a) * t) (𝓝 0) (𝓝 a) := hc'.tendsto' 0 a (by simp)
    have c1 : Tendsto (fun t => a + (b - a) * t) (𝓝 1) (𝓝 b) := hc'.tendsto' 1 b (by simp)
    exact ⟨(c0.eventually hl).mono fun t ht => by simp [hg, ht.1, ht.2],
      (c1.eventually hu).mono fun t ht => by simp [hg, ht.1, ht.2]⟩
  have hclamp : ∀ t : ℝ, max 0 (min 1 t) ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  set P : Fin n → ℝ → ℝ × ℝ := fun i t => g i (max 0 (min 1 t)) with hP
  have hloc : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, P i =ᶠ[𝓝 s] g i := by
    intro i s hs
    rcases hs.1.eq_or_lt with rfl | h0
    · have h1 : Tendsto (fun t : ℝ => max 0 (min 1 t)) (𝓝 0) (𝓝 0) := by
        simpa using (continuous_const.max (continuous_const.min continuous_id)).tendsto' (0 : ℝ) _
          (show max 0 (min 1 (0 : ℝ)) = 0 by simp)
      filter_upwards [h1.eventually (hcut i).1, (hcut i).1] with t e1 e2
      rw [hP, e2]
      exact e1
    rcases hs.2.eq_or_lt with rfl | h1
    · have h1 : Tendsto (fun t : ℝ => max 0 (min 1 t)) (𝓝 1) (𝓝 1) := by
        simpa using (continuous_const.max (continuous_const.min continuous_id)).tendsto' (1 : ℝ) _
          (show max 0 (min 1 (1 : ℝ)) = 1 by simp)
      filter_upwards [h1.eventually (hcut i).2, (hcut i).2] with t e1 e2
      rw [hP, e2]
      exact e1
    filter_upwards [Ioo_mem_nhds h0 h1] with t ht
    simp [hP, min_eq_right ht.2.le, max_eq_right ht.1.le]
  have hmem : ∀ i, ∀ t : ℝ, a + (b - a) * max 0 (min 1 t) ∈
      Icc (S.start (ρ i)) (S.finish (ρ i)) := fun i t => by
    obtain ⟨m0, m1⟩ := hclamp t
    exact ⟨by nlinarith [(hspan i).1], by nlinarith [(hspan i).2]⟩
  let L : Lanes n :=
    { pos := P
      contDiff_pos := fun i => contDiff_iff_contDiffAt.2 fun t => by
        rcases lt_or_ge t 0 with ht | ht
        · refine (contDiffAt_const (c := g i 0)).congr_of_eventuallyEq ?_
          filter_upwards [Iio_mem_nhds ht] with s hs
          simp [hP, min_eq_right (show s ≤ 1 by linarith [mem_Iio.1 hs]),
            max_eq_left (mem_Iio.1 hs).le]
        rcases lt_or_ge 1 t with ht' | ht'
        · refine (contDiffAt_const (c := g i 1)).congr_of_eventuallyEq ?_
          filter_upwards [Ioi_mem_nhds ht'] with s hs
          simp [hP, min_eq_left (mem_Ioi.1 hs).le]
        exact (hgs i).contDiffAt.congr_of_eventuallyEq (hloc i t ⟨ht, ht'⟩)
      pos_mem := fun i t => S.point_mem _ _ (hmem i t)
      pos_injective := fun i j t e => hinj (S.apart _ _ _ (hmem i t) (hmem j t)
        (Prod.mk.inj e).1 (Prod.mk.inj e).2)
      const_near := by
        have hev : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, g i t = g i 0 ∧ g i (1 - t) = g i 1 := by
          refine eventually_all.2 fun i => (hcut i).1.and ?_
          exact ((continuous_const.sub continuous_id).tendsto' 0 1 (by simp)).eventually (hcut i).2
        obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
        refine ⟨min (δ / 2) 1, lt_min (by linarith) one_pos, fun i t => ⟨fun ht => ?_, fun ht => ?_⟩⟩
        · have m := hclamp t
          have hle : max 0 (min 1 t) ≤ δ / 2 :=
            max_le (by linarith) ((min_le_right _ _).trans (ht.trans (min_le_left _ _)))
          simpa [hP] using (hball (y := max 0 (min 1 t))
            (by rw [Real.dist_eq, sub_zero, abs_of_nonneg m.1]; linarith) i).1
        · have m := hclamp t
          have hge : 1 - δ / 2 ≤ max 0 (min 1 t) :=
            le_max_of_le_right (le_min (by linarith) (by linarith [min_le_left (δ / 2) 1]))
          simpa [hP] using (hball (y := 1 - max 0 (min 1 t))
            (by rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith [m.2])]; linarith) i).2
      fst_zero := fun i => by
        simpa [hP, hg] using (h.low.vertical (ρ i) (hspan i).1 (hab.trans (hspan i).2)).1
      fst_one := fun i => by
        simpa [hP, hg] using (h.high.vertical (ρ i) ((hspan i).1.trans hab) (hspan i).2).1 }
  have hvel : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1,
      (L.tracks (fun i => S.colour (ρ i)) fun _ => true).velocity i s =
        (b - a) • S.cubeSpeed a b (ρ i) (a + (b - a) * s) := by
    intro i s hs
    have hd : HasDerivAt (g i) ((b - a) • (deriv (S.depth (ρ i)) (a + (b - a) * s),
        deriv (S.path (ρ i)) (a + (b - a) * s))) s := by
      have hl : HasDerivAt (fun t => a + (b - a) * t) (b - a) s := by
        simpa using ((hasDerivAt_id s).const_mul (b - a)).const_add a
      exact ((((S.contDiff_depth (ρ i)).differentiable (by simp) _).hasDerivAt.prodMk
        ((S.contDiff_path (ρ i)).differentiable (by simp) _).hasDerivAt).scomp s hl)
    show ((deriv (P i) s).1, (deriv (P i) s).2, (1 : ℝ)) = _
    rw [(hloc i s hs).deriv_eq, hd.deriv]
    simp [cubeSpeed, hw.ne']
  have hcurve : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1,
      (L.tracks (fun i => S.colour (ρ i)) fun _ => true).curve i s =
        S.cubePoint a b (ρ i) (a + (b - a) * s) := by
    intro i s hs
    show ((P i s).1, (P i s).2, s) = _
    rw [(hloc i s hs).self_of_nhds]
    simp [hg, cubePoint, hw.ne']
  refine ⟨L, fun i t => rfl, Prod.ext (Set.ext fun z => ?_) ?_, ?_, ?_⟩
  · show z ∈ (S.diagram h).strandFigure ↔ _
    rw [S.mem_strandFigure_diagram h]
    constructor
    · rintro ⟨r, t, ht, hab', α, hα, β, hβ, g', rfl⟩
      obtain ⟨i, rfl⟩ := hall r (lt_of_le_of_ne (ht.1.trans hab'.2) (h.high.ends r).1)
        (lt_of_le_of_ne (hab'.1.trans ht.2) (h.low.ends r).2.symm)
      have hs : (t - a) / (b - a) ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by linarith [hab'.1]) hw.le, (div_le_one hw).2 (by linarith [hab'.2])⟩
      have ht' : a + (b - a) * ((t - a) / (b - a)) = t := by
        rw [mul_div_cancel₀ _ hw.ne']
        ring
      refine ⟨i, _, hs, α / (b - a), div_pos hα hw, β, hβ, g' / (b - a), ?_⟩
      rw [hcurve i _ hs, hvel i _ hs, ht']
      simp [MovingPoints.normal, Lanes.tracks, outward, smul_smul, div_mul_cancel₀ _ hw.ne']
    · rintro ⟨i, s, hs, x, hx, y, hy, w, rfl⟩
      refine ⟨ρ i, a + (b - a) * s, ?_, ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩,
        x * (b - a), mul_pos hx hw, y, hy, w * (b - a), ?_⟩
      · have e := hmem i s
        rwa [min_eq_right hs.2, max_eq_right hs.1] at e
      rw [hcurve i _ hs, hvel i _ hs]
      simp [MovingPoints.normal, Lanes.tracks, outward, smul_smul]
  · show (S.diagram h).couponFigure = ∅
    rw [S.couponFigure_diagram h, image_eq_empty, eq_empty_iff_forall_notMem]
    exact fun c hc' => hc c hc'
  · ext z
    constructor
    · rintro ⟨⟨r, hr⟩, rfl⟩
      obtain ⟨i, rfl⟩ := hall r (hr.1.trans hab) hr.2
      exact ⟨i, by simp [Lanes.tracks, L, hP, hg, (h.low.vertical _ hr.1 hr.2).1]⟩
    · rintro ⟨i, rfl⟩
      exact ⟨⟨ρ i, (hspan i).1, hab.trans (hspan i).2⟩, by
        simp [Lanes.tracks, L, hP, hg,
          (h.low.vertical _ (hspan i).1 (hab.trans (hspan i).2)).1]⟩
  · ext z
    constructor
    · rintro ⟨⟨r, hr⟩, rfl⟩
      obtain ⟨i, rfl⟩ := hall r hr.1 (hab.trans hr.2)
      exact ⟨i, by simp [Lanes.tracks, L, hP, hg, (h.high.vertical _ hr.1 hr.2).1]⟩
    · rintro ⟨i, rfl⟩
      exact ⟨⟨ρ i, (hspan i).1.trans hab, (hspan i).2⟩, by
        simp [Lanes.tracks, L, hP, hg,
          (h.high.vertical _ ((hspan i).1.trans hab) (hspan i).2).1]⟩

omit [RightRigidCategory C] in
/-- The word at a cut lists the ribbons there from left to right. -/
theorem colWord_row {a : ℝ} (ha : S.IsCut a) (l : List S.Ribbon)
    (hl : l.Pairwise fun r r' => S.path r a < S.path r' a)
    (hmem : ∀ r, r ∈ l ↔ S.start r < a ∧ a < S.finish r) :
    (S.row a ha).colWord = S.word l := by
  have e : l.map (fun r => ((((1 : ℝ) / 2, S.path r a)), ((1 : ℝ), (0 : ℝ)), S.colour r, true)) =
      (S.row a ha).pointList := by
    refine (S.row a ha).eq_pointList ?_ fun z => ?_
    · rw [List.pairwise_map]
      exact hl.imp fun h => Or.inl h
    · rw [List.mem_map]
      constructor
      · rintro ⟨r, hr, rfl⟩
        exact ⟨⟨r, (hmem r).1 hr⟩, rfl⟩
      · rintro ⟨⟨r, hr⟩, rfl⟩
        exact ⟨r, (hmem r).2 hr, rfl⟩
  rw [Boundary.colWord, ← e, List.map_map]
  rfl

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  (hθ : TensorCat.IsRibbon θ)

open RibbonDiagramB (endObjs rowIso rowEval) in
/-- **A window of lanes layered like an expression reads as its value.** -/
theorem readsAs_of_eval {a b : ℝ} (h : S.IsWindow a b) {n : ℕ} (ρ : Fin n → S.Ribbon)
    (L M : Lanes n) {rank : Fin n → ℝ} (hrank : Function.Injective rank)
    (hL : L.Layered rank) (hM : M.Layered rank) (h0 : Lanes.SameOrder L M 0 0)
    (h1 : Lanes.SameOrder L M 1 1)
    (hfig : (S.diagram h).figure = (L.tracks (fun i => S.colour (ρ i)) fun _ => true).figure)
    (hlow : (S.row a h.low).pts =
      ((L.tracks (fun i => S.colour (ρ i)) fun _ => true).boundary 0).pts)
    (hhigh : (S.row b h.high).pts =
      ((L.tracks (fun i => S.colour (ρ i)) fun _ => true).boundary 1).pts)
    {P Q : FreeMonoidalCategory (C × Bool)} (T : RibbonDiagramB C P Q)
    (hP : (RibbonDiagramB.boundary P).pts =
      ((M.tracks (fun i => S.colour (ρ i)) fun _ => true).boundary 0).pts)
    (hQ : (RibbonDiagramB.boundary Q).pts =
      ((M.tracks (fun i => S.colour (ρ i)) fun _ => true).boundary 1).pts)
    (hT : T.figure = (M.tracks (fun i => S.colour (ρ i)) fun _ => true).figure)
    {w w' : List (C × Bool)} (hw : (S.row a h.low).colWord = w)
    (hw' : (S.row b h.high).colWord = w') (p : w.map signedObj = endObjs P)
    (q : endObjs Q = w'.map signedObj) :
    S.ReadsAs hθ a b ((tensorListIso signedObj w).inv ≫ eqToHom (congrArg tensorList p) ≫
      (rowIso P).hom ≫ RibbonDiagramB.eval θ T ≫ (rowIso Q).inv ≫
        eqToHom (congrArg tensorList q) ≫ (tensorListIso signedObj w').hom) := by
  subst hw hw'
  refine ⟨h, rfl, rfl, ?_⟩
  obtain ⟨e₀, e₁, he⟩ := Lanes.presentedVal_eq_eval (fun i => S.colour (ρ i)) (fun _ => true) hθ
    L M hrank hL hM h0 h1 T hP hQ hT (S.isCentred_row a h.low) (S.isCentred_row b h.high)
    hlow hhigh hfig
  rw [planarValue, he]
  simp only [rowEval, Boundary.evalObjIso, Iso.trans_hom, Iso.trans_inv, eqToIso.hom, eqToIso.inv,
    Category.assoc, eqToHom_trans_assoc, castIso_refl, Iso.refl_hom, Iso.refl_inv,
    Category.id_comp, Category.comp_id]

end DefectTQFT.FRS.GraphSketch

end
