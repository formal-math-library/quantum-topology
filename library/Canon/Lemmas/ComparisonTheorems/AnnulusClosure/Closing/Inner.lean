/-
Isotopic tangles with straight ends have isotopic closures.
-/
import Canon.Lemmas.ComparisonTheorems.AnnulusClosure.Closing.Family
import Canon.Lemmas.ComparisonTheorems.AnnulusClosure.Closing.Isotopy
import Canon.Lemmas.Tangle.FramedStraighten

/-!
# The closures of isotopic tangles with straight ends

An isotopy of framed tangles in a box whose ends are straight can be made inside a smaller box. So
it closes to an isotopy of links of the annulus.

## Main results

* `ComparisonTheorems.AnnulusClosure.exists_closure`: a framed tangle with straight ends has a closure.
* `ComparisonTheorems.AnnulusClosure.mk_closure_eq`: isotopic ones have isotopic closures.
-/

noncomputable section

namespace ComparisonTheorems.AnnulusClosure

open Set Homfly Filter Topology
open Homfly.Annulus (region)
open scoped ContDiff

variable {M : ℝ} {m c n : ℕ}

/-- Near their ends the arcs are close to the faces. -/
theorem IsOverSquare.eventually_height {S : FramedTangleB m c} (hS : IsOverSquare n S) {ρ : ℝ}
    (hρ : 0 < ρ) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i, (∀ t ∈ Icc (0 : ℝ) ε, 1 - ρ < (S.arc i t).2.2) ∧
      ∀ t ∈ Icc (1 - ε) 1, (S.arc i t).2.2 < ρ := by
  have hz : ∀ i, Continuous fun t => (S.arc i t).2.2 := fun i =>
    continuous_snd.comp (continuous_snd.comp (S.arc_contDiff i).continuous)
  refine eventually_all.2 fun i => ?_
  obtain ⟨r, hr, h⟩ := Metric.isOpen_iff.1 (isOpen_lt continuous_const (hz i)) 0
    (show 1 - ρ < (S.arc i 0).2.2 by rw [hS.arc_zero i]; linarith)
  obtain ⟨r', hr', h'⟩ := Metric.isOpen_iff.1 (isOpen_lt (hz i) continuous_const) 1
    (show (S.arc i 1).2.2 < ρ by rw [hS.arc_one i]; exact hρ)
  filter_upwards [Ioo_mem_nhdsGT hr, Ioo_mem_nhdsGT hr'] with ε hε hε'
  refine ⟨fun t ht => h ?_, fun t ht => h' ?_⟩
  · rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    linarith [ht.2, hε.2]
  · rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [ht.2])]
    linarith [ht.1, hε'.2]

/-- Near the ends of its arcs a framed tangle with straight ends is vertical, with the blackboard
framing, and close to the faces. -/
theorem exists_straight {S : FramedTangleB m c} (hS : IsOverSquare n S)
    (hv : S.toTangleB.HasVerticalEnds) (hb : S.HasBlackboardEnds) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ ε > 0, (∀ i, ∀ t ∈ Icc (0 : ℝ) ε, S.arc i t = ((S.arc i 0).1, 0, (S.arc i t).2.2) ∧
        S.arcFrame i t = (0, -1, 0) ∧ 1 - ρ < (S.arc i t).2.2) ∧
      ∀ i, ∀ t ∈ Icc (1 - ε) 1, S.arc i t = ((S.arc i 1).1, 0, (S.arc i t).2.2) ∧
        S.arcFrame i t = (0, -1, 0) ∧ (S.arc i t).2.2 < ρ := by
  obtain ⟨ε₁, hε₁, hfr⟩ := hb.exists_forall
  obtain ⟨ε, ⟨⟨hv', hz⟩, hε⟩, hε0⟩ := (((hv.eventually_arc_eq.and (hS.eventually_height hρ)).and
    (Ioo_mem_nhdsGT (lt_min hε₁ one_pos))).and self_mem_nhdsWithin).exists
  have hε0 : 0 < ε := hε0
  have hεa := (lt_min_iff.1 hε.2).1
  have hεb := (lt_min_iff.1 hε.2).2
  refine ⟨ε, hε0, fun i t ht => ⟨?_, hfr i t (Or.inl ⟨ht.1, ht.2.trans hεa.le⟩), (hz i).1 t ht⟩,
    fun i t ht => ⟨?_, hfr i t (Or.inr ⟨by linarith [ht.1], ht.2⟩), (hz i).2 t ht⟩⟩
  · obtain ⟨e1, e2⟩ := hv' i 0 (Or.inl rfl) t ⟨ht.1, by linarith [ht.2]⟩
      (by rw [sub_zero, abs_of_nonneg ht.1]; linarith [ht.2])
    exact Prod.ext e1 (Prod.ext e2 rfl)
  · obtain ⟨e1, e2⟩ := hv' i 1 (Or.inr rfl) t ⟨by linarith [ht.1], ht.2⟩
      (by rw [abs_sub_comm, abs_of_nonneg (by linarith [ht.2])]; linarith [ht.1])
    exact Prod.ext e1 (Prod.ext e2 rfl)

/-- A constant family of a framed tangle with straight ends. -/
theorem exists_isEndedFamily_const {S : FramedTangleB m c} (hS : IsOverSquare n S)
    (hv : S.toTangleB.HasVerticalEnds) (hb : S.HasBlackboardEnds) :
    ∃ ε > 0, IsEndedFamily n ε fun _ => S := by
  obtain ⟨ε, hε, h0, h1⟩ := exists_straight hS hv hb one_pos
  exact ⟨ε, hε, FramedTangleB.isSmoothFamily_const S, fun _ => hS,
    fun i t ht _ => ⟨(h0 i t ht).1, (h0 i t ht).2.1⟩,
    fun i t ht _ => ⟨(h1 i t ht).1, (h1 i t ht).2.1⟩⟩

/-- **A framed tangle with straight ends has a closure.** -/
theorem exists_closure (hM : 0 < M) {S : FramedTangleB m c} (hS : IsOverSquare n S)
    (hv : S.toTangleB.HasVerticalEnds) (hb : S.HasBlackboardEnds) :
    ∃ L : ClosedLink region, L.1.points = pushPoints (wrap n) '' ((curvesOf M S).points ∪
      {q ∈ straightStrands n | q.1 1 ∈ Icc (-1) 0}) := by
  obtain ⟨ε, hε, h⟩ := exists_isEndedFamily_const hS hv hb
  obtain ⟨σ, C, D, hs, hp⟩ := h.exists_isStrandSystem hM hε
  obtain ⟨L, hL⟩ := hs.exists_link 0
  exact ⟨L, hL.trans (hp 0)⟩

/-- The framing of a framed tangle changed by a field of vectors on space. -/
def addField (Z : FramedTangleB m c) {W : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hW : ContDiff ℝ ∞ W)
    (h0 : ∀ i, W (Z.arc i 0) = 0) (h1 : ∀ i, W (Z.arc i 1) = 0)
    (hnt : ∀ q ∈ Z.orientedCarrier, ∀ q' ∈ Z.framing, q.1 = q'.1 →
      ∀ r : ℝ, q'.2 + W q.1 ≠ r • q.2) :
    FramedTangleB m c where
  toTangleB := Z.toTangleB
  arcFrame i t := Z.arcFrame i t + W (Z.arc i t)
  circleFrame j t := Z.circleFrame j t + W (Z.circle j t)
  arcFrame_not_tangent i t ht r := hnt (Z.arc i t, deriv (Z.arc i) t)
    (by simpa using Z.toTangleB.mem_orientedCarrier_arc i ht one_pos) _ (Z.mem_framing_arc i ht)
    rfl r
  arcFrame_zero i := by rw [Z.arcFrame_zero, h0, add_zero]
  arcFrame_one i := by rw [Z.arcFrame_one, h1, add_zero]
  arcFrame_contDiff i := (Z.arcFrame_contDiff i).add (hW.comp (Z.arc_contDiff i))
  circleFrame_not_tangent j t r := hnt (Z.circle j t, deriv (Z.circle j) t)
    (by simpa using Z.toTangleB.mem_orientedCarrier_circle j t one_pos) _ (Z.mem_framing_circle j t)
    rfl r
  circleFrame_periodic j t := by
    show Z.circleFrame j (t + 1) + W (Z.circle j (t + 1)) = _
    rw [Z.circleFrame_periodic j t, Z.circle_periodic j t]
  circleFrame_contDiff j := (Z.circleFrame_contDiff j).add (hW.comp (Z.circle_contDiff j))

/-- The framing of `addField Z` is that of `Z` with the vector field `W` added. -/
theorem framing_addField (Z : FramedTangleB m c) {W : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hW : ContDiff ℝ ∞ W)
    (h0 : ∀ i, W (Z.arc i 0) = 0) (h1 : ∀ i, W (Z.arc i 1) = 0)
    (hnt : ∀ q ∈ Z.orientedCarrier, ∀ q' ∈ Z.framing, q.1 = q'.1 →
      ∀ r : ℝ, q'.2 + W q.1 ≠ r • q.2) :
    (addField Z hW h0 h1 hnt).framing =
      (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1, q.2 + W q.1)) '' Z.framing := by
  ext q
  constructor
  · rintro (⟨i, t, ht, rfl⟩ | ⟨j, t, rfl⟩)
    exacts [⟨_, Z.mem_framing_arc i ht, rfl⟩, ⟨_, Z.mem_framing_circle j t, rfl⟩]
  · rintro ⟨_, ⟨i, t, ht, rfl⟩ | ⟨j, t, rfl⟩, rfl⟩
    exacts [Or.inl ⟨i, t, ht, rfl⟩, Or.inr ⟨j, t, rfl⟩]

/-- **Isotopic framed tangles with straight ends have isotopic closures.** -/
theorem mk_closure_eq (hM : 0 < M) {S S' : FramedTangleB m c} (hS : IsOverSquare n S)
    (h : S.FixedEndIsotopic S') (hv : S.toTangleB.HasVerticalEnds) (hb : S.HasBlackboardEnds)
    (hv' : S'.toTangleB.HasVerticalEnds) (hb' : S'.HasBlackboardEnds) {L L' : ClosedLink region}
    (hL : L.1.points = pushPoints (wrap n) '' ((curvesOf M S).points ∪
      {q ∈ straightStrands n | q.1 1 ∈ Icc (-1) 0}))
    (hL' : L'.1.points = pushPoints (wrap n) '' ((curvesOf M S').points ∪
      {q ∈ straightStrands n | q.1 1 ∈ Icc (-1) 0})) :
    Quot.mk (FramedCurves.Isotopic (IsSurfaceTangle region ∅ ∅)) L = Quot.mk _ L' := by
  obtain ⟨hw, hh, H, V, ρ, hρ, hH, hV, off, img, hnt, hV0, hV1⟩ :=
    FramedTangleB.IsInnerIsotopic.of_fixedEndIsotopic h hv hv' hb hb'
  rw [hS.width, hS.height] at off
  have hB : IsotopyExtension.IsAmbientIsotopyRel (TangleB.closedBox S.width S.height) H := by
    refine hH.of_fixed_off (fun u x hx => (off u x hx).1) ?_
    rw [TangleB.interior_closedBox, hS.width, hS.height]
    rintro p ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5, a6⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  obtain ⟨ε, hε, h0, h1⟩ := exists_straight hS hv hb hρ
  -- near the faces nothing moves
  have hface : ∀ u (p : ℝ × ℝ × ℝ), 1 - ρ < p.2.2 ∨ p.2.2 < ρ →
      H u p = p ∧ (∀ v, fderiv ℝ (H u) p v = v) ∧ V (u, p) = 0 := by
    have hout : ∀ {x : ℝ × ℝ × ℝ}, 1 - ρ < x.2.2 ∨ x.2.2 < ρ →
        x ∉ Ioo ρ ((n : ℝ) + 1 - ρ) ×ˢ (Ioo (-1 + ρ) (1 - ρ) ×ˢ Ioo ρ (1 - ρ)) := by
      rintro x hx ⟨-, -, h5, h6⟩
      rcases hx with hx | hx <;> linarith
    have hz : Continuous fun x : ℝ × ℝ × ℝ => x.2.2 := continuous_snd.comp continuous_snd
    have ho : IsOpen {x : ℝ × ℝ × ℝ | 1 - ρ < x.2.2 ∨ x.2.2 < ρ} :=
      (isOpen_lt continuous_const hz).union (isOpen_lt hz continuous_const)
    intro u p hp
    refine ⟨(off u p (hout hp)).1, fun v => ?_, (off u p (hout hp)).2⟩
    have he : H u =ᶠ[𝓝 p] id := by
      filter_upwards [ho.mem_nhds hp] with x hx using (off u x (hout hx)).1
    rw [he.fderiv_eq, fderiv_id]
    rfl
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) ε := ⟨le_rfl, hε.le⟩
  have m1 : (1 : ℝ) ∈ Icc (1 - ε) 1 := ⟨by linarith, le_rfl⟩
  have g0 := fun u i t ht => hface u _ (Or.inl (h0 i t ht).2.2)
  have g1 := fun u i t ht => hface u _ (Or.inr (h1 i t ht).2.2)
  -- the tangle is carried along
  have hX : IsEndedFamily n ε (S.stageImage H hB) := by
    refine ⟨⟨⟨fun _ => rfl, fun _ => rfl,
      fun i => hH.1.comp (contDiff_fst.prodMk ((S.arc_contDiff i).comp contDiff_snd)),
      fun j => hH.1.comp (contDiff_fst.prodMk ((S.circle_contDiff j).comp contDiff_snd))⟩,
      fun i => FramedTangleB.contDiff_fderiv_stage hH.1 contDiff_fst
        ((S.arc_contDiff i).comp contDiff_snd) ((S.arcFrame_contDiff i).comp contDiff_snd),
      fun j => FramedTangleB.contDiff_fderiv_stage hH.1 contDiff_fst
        ((S.circle_contDiff j).comp contDiff_snd) ((S.circleFrame_contDiff j).comp contDiff_snd)⟩,
      fun u => ⟨hS.width, hS.height, ?_, ?_⟩, fun i t ht u => ⟨?_, ?_⟩, fun i t ht u => ⟨?_, ?_⟩⟩
    · rw [← hS.zero]
      exact congrArg range (funext fun i => (g0 u i 0 m0).1)
    · rw [← hS.one]
      exact congrArg range (funext fun i => (g1 u i 1 m1).1)
    · show H u (S.arc i t) = ((H 0 (S.arc i 0)).1, 0, (H 0 (S.arc i t)).2.2)
      rw [(g0 u i t ht).1, (g0 0 i t ht).1, (g0 0 i 0 m0).1]
      exact (h0 i t ht).1
    · exact ((g0 u i t ht).2.1 _).trans (h0 i t ht).2.1
    · show H u (S.arc i t) = ((H 0 (S.arc i 1)).1, 0, (H 0 (S.arc i t)).2.2)
      rw [(g1 u i t ht).1, (g1 0 i t ht).1, (g1 0 i 1 m1).1]
      exact (h1 i t ht).1
    · exact ((g1 u i t ht).2.1 _).trans (h1 i t ht).2.1
  -- then its framing is changed
  let Z := S.stageImage H hB 1
  have hZ : Z.orientedCarrier = S'.orientedCarrier :=
    (TangleB.orientedCarrier_stageImage S.toTangleB H hB 1).trans img
  have hZf : Z.framing = TangleB.pushPair (H 1) '' S.framing :=
    FramedTangleB.framing_stageImage S H hB 1
  have z0 : ∀ s i, V (s, Z.arc i 0) = 0 := fun s i => by
    show V (s, H 1 (S.arc i 0)) = 0
    rw [(g0 1 i 0 m0).1, (g0 s i 0 m0).2.2]
  have z1 : ∀ s i, V (s, Z.arc i 1) = 0 := fun s i => by
    show V (s, H 1 (S.arc i 1)) = 0
    rw [(g1 1 i 1 m1).1, (g1 s i 1 m1).2.2]
  have hW : ∀ s : ℝ, ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => V (s, p) := fun s =>
    hV.comp (contDiff_const.prodMk contDiff_id)
  let Y : ℝ → FramedTangleB m c := fun s => addField Z (hW s) (z0 s) (z1 s)
    fun q hq q' hq' => hnt s q (hZ ▸ hq) q' (hZf ▸ hq')
  have hY : IsEndedFamily n ε Y := by
    refine ⟨⟨⟨fun _ => rfl, fun _ => rfl, fun i => (Z.arc_contDiff i).comp contDiff_snd,
      fun j => (Z.circle_contDiff j).comp contDiff_snd⟩,
      fun i => ((Z.arcFrame_contDiff i).comp contDiff_snd).add
        (hV.comp (contDiff_fst.prodMk ((Z.arc_contDiff i).comp contDiff_snd))),
      fun j => ((Z.circleFrame_contDiff j).comp contDiff_snd).add
        (hV.comp (contDiff_fst.prodMk ((Z.circle_contDiff j).comp contDiff_snd)))⟩,
      fun _ => ⟨(hX.isOverSquare 1).width, (hX.isOverSquare 1).height, (hX.isOverSquare 1).zero,
        (hX.isOverSquare 1).one⟩, fun i t ht u => ⟨?_, ?_⟩, fun i t ht u => ⟨?_, ?_⟩⟩
    · show H 1 (S.arc i t) = ((H 1 (S.arc i 0)).1, 0, (H 1 (S.arc i t)).2.2)
      rw [(g0 1 i t ht).1, (g0 1 i 0 m0).1]
      exact (h0 i t ht).1
    · show fderiv ℝ (H 1) (S.arc i t) (S.arcFrame i t) + V (u, H 1 (S.arc i t)) = _
      rw [(g0 1 i t ht).2.1, (g0 1 i t ht).1, (g0 u i t ht).2.2, add_zero]
      exact (h0 i t ht).2.1
    · show H 1 (S.arc i t) = ((H 1 (S.arc i 1)).1, 0, (H 1 (S.arc i t)).2.2)
      rw [(g1 1 i t ht).1, (g1 1 i 1 m1).1]
      exact (h1 i t ht).1
    · show fderiv ℝ (H 1) (S.arc i t) (S.arcFrame i t) + V (u, H 1 (S.arc i t)) = _
      rw [(g1 1 i t ht).2.1, (g1 1 i t ht).1, (g1 u i t ht).2.2, add_zero]
      exact (h1 i t ht).2.1
  -- the framed points at the four ends of the two families
  have e0 : (curvesOf M (S.stageImage H hB 0)).points = (curvesOf M S).points := by
    have hid : TangleB.pushPair (H 0) = id := by
      have : H 0 = id := funext hH.2.1
      funext q
      simp [TangleB.pushPair, this]
    rw [points_curvesOf hM, points_curvesOf hM, FramedTangleB.framing_stageImage, hid, image_id]
    congr 1
    exact (TangleB.orientedCarrier_stageImage S.toTangleB H hB 0).trans
      ((congrArg (· '' S.orientedCarrier) hid).trans (image_id _))
  have e1 : (curvesOf M (Y 0)).points = (curvesOf M Z).points := by
    rw [points_curvesOf hM, points_curvesOf hM, framing_addField]
    congr 1
    refine (image_congr fun q hq => ?_).trans (image_id _)
    rw [hV0 q (hZf ▸ hq), add_zero]
    rfl
  have e2 : (curvesOf M (Y 1)).points = (curvesOf M S').points := by
    rw [points_curvesOf hM, points_curvesOf hM, framing_addField, ← hV1, hZf, ← hZ]
    rfl
  obtain ⟨σ, C, D, hs, hp⟩ := hX.exists_isStrandSystem hM hε
  obtain ⟨σ', C', D', hs', hp'⟩ := hY.exists_isStrandSystem hM hε
  obtain ⟨L₁, hL₁⟩ := hs.exists_link 1
  exact (hs.mk_eq L L₁ (by rw [hL, hp, e0]) hL₁).trans
    (hs'.mk_eq L₁ L' (by rw [hL₁, hp, hp', e1]) (by rw [hL', hp', e2]))

end ComparisonTheorems.AnnulusClosure
