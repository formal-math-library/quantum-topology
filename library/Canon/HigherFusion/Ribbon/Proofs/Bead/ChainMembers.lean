import Canon.HigherFusion.Ribbon.Proofs.Bead.LineFamilies
import Canon.HigherFusion.Ribbon.Proofs.Bead.StrandContraction

/-!
# The configuration of a family of vertical lines

A family with beads of vertical lines is the family of lines over a configuration of points of the
first two directions, coloured by the colours of the lines and the chains of zones of their
heights at the intervals of the last direction.

## Main definitions

* `HigherFusion.Bead.lineHeight μ e t`: the height of the line over a point at a time.
* `HigherFusion.Bead.chainMember c μ`: the configuration.

## Main results

* `HigherFusion.Bead.isTangFamily_chainMember`: the configurations form families.
* `HigherFusion.Bead.isLineHeight_lineHeight`: the heights are heights of their chains.
* `HigherFusion.Bead.lineMember_chainMember`, `HigherFusion.Bead.chainMember_lineMember`: vertical
  families are the lines over their configurations, and conversely.
-/

open CategoryTheory Set Filter Canon.Bordism HigherBord HigherTangle
open CobordismLow (totalSet)
open TangleGeneral.Continuous
open TangleGeneral.Excision (timesInside)
open TangleGeneral.Labels (PathSpace union_eq_part)
open scoped Topology unitInterval

noncomputable section

namespace HigherFusion.Bead

variable {S : Type} [TopologicalSpace S] {c : ℕ} {K : Fin (2 + 1) → ℕ} {P : Type}
  [TopologicalSpace P] {v : P → TangMember (beadPlane S) K}

/-- The height of the line over a point at a time. -/
def lineHeight (μ : TangMember (beadPlane S) K) (e : Canon.Bordism.Ambient (2 + 0)) (t : ℝ) : ℝ :=
  (μ.label (linePoint e t)).elim 0 fun z ↦ z.1.1.2

/-- The zones at the middles of the intervals of the last direction. -/
def lineZones (c : ℕ) (μ : TangMember (beadPlane S) K) (e : Canon.Bordism.Ambient (2 + 0))
    (j : Fin (K 2 + 1)) : Fin (c + 1) :=
  zoneOf c (lineHeight μ e ((μ.base.lo 2 j + μ.base.hi 2 j) / 2))

open Classical in
/-- **The configuration of a vertical member**: the feet of its lines with their colours and
chains. -/
def chainMember (c : ℕ) (μ : TangMember (beadPlane S) K) :
    TangMember (chainPlane S c (SimplexCategory.mk (K 2))) (baseLengths K) :=
  ⟨⟨fun i ↦ μ.base.lo i.castSucc, fun i ↦ μ.base.hi i.castSucc,
      fun _ ↦ {e | linePoint e (lastMiddle μ) ∈ μ.base.union}⟩,
    fun e ↦ if linePoint e (lastMiddle μ) ∈ μ.base.union then
      (μ.label (linePoint e (lastMiddle μ))).bind fun z ↦
        if h : Monotone (lineZones c μ e) then
          some ⟨((z.1.1.1, ⟨lineZones c μ e, h⟩), ContinuousMap.const I (basePoint 0 2 0)), rfl⟩
        else none
    else none⟩

/-- The points of the configuration. -/
theorem mem_union_chainMember {μ : TangMember (beadPlane S) K}
    {e : Canon.Bordism.Ambient (2 + 0)} :
    e ∈ (chainMember c μ).base.union ↔ linePoint e (lastMiddle μ) ∈ μ.base.union := by
  rw [union_eq_part]
  rfl

/-- Labels over the plane of configurations are determined by their colour and chain. -/
theorem chainPlane_label_ext {Z : SimplexCategory} {z z' : PathSpace (chainPlane S c Z)}
    (h : z.1.1 = z'.1.1) : z = z' :=
  Subtype.ext (Prod.ext h (ContinuousMap.ext fun _ ↦
    (TangleGeneral.DimensionZero.subsingleton_normalPlanes 2).elim _ _))

variable (h : IsBeadFamily c v) (hvert : ∀ s, IsVerticalMember (v s))

include h hvert

/-- Vertical lines go through all last times of the box. -/
theorem linePoint_mem_union {s : P} {p : Canon.Bordism.Ambient (2 + 1)}
    (hp : p ∈ (v s).base.union) {t : ℝ} (ht : (t, s) ∈ lastTimes v) :
    linePoint (lineFoot p) t ∈ (v s).base.union := by
  let w : Canon.TopologicalSimplex 0 → TangMember (beadPlane S) K := fun _ ↦ v s
  have hw : IsTangFamily w := h.isTangFamily.comp (ContinuousMap.const _ s)
  have hup : StartsUpright w :=
    startsUpright_of_isUprightMember fun _ ↦ (hvert s).isUprightMember
  have : LocallyPathConnectedSpace (Canon.TopologicalSimplex 0) :=
    (convex_stdSimplex ℝ (Fin 1)).locallyPathConnectedSpace
  have : ContractibleSpace (Canon.TopologicalSimplex 0) :=
    (convex_stdSimplex ℝ (Fin 1)).contractibleSpace ⟨_, single_mem_stdSimplex ℝ 0⟩
  obtain ⟨T, hT⟩ := exists_strandSlide hw hup
  let q : Canon.Bordism.Ambient (2 + 1) × Canon.TopologicalSimplex 0 := (p, stdSimplex.vertex 0)
  have hm := (hT.mem q hp t ht).1
  rw [hT.of_isVerticalMember hw hup (p := q) hp (hvert s) ht] at hm
  have he : (linePoint (lineFoot p) t) = (p.1, Function.update p.2 2 t) := by
    refine Prod.ext rfl (funext fun i ↦ ?_)
    refine Fin.lastCases ?_ (fun i ↦ ?_) i
    · exact (linePoint_last _ t).trans (Function.update_self (f := p.2) 2 t).symm
    · change (linePoint (lineFoot p) t).2 i.castSucc = Function.update p.2 2 t i.castSucc
      rw [linePoint_castSucc, Function.update_of_ne (show i.castSucc ≠ (2 : Fin (2 + 1)) from
        (Fin.castSucc_lt_last i).ne)]
      rfl
  rw [he]
  exact hm

/-- The points of a vertical member are those over the points of its configuration. -/
theorem mem_union_iff_lineFoot {s : P} {p : Canon.Bordism.Ambient (2 + 1)} :
    p ∈ (v s).base.union ↔
      lineFoot p ∈ (chainMember c (v s)).base.union ∧ (p.2 2, s) ∈ lastTimes v := by
  rw [mem_union_chainMember]
  refine ⟨fun hp ↦ ⟨linePoint_mem_union h hvert hp (lastMiddle_mem h.isTangFamily s),
    mem_lastTimes h.isTangFamily (p := (p, s)) hp⟩, fun ⟨hp, ht⟩ ↦ ?_⟩
  have := linePoint_mem_union h hvert hp ht
  rwa [lineFoot_linePoint, linePoint_lineFoot] at this

/-- The lines over the configurations are continuous. -/
theorem exists_lineLabel : ∃ w : {a : (Canon.Bordism.Ambient (2 + 0) × P) × ℝ |
      a.1 ∈ totalSet (fun s ↦ (chainMember c (v s)).base) ∧ (a.2, a.1.2) ∈ lastTimes v} →
        PathSpace (beadPlane S), Continuous w ∧
      ∀ a, (v a.1.1.2).label (linePoint a.1.1.1 a.1.2) = some (w a) := by
  obtain ⟨w, hw, hwv⟩ := h.isTangFamily.exists_label
  have hmem : ∀ a : (Canon.Bordism.Ambient (2 + 0) × P) × ℝ,
      a.1 ∈ totalSet (fun s ↦ (chainMember c (v s)).base) → (a.2, a.1.2) ∈ lastTimes v →
        linePoint a.1.1 a.2 ∈ (v a.1.2).base.union := fun a h₁ h₂ ↦
    (mem_union_iff_lineFoot h hvert).2 ⟨by rwa [lineFoot_linePoint], by rwa [linePoint_last]⟩
  let i : {a : (Canon.Bordism.Ambient (2 + 0) × P) × ℝ |
      a.1 ∈ totalSet (fun s ↦ (chainMember c (v s)).base) ∧ (a.2, a.1.2) ∈ lastTimes v} →
        totalSet fun s ↦ (v s).base := fun a ↦
    ⟨(linePoint a.1.1.1 a.1.2, a.1.1.2), hmem a.1 a.2.1 a.2.2⟩
  have hi : Continuous i :=
    ((continuous_linePoint.comp (f := fun a : {a : (Canon.Bordism.Ambient (2 + 0) × P) × ℝ |
      a.1 ∈ totalSet (fun s ↦ (chainMember c (v s)).base) ∧ (a.2, a.1.2) ∈ lastTimes v} ↦
        (a.1.1.1, a.1.2)) (by fun_prop)).prodMk (by fun_prop)).subtype_mk _
  exact ⟨w ∘ i, hw.comp hi, fun a ↦ (hwv (i a)).1⟩

/-- **The heights of a vertical member are heights of their chains.** -/
theorem isLineHeight_lineHeight {s : P} {e : Canon.Bordism.Ambient (2 + 0)}
    (he : e ∈ (chainMember c (v s)).base.union) :
    IsLineHeight c ((v s).base.lo 2) ((v s).base.hi 2) (lineZones c (v s) e)
      (lineHeight (v s) e) := by
  obtain ⟨w, hw, hwv⟩ := exists_lineLabel h hvert
  set J := Ioo ((v s).base.lo 2 0) ((v s).base.hi 2 (Fin.last _))
  have hlab : ∀ t (ht : t ∈ J),
      (v s).label (linePoint e t) = some (w ⟨((e, s), t), he, ht⟩) :=
    fun t ht ↦ hwv ⟨((e, s), t), he, ht⟩
  have hval : ∀ t (ht : t ∈ J), lineHeight (v s) e t = (w ⟨((e, s), t), he, ht⟩).1.1.2 :=
    fun t ht ↦ by rw [lineHeight, hlab t ht, Option.elim_some]
  refine ⟨?_, fun t ht hm ↦ ?_, fun t ht hm j hj ↦ ?_, fun j ↦ rfl⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine ((continuous_snd.comp (continuous_fst.comp (continuous_subtype_val.comp hw))).comp
      (g := fun a ↦ _) (f := fun t : J ↦ (⟨((e, s), t.1), he, t.2⟩ :
        {a : (Canon.Bordism.Ambient (2 + 0) × P) × ℝ |
          a.1 ∈ totalSet (fun s ↦ (chainMember c (v s)).base) ∧ (a.2, a.1.2) ∈ lastTimes v}))
      (by fun_prop)).congr fun t ↦ (hval t.1 t.2).symm
  · rw [hval t ht] at hm
    have hcu := (isPassingUp_iff_isCrossingUp h.isTangFamily
      fun e z hz _ ↦ (hvert s).isUprightMember e z hz).1 (h.passingUp s) _ _ (hlab t ht) hm
    have hto : Tendsto (linePoint e) (𝓝 t) (𝓝[(v s).base.union] linePoint e t) := by
      refine tendsto_nhdsWithin_iff.2 ⟨(continuous_linePoint.comp
        (Continuous.prodMk_right e)).tendsto t, ?_⟩
      filter_upwards [isOpen_Ioo.mem_nhds ht] with t' ht'
      exact h.isTangFamily.mem_union (hlab t' ht')
    filter_upwards [hto.eventually hcu, isOpen_Ioo.mem_nhds ht] with t' ht' hJ
    have h' := ht' _ (hlab t' hJ)
    rw [linePoint_last, linePoint_last] at h'
    rw [hval t ht, hval t' hJ]
    exact h'
  · rw [hval t ht] at hm
    refine h.avoidsIntervals s _ _ (hlab t ht) hm 2 j ?_
    rwa [linePoint_last]

/-- The chains rise. -/
theorem monotone_lineZones {s : P} {e : Canon.Bordism.Ambient (2 + 0)}
    (he : e ∈ (chainMember c (v s)).base.union) : Monotone (lineZones c (v s) e) := by
  obtain ⟨G, hG⟩ := h.isTangFamily.isMemberFamily
  refine (isLineHeight_lineHeight h hvert he).monotone_zone ?_ ?_ ?_ <;> rw [← congrFun hG s]
  · exact fun j ↦ G.grid.lo_lt_hi 2 j s
  · exact G.grid.monotone_lo 2 s
  · exact G.grid.monotone_hi 2 s

/-- **The configurations form families of points.** -/
theorem isTangFamily_chainMember [DiscreteTopology S] :
    IsTangFamily fun s ↦ chainMember c (v s) := by
  obtain ⟨G, hG⟩ := h.isTangFamily.isMemberFamily
  have hM := isParamFamilyIn_part G hG h.isTangFamily
  have hpart : ∀ (e : Canon.Bordism.Ambient (2 + 1)) (s : P),
      (e, s) ∈ G.part 0 ↔ e ∈ (v s).base.union := fun e s ↦
    Set.ext_iff.1 (fibre_part_eq_union G hG s) e
  have hlo : ∀ s i j, (v s).base.lo i j = G.grid.lo i j s := fun s i j ↦ by
    rw [← congrFun hG s]
    rfl
  have hhi : ∀ s i j, (v s).base.hi i j = G.grid.hi i j s := fun s i j ↦ by
    rw [← congrFun hG s]
    rfl
  have hm : Continuous fun s ↦ lastMiddle (v s) := by
    simp only [lastMiddle, hlo, hhi]
    fun_prop
  let G₀ : ParamGrid (baseLengths K) P :=
    { lo := fun i ↦ G.grid.lo i.castSucc
      hi := fun i ↦ G.grid.hi i.castSucc
      lo_lt_hi := fun i ↦ G.grid.lo_lt_hi i.castSucc
      monotone_lo := fun i ↦ G.grid.monotone_lo i.castSucc
      monotone_hi := fun i ↦ G.grid.monotone_hi i.castSucc }
  let up : Canon.Bordism.Ambient (2 + 0) × P → Canon.Bordism.Ambient (2 + 1) × P :=
    fun q ↦ (linePoint q.1 (lastMiddle (v q.2)), q.2)
  have hup : Continuous up :=
    (continuous_linePoint.comp (continuous_fst.prodMk (hm.comp continuous_snd))).prodMk
      continuous_snd
  have hmem : ∀ q, q ∈ totalSet (fun s ↦ (chainMember c (v s)).base) ↔
      (up q).1 ∈ (v q.2).base.union := fun q ↦ mem_union_chainMember
  have hstarts := startsUpright_of_isUprightMember fun s ↦ (hvert s).isUprightMember
  refine isTangFamily_of_sections G₀ (fun s i j ↦ hlo s i.castSucc j)
    (fun s i j ↦ hhi s i.castSucc j)
    (fun q hq ↦ h.isTangFamily.fst_eq_zero q.2 _ ((hmem q).1 hq)) (fun q hq i ↦ ?_)
    (fun q hq hb ↦ (hmem q).2 ((hpart _ _).1 (hM.isClosed (up q)
      (map_mem_closure hup hq fun x hx ↦ (hpart _ _).2 ((hmem x).1 hx)) fun i ↦ ?_)))
    (fun q hq i j hij ↦ ?_) (fun s e he ↦ ?_) (fun q hq ↦ ?_) ?_
  · have hb := hM.mem_box _ ((hpart _ _).2 ((hmem q).1 hq)) i.castSucc
    simp only [paramTime, up, linePoint_castSucc] at hb
    change q.1.2 i ∈ Ioo ((v q.2).base.lo i.castSucc 0) ((v q.2).base.hi i.castSucc (Fin.last _))
    rw [hlo, hhi]
    exact hb
  · refine Fin.lastCases ?_ (fun i ↦ ?_) i
    · change (linePoint q.1 _).2 2 ∈ Ioo (G.grid.lo 2 0 q.2) (G.grid.hi 2 (Fin.last _) q.2)
      rw [linePoint_last, ← hlo, ← hhi]
      exact lastMiddle_mem h.isTangFamily q.2
    · have hb' : q.1.2 i ∈ Ioo ((v q.2).base.lo i.castSucc 0)
          ((v q.2).base.hi i.castSucc (Fin.last _)) := hb i
      rw [hlo, hhi] at hb'
      simp only [paramTime, up, linePoint_castSucc]
      exact hb'
  · refine notMem_Icc_of_ne_last h.isTangFamily hstarts (p := up q) ((hmem q).1 hq)
      (i := i.castSucc) (Fin.castSucc_lt_last i).ne j ?_
    simp only [up, linePoint_castSucc]
    exact hij
  · have he' : linePoint e (lastMiddle (v s)) ∉ (v s).base.union :=
      fun h' ↦ he (mem_union_chainMember.2 h')
    simp only [chainMember, if_neg he']
  · obtain ⟨O, W, ρ, hg, hW, -⟩ :=
      exists_isLastGraph h.isTangFamily hstarts (p := up q) ((hmem q).1 hq)
    have hOq : IsOpen {s : P | (lastMiddle (v s), s) ∈ O} := hg.isOpen_dom.preimage (by fun_prop)
    refine ⟨{s | (lastMiddle (v s), s) ∈ O}, up ⁻¹' W,
      fun s ↦ lineFoot (inclLinear (2 + 1) 0 (ρ (lastMiddle (v s), s))), hOq,
      hg.isOpen_nhd.preimage hup, hW, ?_, fun s hs ↦ ?_, fun x hx hxm ↦ ?_⟩
    · exact (continuous_lineFoot.comp (inclLinear (2 + 1) 0).continuous).comp_continuousOn
        (hg.smooth.continuousOn.comp (f := fun s ↦ (lastMiddle (v s), s)) (by fun_prop)
          fun s hs ↦ hs)
    · refine (hmem _).2 ?_
      have hl : (inclLinear (2 + 1) 0 (ρ (lastMiddle (v s), s))).2 2 = lastMiddle (v s) :=
        hg.last _ hs
      have := hg.mem _ hs
      rw [← linePoint_lineFoot (inclLinear (2 + 1) 0 (ρ (lastMiddle (v s), s))), hl] at this
      exact this
    · obtain ⟨hO, he⟩ := hg.unique (up x) hx ((hmem x).1 hxm)
      simp only [up, linePoint_last] at hO he
      refine ⟨hO, ?_⟩
      change lineFoot (inclLinear (2 + 1) 0 (ρ (lastMiddle (v x.2), x.2))) = x.1
      rw [he, lineFoot_linePoint]
  · obtain ⟨w, hw, hwv⟩ := exists_lineLabel h hvert
    let D := {a : (Canon.Bordism.Ambient (2 + 0) × P) × ℝ |
      a.1 ∈ totalSet (fun s ↦ (chainMember c (v s)).base) ∧ (a.2, a.1.2) ∈ lastTimes v}
    let at₀ : totalSet (fun s ↦ (chainMember c (v s)).base) → D := fun p ↦
      ⟨(p.1, lastMiddle (v p.1.2)), p.2, lastMiddle_mem h.isTangFamily p.1.2⟩
    have hat : Continuous at₀ := (continuous_subtype_val.prodMk
      (hm.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _
    have hrange : ∀ j s, (((v s).base.lo 2 j + (v s).base.hi 2 j) / 2, s) ∈ lastTimes v :=
      fun j s ↦ by
        change _ ∈ Ioo ((v s).base.lo 2 0) ((v s).base.hi 2 (Fin.last _))
        rw [← congrFun hG s]
        exact midpoint_mem_Ioo (fun j ↦ G.grid.lo_lt_hi 2 j s) (G.grid.monotone_lo 2 s)
          (G.grid.monotone_hi 2 s) j
    have hchain : Continuous fun p : totalSet (fun s ↦ (chainMember c (v s)).base) ↦
        (⟨lineZones c (v p.1.2) p.1.1, monotone_lineZones h hvert p.2⟩ :
          ZoneChain c (SimplexCategory.mk (K 2))) := by
      refine (continuous_pi fun j ↦ ?_).subtype_mk _
      refine continuous_iff_continuousAt.2 fun p ↦ ?_
      let atj : totalSet (fun s ↦ (chainMember c (v s)).base) → D := fun p ↦
        ⟨(p.1, ((v p.1.2).base.lo 2 j + (v p.1.2).base.hi 2 j) / 2), p.2, hrange j p.1.2⟩
      have hatj : Continuous atj := by
        refine (continuous_subtype_val.prodMk ?_).subtype_mk _
        simp only [hlo, hhi]
        fun_prop
      have hval : ∀ p, lineZones c (v p.1.2) p.1.1 j = zoneOf c (w (atj p)).1.1.2 := fun p ↦ by
        rw [lineZones, lineHeight, show (v p.1.2).label _ = _ from hwv (atj p), Option.elim_some]
      have hnot : ¬ IsMiddle c (w (atj p)).1.1.2 := fun hmid ↦
        h.avoidsIntervals p.1.2 _ _ (hwv (atj p)) hmid 2 j (by
          rw [linePoint_last, hlo, hhi]
          change ((v p.1.2).base.lo 2 j + (v p.1.2).base.hi 2 j) / 2 ∈ _
          rw [hlo, hhi]
          constructor <;> linarith [G.grid.lo_lt_hi 2 j p.1.2])
      refine continuousAt_const.congr (f := fun _ ↦ lineZones c (v p.1.2) p.1.1 j) ?_
      filter_upwards [(((continuous_snd.comp (continuous_fst.comp (continuous_subtype_val.comp
        (hw.comp hatj)))).tendsto p).eventually (eventually_zoneOf_eq hnot))] with p' hp'
      rw [hval, hval]
      exact hp'.symm
    refine ⟨fun p ↦ ⟨(((w (at₀ p)).1.1.1,
        ⟨lineZones c (v p.1.2) p.1.1, monotone_lineZones h hvert p.2⟩),
          ContinuousMap.const I (basePoint 0 2 0)), rfl⟩,
      (((continuous_fst.comp (continuous_fst.comp (continuous_subtype_val.comp
        (hw.comp hat)))).prodMk hchain).prodMk continuous_const).subtype_mk _, fun p ↦ ?_⟩
    simp only [chainMember, if_pos (mem_union_chainMember.1 p.2)]
    rw [show (v p.1.2).label (linePoint p.1.1 (lastMiddle (v p.1.2))) = _ from hwv (at₀ p),
      Option.bind_some, dif_pos (monotone_lineZones h hvert p.2)]

/-- The colour is constant along a line. -/
theorem colour_eq_lastMiddle [DiscreteTopology S] {s : P} {p : Canon.Bordism.Ambient (2 + 1)}
    {z z₀ : PathSpace (beadPlane S)} (hz : (v s).label p = some z)
    (hz₀ : (v s).label (linePoint (lineFoot p) (lastMiddle (v s))) = some z₀) :
    z.1.1.1 = z₀.1.1.1 := by
  obtain ⟨w, hw, hwv⟩ := exists_lineLabel h hvert
  obtain ⟨he, ht⟩ := (mem_union_iff_lineFoot h hvert).1 (h.isTangFamily.mem_union hz)
  set J := Ioo ((v s).base.lo 2 0) ((v s).base.hi 2 (Fin.last _))
  have : PreconnectedSpace J := isPreconnected_iff_preconnectedSpace.1 isPreconnected_Ioo
  let g : J → S := fun t ↦ (w ⟨((lineFoot p, s), t.1), he, t.2⟩).1.1.1
  have hg : Continuous g :=
    (continuous_fst.comp (continuous_fst.comp (continuous_subtype_val.comp hw))).comp
      ((Continuous.prodMk_right (lineFoot p, s)).comp continuous_subtype_val |>.subtype_mk _)
  have hconst := PreconnectedSpace.constant ‹_› hg (x := ⟨p.2 2, ht⟩)
    (y := ⟨lastMiddle (v s), lastMiddle_mem h.isTangFamily s⟩)
  have e₁ := hwv ⟨((lineFoot p, s), p.2 2), he, ht⟩
  rw [linePoint_lineFoot, hz] at e₁
  have e₂ := (hwv ⟨((lineFoot p, s), lastMiddle (v s)), he,
    lastMiddle_mem h.isTangFamily s⟩).symm.trans hz₀
  exact (congrArg (fun z ↦ z.1.1.1) (Option.some_injective _ e₁)).trans
    (hconst.trans (congrArg (fun z ↦ z.1.1.1) (Option.some_injective _ e₂)))

/-- **A vertical family is the family of lines over its configuration.** -/
theorem lineMember_chainMember [DiscreteTopology S] (s : P) :
    lineMember (chainMember c (v s)) ((v s).base.lo 2) ((v s).base.hi 2) (lineHeight (v s)) =
      v s := by
  have hset : lineSet (chainMember c (v s)) ((v s).base.lo 2) ((v s).base.hi 2) =
      (v s).base.union := Set.ext fun p ↦ (mem_union_iff_lineFoot h hvert).symm
  refine TangMember.ext (FamilyMember.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
    (funext fun β ↦ ?_)) (funext fun p ↦ ?_)
  · refine Fin.lastCases ?_ (fun i ↦ ?_) i
    · simp only [lineMember, Fin.lastCases_last]
      rfl
    · simp only [lineMember, Fin.lastCases_castSucc]
      rfl
  · refine Fin.lastCases ?_ (fun i ↦ ?_) i
    · simp only [lineMember, Fin.lastCases_last]
      rfl
    · simp only [lineMember, Fin.lastCases_castSucc]
      rfl
  · change lineSet _ _ _ = _
    rw [hset, union_eq_part, Subsingleton.elim β 0]
  · by_cases hp : p ∈ (v s).base.union
    · have hp' : p ∈ lineSet (chainMember c (v s)) ((v s).base.lo 2) ((v s).base.hi 2) :=
        hset ▸ hp
      obtain ⟨w, -, hwv⟩ := h.isTangFamily.exists_label
      have hz : (v s).label p = some (w ⟨(p, s), hp⟩) := (hwv ⟨(p, s), hp⟩).1
      have hfoot := mem_union_chainMember.1 hp'.1
      have hz₀ : (v s).label (linePoint (lineFoot p) (lastMiddle (v s))) =
          some (w ⟨(_, s), hfoot⟩) := (hwv ⟨(_, s), hfoot⟩).1
      simp only [lineMember]
      rw [if_pos hp']
      simp only [chainMember, if_pos hfoot, hz₀, Option.bind_some,
        dif_pos (monotone_lineZones h hvert hp'.1), Option.map_some, hz]
      refine congrArg some (Subtype.ext (Prod.ext (Prod.ext ?_ ?_) ?_))
      · exact (colour_eq_lastMiddle h hvert hz hz₀).symm
      · change lineHeight (v s) (lineFoot p) (p.2 2) = _
        rw [lineHeight, linePoint_lineFoot, hz, Option.elim_some]
      · exact (hvert s p _ hz).symm
    · have hp' : p ∉ lineSet (chainMember c (v s)) ((v s).base.lo 2) ((v s).base.hi 2) :=
        hset ▸ hp
      simp only [lineMember, if_neg hp', h.isTangFamily.label_eq_none s p hp]

omit h hvert

/-- **The configuration of lines is the configuration.** -/
theorem chainMember_lineMember {μ : P → TangMember (chainPlane S c (SimplexCategory.mk (K 2)))
      (baseLengths K)} (hμ : IsTangFamily μ) {s : P} {lo hi : Fin (K 2 + 1) → ℝ}
    (hlh : ∀ j, lo j < hi j) (hlo : Monotone lo) (hhi : Monotone hi)
    {g : Canon.Bordism.Ambient (2 + 0) → ℝ → ℝ}
    (hline : ∀ e z, (μ s).label e = some z → IsLineHeight c lo hi z.1.1.2.1 (g e)) :
    chainMember c (lineMember (μ s) lo hi g) = μ s := by
  have hmid : lastMiddle (lineMember (μ s) lo hi g) ∈ Ioo (lo 0) (hi (Fin.last _)) := by
    have h' := (hlh 0).trans_le (hhi (Fin.zero_le (Fin.last _)))
    simp only [lastMiddle, lineMember_lo_last, lineMember_hi_last]
    constructor <;> linarith
  have hfoot : ∀ e, linePoint e (lastMiddle (lineMember (μ s) lo hi g)) ∈
      (lineMember (μ s) lo hi g).base.union ↔ e ∈ (μ s).base.union := fun e ↦ by
    rw [union_lineMember]
    refine ⟨fun h' ↦ by simpa [lineFoot_linePoint] using h'.1, fun h' ↦ ⟨?_, ?_⟩⟩
    · rwa [lineFoot_linePoint]
    · rwa [linePoint_last]
  refine TangMember.ext (FamilyMember.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
    (funext fun β ↦ ?_)) (funext fun e ↦ ?_)
  · exact lineMember_lo_castSucc (hi := hi) (h := g) i
  · exact lineMember_hi_castSucc (lo := lo) (h := g) i
  · rw [Subsingleton.elim β 0, ← union_eq_part, ← union_eq_part]
    exact Set.ext fun e ↦ mem_union_chainMember.trans (hfoot e)
  · by_cases he : e ∈ (μ s).base.union
    · obtain ⟨w, -, hwv⟩ := hμ.exists_label
      have hz : (μ s).label e = some (w ⟨(e, s), he⟩) := (hwv ⟨(e, s), he⟩).1
      have hlab : ∀ t ∈ Ioo (lo 0) (hi (Fin.last _)),
          (lineMember (μ s) lo hi g).label (linePoint e t) =
            some (verticalLabel ((w ⟨(e, s), he⟩).1.1.1, g e t)) := fun t ht ↦ by
        have hin : linePoint e t ∈ lineSet (μ s) lo hi :=
          ⟨by rwa [lineFoot_linePoint], by rwa [linePoint_last]⟩
        simp only [lineMember, if_pos hin, lineFoot_linePoint, hz, Option.map_some, linePoint_last]
      have hzones : lineZones c (lineMember (μ s) lo hi g) e = (w ⟨(e, s), he⟩).1.1.2.1 :=
        funext fun j ↦ by
          rw [lineZones, lineMember_lo_last, lineMember_hi_last, lineHeight,
            hlab _ (midpoint_mem_Ioo hlh hlo hhi j), Option.elim_some]
          exact (hline e _ hz).zone j
      simp only [chainMember, if_pos ((hfoot e).2 he), hlab _ hmid, Option.bind_some]
      rw [dif_pos (hzones ▸ (w ⟨(e, s), he⟩).1.1.2.2), hz]
      exact congrArg some (chainPlane_label_ext (Prod.ext rfl (Subtype.ext hzones)))
    · simp only [chainMember, if_neg (mt (hfoot e).1 he), hμ.label_eq_none s e he]

end HigherFusion.Bead

end
