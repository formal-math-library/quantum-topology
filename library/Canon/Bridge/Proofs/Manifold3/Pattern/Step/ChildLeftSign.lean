/-
The left signs of the children at the rungs of a pushed pattern.
-/
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.NewInner
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.NewJoinCell
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.NewPlaceTraces
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.SeatPaths
import Canon.Lemmas.Manifold3.Pattern.CutRegionTie

/-!
# Left signs at rungs

A rung between a label and a face of a child is traced only if it is the segment at the end of a
trace.  The two cells there are the triangles over the zones before and after it, so, where the
orientation reads the left sides from the minus ends, the sign of the children is the left side at
that rung, in either direction.

## Main results

* `Manifold3.Pattern.Cut.Triangulation.Pushed.Orientation.isLeftSignAt_rung`: **the left side at
  a rung**.
* `Manifold3.Pattern.Cut.Triangulation.Pushed.Orientation.isLeftSignAt_of_isRight_ne`: **at a
  link between a kept and a new face**.

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Filter Topology TopManifold FinePattern
open AbstractSimplicialComplex (closedFace)
open scoped Pointwise

namespace Manifold3.Pattern.Cut.Triangulation.Pushed.Orientation

attribute [local instance] Region.decEq Region.decEqColour Region.finite Pushed.decEq

variable {X X' W : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace W]
  {m : Marking X} {m' : Marking X'} {p : W → X} {G F : Type} [Group G] [DecidableEq G]
  [MulAction G F] {D : SimpleGraph F} {c : Cut m m'} {st : Stage m p G D}
  {τ : c.Triangulation st.placeMarks} {S : LiftedSurface c.C st.deck τ.K τ.e} {Pos : Type}
  [Fintype Pos] {b : Pos → τ.Vertex} {next : Equiv.Perm Pos}
  {hb : IsBoundary (smallFaces τ.K) b next} {hp : Canon.IsUniversalCover p}
  {P : τ.Pushed S hb hp} {ι : Type} [Fintype ι] [DecidableEq ι] {L : AbstractSimplicialComplex ι}
  {e₀ : L.stdRealization ≃ₜ c.C.surface} {Re T : Set (Finset ι)} {O : ι → ι → ι → Prop}
  (or : P.Orientation e₀ Re T O)
  (hrim : {x : τ.K.stdRealization | ∃ y, (x : τ.Vertex → ℝ) ∈ closedFace {b y, b (next y)}} =
    complexPart τ.R)
  (hrv : ∀ a, τ.K.vertex a ∈ complexPart τ.R → ∃ y, b y = a)
  (hbd : IsClosed (boundary 3 X)) [T2Space X] [T2Space W] [LocallyPathConnectedSpace W]
  [LocallyCompactSpace W] [CompactSpace X] [ConnectedSpace X] [CompactSpace X']
  [PathConnectedSpace X] [LocallyPathConnectedSpace X] (w₀ : W)
  (hX : IsTopologicalManifold 3 X)
  (positive : (liftedRegion τ S hb).Vert → (liftedRegion τ S hb).Vert →
    (liftedRegion τ S hb).Vert → Prop)
  (hpos : FinePattern.IsOrientation (liftedRegion τ S hb).faces positive)
  (hpos_act : ∀ g {u v w}, positive u v w → positive ((liftedRegion τ S hb).act g u)
    ((liftedRegion τ S hb).act g v) ((liftedRegion τ S hb).act g w))
  (ideal : Set (Sym2 (liftedRegion τ S hb).Face)) (hsparse : IsSparse ideal)
  (hideal : ∀ g : G, ∀ e ∈ ideal, e.map ((liftedRegion τ S hb).faceHom g) ∈ ideal)
  (hO : FinePattern.IsOrientation L.faces O)
  (hrule : ∀ i j k, O i j k → ∀ (d : Canon.Piece (p w₀) c.C.surface) (side : Bool)
    (α : unitInterval → L.stdRealization) (a g : unitInterval → LiftedCut c.q p),
    Continuous a → Continuous g → (∀ t, (α t : ι → ℝ) ∈ closedFace {i, j}) →
    StrictMono (fun t => (α t : ι → ℝ) j) → (∀ t, p (a t).1.2 = (e₀ (α t) : X)) →
    (∀ t, (a t).1.2 ∈ hp.pieceSet w₀ d) →
    (∀ t, c.splitting.vertex hp w₀ c.isManifold (a t) =
      if side then c.C.minus d else c.C.plus d) →
    g 0 = a midTime → ({i, j} : Finset ι) ∈ T →
    (∃ ε : unitInterval, 0 < ε ∧ ∀ t, 0 < t → t < ε →
      (g t).1.2 ∈ hp.pieceSet w₀ d ∧ ∃ z : L.stdRealization, p (g t).1.2 = (e₀ z : X) ∧
        (z : ι → ℝ) ∈ closedFace {i, j, k} ∧ (z : ι → ℝ) k ≠ 0) →
    ((fun t => (a t).1.1, fun t => (g t).1.1) ∈ m'.left ↔ side) ∧
      ((fun t => (a (unitInterval.symm t)).1.1, fun t => (g t).1.1) ∈ m'.left ↔ side = false))

include or hO hrule in
/-- **The sign of the children is the left side at a rung**, read either way, if each cell of a
child has one region. -/
theorem isLeftSignAt_rung :
    letI := vertexAction c.C hp w₀ st.deck
    letI := lineAction c st.deck
    let R := τ.cutRegion S hb hrim hrv hp hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    let place := P.newPlace hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    let link := P.newLink hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    R.IsCellular → ∀ (τ' : F → F → F → SignType) (v : Canon.Piece (p w₀) c.C.surfaceᶜ),
      (∀ s : Set (R.FaceAt v), IsCell (R.graphAt v) s →
        ∃! C, C ∈ regions (fun y : c.LiftedPiece hp w₀ v => y.1.1.1) (R.graphAt v)
            (fun a => {y | y.1.1.2 ∈ st.childPlace place a.1})
            (fun a b => {y | y.1.1.2 ∈ st.childLink link a.1 b.1}) ∧
          IsCellRegion (R.graphAt v)
            (fun a : R.FaceAt v => {y : c.LiftedPiece hp w₀ v | y.1.1.2 ∈ st.childPlace place a.1})
            (fun a b => {y | y.1.1.2 ∈ st.childLink link a.1 b.1}) s C) →
      ∀ (a a' : R.FaceAt v) t q, R.base a.1 = .inl t → R.base a'.1 = .inr q →
        IsLeftSignAt m' (fun y : c.LiftedPiece hp w₀ v => y.1.1.1) (R.graphAt v)
            (fun a => {y | y.1.1.2 ∈ st.childPlace place a.1})
            (fun a b => {y | y.1.1.2 ∈ st.childLink link a.1 b.1})
            (fun a b d => R.cornerSign τ' st.sign a.1 b.1 d.1) a a' ∧
          IsLeftSignAt m' (fun y : c.LiftedPiece hp w₀ v => y.1.1.1) (R.graphAt v)
            (fun a => {y | y.1.1.2 ∈ st.childPlace place a.1})
            (fun a b => {y | y.1.1.2 ∈ st.childLink link a.1 b.1})
            (fun a b d => R.cornerSign τ' st.sign a.1 b.1 d.1) a' a := by
  let := vertexAction c.C hp w₀ st.deck
  let := lineAction c st.deck
  intro R place link hS τ' v hcells a a' t q ha ha'
  set lab := τ.rimLabel S hb hrim hrv hp hbd hX with hlab
  have hright : a'.1.isRight :=
    isRight_of_base hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal ha'
  have hlk : st.childLink link a.1 a'.1 = P.linkAt lab (.inl t) (.inr q) := by
    rw [P.childLink_newLink hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal a.1 a'.1
      (.inr hright), ha, ha', hlab]
    rfl
  have hlk' : st.childLink link a'.1 a.1 = st.childLink link a.1 a'.1 := by
    rw [hlk, P.childLink_newLink hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal a'.1
      a.1 (.inl hright), ha, ha']
    exact P.linkAt_comm _ _ _
  have hpl : ∀ u : R.FaceAt v, st.childPlace place u.1 = P.basePlace (R.base u.1) := fun u =>
    P.childPlace_newPlace hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal u.1
  -- it is enough to treat the two cells at a traced rung
  suffices main : (R.graphAt v).Adj a a' →
      {y : c.LiftedPiece hp w₀ v | y.1.1.2 ∈ st.childLink link a.1 a'.1} ⊆
        (fun y : c.LiftedPiece hp w₀ v => y.1.1.1) ⁻¹' m'.traces →
      ∃ f : unitInterval → c.LiftedPiece hp w₀ v, Continuous f ∧ Function.Injective f ∧
        range f = {y | y.1.1.2 ∈ st.childLink link a.1 a'.1} ∧
        f ⁻¹' {y | y.1.1.2 ∈ st.childPlace place a.1} = {0} ∧
        f ⁻¹' {y | y.1.1.2 ∈ st.childPlace place a'.1} = {1} ∧
        ∀ d s C, (IsCorner (R.graphAt v) a a' d ∨ IsCorner (R.graphAt v) a' a d) →
          IsCell (R.graphAt v) s → a ∈ s → a' ∈ s → d ∈ s →
          C ∈ regions (fun y : c.LiftedPiece hp w₀ v => y.1.1.1) (R.graphAt v)
            (fun a => {y | y.1.1.2 ∈ st.childPlace place a.1})
            (fun a b => {y | y.1.1.2 ∈ st.childLink link a.1 b.1}) →
          IsCellRegion (R.graphAt v)
            (fun a : R.FaceAt v => {y : c.LiftedPiece hp w₀ v | y.1.1.2 ∈ st.childPlace place a.1})
            (fun a b => {y | y.1.1.2 ∈ st.childLink link a.1 b.1}) s C →
          ∃ γ : unitInterval → c.LiftedPiece hp w₀ v, Continuous γ ∧ γ 0 = f midTime ∧
            (∀ t, 0 < t → γ t ∈ C \ (fun y : c.LiftedPiece hp w₀ v => y.1.1.1) ⁻¹' m'.traces) ∧
            (R.cornerSign τ' st.sign a.1 a'.1 d.1 = 1 ↔
              (fun t => (f t).1.1.1, fun t => (γ t).1.1.1) ∈ m'.left) ∧
            (R.cornerSign τ' st.sign a'.1 a.1 d.1 = 1 ↔
              (fun t => (f (unitInterval.symm t)).1.1.1, fun t => (γ t).1.1.1) ∈ m'.left) by
    refine ⟨fun d s C hc hs has ha's hds hC hcell htr => ?_,
      fun d s C hc hs ha's has hds hC hcell htr => ?_⟩
    · obtain ⟨f, hf, hfi, hfr, hf0, hf1, h⟩ := main hc.1 htr
      obtain ⟨γ, hγ, hγ0, hγC, hl, -⟩ := h d s C (.inl hc) hs has ha's hds hC hcell
      exact ⟨f, γ, hf, hfi, hfr, hf0, hf1, hγ, hγ0, hγC, hl⟩
    · simp only [hlk'] at htr
      obtain ⟨f, hf, hfi, hfr, hf0, hf1, h⟩ := main hc.1.symm htr
      obtain ⟨γ, hγ, hγ0, hγC, -, hl⟩ := h d s C (.inr hc) hs has ha's hds hC hcell
      refine ⟨f ∘ unitInterval.symm, γ, hf.comp unitInterval.continuous_symm,
        hfi.comp (Function.Involutive.injective unitInterval.symm_symm), ?_, ?_, ?_, hγ, ?_, hγC,
        hl⟩
      · rw [Function.Surjective.range_comp (Function.Involutive.surjective unitInterval.symm_symm),
          hfr]
        simp only [hlk']
      · rw [preimage_comp, hf1]
        ext t
        simp [unitInterval.symm_eq_one]
      · rw [preimage_comp, hf0]
        ext t
        simp [unitInterval.symm_eq_zero]
      · rw [hγ0, Function.comp_apply, show unitInterval.symm midTime = midTime from
          Subtype.ext (show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num)]
  intro hadj htr
  -- the rung
  have htouch : R.TouchAt t q := by
    have h := (R.childAdj_iff_model.1 hadj).2
    rwa [ha, ha'] at h
  obtain ⟨x, rfl⟩ := Touches.mem_range htouch
  replace htouch : τ.rimTouch S hb hrim hrv hp hbd hX t x := htouch
  obtain ⟨sn, hn⟩ : ∃ sn : Bool, a'.1 = .inr (.inr ((liftedRegion τ S hb).faceBoundary x), sn) := by
    obtain ⟨k | ⟨l | q', sn⟩, hk⟩ := a'
    · exact absurd ha' Sum.inl_ne_inr
    · exact absurd ha' Sum.inl_ne_inr
    · obtain rfl : q' = _ := Sum.inr_injective ha'
      exact ⟨sn, rfl⟩
  obtain ⟨d₀, hd₀, hlev⟩ := P.point_drawing_mem w₀ ((liftedRegion τ S hb).faceBoundary x)
  have hvd : v = if !sn then c.C.minus d₀ else c.C.plus d₀ := by
    have h := a'.2
    replace h : R.vertexAt (.inr (.inr ((liftedRegion τ S hb).faceBoundary x), sn)) = v := hn ▸ h
    rw [← h]
    show (sideEdge ((liftedRegion τ S hb).faceLevel (S.plane hp w₀) _) sn).1 = _
    rw [hlev]
    cases sn <;> rfl
  have hqv : P.drawing.point ((liftedRegion τ S hb).faceBoundary x) ∈ c.C.region hp w₀ v :=
    c.C.pieceSet_subset_region hp w₀ (by cases sn <;> simp [hvd]) hd₀
  have hrS : P.rung lab t x ⊆ p ⁻¹' c.C.surface := by
    rw [← P.linkAt_rim lab t x]
    exact P.linkAt_subset_surface lab _ _
  have hrp : IsPreconnected (P.rung lab t x) :=
    (P.rung_eq lab t x).symm ▸ isPreconnected_Icc.image _ (P.continuousOn_rungPoint lab t x)
  have htop : P.drawing.point ((liftedRegion τ S hb).faceBoundary x) ∈ P.rung lab t x :=
    (P.rung_eq lab t x).symm.subset ⟨1, ⟨zero_le_one, le_rfl⟩, P.rungPoint_one lab t x⟩
  have hrv' : P.rung lab t x ⊆ c.C.region hp w₀ v :=
    c.subset_region_of_surface hp w₀ hrp hrS htop hqv
  have hrd : P.rung lab t x ⊆ hp.pieceSet w₀ d₀ :=
    c.C.subset_pieceSet_of_isPreconnected hp w₀ hrp hrS ⟨_, htop, hd₀⟩
  have hlr : st.childLink link a.1 a'.1 = P.rung lab t x := hlk.trans (P.linkAt_rim lab t x)
  set e := c.splitting.regionHomeomorph hp w₀ c.isManifold
    (IsSplitting.exists_nhds_loops_null hX) v
  have hmemr : ∀ r : unitInterval, P.rungPoint lab t x r ∈ P.rung lab t x := fun r =>
    (P.rung_eq lab t x).symm.subset (mem_image_of_mem _ r.2)
  -- it is the segment at the end of a trace
  obtain ⟨y, hy, rfl, rfl⟩ : ∃ y : G × Pos, (∃ e ∈ τ.T, b y.2 ∈ e) ∧
      x = (((y, false), false), false) ∧ t = lab y := by
    have half : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
    refine P.exists_seat_of_rungPoint_mem hrim hrv hbd hX htouch half (by_contra fun hΓ => ?_)
    set z := e.symm ⟨_, hrv' (hmemr midTime)⟩
    have hz : z.1.1.2 = P.rungPoint lab t x (1 / 2) :=
      congrArg Subtype.val (e.apply_symm_apply _)
    exact P.notMem_traces (z := z.1) (hz ▸ (P.rungPoint_off hrim hrv hbd half).1) (hz ▸ hΓ)
      (htr (hlr.symm.subset (hz ▸ hmemr midTime)))
  -- the arc
  let f : unitInterval → c.LiftedPiece hp w₀ v := fun r => e.symm ⟨_, hrv' (hmemr r)⟩
  set x₀ : (liftedRegion τ S hb).fineRegion.Pos × Bool := (((y, false), false), false)
  have hfr : ∀ r, (f r).1.1.2 = P.rungPoint lab (lab y) x₀ r := fun r =>
    congrArg Subtype.val (e.apply_symm_apply _)
  have hfc : Continuous f := e.symm.continuous.comp
    (((P.continuousOn_rungPoint lab (lab y) x₀).comp_continuous continuous_subtype_val
      fun r => r.2).subtype_mk _)
  have hfd : ∀ r, (f r).1.1.2 ∈ hp.pieceSet w₀ d₀ := fun r => (hfr r).symm ▸ hrd (hmemr r)
  have hfinj : Function.Injective f := fun r r' h =>
    Subtype.ext (P.injOn_rungPoint lab (lab y) x₀ r.2 r'.2 (by rw [← hfr, ← hfr, h]))
  have hinner : ∀ r : unitInterval, r ≠ 0 → r ≠ 1 → (r : ℝ) ∈ Ioo (0 : ℝ) 1 := fun r h0 h1 =>
    ⟨lt_of_le_of_ne r.2.1 fun h => h0 (Subtype.ext h.symm),
      lt_of_le_of_ne r.2.2 fun h => h1 (Subtype.ext h)⟩
  refine ⟨f, hfc, hfinj, ?_, ?_, ?_, fun d s C hc hs has ha's hds hC hcell => ?_⟩
  · ext z
    rw [mem_ofPred_eq, hlr]
    refine ⟨?_, fun hz => ?_⟩
    · rintro ⟨r, rfl⟩
      exact (hfr r).symm ▸ hmemr r
    · obtain ⟨r, hr, hrz⟩ := (P.rung_eq lab (lab y) x₀).subset hz
      exact ⟨⟨r, hr⟩, (e.symm_apply_eq).2 (Subtype.ext hrz)⟩
  · ext r
    rw [mem_preimage, mem_ofPred_eq, hpl, ha, hfr, mem_singleton_iff]
    refine ⟨fun h => by_contra fun h0 => ?_, fun h => ?_⟩
    · have hb' := c.labelPlace_subset_boundary st hbd _ h
      rcases eq_or_ne r 1 with rfl | h1
      · rw [show ((1 : unitInterval) : ℝ) = 1 from rfl, P.rungPoint_one] at hb'
        exact (P.point_mem_surface hrim hrv hbd _).2 hb'
      · exact (P.rungPoint_off hrim hrv hbd (hinner r h0 h1)).1 hb'
    · subst h
      exact P.rungPoint_zero_mem hrim hrv hbd hX htouch
  · ext r
    rw [mem_preimage, mem_ofPred_eq, hpl, ha', hfr, mem_singleton_iff]
    refine ⟨fun h => Subtype.ext (P.injOn_rungPoint lab (lab y) x₀ r.2 ⟨zero_le_one, le_rfl⟩
      ((mem_singleton_iff.1 h).trans (P.rungPoint_one lab (lab y) x₀).symm)), ?_⟩
    rintro rfl
    exact P.rungPoint_one lab (lab y) x₀
  -- the triangles before and after
  obtain ⟨z, n, n', hz, hlz, hlx, hn₁, he₁, hn₂, he₂, hside⟩ :=
    P.exists_seat_zones hrim hrv hbd hX hy
  obtain ⟨dd, hdd, hdd', -, hlo, hhi⟩ := P.exists_joinZone hrim hrv hbd hX z
  have hzv : P.drawing.point ((liftedRegion τ S hb).faceBoundary z) ∈ c.C.region hp w₀ v := by
    rw [hz] at hdd hdd' hlo hhi
    obtain ⟨hUp, -, -, -, hUS, -, -⟩ := P.zone_spec hrim hrv hbd (C := P.foot (coarse z))
      ⟨hlo, hhi.le⟩ (add_lt_add_of_le_of_lt hlo hhi)
    obtain ⟨-, hL, -⟩ := P.joinZone_spec hrim hrv hbd hX (x := z) (d := dd) (by rw [hz]; exact hdd)
      (by rw [hz]; exact hdd')
    rw [hz] at hL
    exact c.subset_region_of_surface hp w₀ hUp.closure hUS
      (hL (.inr (P.point_mem_cell _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))))
      hqv (hL (.inr (P.point_mem_cell _ (Finset.mem_insert_self _ _))))
  have hxv : P.drawing.point ((liftedRegion τ S hb).faceBoundary x₀) ∈ c.C.region hp w₀ v := hqv
  obtain ⟨am, nm, nm', ham, hnm, hnm', hma, hmm, -, hUm, hregm, hcellm⟩ :=
    P.exists_joinCell hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
      (x := z) (d := n) (by rw [hz]; exact hn₁) (by rw [hz]; exact he₁) hzv
  obtain ⟨ap, np', np, hap, hnp', hnp, -, hpp, hpn, hUp, hregp, hcellp⟩ :=
    P.exists_joinCell hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
      (x := x₀) (d := n') hn₂ he₂ hxv
  have same : ∀ {u u' : R.FaceAt v}, R.base u.1 = R.base u'.1 → u = u' := fun {u u'} h =>
    Subtype.ext (R.base_injective (u.2.trans u'.2.symm) h)
  rw [hz] at hnm'
  obtain rfl : am = a := same (by rw [ham, ha, hlz])
  obtain rfl : ap = am := same (by rw [hap, ha, hlx])
  obtain rfl : nm' = a' := same (hnm'.trans ha'.symm)
  obtain rfl : np' = nm' := same (hnp'.trans ha'.symm)
  rw [hlz, hz] at hUm hregm hcellm
  rw [hlx] at hUp hregp hcellp
  have hbz : ∀ {C : P.Corner} {Q : Set (ℝ × ℝ)}, (∀ q ∈ Q, q.2 ∈ Ioo (0 : ℝ) 1) →
      ∀ w ∈ P.chart C '' Q, p w ∉ boundary 3 X := by
    rintro C Q hQ _ ⟨q, hq, rfl⟩ hb'
    exact (hQ q hq).1.ne' (P.level_eq_zero hrim hrv hbd (Ioo_subset_Icc_self (hQ q hq)) hb')
  obtain ⟨⟨γm, hγm, hγm0, hγmU, hlm, hlm'⟩, γp, hγp, hγp0, hγpU, hlp, hlp'⟩ :=
    or.exists_side_paths w₀ hX hO hrule hy hvd hUm hUp
      (fun w hw => ⟨hbz (fun q hq => hq.1) w hw,
        P.joinZone_notMem_traceLifts hrim hrv hbd hX (x := z) (d := n) (by rw [hz]; exact hn₁)
          (by rw [hz]; exact he₁) w (by rw [hlz, hz]; exact hw)⟩)
      (fun w hw => ⟨hbz (fun q hq => hq.1) w hw,
        P.joinZone_notMem_traceLifts hrim hrv hbd hX (x := x₀) (d := n') hn₂ he₂ w
          (by rw [hlx]; exact hw)⟩)
      (hside _ (by norm_num)).1 (hside _ (by norm_num)).2 hfc
      (fun r => (hfr r).trans (P.rungPoint_seat hrim hrv hbd hX hy r)) hfd
  -- their signs
  have hpos₁ : R.PositiveAt (.inr ((liftedRegion τ S hb).faceBoundary x₀))
      (.inr ((liftedRegion τ S hb).faceBoundary z)) (.inl (lab y)) := ⟨z, congrArg _ hz, rfl, hlz⟩
  have hpos₂ : R.PositiveAt (.inr ((liftedRegion τ S hb).faceBoundary (τ.fineNext S hb x₀)))
      (.inr ((liftedRegion τ S hb).faceBoundary x₀)) (.inl (lab y)) := ⟨x₀, rfl, rfl, hlx⟩
  have sign : ∀ (n₁ : R.FaceAt v), (R.graphAt v).Adj n₁ ap → (R.graphAt v).Adj np' n₁ →
      ∀ n₀, n₁.1 = .inr n₀ →
      R.cornerSign τ' st.sign ap.1 np'.1 n₁.1 =
          R.sideSign ((.inr ((liftedRegion τ S hb).faceBoundary x₀), sn) : R.New) *
          R.surfaceSign (R.base n₁.1) (.inl (lab y))
            (.inr ((liftedRegion τ S hb).faceBoundary x₀)) ∧
        R.cornerSign τ' st.sign np'.1 ap.1 n₁.1 =
          R.sideSign ((.inr ((liftedRegion τ S hb).faceBoundary x₀), sn) : R.New) *
          R.surfaceSign (R.base n₁.1) (.inr ((liftedRegion τ S hb).faceBoundary x₀))
            (.inl (lab y)) := by
    intro n₁ h₁ h₂ n₀ hn₀
    have h₁' : R.newFaces.childAdj.Adj n₁.1 ap.1 := h₁
    have h₂' : R.newFaces.childAdj.Adj np'.1 n₁.1 := h₂
    have hs' : R.sideSign n₀ =
        R.sideSign ((.inr ((liftedRegion τ S hb).faceBoundary x₀), sn) : R.New) :=
      R.sideSign_eq_of_adj (hn ▸ hn₀ ▸ h₂')
    rw [hn₀] at h₁' h₂' ⊢
    refine ⟨?_, ?_⟩
    · rw [R.cornerSign_of_adj τ' st.sign h₂',
        (R.childSign_of_adj st.sign h₁' h₂'.symm).2.1,
        (R.childSign_of_adj st.sign h₁' h₂'.symm).1, hs', ha, ha']
      rfl
    · rw [R.cornerSign_of_adj τ' st.sign h₁'.symm,
        (R.childSign_of_adj st.sign h₂'.symm h₁').2.1,
        (R.childSign_of_adj st.sign h₂'.symm h₁').1, hs', ha, ha']
      rfl
  have σside : (R.sideSign ((.inr ((liftedRegion τ S hb).faceBoundary x₀), sn) : R.New) * 1 = 1 ↔
      (!sn) = true) ∧
      (R.sideSign ((.inr ((liftedRegion τ S hb).faceBoundary x₀), sn) : R.New) * -1 = 1 ↔
        (!sn) = false) := by
    show ((if sn then -1 else 1 : SignType) * 1 = 1 ↔ _) ∧
      ((if sn then -1 else 1 : SignType) * -1 = 1 ↔ _)
    cases sn <;> decide
  have hne₂ : np ≠ nm := fun e' => by
    have h := Sum.inr_injective
      (hnp.symm.trans ((congrArg (fun u : R.FaceAt v => R.base u.1) e').trans hnm))
    have h' := fineBoundary_injective (liftedRegion τ S hb).fineRegion.isBoundary h
    exact R.isConvexBoundary_faceGraph.apply_apply_ne z ((congrArg (τ.fineNext S hb) hz).trans h')
  have corners : ∀ {u u' d' : R.FaceAt v}, IsCorner (R.graphAt v) u u' d' →
      IsCorner R.newFaces.childAdj u.1 u'.1 d'.1 := fun {u u' d'} h =>
    ⟨h.1, h.2.1, h.2.2.imp id fun ⟨w, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ =>
      ⟨w.1, h₁, h₂, h₃, h₄, fun e' => h₅ (Subtype.ext e'), fun e' => h₆ (Subtype.ext e'),
        h₇, h₈⟩⟩
  have hdcases : d = np ∨ d = nm := by
    rcases hc with hc | hc
    · exact (hS.eq_or_eq_of_corner (corners ⟨hadj, hpn.symm, .inl hpp⟩)
        (corners ⟨hadj, hma, .inl hmm.symm⟩)
        (fun e' => hne₂ (Subtype.ext e')) (corners hc)).imp Subtype.ext Subtype.ext
    · exact (hS.eq_or_eq_of_corner (corners ⟨hadj.symm, hpp, .inl hpn.symm⟩)
        (corners ⟨hadj.symm, hmm.symm, .inl hma⟩)
        (fun e' => hne₂ (Subtype.ext e')) (corners hc)).imp Subtype.ext Subtype.ext
  rcases hdcases with rfl | rfl
  · obtain rfl := IsCell.eq_of_subset (.inl ⟨_, _, _, hadj, hpp, hpn, rfl⟩) hs
      (insert_subset has (insert_subset ha's (singleton_subset_iff.2 hds)))
    obtain rfl := (hcells _ hs).unique ⟨hC, hcell⟩ ⟨hregp, hcellp⟩
    obtain ⟨n₀, hn₀⟩ : ∃ n₀, d.1 = .inr n₀ := Sum.isRight_iff.1
      (isRight_of_base hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal hnp)
    obtain ⟨s₁, s₂⟩ := sign d hpn hpp n₀ hn₀
    refine ⟨γp, hγp, hγp0, fun r hr => hγpU r hr, Iff.trans ?_ hlp.symm, Iff.trans ?_ hlp'.symm⟩
    · rw [s₁, hnp, R.surfaceSign_of_positive_swap (by simp) hpos₂]
      exact σside.2
    · rw [s₂, hnp, R.surfaceSign_of_positive hpos₂]
      exact σside.1
  · obtain rfl := IsCell.eq_of_subset
      (.inl ⟨_, _, _, hadj, hmm.symm, hma.symm, rfl⟩) hs
      (insert_subset has (insert_subset ha's (singleton_subset_iff.2 hds)))
    obtain rfl := (hcells _ hs).unique ⟨hC, hcell⟩
      ⟨hregm, by rwa [Set.pair_comm] at hcellm⟩
    obtain ⟨n₀, hn₀⟩ : ∃ n₀, d.1 = .inr n₀ := Sum.isRight_iff.1
      (isRight_of_base hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal hnm)
    obtain ⟨s₁, s₂⟩ := sign d hma.symm hmm.symm n₀ hn₀
    refine ⟨γm, hγm, hγm0, fun r hr => hγmU r hr, Iff.trans ?_ hlm.symm, Iff.trans ?_ hlm'.symm⟩
    · have e' : R.surfaceSign (R.base d.1) (.inl (lab y))
          (.inr ((liftedRegion τ S hb).faceBoundary x₀)) = 1 := by
        rw [hnm]
        exact (R.surfaceSign_rotate _ _ _).trans (R.surfaceSign_of_positive hpos₁)
      rw [s₁, e']
      exact σside.1
    · have e' : R.surfaceSign (R.base d.1) (.inr ((liftedRegion τ S hb).faceBoundary x₀))
          (.inl (lab y)) = -1 := by
        rw [hnm]
        exact (R.surfaceSign_rotate _ _ _).symm.trans
          (R.surfaceSign_of_positive_swap Sum.inr_ne_inl hpos₁)
      rw [s₂, e']
      exact σside.2

include or hO hrule in
/-- **The sign of the children is the left side at a link between a kept and a new face**: the
hypothesis of the assembly of their left sign. -/
theorem isLeftSignAt_of_isRight_ne :
    letI := vertexAction c.C hp w₀ st.deck
    letI := lineAction c st.deck
    let R := τ.cutRegion S hb hrim hrv hp hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    let place := P.newPlace hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    let link := P.newLink hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    R.IsCellular → ∀ (τ' : F → F → F → SignType) (v : Canon.Piece (p w₀) c.C.surfaceᶜ),
      (∀ s : Set (R.FaceAt v), IsCell (R.graphAt v) s →
        ∃! C, C ∈ regions (fun y : c.LiftedPiece hp w₀ v => y.1.1.1) (R.graphAt v)
            (fun a => {y | y.1.1.2 ∈ st.childPlace place a.1})
            (fun a b => {y | y.1.1.2 ∈ st.childLink link a.1 b.1}) ∧
          IsCellRegion (R.graphAt v)
            (fun a : R.FaceAt v => {y : c.LiftedPiece hp w₀ v | y.1.1.2 ∈ st.childPlace place a.1})
            (fun a b => {y | y.1.1.2 ∈ st.childLink link a.1 b.1}) s C) →
      ∀ a a' : R.FaceAt v, a.1.isRight ≠ a'.1.isRight →
        IsLeftSignAt m' (fun y : c.LiftedPiece hp w₀ v => y.1.1.1) (R.graphAt v)
          (fun a => {y | y.1.1.2 ∈ st.childPlace place a.1})
          (fun a b => {y | y.1.1.2 ∈ st.childLink link a.1 b.1})
          (fun a b d => R.cornerSign τ' st.sign a.1 b.1 d.1) a a' := by
  let := vertexAction c.C hp w₀ st.deck
  let := lineAction c st.deck
  intro R place link hS τ' v hcells a a' hne d s C hc
  have h := fun u u' t q => or.isLeftSignAt_rung hrim hrv hbd w₀ hX positive hpos hpos_act ideal
    hsparse hideal hO hrule hS τ' v hcells u u' t q
  -- a kept face is a label and is next to no line
  have key : ∀ {u u' : R.FaceAt v}, (R.graphAt v).Adj u u' → ¬ u.1.isRight → u'.1.isRight →
      ∃ t q, R.base u.1 = .inl t ∧ R.base u'.1 = .inr q := by
    rintro ⟨k | n, hu⟩ ⟨k' | ⟨l | q, sn⟩, hu'⟩ hadj h₁ h₂
    · exact absurd h₂ (by simp)
    · obtain ⟨_, _, -, e, -⟩ := R.exists_inl_of_labelGraph (s := .inl k.1.2) (t := .inr l)
        (R.childAdj_iff_model.1 hadj).2
      exact absurd e Sum.inr_ne_inl
    · exact ⟨.inl k.1.2, q, rfl, rfl⟩
    all_goals exact absurd rfl h₁
  cases h₁ : a.1.isRight <;> cases h₂ : a'.1.isRight <;> rw [h₁, h₂] at hne
  · exact absurd rfl hne
  · obtain ⟨t, q, ha, ha'⟩ := key hc.1 (by simp [h₁]) h₂
    exact (h a a' t q ha ha').1 d s C hc
  · obtain ⟨t, q, ha', ha⟩ := key hc.1.symm (by simp [h₂]) h₁
    exact (h a' a t q ha' ha).2 d s C hc
  · exact absurd rfl hne

end Manifold3.Pattern.Cut.Triangulation.Pushed.Orientation

end
