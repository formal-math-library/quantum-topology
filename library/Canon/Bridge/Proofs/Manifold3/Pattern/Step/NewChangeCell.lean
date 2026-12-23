/-
The cells of a child over the zones of changes between adjacent faces.
-/
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.ChildOverSurface
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.NewBottom
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.NewChildSurface
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.NewZoneCells
import Canon.Lemmas.Manifold3.Pattern.CutRegionSurface

/-!
# The cell over the zone of a change

Where the label changes between two adjacent faces of the parent their link runs below the zone.
At a vertex at the pushed point of the change both are kept, so with the new face at the point
they are a triangle of the child, and the zone lifts to a region of it.

## Main results

* `Manifold3.Pattern.Cut.Triangulation.Pushed.exists_changeCell`: **the cell over a change**.

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Topology TopManifold FinePattern
open AbstractSimplicialComplex (closedFace)
open scoped Pointwise

namespace Manifold3.Pattern

attribute [local instance] Region.decEq Region.decEqColour Region.finite
  Cut.Triangulation.Pushed.decEq

variable {X X' W : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace W]
  {m : Marking X} {m' : Marking X'} {p : W → X} {G F : Type} [Group G] [DecidableEq G]
  [MulAction G F] {D : SimpleGraph F} {c : Cut m m'} {st : Stage m p G D}

namespace Cut.Triangulation.Pushed

variable {τ : c.Triangulation st.placeMarks} {S : LiftedSurface c.C st.deck τ.K τ.e} {Pos : Type}
  {b : Pos → τ.Vertex} {next : Equiv.Perm Pos} {hb : IsBoundary (smallFaces τ.K) b next}
  {hp : Canon.IsUniversalCover p} (P : Pushed τ S hb hp) [T2Space W] [Fintype Pos]
  (hrim : {x : τ.K.stdRealization | ∃ y, (x : τ.Vertex → ℝ) ∈ closedFace {b y, b (next y)}} =
    complexPart τ.R)
  (hrv : ∀ a, τ.K.vertex a ∈ complexPart τ.R → ∃ y, b y = a)
  (hbd : IsClosed (boundary 3 X)) [T2Space X] [LocallyPathConnectedSpace W]
  [LocallyCompactSpace W] [CompactSpace X] [ConnectedSpace X] (w₀ : W)
  (hX : IsTopologicalManifold 3 X)
  (positive : (liftedRegion τ S hb).Vert → (liftedRegion τ S hb).Vert →
    (liftedRegion τ S hb).Vert → Prop)
  (hpos : FinePattern.IsOrientation (liftedRegion τ S hb).faces positive)
  (hpos_act : ∀ g {u v w}, positive u v w → positive ((liftedRegion τ S hb).act g u)
    ((liftedRegion τ S hb).act g v) ((liftedRegion τ S hb).act g w))
  (ideal : Set (Sym2 (liftedRegion τ S hb).Face)) (hsparse : IsSparse ideal)
  (hideal : ∀ g : G, ∀ e ∈ ideal, e.map ((liftedRegion τ S hb).faceHom g) ∈ ideal)
  [CompactSpace X'] [PathConnectedSpace X] [LocallyPathConnectedSpace X]
  {v : Canon.Piece (p w₀) c.C.surfaceᶜ}

/-- **The cell over the zone of a change between adjacent faces**: at a vertex at the point of the
change the two faces and the new one there are a triangle of the child, and the zone lifts to a
region of it. -/
theorem exists_changeCell {z : (liftedRegion τ S hb).fineRegion.Pos × Bool}
    (hne : τ.fineLabel S hb hrim hrv hp hbd hX z ≠
      τ.fineLabel S hb hrim hrv hp hbd hX (τ.fineNext S hb z))
    {u u' : F} (hu : τ.fineLabel S hb hrim hrv hp hbd hX z = .inl u)
    (hu' : τ.fineLabel S hb hrim hrv hp hbd hX (τ.fineNext S hb z) = .inl u') (hD : D.Adj u u')
    (hzv : P.drawing.point ((liftedRegion τ S hb).faceBoundary (τ.fineNext S hb z)) ∈
      c.C.region hp w₀ v) :
    letI := vertexAction c.C hp w₀ st.deck
    letI := lineAction c st.deck
    let R := τ.cutRegion S hb hrim hrv hp hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    let place := P.newPlace hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    let link := P.newLink hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    let lab := τ.rimLabel S hb hrim hrv hp hbd hX
    let q := τ.fineNext S hb z
    let t := τ.fineLabel S hb hrim hrv hp hbd hX z
    let t' := τ.fineLabel S hb hrim hrv hp hbd hX q
    let U := P.chart (P.foot (coarse q)) '' quad (P.rungEnds lab t q 0) (P.rungEnds lab t' q 0)
    ∃ a a' n : R.FaceAt v, R.base a.1 = .inl t ∧ R.base a'.1 = .inl t' ∧
      R.base n.1 = .inr ((liftedRegion τ S hb).faceBoundary q) ∧
      (R.graphAt v).Adj a a' ∧ (R.graphAt v).Adj a' n ∧ (R.graphAt v).Adj n a ∧
      U ⊆ c.C.region hp w₀ v ∧
      {y : c.LiftedPiece hp w₀ v | y.1.1.2 ∈ U} ∈
        regions (fun y : c.LiftedPiece hp w₀ v => y.1.1.1) (R.graphAt v)
          (fun a => {y | y.1.1.2 ∈ st.childPlace place a.1})
          (fun a b => {y | y.1.1.2 ∈ st.childLink link a.1 b.1}) ∧
      IsCellRegion (R.graphAt v)
        (fun a => {y : c.LiftedPiece hp w₀ v | y.1.1.2 ∈ st.childPlace place a.1})
        (fun a b => {y | y.1.1.2 ∈ st.childLink link a.1 b.1}) {a, a', n}
        {y | y.1.1.2 ∈ U} := by
  let := vertexAction c.C hp w₀ st.deck
  let := lineAction c st.deck
  intro R place link lab q t t' U
  set C := P.foot (coarse q)
  have h₁ : τ.rimTouch S hb hrim hrv hp hbd hX t q :=
    (τ.rimTouch_fineLabel S hb hrim hrv hp hbd hX z).2
  have h₂ : τ.rimTouch S hb hrim hrv hp hbd hX t' q :=
    (τ.rimTouch_fineLabel S hb hrim hrv hp hbd hX q).1
  have hlo := P.changeZone hrim hrv hbd hX hne
  obtain ⟨hfr, hL, hpt, -, -⟩ := P.changeZone_spec hrim hrv hbd hX hne
  obtain ⟨hUp, ⟨z₀, hz₀⟩, -, hK, hS, hUb, hUo⟩ :=
    P.zone_spec hrim hrv hbd (C := C) (a := P.rungEnds lab t q 0) (d := P.rungEnds lab t' q 0)
      ⟨hlo.le, le_rfl⟩ (add_lt_add_of_lt_of_le hlo le_rfl)
  obtain ⟨w, w', hw, hw', -, hlow, hhigh, -, hbot⟩ := P.change_bottom hrim hrv hbd hX hne
  obtain rfl : w = u := Sum.inl_injective (hw.symm.trans hu)
  obtain rfl : w' = u' := Sum.inl_injective (hw'.symm.trans hu')
  have hlink₀ : P.bottom C '' Icc (-(P.back C : ℝ)) 1 = st.link w w' :=
    (hbot.resolve_right fun h => h.1 hD).2
  have hreg : closure U ⊆ c.C.region hp w₀ v :=
    c.subset_region_of_surface hp w₀ hUp.closure hS hpt hzv
  have hUv : U ⊆ c.C.region hp w₀ v := subset_closure.trans hreg
  -- the faces
  obtain ⟨n₀, hn₀, hn₀v⟩ :=
    P.exists_faceAt hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal hzv
  let n : R.FaceAt v := ⟨.inr n₀, hn₀v⟩
  have hn : R.base n.1 = .inr ((liftedRegion τ S hb).faceBoundary q) := by
    show Sum.map Sum.inr id n₀.1 = _
    rw [hn₀]
    rfl
  obtain ⟨a, ha, hap⟩ :=
    P.exists_labelFace hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal hzv t h₁
  obtain ⟨a', ha', hap'⟩ :=
    P.exists_labelFace hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal hzv t' h₂
  obtain ⟨k, hk, hk₂⟩ := R.exists_kept_of_base (ha.trans (congrArg Sum.inl hu))
  obtain ⟨k', hk', hk₂'⟩ := R.exists_kept_of_base (ha'.trans (congrArg Sum.inl hu'))
  subst hk₂ hk₂'
  -- they are adjacent
  have adj : ∀ {s s' : R.FaceAt v} {A A'}, R.base s.1 = A → R.base s'.1 = A' →
      R.model.Adj A A' → (R.graphAt v).Adj s s' := fun {s s'} {A A'} hs hs' h =>
    R.childAdj_iff_model.2 ⟨s.2.trans s'.2.symm, by rw [hs, hs']; exact h⟩
  have haa : (R.graphAt v).Adj a a' :=
    adj (ha.trans (congrArg Sum.inl hu)) (ha'.trans (congrArg Sum.inl hu')) hD
  have han : (R.graphAt v).Adj a' n := adj ha' hn h₂
  have hna : (R.graphAt v).Adj n a := adj hn ha h₁
  refine ⟨a, a', n, ha, ha', hn, haa, han, hna, hUv, ?_⟩
  have hr : n.1.isRight := rfl
  have hlink : ∀ {s s' : R.FaceAt v} {A A'}, R.base s.1 = A → R.base s'.1 = A' →
      (s.1.isRight ∨ s'.1.isRight) → st.childLink link s.1 s'.1 = P.linkAt lab A A' :=
    fun {s s'} {A A'} hs hs' hr => by
      rw [P.childLink_newLink hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
        s.1 s'.1 hr, hs, hs']
  have l₁ : st.childLink link a.1 n.1 = P.rung lab t q :=
    (hlink ha hn (.inr hr)).trans (P.linkAt_rim lab t q)
  have l₁' : st.childLink link n.1 a.1 = P.rung lab t q :=
    (hlink hn ha (.inl hr)).trans ((P.linkAt_comm _ _ _).trans (P.linkAt_rim lab t q))
  have l₂ : st.childLink link a'.1 n.1 = P.rung lab t' q :=
    (hlink ha' hn (.inr hr)).trans (P.linkAt_rim lab t' q)
  have l₂' : st.childLink link n.1 a'.1 = P.rung lab t' q :=
    (hlink hn ha' (.inl hr)).trans ((P.linkAt_comm _ _ _).trans (P.linkAt_rim lab t' q))
  have l₃ : st.childLink link a.1 a'.1 = P.bottom C '' Icc (-(P.back C : ℝ)) 1 := by
    rw [hk, hk', hlink₀]
    rfl
  have l₃' : st.childLink link a'.1 a.1 = P.bottom C '' Icc (-(P.back C : ℝ)) 1 := by
    rw [hk, hk', hlink₀, st.link_comm]
    rfl
  let Pl : R.FaceAt v → Set W := fun s => st.childPlace place s.1
  let Lk : R.FaceAt v → R.FaceAt v → Set W := fun s s' => st.childLink link s.1 s'.1
  have hsub : closure U \ U ⊆ web (R.graphAt v) Pl Lk {a, a', n} := fun x hx => by
    rcases hfr hx with (h | h) | h <;> refine .inr ?_
    · exact mem_iUnion₂.2 ⟨a, by simp, mem_iUnion₂.2 ⟨n, by simp, mem_iUnion.2 ⟨hna.symm,
        l₁.symm.subset h⟩⟩⟩
    · exact mem_iUnion₂.2 ⟨a', by simp, mem_iUnion₂.2 ⟨n, by simp, mem_iUnion.2 ⟨han,
        l₂.symm.subset h⟩⟩⟩
    · exact mem_iUnion₂.2 ⟨a, by simp, mem_iUnion₂.2 ⟨a', by simp, mem_iUnion.2 ⟨haa,
        l₃.symm.subset h⟩⟩⟩
  refine ⟨?_, c.child_isCellRegion_over_surface hp w₀ hX hUv (P := Pl) (L := Lk) hK hsub ?_ ?_⟩
  · -- it is a component
    set e := c.splitting.regionHomeomorph hp w₀ c.isManifold
      (IsSplitting.exists_nhds_loops_null hX) v
    set y₀ := e.symm ⟨z₀, hUv hz₀⟩
    have hy₀ : y₀.1.1.2 ∈ U := by
      rw [show y₀.1.1.2 = z₀ from congrArg Subtype.val (e.apply_symm_apply ⟨z₀, hUv hz₀⟩)]
      exact hz₀
    set Wb := web (R.graphAt v)
      (fun a => {y : c.LiftedPiece hp w₀ v | y.1.1.2 ∈ st.childPlace place a.1})
      (fun a b => {y : c.LiftedPiece hp w₀ v | y.1.1.2 ∈ st.childLink link a.1 b.1}) univ
    have hUw : ∀ y : c.LiftedPiece hp w₀ v, y.1.1.2 ∈ U → y ∉ Wb := fun y hy hw => by
      obtain ⟨hshrink, -, hoff⟩ := P.zone_notMem hrim hrv hbd hX
        (fun t₁ x₁ i h₁' hi => P.changeZone_side hrim hrv hbd hX h₁' hi) hy
      rcases (P.mem_web_child_iff hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
        y (hS (subset_closure hy)) (hUb _ hy)).1 hw with ⟨r, hr⟩ | ⟨r, r', hadj, hr⟩ | ⟨t₁, x₁, h, hr⟩
      · exact hshrink (hr ▸ P.cell_subset_shrink (.inr (Finset.card_singleton r))
          (P.point_mem_cell r (Finset.mem_singleton_self r)))
      · exact hoff (.inr r) (.inr r') (SimpleGraph.deleteEdges_le _ hadj)
          (mem_iUnion.2 ⟨SimpleGraph.deleteEdges_le _ hadj, hr⟩)
      · exact hoff (.inl t₁) (.inr _) h ((P.linkAt_rim lab t₁ x₁).symm ▸ hr)
    have hfront : ∀ y : c.LiftedPiece hp w₀ v, y.1.1.2 ∈ closure U → y.1.1.2 ∉ U → y ∈ Wb :=
      fun y h h' => by
        rcases hsub ⟨h, h'⟩ with hw | hw
        · obtain ⟨s, -, hs⟩ := mem_iUnion₂.1 hw
          exact .inl (mem_iUnion₂.2 ⟨s, mem_univ _, hs⟩)
        · simp only [mem_iUnion] at hw
          obtain ⟨s, -, s', -, hadj, hs⟩ := hw
          exact .inr (mem_iUnion₂.2 ⟨s, mem_univ _,
            mem_iUnion₂.2 ⟨s', mem_univ _, mem_iUnion.2 ⟨hadj, hs⟩⟩⟩)
    refine ⟨y₀, ⟨?_, hUw y₀ hy₀⟩, c.child_component_over_surface hp w₀ hX hUv hUp hUb
      (subset_closure.trans hS) hUo hUw hfront hy₀⟩
    rw [c.preimage_boundary hp w₀]
    exact .inr (hS (subset_closure hy₀))
  · -- it reaches the three places
    have hlo1 : -(P.back C : ℝ) ≤ 1 := by linarith [Nat.cast_nonneg (α := ℝ) (P.back C)]
    rintro s (rfl | rfl | rfl)
    · exact ⟨_, hL (.inr (mem_image_of_mem _ ⟨le_rfl, hlo1⟩)),
        hap.symm.subset ((congrArg (c.labelPlace st) hu).symm.subset hlow)⟩
    · exact ⟨_, hL (.inr (mem_image_of_mem _ ⟨hlo1, le_rfl⟩)),
        hap'.symm.subset ((congrArg (c.labelPlace st) hu').symm.subset hhigh)⟩
    · refine ⟨_, hpt, ?_⟩
      show _ ∈ st.childPlace place (Sum.inr n₀)
      rw [P.childPlace_newPlace, show R.base (Sum.inr n₀) = _ from hn]
      exact rfl
  · -- it runs along the three links
    rintro s (rfl | rfl | rfl) s' (rfl | rfl | rfl) h
    exacts [absurd rfl h.ne, l₃.subset.trans fun _ hz => hL (.inr hz),
      l₁.subset.trans fun _ hz => hL (.inl (.inl hz)),
      l₃'.subset.trans fun _ hz => hL (.inr hz), absurd rfl h.ne,
      l₂.subset.trans fun _ hz => hL (.inl (.inr hz)),
      l₁'.subset.trans fun _ hz => hL (.inl (.inl hz)),
      l₂'.subset.trans fun _ hz => hL (.inl (.inr hz)), absurd rfl h.ne]

end Cut.Triangulation.Pushed

end Manifold3.Pattern

end
