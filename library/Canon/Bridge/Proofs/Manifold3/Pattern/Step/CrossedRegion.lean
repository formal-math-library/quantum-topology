/-
Crossed cusps in the cut region of a stage.
-/
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.CrossedCount
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.Placing
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.RimCircles
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.TouchedCusps
import Canon.Lemmas.Manifold3.Pattern.CutRegionKept

/-!
# Crossed cusps in the cut region

Two sides of one cusp component at a vertex follow each other once on each lifted surface that
they cross there, so the new faces at both are as many as these surfaces, and with their common
neighbours there they have two common neighbours in the child.  These are not adjacent.  Hence two
faces of a cusp of the parent at one vertex are kept by one element or have two common neighbours
that are not adjacent.

## Main results

* `Manifold3.Pattern.LiftedRim.encard_changes`: one change of label on each crossed surface.
* `Manifold3.Pattern.Cut.Triangulation.encard_common_crossed`: two common neighbours.
* `Manifold3.Pattern.Cut.Triangulation.crossed`: what `CutRegion.IsCellular.crossed` asks.
* `Manifold3.Pattern.Cut.Triangulation.crossed_pair`: the condition on crossed pairs.

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Topology TopManifold FinePattern
open AbstractSimplicialComplex (closedFace)
open scoped Pointwise

namespace Manifold3.Pattern

namespace LiftedRim

variable {X X' W : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace W]
  {m : Marking X} {m' : Marking X'} {p : W → X} {G F : Type} [Group G] [MulAction G F]
  {D : SimpleGraph F} {c : Cut m m'} {st : Stage m p G D} {Pos : Type} (Q : LiftedRim c st Pos)
  (hp : Canon.IsUniversalCover p) [T2Space X] (hX : IsTopologicalManifold 3 X)
  (hb : IsClosed (boundary 3 X)) [LocallyPathConnectedSpace W] (w₀ : W)
  (hsingle : ∀ y z : Pos, y ∈ Function.periodicPts Q.next →
    Q.piece hp w₀ y = Q.piece hp w₀ z → Q.next.SameCycle y z)

include hp hX hb hsingle in
/-- **Two sides of one cusp component follow each other once on each surface that they cross.** -/
theorem encard_changes {u v : F} (hne : u ≠ v) {w : W}
    (hsub : st.place u ∪ st.place v ⊆ p ⁻¹' m.sides ∩ connectedComponentIn (p ⁻¹' m.cusp) w)
    (hboth : ∀ d : Canon.Piece (p w₀) c.C.surface, (st.place u ∩ hp.pieceSet w₀ d).Nonempty →
      (st.place v ∩ hp.pieceSet w₀ d).Nonempty)
    (x : Canon.Piece (p w₀) c.C.surfaceᶜ) :
    {y | ((Q.label hp hX hb y = .inl u ∧ Q.label hp hX hb (Q.next y) = .inl v) ∨
        (Q.label hp hX hb y = .inl v ∧ Q.label hp hX hb (Q.next y) = .inl u)) ∧
      (c.C.minus (Q.piece hp w₀ y) = x ∨ c.C.plus (Q.piece hp w₀ y) = x)}.encard =
    {d : Canon.Piece (p w₀) c.C.surface | (c.C.minus d = x ∨ c.C.plus d = x) ∧
        (st.place u ∩ hp.pieceSet w₀ d).Nonempty}.encard := by
  have hroot : ∀ {y}, Q.label hp hX hb y = .inl u →
      (st.place u ∩ hp.pieceSet w₀ (Q.piece hp w₀ y)).Nonempty := fun {y} hy =>
    ⟨_, (Q.label_eq_inl_iff hp hX hb).1 hy,
      Q.piece_root hp hX hb w₀ y ▸ Q.pt_mem_pieceSet hp w₀ _⟩
  refine (fun h : BijOn (Q.piece hp w₀) _ _ => (h.injOn.encard_image ▸ congrArg encard h.image_eq))
    ⟨?_, ?_, ?_⟩
  · rintro y ⟨⟨hy, -⟩ | ⟨-, hy⟩, hx⟩
    · exact ⟨hx, hroot hy⟩
    · exact ⟨hx, Q.piece_next hp w₀ y ▸ hroot hy⟩
  · rintro y ⟨hy, -⟩ z ⟨hz, -⟩ h
    exact Q.eq_of_change hp hX hb w₀ hsingle hne hy hz h
  · rintro d ⟨hd, hud⟩
    obtain ⟨y, rfl, hy⟩ :=
      Q.exists_label_next_of_cusp hp hX hb w₀ hne hsub hud (hboth d hud)
    exact ⟨y, ⟨hy, hd⟩, rfl⟩

end LiftedRim

namespace Cut.Triangulation

attribute [local instance] Region.decEq Region.decEqColour Region.finite

variable {X X' W : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace W]
  {m : Marking X} {m' : Marking X'} {p : W → X} {G F : Type} [Group G] [DecidableEq G]
  [MulAction G F] {D : SimpleGraph F} {c : Cut m m'} {st : Stage m p G D}
  (τ : c.Triangulation st.placeMarks) (S : LiftedSurface c.C st.deck τ.K τ.e) {Pos : Type}
  [Fintype Pos] {b : Pos → τ.Vertex} {next : Equiv.Perm Pos}
  (hb : IsBoundary (smallFaces τ.K) b next)
  (hrim : {x : τ.K.stdRealization | ∃ y, (x : τ.Vertex → ℝ) ∈ closedFace {b y, b (next y)}} =
    complexPart τ.R)
  (hrv : ∀ a, τ.K.vertex a ∈ complexPart τ.R → ∃ y, b y = a)
  (hp : Canon.IsUniversalCover p) (hbd : IsClosed (boundary 3 X)) [T2Space X] [T2Space W]
  [LocallyPathConnectedSpace W] [LocallyCompactSpace W] [CompactSpace X] [ConnectedSpace X]
  (w₀ : W) (hX : IsTopologicalManifold 3 X)
  (positive : (liftedRegion τ S hb).Vert → (liftedRegion τ S hb).Vert →
    (liftedRegion τ S hb).Vert → Prop)
  (hpos : FinePattern.IsOrientation (liftedRegion τ S hb).faces positive)
  (hpos_act : ∀ g {u v w}, positive u v w → positive ((liftedRegion τ S hb).act g u)
    ((liftedRegion τ S hb).act g v) ((liftedRegion τ S hb).act g w))
  (ideal : Set (Sym2 (liftedRegion τ S hb).Face)) (hsparse : IsSparse ideal)
  (hideal : ∀ g : G, ∀ e ∈ ideal, e.map ((liftedRegion τ S hb).faceHom g) ∈ ideal)

omit [DecidableEq G] [T2Space W] in
/-- A face at two vertices crosses a surface at each of them. -/
theorem exists_crossed_of_ne {u : F} {x y : Canon.Piece (p w₀) c.C.surfaceᶜ} (hne : y ≠ x) :
    letI := vertexAction c.C hp w₀ st.deck
    u ∈ (st.skeleton c hp w₀ hX).S x → u ∈ (st.skeleton c hp w₀ hX).S y →
      ∃ d : Canon.Piece (p w₀) c.C.surface, (c.C.minus d = x ∨ c.C.plus d = x) ∧
        (st.place u ∩ hp.pieceSet w₀ d).Nonempty := by
  let := vertexAction c.C hp w₀ st.deck
  intro hx hy
  have := hX.pathConnectedSpace
  have := hX.locallyPathConnectedSpace
  obtain ⟨q⟩ := (st.skeleton c hp w₀ hX).preconnected u ⟨x, hx⟩ ⟨y, hy⟩
  cases q with
  | nil => exact absurd rfl hne
  | @cons _ a _ hadj _ =>
    rcases (c.C.graph_adj_iff (IsSplitting.exists_nhds_loops_null hX)).1 hadj with
      ⟨d, h₁, h₂⟩ | ⟨d, h₁, h₂⟩
    · exact ⟨d, .inl h₁, (st.mem_skeleton_ends_iff c hp w₀ hX u d).1 ⟨h₁ ▸ hx, h₂ ▸ a.2⟩⟩
    · exact ⟨d, .inr h₂, (st.mem_skeleton_ends_iff c hp w₀ hX u d).1 ⟨h₁ ▸ a.2, h₂ ▸ hx⟩⟩

/-- **New faces at two sides of one cusp component** at a vertex are as many as the surfaces that
they cross there. -/
theorem encard_new_crossed {u v : F} (hne : u ≠ v) {w : W}
    (hsub : st.place u ∪ st.place v ⊆ p ⁻¹' m.sides ∩ connectedComponentIn (p ⁻¹' m.cusp) w)
    {e : Canon.Piece (p w₀) c.C.surface} (hue : (st.place u ∩ hp.pieceSet w₀ e).Nonempty) :
    letI := vertexAction c.C hp w₀ st.deck
    letI := lineAction c st.deck
    let R := τ.cutRegion S hb hrim hrv hp hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    ∀ k k' : (st.skeleton c hp w₀ hX).Kept, k.1.1 = k'.1.1 → k.1.2 = u → k'.1.2 = v →
      {n : R.New | R.newFaces.childAdj.Adj (.inl k) (.inr n) ∧
          R.newFaces.childAdj.Adj (.inl k') (.inr n)}.encard =
        {d : Canon.Piece (p w₀) c.C.surface | (c.C.minus d = k.1.1 ∨ c.C.plus d = k.1.1) ∧
          (st.place u ∩ hp.pieceSet w₀ d).Nonempty}.encard := by
  let := vertexAction c.C hp w₀ st.deck
  let := lineAction c st.deck
  intro R k k' hkk hk hk'
  subst hk hk'
  rw [R.encard_new_common hkk fun h => hne (by rw [h])]
  obtain ⟨hsu, hsv⟩ := union_subset_iff.1 hsub
  exact (τ.liftedRim S hb hrim hrv hp hbd).encard_changes hp hX hbd w₀
    (τ.sameCycle_of_piece_eq S hb hrim hrv hp hbd w₀ hX) hne hsub
    (fun d hd => (st.crossed_cusp c hp hX w₀ hne hsu hsv hd).2.1) k.1.1

/-- **Two sides of one cusp component at a vertex have two common neighbours in the child**, when
they cross some lifted surface. -/
theorem encard_common_crossed {u v : F} (hne : u ≠ v) {w : W}
    (hsub : st.place u ∪ st.place v ⊆ p ⁻¹' m.sides ∩ connectedComponentIn (p ⁻¹' m.cusp) w)
    {e : Canon.Piece (p w₀) c.C.surface} (hue : (st.place u ∩ hp.pieceSet w₀ e).Nonempty) :
    letI := vertexAction c.C hp w₀ st.deck
    letI := lineAction c st.deck
    let R := τ.cutRegion S hb hrim hrv hp hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    ∀ k k' : (st.skeleton c hp w₀ hX).Kept, k.1.1 = k'.1.1 → k.1.2 = u → k'.1.2 = v →
      {d | R.newFaces.childAdj.Adj (.inl k) d ∧ R.newFaces.childAdj.Adj (.inl k') d}.encard = 2 := by
  let := vertexAction c.C hp w₀ st.deck
  let := lineAction c st.deck
  intro R k k' hkk hk hk'
  rw [R.encard_common_kept, τ.encard_new_crossed S hb hrim hrv hp hbd w₀ hX positive hpos hpos_act
    ideal hsparse hideal hne hsub hue k k' hkk hk hk', add_comm]
  subst hk hk'
  obtain ⟨hsu, hsv⟩ := union_subset_iff.1 hsub
  rw [← st.encard_crossed_add_common c hp hX w₀ hsu hne hsv hue (x := k.1.1) k.2]
  congr 1
  refine (fun h : BijOn (fun j : (st.skeleton c hp w₀ hX).Kept => j.1.2) _ _ =>
    (h.injOn.encard_image ▸ congrArg encard h.image_eq)) ⟨?_, ?_, ?_⟩
  · rintro j ⟨⟨hj, h₁⟩, -, h₂⟩
    exact ⟨⟨h₁, h₂⟩, hj ▸ j.2⟩
  · rintro i ⟨⟨hi, -⟩, -⟩ j ⟨⟨hj, -⟩, -⟩ h
    exact Subtype.ext (Prod.ext (hi.trans hj.symm) h)
  · rintro q ⟨⟨h₁, h₂⟩, hq⟩
    exact ⟨⟨(k.1.1, q), hq⟩, ⟨⟨rfl, h₁⟩, hkk, h₂⟩, rfl⟩

/-- **Where the rim crosses a cusp the two kept faces have two common neighbours.** -/
theorem crossed :
    letI := vertexAction c.C hp w₀ st.deck
    letI := lineAction c st.deck
    let R := τ.cutRegion S hb hrim hrv hp hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    ∀ (n : R.New) (k k' : (st.skeleton c hp w₀ hX).Kept), k ≠ k' →
      R.newFaces.childAdj.Adj (.inl k) (.inr n) → R.newFaces.childAdj.Adj (.inl k') (.inr n) →
      ¬ D.Adj k.1.2 k'.1.2 →
      {d | R.newFaces.childAdj.Adj (.inl k) d ∧
        R.newFaces.childAdj.Adj (.inl k') d}.encard = 2 := by
  let := vertexAction c.C hp w₀ st.deck
  let := lineAction c st.deck
  intro R n k k' hne hk hk' hnadj
  obtain ⟨hv, ht⟩ := R.newFaces.childAdj_inl_inr.1 hk
  have hkk : k.1.1 = k'.1.1 := hv.trans (R.newFaces.childAdj_inl_inr.1 hk').1.symm
  have hne' : k.1.2 ≠ k'.1.2 := fun h => hne (Subtype.ext (Prod.ext hkk h))
  obtain ⟨w, hw⟩ := τ.exists_cusp_of_childAdj S hb hrim hrv hp hbd w₀ hX positive hpos hpos_act
    ideal hsparse hideal n k k' hk hk' hne' hnadj
  obtain ⟨d, -, hd⟩ := exists_crossed_of_ne hp w₀ hX (R.adj_newEdge n).ne'
    (R.mem_of_touch ht).1 (R.mem_of_touch ht).2
  exact τ.encard_common_crossed S hb hrim hrv hp hbd w₀ hX positive hpos hpos_act ideal hsparse
    hideal hne' hw hd k k' hkk rfl rfl

/-- **Two sides of a cusp of the parent at one vertex** are kept there by one element or have two
common neighbours that are not adjacent. -/
theorem crossed_pair :
    letI := vertexAction c.C hp w₀ st.deck
    letI := lineAction c st.deck
    let R := τ.cutRegion S hb hrim hrv hp hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    ∀ k k' : (st.skeleton c hp w₀ hX).Kept, k.1.1 = k'.1.1 →
      TreeOfPieces.HasCuspPair G D k.1.2 k'.1.2 →
      (∃ g : G, g ≠ 1 ∧ g • k.1.1 = k.1.1 ∧ g • k.1.2 = k.1.2 ∧ g • k'.1.2 = k'.1.2) ∨
        ∃ a a' : R.FaceAt k.1.1, a ≠ a' ∧ ¬ R.newFaces.childAdj.Adj a.1 a'.1 ∧
          R.newFaces.childAdj.Adj (.inl k) a.1 ∧ R.newFaces.childAdj.Adj (.inl k) a'.1 ∧
          R.newFaces.childAdj.Adj (.inl k') a.1 ∧ R.newFaces.childAdj.Adj (.inl k') a'.1 := by
  let := vertexAction c.C hp w₀ st.deck
  let := lineAction c st.deck
  intro R k k' hkk ⟨hne, hnadj, hcase⟩
  have := hX.pathConnectedSpace
  have := hX.locallyPathConnectedSpace
  have hloc := IsSplitting.exists_nhds_loops_null hX
  obtain ⟨⟨x, u⟩, hku⟩ := k
  obtain ⟨⟨x', v⟩, hkv⟩ := k'
  dsimp only at hkk hne hnadj hcase ⊢
  subst hkk
  set k : (st.skeleton c hp w₀ hX).Kept := ⟨(x, u), hku⟩
  set k' : (st.skeleton c hp w₀ hX).Kept := ⟨(x, v), hkv⟩
  have hkne : k ≠ k' := fun h => hne (congrArg (fun k => k.1.2) h)
  -- two sides crossing a surface have two common neighbours that are not adjacent
  have hpair : ∀ {w : W},
      st.place u ∪ st.place v ⊆ p ⁻¹' m.sides ∩ connectedComponentIn (p ⁻¹' m.cusp) w →
      ∀ {d : Canon.Piece (p w₀) c.C.surface}, (c.C.minus d = x ∨ c.C.plus d = x) →
      (st.place u ∩ hp.pieceSet w₀ d).Nonempty →
      ∃ a a' : R.FaceAt x, a ≠ a' ∧ ¬ R.newFaces.childAdj.Adj a.1 a'.1 ∧
        R.newFaces.childAdj.Adj (.inl k) a.1 ∧ R.newFaces.childAdj.Adj (.inl k) a'.1 ∧
        R.newFaces.childAdj.Adj (.inl k') a.1 ∧ R.newFaces.childAdj.Adj (.inl k') a'.1 := by
    intro w hw d hd hud
    have hcard := τ.encard_common_crossed S hb hrim hrv hp hbd w₀ hX positive hpos hpos_act ideal
      hsparse hideal hne hw hud k k' rfl rfl rfl
    obtain ⟨n, hn, hn'⟩ : {n : R.New | R.newFaces.childAdj.Adj (.inl k) (.inr n) ∧
        R.newFaces.childAdj.Adj (.inl k') (.inr n)}.Nonempty := by
      rw [← encard_ne_zero, τ.encard_new_crossed S hb hrim hrv hp hbd w₀ hX positive hpos hpos_act
        ideal hsparse hideal hne hw hud k k' rfl rfl rfl, encard_ne_zero]
      exact ⟨d, hd, hud⟩
    obtain ⟨a, ⟨ha, ha'⟩, hane⟩ := Set.exists_ne_of_one_lt_encard
      (show 1 < {d | R.newFaces.childAdj.Adj (.inl k) d ∧
        R.newFaces.childAdj.Adj (.inl k') d}.encard by rw [hcard]; norm_num) (Sum.inr n)
    obtain ⟨hxn, htn⟩ := R.newFaces.childAdj_inl_inr.1 hn
    obtain ⟨-, htn'⟩ := R.newFaces.childAdj_inl_inr.1 hn'
    have hat : R.vertexAt a = x := by
      rcases a with j | n'
      · exact (R.newFaces.childAdj_inl_inl.1 ha).1.symm
      · exact (R.newFaces.childAdj_inl_inr.1 ha).1.symm
    refine ⟨⟨.inr n, hxn.symm⟩, ⟨a, hat⟩, fun h => hane (congrArg Subtype.val h).symm, ?_, hn, ha,
      hn', ha'⟩
    intro hadj
    rcases a with j | n'
    · obtain ⟨p₀, hp₀, tu⟩ := htn
      obtain ⟨p₁, hp₁, tv⟩ := htn'
      obtain ⟨p₂, hp₂, tj⟩ := (R.newFaces.childAdj_inl_inr.1 hadj.symm).2
      obtain rfl : p₀ = p₁ := Sum.inr_injective (hp₀.symm.trans hp₁)
      obtain rfl : p₀ = p₂ := Sum.inr_injective (hp₀.symm.trans hp₂)
      rcases tu.eq_of_three R.isConvexBoundary_faceGraph.injective tv tj with e | e | e
      · exact hne (Sum.inl_injective e)
      · exact (R.newFaces.childAdj_inl_inl.1 ha).2.ne (Sum.inl_injective e)
      · exact (R.newFaces.childAdj_inl_inl.1 ha').2.ne (Sum.inl_injective e)
    · -- two new faces on one surface between the two sides are one
      have hedge : R.newEdge n = R.newEdge n' :=
        R.newEdge_eq_of_adj (R.newFaces.childAdj_inr_inr.1 hadj)
      obtain ⟨y, hy, hly⟩ := R.exists_changeFace_of_touch hne htn htn'
      obtain ⟨y', hy', hly'⟩ := R.exists_changeFace_of_touch hne
        (R.newFaces.childAdj_inl_inr.1 ha).2 (R.newFaces.childAdj_inl_inr.1 ha').2
      obtain ⟨n₁, s⟩ := n
      obtain ⟨n₁', s'⟩ := n'
      obtain rfl : n₁ = .inr (R.changeFace y) := hy
      obtain rfl : n₁' = .inr (R.changeFace y') := hy'
      change sideEdge (R.region.faceLevel R.plane (R.changeFace y)) s =
        sideEdge (R.region.faceLevel R.plane (R.changeFace y')) s' at hedge
      rw [R.faceLevel_changeFace, R.faceLevel_changeFace] at hedge
      obtain ⟨hs, hplane⟩ : s = s' ∧
          R.plane (R.region.bd y) = R.plane (R.region.bd y') := by
        cases s <;> cases s'
        · exact ⟨rfl, hedge⟩
        · exact absurd hedge (R.plane_ne_swap _ _)
        · exact absurd hedge.symm (R.plane_ne_swap _ _)
        · exact ⟨rfl, Prod.swap_injective hedge⟩
      subst hs
      let Q := τ.liftedRim S hb hrim hrv hp hbd
      have hends : (c.C.minus (Q.piece hp w₀ y), c.C.plus (Q.piece hp w₀ y)) =
          (c.C.minus (Q.piece hp w₀ y'), c.C.plus (Q.piece hp w₀ y')) := hplane
      have hpiece : Q.piece hp w₀ y = Q.piece hp w₀ y' :=
        c.C.ends_injective hloc (congrArg Prod.fst hends) (congrArg Prod.snd hends)
      obtain rfl := Q.eq_of_change hp hX hbd w₀
        (τ.sameCycle_of_piece_eq S hb hrim hrv hp hbd w₀ hX) hne hly hly' hpiece
      exact hane rfl
  by_cases hthere : ∀ y, u ∈ (st.skeleton c hp w₀ hX).S y → y = x
  · rcases hcase with ⟨g, hg, hgu, hgv⟩ | ⟨b₁, d₁, hbd₁, hnbd, hub, hud, hvb, hvd⟩
    · refine .inl ⟨g, hg, hthere _ ?_, hgu, hgv⟩
      have := (st.skeleton c hp w₀ hX).smul_mem g hku
      rwa [hgu] at this
    · -- the other two faces of the square are at the vertex
      have hat : ∀ {q}, D.Adj u q → q ∈ (st.skeleton c hp w₀ hX).S x := fun hq => by
        obtain ⟨y, hy, hy'⟩ := (st.skeleton c hp w₀ hX).exists_mem_of_adj hq
        exact hthere y hy ▸ hy'
      exact .inr ⟨⟨.inl ⟨(x, b₁), hat hub⟩, rfl⟩, ⟨.inl ⟨(x, d₁), hat hud⟩, rfl⟩,
        fun h => hbd₁ (congrArg (fun k => k.1.2) (Sum.inl_injective (congrArg Subtype.val h))),
        fun h => hnbd (R.newFaces.childAdj_inl_inl.1 h).2,
        R.newFaces.childAdj_inl_inl.2 ⟨rfl, hub⟩, R.newFaces.childAdj_inl_inl.2 ⟨rfl, hud⟩,
        R.newFaces.childAdj_inl_inl.2 ⟨rfl, hvb⟩, R.newFaces.childAdj_inl_inl.2 ⟨rfl, hvd⟩⟩
  push Not at hthere
  obtain ⟨y, hy, hyx⟩ := hthere
  obtain ⟨d, hd, hud⟩ := exists_crossed_of_ne hp w₀ hX hyx hku hy
  obtain ⟨w, hw⟩ : ∃ w,
      st.place u ∪ st.place v ⊆ p ⁻¹' m.sides ∩ connectedComponentIn (p ⁻¹' m.cusp) w := by
    rcases hcase with ⟨g, hg, hgu, hgv⟩ | ⟨b₁, d₁, hbd₁, hnbd, hub, hud₁, hvb, hvd⟩
    · obtain ⟨w, hw, hwu, hgw⟩ := st.exists_side_of_smul_face hp c.sides_subset hg hgu
      obtain ⟨w', hw', hwv, hgw'⟩ := st.exists_side_of_smul_face hp c.sides_subset hg hgv
      have heq := st.malnormal g hg w (c.sides_subset hw) w' (c.sides_subset hw') hgw hgw'
      refine ⟨w, union_subset ?_ ?_⟩
      · rw [hwu]
        exact subset_inter (connectedComponentIn_subset _ _)
          (connectedComponentIn_mono _ (preimage_mono c.sides_subset))
      · rw [hwv, heq]
        exact subset_inter (connectedComponentIn_subset _ _)
          (connectedComponentIn_mono _ (preimage_mono c.sides_subset))
    · obtain ⟨z, hz, hze⟩ := hud
      have hzt : p z ∈ m.traces :=
        c.rim_subset ⟨hze.1, closure_minimal sdiff_subset hbd (st.place_subset u hz)⟩
      rcases st.square_cases u b₁ v d₁
          ⟨hub, hvb.symm, hvd, hud₁.symm, hne, hbd₁, hnadj, hnbd⟩ with
        ⟨w, hw⟩ | ⟨w, ⟨hw, -⟩ | ⟨-, hoff⟩⟩
      · exact absurd hzt (connectedComponentIn_subset (p ⁻¹' (m.patterned \ m.traces)) w
          (hw u (.inl rfl) hz)).2
      · exact ⟨w, hw⟩
      · exact absurd hzt (disjoint_left.1 hoff (Or.inl hz))
  exact .inr (hpair hw hd hud)

end Cut.Triangulation

end Manifold3.Pattern

end
