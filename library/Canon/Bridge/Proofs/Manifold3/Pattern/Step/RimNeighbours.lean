/-
The cells about a kept face of a stage.
-/
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.RimCells
import Canon.Lemmas.Manifold3.Pattern.KeptLink

/-!
# The cells about a kept face of a stage

The positions of one face on one lifted surface form a run, which ends at another mark in both
directions.  The two faces there are different, and not both across a crossed cusp component, as
that has only two sides.  So a face that crosses a surface has a neighbour crossing it, and the
cells about a kept face of the cut region are connected as those about its parent are.

## Main results

* `Manifold3.Pattern.LiftedRim.exists_adj_change`: an adjacent face follows.
* `Manifold3.Pattern.Cut.Triangulation.kept_link`: the cells about a kept face are connected.

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Topology TopManifold FinePattern
open AbstractSimplicialComplex (closedFace)
open scoped Pointwise

namespace Manifold3.Pattern

variable {X X' W : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace W]
  {m : Marking X} {m' : Marking X'} {p : W → X} {G F : Type} [Group G] [MulAction G F]
  {D : SimpleGraph F} {c : Cut m m'} {st : Stage m p G D}

namespace LiftedRim

variable {Pos : Type} (Q : LiftedRim c st Pos) (hp : Canon.IsUniversalCover p) [T2Space X]
  (hX : IsTopologicalManifold 3 X) (hb : IsClosed (boundary 3 X))

/-- A run ends at a mark. -/
theorem exists_last_of_run (x : Pos) :
    ∃ a, Q.root hp hX hb a = Q.root hp hX hb x ∧ Q.Marked (Q.next a) := by
  obtain ⟨z, hxz, hz⟩ := Q.exists_marked hp hX hb (Q.next x)
  have hcomm : ∀ g y, Q.act g (Q.next.symm y) = Q.next.symm (Q.act g y) := fun g y => by
    rw [Equiv.eq_symm_apply, ← Q.act_next, Equiv.apply_symm_apply]
  obtain ⟨k, hk⟩ := exists_iterate_symm_marked Q.next.symm Q.Marked Q.act hcomm Q.marked_act
    Q.finite_pos (Equiv.Perm.sameCycle_inv.2 hxz) hz
  rw [Equiv.symm_symm] at hk
  clear hxz hz
  induction k generalizing x with
  | zero => exact ⟨x, rfl, hk⟩
  | succ k ih =>
    by_cases hm : Q.Marked (Q.next x)
    · exact ⟨x, rfl, hm⟩
    obtain ⟨a, ha, hma⟩ := ih (Q.next x) (by rwa [Function.iterate_succ_apply] at hk)
    exact ⟨a, ha.trans (lastMarked_apply Q.next Q.Marked _ hm), hma⟩

variable [CompactSpace X] [ConnectedSpace X] [LocallyPathConnectedSpace W]
  [LocallyCompactSpace W] (w₀ : W)
  (hsingle : ∀ y z : Pos, y ∈ Function.periodicPts Q.next →
    Q.piece hp w₀ y = Q.piece hp w₀ z → Q.next.SameCycle y z)

include hp hX hb hsingle in
/-- **A face along a lifted surface is followed by a neighbour somewhere on it.** -/
theorem exists_adj_change {y : Pos} {u : F} (hy : Q.label hp hX hb y = .inl u) :
    ∃ a v, Q.piece hp w₀ a = Q.piece hp w₀ y ∧ D.Adj u v ∧
      ((Q.label hp hX hb a = .inl u ∧ Q.label hp hX hb (Q.next a) = .inl v) ∨
        (Q.label hp hX hb a = .inl v ∧ Q.label hp hX hb (Q.next a) = .inl u)) := by
  set hk := Q.exists_back_marked hp hX hb
  have := hX.pathConnectedSpace
  have := hX.locallyPathConnectedSpace
  set r := Q.root hp hX hb y
  have hrm : Q.Marked r := marked_lastMarked Q.next Q.Marked hk y
  have hru : Q.label hp hX hb r = .inl u := by
    rw [label_eq_inl_iff] at hy ⊢
    rwa [show Q.root hp hX hb r = r from lastMarked_of_marked Q.next Q.Marked hk hrm]
  have hline := (Q.label_spec hp hX w₀).2.2.2.2.2.2.2
  -- the run is not all of a circle
  have two : ∀ {a}, Q.root hp hX hb a = r → Q.Marked (Q.next a) → Q.next a ≠ r := by
    intro a ha hm e
    have h3 := Q.three_le_encard_of_runs hp hX hb w₀ hsingle (M := {r}) (Set.finite_singleton r)
      (Set.singleton_nonempty r) fun r' hr' => ⟨a, ha.trans hr'.symm, hm, e⟩
    exact absurd (h3.trans ((Set.encard_le_encard (sep_subset _ _)).trans
      (Set.encard_singleton r).le)) (by norm_num)
  obtain ⟨a, ha, hma⟩ := Q.exists_last_of_run hp hX hb y
  have hau : Q.label hp hX hb a = .inl u := by
    rw [label_eq_inl_iff] at hy ⊢
    rwa [ha]
  have hPa : Q.piece hp w₀ a = Q.piece hp w₀ y := by
    rw [← Q.piece_root hp hX hb w₀ a, ha, Q.piece_root]
  -- after the run
  obtain ⟨v, hav⟩ : ∃ v, Q.label hp hX hb (Q.next a) = .inl v := by
    rcases hl : Q.label hp hX hb (Q.next a) with v | l
    · exact ⟨v, rfl⟩
    · exact absurd (((hline a l).2 hl).symm.trans hau) Sum.inr_ne_inl
  have hvu : u ≠ v := fun e => two ha hma <| by
    have h₁ := Q.root_eq hp hX hb w₀ (e ▸ hav) hy ((Q.piece_next hp w₀ a).trans hPa)
    rwa [show Q.root hp hX hb (Q.next a) = Q.next a from
      lastMarked_of_marked Q.next Q.Marked hk hma] at h₁
  -- before the run
  set b := Q.next.symm r with hbdef
  have hbn : Q.next b = r := Q.next.apply_symm_apply r
  have hPb : Q.piece hp w₀ b = Q.piece hp w₀ y := by
    rw [← Q.piece_next, hbn, Q.piece_root]
  obtain ⟨w, hbw⟩ : ∃ w, Q.label hp hX hb b = .inl w := by
    rcases hl : Q.label hp hX hb b with w | l
    · exact ⟨w, rfl⟩
    · have h := (hline b l).1 hl
      rw [hbn] at h
      exact absurd (h.symm.trans hru) Sum.inr_ne_inl
  have hwu : u ≠ w := fun e => two
    (show Q.root hp hX hb b = r from Q.root_eq hp hX hb w₀ (e ▸ hbw) hy hPb)
    (hbn.symm ▸ hrm) hbn
  by_cases hv : D.Adj u v
  · exact ⟨a, v, hPa, hv, .inl ⟨hau, hav⟩⟩
  by_cases hw : D.Adj u w
  · exact ⟨b, w, hPb, hw, .inr ⟨hbw, hbn.symm ▸ hru⟩⟩
  -- otherwise both are across a crossed cusp component
  exfalso
  have hvw : v ≠ w := fun e => by
    have hab := Q.eq_of_change hp hX hb w₀ hsingle hvu (.inl ⟨hau, hav⟩)
      (.inr ⟨e ▸ hbw, hbn.symm ▸ hru⟩) (hPa.trans hPb.symm)
    exact two ha hma (hab ▸ hbn)
  obtain ⟨z, hz⟩ := Q.exists_cusp_of_label_next hp hX hb hau hav hvu hv
  obtain ⟨z', hz'⟩ := Q.exists_cusp_of_label_next hp hX hb hbw (hbn.symm ▸ hru) hwu.symm
    fun h => hw h.symm
  obtain ⟨hzu, hzv⟩ := union_subset_iff.1 hz
  obtain ⟨hzw, hzu'⟩ := union_subset_iff.1 hz'
  have hu : Q.pt r ∈ st.place u := (Q.label_eq_inl_iff hp hX hb).1 hy
  have hzz : connectedComponentIn (p ⁻¹' m.cusp) z' = connectedComponentIn (p ⁻¹' m.cusp) z :=
    (connectedComponentIn_eq (hzu' hu).2).trans (connectedComponentIn_eq (hzu hu).2).symm
  have hue : (st.place u ∩ hp.pieceSet w₀ (Q.piece hp w₀ r)).Nonempty :=
    ⟨_, hu, Q.pt_mem_pieceSet hp w₀ r⟩
  obtain ⟨-, -, honly, -⟩ := st.crossed_cusp c hp hX w₀ hvu hzu hzv hue
  exact (honly w (hzz ▸ hzw)).elim (fun e => hwu e.symm) fun e => hvw e.symm

end LiftedRim

namespace Cut.Triangulation

attribute [local instance] Region.decEq Region.decEqColour Region.finite

variable [DecidableEq G] (τ : c.Triangulation st.placeMarks)
  (S : LiftedSurface c.C st.deck τ.K τ.e) {Pos : Type}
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

/-- **The cells about a kept face of the cut region of a stage are connected.** -/
theorem kept_link :
    letI := vertexAction c.C hp w₀ st.deck
    letI := lineAction c st.deck
    let R := τ.cutRegion S hb hrim hrv hp hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    ∀ (k : (st.skeleton c hp w₀ hX).Kept) a a', R.newFaces.childAdj.Adj (.inl k) a →
      R.newFaces.childAdj.Adj (.inl k) a' →
      Relation.ReflTransGen (IsCorner R.newFaces.childAdj (.inl k)) a a' := by
  let := vertexAction c.C hp w₀ st.deck
  let := lineAction c st.deck
  intro R
  refine CutRegion.kept_link_of_parent ?_ st.isSurfacePattern.link_connected ?_
  · intro a₁ a₂ a₃ a₄ hsq
    exact τ.square_changes S hb hrim hrv hp hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
      hsq
  intro u x y hxy hux huy
  obtain ⟨z, hz, hPz⟩ := R.exists_label hxy hux huy
  obtain ⟨a, v, hPa, hv, hlab⟩ := (τ.liftedRim S hb hrim hrv hp hbd).exists_adj_change hp hX hbd w₀
    (τ.sameCycle_of_piece_eq S hb hrim hrv hp hbd w₀ hX) hz
  have hP : R.plane (R.region.bd a) = (x, y) ∨ R.plane (R.region.bd a) = (y, x) := by
    show (c.C.minus ((τ.liftedRim S hb hrim hrv hp hbd).piece hp w₀ a),
        c.C.plus ((τ.liftedRim S hb hrim hrv hp hbd).piece hp w₀ a)) = (x, y) ∨
      (c.C.minus ((τ.liftedRim S hb hrim hrv hp hbd).piece hp w₀ a),
        c.C.plus ((τ.liftedRim S hb hrim hrv hp hbd).piece hp w₀ a)) = (y, x)
    rw [hPa]
    exact hPz
  obtain ⟨-, h₁, h₂⟩ := (show R.IsChange u v a from hlab).mem
  refine ⟨v, hv, ?_⟩
  rcases hP with e | e <;> rw [e] at h₁ h₂
  · exact ⟨h₁, h₂⟩
  · exact ⟨h₂, h₁⟩

end Cut.Triangulation

end Manifold3.Pattern

end
