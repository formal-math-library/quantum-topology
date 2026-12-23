/-
The joins of an interaction inside a diagram, on the marked points of the codes.
-/
import Canon.Bridge.Proofs.BarNatan.CompositeEdges
import Canon.Bridge.Proofs.BarNatan.TransferLinks
import Canon.ClarkMorrisonWalker.StepSurface

/-!
# The joins of an interaction on the codes

When the two diagrams in the hole differ by a renaming of darts that carries arcs to arcs, as
those of a third move do, an interaction without joins of its own joins a point of the code before
it to the places of its renamed point and to no others.  Only the darts on arcs between two
crossings of the hole are joined to nothing.

## Main definitions and results

* `ClarkMorrisonWalker.codePoint`: the marked points of the code as points of the oriented code;
* `ClarkMorrisonWalker.isAtMarkedPoint_iff`: the points on the strand through a marked point;
* `ClarkMorrisonWalker.samePlace_actPoint_of_actJoin`, `actJoin_actPoint`: the joins.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace ClarkMorrisonWalker

open BarNatan BarNatan.ArcDiagram BarNatan.OrientedPlanarArcCode
open Canon.LinkHomology (MarkedPoint)

/-- The marked points of the code of a diagram as points of its oriented code. -/
def codePoint (X : OrientedTangleDiagram []) :
    MarkedPoint X.linkCode.toUnorientedDiagram ≃ CodePoint X.toCode :=
  Equiv.sumCongr ((OrientedTangleDiagram.toPD X).slotDart (OrientedTangleDiagram.toOrientation X))
    (Equiv.refl _)

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) [])
  {L L' : OrientedTangleDiagram s₀} (φ : L.DartTransfer L')
  (T : ∀ j, OrientedTangleDiagram (ss j))
  {m : ℕ} (J : D.PieceRegion (withActive L T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T))
  (hJ : D.IsRegionGluing (withActive L T) J)
  {m' : ℕ} (J' : D.PieceRegion (withActive L' T) → Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T))
  (hJ' : D.IsRegionGluing (withActive L' T) J')

/-- Strands that end at the crossings are the arcs and closed curves of the composite. -/
theorem onStrand_false_iff_onCurve (u v : Place (withActive L T)) :
    D.toPlanarArcCode.toArcDiagram.OnStrand (pieces L T) false u v ↔
      D.OnCurve (withActive L T) u v := by
  refine (curveSetoid_iff_eqvGen _ _ u v).trans
    (Iff.trans (Iff.of_eq ?_) (curveSetoid_iff_eqvGen _ _ u v).symm)
  congr 1
  funext x y
  rcases x with (q | ⟨i, p⟩) | ⟨i, (p | ⟨c, p⟩)⟩ <;> rfl

/-- **The points on the strand through a marked point** are those at its place. -/
theorem isAtMarkedPoint_iff
    (p : MarkedPoint (D.composite (withActive L T) J ν hJ).linkCode.toUnorientedDiagram)
    (z : ArcEnd (Fin (d + 1)) (fun j => (withActiveString s₀ ss j).length) 0) :
    IsAtMarkedPoint D T J ν hJ (codePoint _ p) z ↔
      (D.composite (withActive L T) J ν hJ).linkCode.SamePlace
        (D.placePoint (withActive L T) J ν hJ (Sum.inl z)) p := by
  rcases p with x | n
  · exact (onStrand_false_iff_onCurve D T _ _).trans
      (D.samePlace_placePoint_inl_iff (withActive L T) J ν hJ (Sum.inl z) x).symm
  · constructor
    · rintro ⟨δ, hδ, hz⟩
      refine .inl (((D.placePoint_eq_seam_iff _ J ν hJ _ δ).2 hz).trans (congrArg Sum.inr ?_))
      exact (D.loopKind _ ν).injective ((D.loopKind_seamNumber _ J ν hJ δ).trans hδ.symm)
    · intro h
      have e := Canon.LinkDiagram.eq_of_samePlace_inr h.symm
      obtain ⟨γ, rfl⟩ := D.exists_seam_of_placePoint_eq_inr _ J ν hJ e
      exact ⟨γ, D.loopKind_seamNumber _ J ν hJ γ,
        (D.placePoint_eq_seam_iff _ J ν hJ _ γ).1 e⟩

/-- The name of a point outside the hole. -/
def outsideKind :
    (Σ j, Fin (T j).numCrossings × ZMod 4) ⊕
      (Fin D.toPlanarArcCode.toArcDiagram.loops ⊕ Σ j, Fin (T j).arcs.loops) → D.Kind T :=
  Sum.elim (fun y => .dart y.1 y.2.1 y.2.2) (Sum.elim .arc fun y => .piece y.1 y.2)

theorem outsidePoint_eq (x) :
    outsidePoint D T J ν hJ x = codePoint _ (D.kindPoint T J ν hJ (outsideKind D T x)) := by
  rcases x with ⟨j, c, v⟩ | l | ⟨j, l⟩
  · exact congrArg Sum.inl
      (OrientedTangleDiagram.slotDart_dartSlot (D.composite (withActive L T) J ν hJ)
        (finSigmaFinEquiv (⟨j.succ, c⟩ : Σ i, Fin (withActive L T i).numCrossings)) v).symm
  · exact congrArg Sum.inr ((D.loopKind _ ν).symm_apply_eq.2
      (D.loopKind_arcLoopNumber _ J ν hJ l).symm)
  · exact congrArg Sum.inr ((D.loopKind _ ν).symm_apply_eq.2
      (D.loopKind_pieceLoopNumber _ J ν hJ j.succ l).symm)

/-- The renamed point of a dart lies on the renamed arc. -/
theorem samePlace_actPoint_of_onCurve {u : Place (withActive L T)} {i : Fin (d + 1)}
    {w : Σ _ : Fin (withActive L T i).numCrossings, Fin 4}
    (h : D.OnCurve (withActive L T) u (Sum.inr ⟨i, Sum.inr w⟩)) :
    (D.composite (withActive L' T) J' ν' hJ').linkCode.SamePlace
      (D.placePoint (withActive L' T) J' ν' hJ' (seamTransfer φ T u))
      (D.actPoint φ φ.dart T J ν hJ J' ν' hJ' (Sum.inl
        ((D.composite (withActive L T) J ν hJ).dartSlot
          (finSigmaFinEquiv ⟨i, w.1⟩) w.2))) := by
  rw [D.actPoint_dartSlot]
  refine (D.samePlace_placePoint_inl_iff (withActive L' T) J' ν' hJ' _ _).2 ?_
  rw [D.slotPlace_dartSlot]
  have e : pieceDart φ.dart T i w = pieceTransfer φ T i w := by
    cases i using Fin.cases <;> rfl
  rw [show (⟨(pieceDart φ.dart T i w).1, (pieceDart φ.dart T i w).2⟩ :
    Σ _ : Fin (withActive L' T i).numCrossings, Fin 4) = pieceTransfer φ T i w from e]
  exact D.onCurve_seamTransfer φ T h

include φ in
/-- **Joined points are at the place of the renamed one.** -/
theorem samePlace_actPoint_of_actJoin
    {p : MarkedPoint (D.composite (withActive L T) J ν hJ).linkCode.toUnorientedDiagram}
    {q : MarkedPoint (D.composite (withActive L' T) J' ν' hJ').linkCode.toUnorientedDiagram}
    (hpq : ActJoin D T J ν hJ J' ν' hJ' (fun _ _ => False) (Sum.inl (codePoint _ p))
      (Sum.inr (codePoint _ q))) :
    (D.composite (withActive L' T) J' ν' hJ').linkCode.SamePlace
      (D.actPoint φ φ.dart T J ν hJ J' ν' hJ' p) q := by
  rcases hpq with ⟨u, v, z, hu, hv, hp, hq⟩ | ⟨x, hx, hy⟩ | ⟨_, _, hf, -, -⟩
  · obtain rfl := Sum.inl_injective hu
    obtain rfl := Sum.inr_injective hv
    rw [isAtMarkedPoint_iff] at hp hq
    refine Canon.LinkDiagram.SamePlace.trans ?_ hq
    rcases p with x | n
    · obtain ⟨i, c, v, rfl⟩ := D.exists_dart_eq (withActive L T) J ν hJ x
      refine (samePlace_actPoint_of_onCurve D φ T J ν hJ J' ν' hJ' (u := Sum.inl z)
        (w := ⟨c, v⟩)
        ?_).symm
      rw [← D.slotPlace_dartSlot (withActive L T) J ν hJ i c v]
      exact (D.samePlace_placePoint_inl_iff (withActive L T) J ν hJ _ _).1 hp
    · have e := Canon.LinkDiagram.eq_of_samePlace_inr hp.symm
      obtain ⟨γ, rfl⟩ := D.exists_seam_of_placePoint_eq_inr _ J ν hJ e
      obtain ⟨hk, ha⟩ := D.actPoint_seam φ φ.dart T J ν hJ J' ν' hJ' γ
        ((D.placePoint_eq_seam_iff _ J ν hJ _ γ).1 e)
      exact .inl ((congrArg (D.actPoint φ φ.dart T J ν hJ J' ν' hJ') hk.symm).trans ha)
  · rw [outsidePoint_eq] at hx hy
    rw [(codePoint _).injective (Sum.inl_injective hx),
      (codePoint _).injective (Sum.inr_injective hy)]
    refine .inl ?_
    rcases x with ⟨j, c, v⟩ | l | ⟨j, l⟩
    · exact D.actPoint_dartSlot φ φ.dart T J ν hJ J' ν' hJ' j.succ c v
    · exact D.actPoint_arc φ φ.dart T J ν hJ J' ν' hJ' l
    · exact D.actPoint_piece φ φ.dart T J ν hJ J' ν' hJ' j l
  · exact hf.elim

include φ in
/-- **A point off the inner arcs of the hole is joined to its renamed point.** -/
theorem actJoin_actPoint (h0 : L.arcs.loops = 0)
    (join : HolePoint L L' → HolePoint L L' → Prop)
    (p : MarkedPoint (D.composite (withActive L T) J ν hJ).linkCode.toUnorientedDiagram)
    (hp : ∀ x, p = D.holePoint T J ν hJ x → ∃ q, L.arcs.pair (Sum.inr x) = Sum.inl q) :
    ActJoin D T J ν hJ J' ν' hJ' join (Sum.inl (codePoint _ p))
      (Sum.inr (codePoint _ (D.actPoint φ φ.dart T J ν hJ J' ν' hJ' p))) := by
  rcases D.actPoint_cases φ φ.dart T J ν hJ J' ν' hJ' h0 p with ⟨x, rfl⟩ | ⟨k, rfl, hk⟩
  · obtain ⟨q, hq⟩ := hp x rfl
    have hc : D.OnCurve (withActive L T) (Sum.inl (Sum.inr ⟨0, q⟩))
        (Sum.inr ⟨0, Sum.inr x⟩) := by
      refine Setoid.trans' _ (curveSetoid_apply_b (substArc_involutive _ _) substSeam_involutive _)
        ?_
      have e : substArc D.toPlanarArcCode.toArcDiagram (fun i => (withActive L T i).arcs)
          (Sum.inr ⟨0, Sum.inl q⟩) = Sum.inr ⟨0, Sum.inr x⟩ := by
        refine congrArg (fun w => (Sum.inr ⟨0, w⟩ : Place (withActive L T))) ?_
        show L.arcs.pair (Sum.inl q) = Sum.inr x
        rw [← hq, L.arcs.pair_pair]
      exact e ▸ curveSetoid_apply_a (substArc_involutive _ _) substSeam_involutive _
    refine .inl ⟨_, _, Sum.inr ⟨0, q⟩, rfl, rfl, ?_, ?_⟩
    · rw [isAtMarkedPoint_iff]
      refine (D.samePlace_placePoint_inl_iff (withActive L T) J ν hJ _ _).2 ?_
      rw [D.slotPlace_dartSlot]
      exact hc
    · rw [isAtMarkedPoint_iff]
      exact samePlace_actPoint_of_onCurve D φ T J ν hJ J' ν' hJ' (i := 0) (w := x) hc
  · rw [hk]
    have outside : ∀ x, ActJoin D T J ν hJ J' ν' hJ' join
        (Sum.inl (codePoint _ (D.kindPoint T J ν hJ (outsideKind D T x))))
        (Sum.inr (codePoint _ (D.kindPoint T J' ν' hJ' (outsideKind D T x)))) := fun x =>
      .inr (.inl ⟨x, congrArg Sum.inl (outsidePoint_eq D T J ν hJ x).symm,
        congrArg Sum.inr (outsidePoint_eq D T J' ν' hJ' x).symm⟩)
    rcases k with l | ⟨j, l⟩ | ⟨j, c, v⟩ | z
    · exact outside (.inr (.inl l))
    · exact outside (.inr (.inr ⟨j, l⟩))
    · exact outside (.inl ⟨j, c, v⟩)
    · refine .inl ⟨_, _, z, rfl, rfl, ?_, ?_⟩ <;> rw [isAtMarkedPoint_iff] <;> exact .inl rfl

end ClarkMorrisonWalker
