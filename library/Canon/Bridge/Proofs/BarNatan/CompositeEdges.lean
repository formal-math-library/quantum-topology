/-
The arcs of a composite diagram as the edges and free circles of its code.
-/
import Canon.Bridge.Proofs.BarNatan.HoleCircles
import Canon.Bridge.Proofs.BarNatan.SaddlePieces
import Canon.Other.Proofs.Lemmas.Knot.ClassesTransport
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.RelabelledMap
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.Identification

/-!
# Arcs of composites and places of codes

Two places of a composite lie on one of its arcs or closed curves exactly when their marked points
name one edge or free circle of the code.

## Main results

* `Canon.LinkDiagram.Relabelling.samePlace_point_iff`, `isPlanar`: relabellings keep both;
* `Canon.LinkHomology.closedCircleOf_samePlace`: one place lies on one circle;
* `BarNatan.OrientedPlanarArcCode.samePlace_placePoint_iff`, `onCurve_slotPlace_iff`: the
  comparison.
-/

namespace Canon

namespace LinkDiagram

variable {D E : LinkDiagram}

theorem samePlace_refl (p : (Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles) :
    D.SamePlace p p :=
  .inl rfl

theorem samePlace_inl_iff (x y : Fin D.numCrossings × Fin 4) :
    D.SamePlace (.inl x) (.inl y) ↔ y = x ∨ y = D.edge x := by
  constructor
  · rintro (h | ⟨z, hz, hx⟩)
    · exact .inl (Sum.inl_injective h).symm
    · obtain rfl := Sum.inl_injective hz
      refine .inr ?_
      rw [Sum.inl_injective hx, D.edge_edge]
  · rintro (rfl | rfl)
    · exact .inl rfl
    · exact .inr ⟨_, rfl, congrArg Sum.inl (D.edge_edge x).symm⟩

/-- A free circle is a place by itself. -/
theorem eq_of_samePlace_inr {k : Fin D.numFreeCircles}
    {p : (Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles} (h : D.SamePlace (.inr k) p) :
    p = .inr k := by
  rcases h with h | ⟨z, -, h⟩
  · exact h.symm
  · exact absurd h Sum.inr_ne_inl

theorem IsLeftColouring.eq_of_samePlace {c : LinkHomology.MarkedPoint D.toUnorientedDiagram → Bool}
    (hc : D.IsLeftColouring c) {p q : LinkHomology.MarkedPoint D.toUnorientedDiagram}
    (h : D.SamePlace p q) : c p = c q := by
  rcases h with rfl | ⟨z, rfl, rfl⟩
  · rfl
  · exact hc.edge z

namespace Relabelling

variable (M : D.Relabelling E)

theorem point_injective : Function.Injective M.point := by
  rintro (x | k) (y | l) h
  · exact congrArg Sum.inl
      ((M.crossing.injective.prodMap Function.injective_id) (Sum.inl_injective h))
  · exact absurd h Sum.inl_ne_inr
  · exact absurd h Sum.inr_ne_inl
  · exact congrArg Sum.inr (M.circle.injective (Sum.inr_injective h))

theorem point_surjective : Function.Surjective M.point := by
  rintro (⟨c, v⟩ | k)
  · exact ⟨.inl (M.crossing.symm c, v),
      congrArg Sum.inl (Prod.ext (M.crossing.apply_symm_apply c) rfl)⟩
  · exact ⟨.inr (M.circle.symm k), congrArg Sum.inr (M.circle.apply_symm_apply k)⟩

theorem samePlace_point_iff (p q : (Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles) :
    E.SamePlace (M.point p) (M.point q) ↔ D.SamePlace p q := by
  refine ⟨?_, fun h => h.map M⟩
  rintro (h | ⟨z, hq, hp⟩)
  · exact .inl (M.point_injective h)
  · obtain ⟨y, hy⟩ := M.point_surjective (.inl z)
    rcases y with y | k
    · refine .inr ⟨y, M.point_injective (hq.trans hy.symm), M.point_injective (hp.trans ?_)⟩
      rw [← Sum.inl_injective hy]
      exact congrArg Sum.inl (M.edge_eq y).symm
    · exact absurd hy Sum.inr_ne_inl

include M in
/-- A relabelling of a planar code gives a planar code. -/
theorem isPlanar (hD : D.IsPlanar) : E.IsPlanar := by
  let φ : Fin D.numCrossings × Fin 4 ≃ Fin E.numCrossings × Fin 4 :=
    M.crossing.prodCongr (Equiv.refl _)
  have he : ∀ x, φ (D.edge x) = E.edge (φ x) := M.edge_eq
  have ht : ∀ x, φ (D.turn x) = E.turn (φ x) := fun _ => rfl
  have hF : D.numFaces = E.numFaces :=
    numClassesUnder_congr φ (fun x => (ht _).trans (congrArg E.turn (he x))) fun _ => rfl
  have hP : numClassesUnder D.edge D.turn = numClassesUnder E.edge E.turn :=
    numClassesUnder_congr φ he ht
  have hn : D.numCrossings = E.numCrossings := by simpa using Fintype.card_congr M.crossing
  show E.numFaces = E.numCrossings + 2 * numClassesUnder E.edge E.turn
  rw [← hF, ← hP, ← hn]
  exact hD

end Relabelling

end LinkDiagram

namespace LinkHomology

variable {D : LinkDiagram}

/-- One place lies on one circle in every state. -/
theorem closedCircleOf_samePlace (hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar)
    (B : Finset (Fin D.numCrossings)) {p q : MarkedPoint D.toUnorientedDiagram}
    (h : D.SamePlace p q) :
    UnorientedVirtualTangleDiagram.closedCircleOf hD B p =
      UnorientedVirtualTangleDiagram.closedCircleOf hD B q := by
  rcases h with rfl | ⟨z, rfl, rfl⟩
  · rfl
  · exact (closedCircleOf_eq_iff_markedCircle hD _ _).2
      ((markedCircle_inl_eq_iff B).2 (.rel _ _ (.inl (D.edge_edge z))))

/-- Joined by edges alone means at one place. -/
theorem samePlace_of_sameThrough {p q : MarkedPoint D.toUnorientedDiagram}
    (h : SameThrough D.toUnorientedDiagram ∅ p q) : D.SamePlace p q := by
  rcases h with rfl | ⟨x, y, rfl, rfl, h⟩
  · exact .inl rfl
  · refine (LinkDiagram.samePlace_inl_iff x y).2 ?_
    induction h with
    | rel x y h =>
      rcases h with h | h
      · exact .inr h.symm
      · refine .inl (h.symm.trans ?_)
        unfold UnorientedDiagram.passThrough
        exact if_neg (Finset.notMem_empty _)
    | refl => exact .inl rfl
    | symm x y _ ih =>
      rcases ih with rfl | rfl
      · exact .inl rfl
      · exact .inr (D.edge_edge x).symm
    | trans x y z _ _ ih ih' =>
      rcases ih with rfl | rfl
      · exact ih'
      · rcases ih' with rfl | rfl
        · exact .inr rfl
        · exact .inl (D.edge_edge x)

theorem sameThrough_of_samePlace (S : Finset (Fin D.numCrossings))
    {p q : MarkedPoint D.toUnorientedDiagram} (h : D.SamePlace p q) :
    SameThrough D.toUnorientedDiagram S p q := by
  rcases h with rfl | ⟨z, rfl, rfl⟩
  · exact .inl rfl
  · exact .inr ⟨_, _, rfl, rfl, .rel _ _ (.inl (D.edge_edge z))⟩

end LinkHomology

end Canon

namespace BarNatan.OrientedPlanarArcCode

open ArcDiagram
open Canon.LinkHomology (MarkedPoint SameThrough samePlace_of_sameThrough sameThrough_of_samePlace)

variable {d : ℕ} {ss : Fin d → List Bool} (D : OrientedPlanarArcCode (Fin d) ss [])
  (T : ∀ i, OrientedTangleDiagram (ss i)) {m : ℕ} (J : D.PieceRegion T → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop T)) ≃ D.SeamLoop T) (hJ : D.IsRegionGluing T J)

/-- Places on one arc or closed curve, and only they, have one place in the code. -/
theorem samePlace_placePoint_iff (u v : Place T) :
    (D.composite T J ν hJ).linkCode.SamePlace (D.placePoint T J ν hJ u)
      (D.placePoint T J ν hJ v) ↔ D.OnCurve T u v := by
  have hS : D.crossingsIn T J ν hJ ∅ = ∅ := by simp [crossingsIn]
  refine ⟨fun h => ?_, fun h => samePlace_of_sameThrough
    (D.sameThrough_placePoint_of_curve T J ν hJ h ∅)⟩
  have h' := (D.placeRel_iff T J ν hJ ∅ u v).2 (hS ▸ sameThrough_of_samePlace _ h)
  clear h
  induction h' with
  | rel a b h =>
    rcases h with rfl | rfl
    · exact (curveSetoid_iff_eqvGen _ _ _ _).2 (.rel _ _ (.inl rfl))
    · refine (curveSetoid_iff_eqvGen _ _ _ _).2 (.rel _ _ (.inr ?_))
      rcases a with (q | ⟨i, p⟩) | ⟨i, (p | ⟨c, p⟩)⟩
      · exact q.elim0
      · rfl
      · rfl
      · simp [passSeam, substSeam]
  | refl => exact (curveSetoid _ _).refl _
  | symm _ _ _ ih => exact (curveSetoid _ _).symm ih
  | trans _ _ _ _ _ ih ih' => exact (curveSetoid _ _).trans ih ih'

/-- The point at the place of a slot names the edge of the slot. -/
theorem samePlace_slotPlace (x : Fin (D.composite T J ν hJ).numCrossings × Fin 4) :
    (D.composite T J ν hJ).linkCode.SamePlace
      (D.placePoint T J ν hJ (D.slotPlace T J ν hJ x)) (Sum.inl x) :=
  samePlace_of_sameThrough (D.sameThrough_slotPlace T J ν hJ x ∅)

theorem samePlace_placePoint_inl_iff (u : Place T)
    (x : Fin (D.composite T J ν hJ).numCrossings × Fin 4) :
    (D.composite T J ν hJ).linkCode.SamePlace (D.placePoint T J ν hJ u) (Sum.inl x) ↔
      D.OnCurve T u (D.slotPlace T J ν hJ x) := by
  rw [← D.samePlace_placePoint_iff T J ν hJ]
  exact ⟨fun h => h.trans (D.samePlace_slotPlace T J ν hJ x).symm,
    fun h => h.trans (D.samePlace_slotPlace T J ν hJ x)⟩

/-- Two slots are on one arc exactly when they are the ends of one edge. -/
theorem onCurve_slotPlace_iff (x y : Fin (D.composite T J ν hJ).numCrossings × Fin 4) :
    D.OnCurve T (D.slotPlace T J ν hJ x) (D.slotPlace T J ν hJ y) ↔
      y = x ∨ y = (D.composite T J ν hJ).linkCode.edge x := by
  refine (D.samePlace_placePoint_inl_iff T J ν hJ _ y).symm.trans
    (Iff.trans ⟨fun h => (D.samePlace_slotPlace T J ν hJ x).symm.trans h,
      fun h => (D.samePlace_slotPlace T J ν hJ x).trans h⟩ ?_)
  exact Canon.LinkDiagram.samePlace_inl_iff (D := (D.composite T J ν hJ).linkCode) x y

/-- A place on the arc of no slot lies on a closed curve through the seams. -/
theorem exists_seam_of_not_onCurve {u : Place T}
    (hu : ∀ x, ¬D.OnCurve T u (D.slotPlace T J ν hJ x)) :
    ∃ γ : D.SeamLoop T, Quotient.mk _ u = γ.1 ∧
      D.placePoint T J ν hJ u = Sum.inr (D.seamNumber T J ν hJ γ) := by
  cases h : D.placePoint T J ν hJ u with
  | inl x => exact absurd ((D.samePlace_placePoint_inl_iff T J ν hJ u x).1 (.inl h)) (hu x)
  | inr n =>
    obtain ⟨γ, rfl⟩ := D.exists_seam_of_placePoint_eq_inr T J ν hJ h
    exact ⟨γ, (D.placePoint_eq_seam_iff T J ν hJ u γ).1 h, rfl⟩

end BarNatan.OrientedPlanarArcCode
