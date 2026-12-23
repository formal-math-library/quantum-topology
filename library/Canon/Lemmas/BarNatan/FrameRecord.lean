/-
The record of an oriented link diagram with the regions of a frame.
-/
import Canon.BarNatan.MovieCode
import Canon.Lemmas.BarNatan.PlanarCheckerboard
import Canon.Lemmas.Diagram.PresentsPlanar
import Canon.Lemmas.Diagram.Raw.Drawing.Regions

/-!
# The record of a frame

A frame shows a code, not the regions of its diagram.  The record of a frame is the record with
the same code whose regions are those into which the diagram of the frame cuts the plane, known by
their winding numbers, the base point lying in the outer one.

## Main definitions and results

* `Knot.Frame.complexDrawing`, `Knot.Frame.partData`: the drawing of a frame and its parts.
* `BarNatan.OrientedTangleDiagram.ofFrame`: the record of a frame, with
  `BarNatan.OrientedTangleDiagram.toCode_ofFrame`.
-/

open Set Filter
open scoped Topology

noncomputable section

namespace Knot.Frame

open BarNatan

variable {X : OrientedTangleDiagram []} (F : Frame X.toCode)

/-- The diagram of a frame as a drawing in the complex plane of the raw code. -/
def complexDrawing : X.toCode.1.toRaw.ComplexDrawing X.toCode.2.toRaw F.n :=
  F.isMarking.toRaw.exists_complexDrawing.choose

theorem complexDrawing_curve (i : Fin F.n) (t : ℝ) :
    F.complexDrawing.curve i t = Diagram.planeToComplex (F.diagram i t) :=
  F.isMarking.toRaw.exists_complexDrawing.choose_spec.1 i t

theorem complexDrawing_comp : F.complexDrawing.comp = F.comp :=
  F.isMarking.toRaw.exists_complexDrawing.choose_spec.2.2.1

theorem complexDrawing_par : F.complexDrawing.par = F.par :=
  F.isMarking.toRaw.exists_complexDrawing.choose_spec.2.2.2

/-- The connected piece of a crossing. -/
def pieceOf (c : X.toCode.1.toRaw.Crossing) :
    ↥(Finset.univ.image fun x : ArcEnd (Fin X.numCrossings) (fun _ => 4) 0 =>
      X.arcs.ball (ArcDiagram.circle x) (Fintype.card (Fin X.numCrossings))) :=
  ⟨X.arcs.ball (some c) (Fintype.card (Fin X.numCrossings)),
    Finset.mem_image.2 ⟨Sum.inr ⟨c, (0 : Fin 4)⟩, Finset.mem_univ _, rfl⟩⟩

/-- The parts of the diagram of a frame. -/
def partData : F.complexDrawing.PartData
    ↥(Finset.univ.image fun x : ArcEnd (Fin X.numCrossings) (fun _ => 4) 0 =>
      X.arcs.ball (ArcDiagram.circle x) (Fintype.card (Fin X.numCrossings))) X.arcs.loops :=
  ⟨(pieceOf, fun j => (F.loop j).1), by
    refine ⟨⟨fun d => Subtype.ext (X.arcs.ball_eq_of_adj ?_).symm, fun c c' h => ?_⟩, ?_,
      fun j j' h => F.loop.injective (Subtype.ext h), fun d j h => ?_, fun j t i s h => ?_⟩
    · refine ⟨Sum.inr ⟨d.1, d.2⟩, rfl, ?_⟩
      show ArcDiagram.circle (X.arcs.pair (Sum.inr ⟨d.1, d.2⟩)) =
        some (OrientedTangleDiagram.dartOf (X.arcs.pair (Sum.inr ⟨d.1, d.2⟩))).1
      rcases X.arcs.pair (Sum.inr ⟨d.1, d.2⟩) with q | y
      · exact q.elim0
      · rfl
    · have hmem : some c' ∈ X.arcs.ball (some c) (Fintype.card (Fin X.numCrossings)) := by
        have h' : X.arcs.ball (some c) (Fintype.card (Fin X.numCrossings)) =
          X.arcs.ball (some c') (Fintype.card (Fin X.numCrossings)) := congrArg Subtype.val h
        rw [h']
        exact X.arcs.self_mem_ball (some c') _
      have hrel := (X.arcs.mem_ball_iff _ _).1 hmem
      suffices ∀ b, Relation.ReflTransGen X.arcs.Adj (some c) b →
          ∀ b', b = some b' → Relation.ReflTransGen
            (fun a e => ∃ i : ZMod 4, (X.toCode.1.toRaw.edge (a, i)).1 = e) c b' from
        this _ hrel _ rfl
      intro b hb
      induction hb with
      | refl => intro b' hb'; cases hb'; exact .refl
      | @tail a b _ hab ih =>
        rintro b' rfl
        obtain ⟨x, rfl, hx⟩ := hab
        rcases x with q | ⟨a, i⟩
        · exact q.elim0
        refine (ih a rfl).tail ⟨i, ?_⟩
        show (OrientedTangleDiagram.dartOf (X.arcs.pair (Sum.inr ⟨a, i⟩))).1 = b'
        rcases hy : X.arcs.pair (Sum.inr ⟨a, i⟩) with q | y
        · exact q.elim0
        · rw [hy] at hx; exact Option.some.inj hx
    · rintro ⟨S, hS⟩
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hS
      rcases x with q | y
      · exact q.elim0
      · exact ⟨y.1, rfl⟩
    · rw [F.complexDrawing_comp] at h
      dsimp only at h
      exact (F.loop j).2 (F.par d) (h ▸ F.isMarking.toRaw.mem_crossings d)
    · rw [F.complexDrawing_curve, F.complexDrawing_curve] at h
      have h' := Diagram.planeToComplex_injective h
      by_contra hne
      exact (F.loop j).2 t (h' ▸ F.diagram.mem_crossings h' hne)⟩

end Knot.Frame

namespace BarNatan.OrientedTangleDiagram

variable (X : OrientedTangleDiagram []) (F : Knot.Frame X.toCode)

instance : Finite F.partData.values := F.partData.finite_values.to_subtype

/-- The number of a region of the diagram of a frame. -/
def frameRegionEquiv : F.partData.values ≃ Fin F.partData.values.ncard :=
  (Finite.equivFin _).trans (finCongr (Nat.card_coe_set_eq _))

/-- The number of the region with given winding numbers. -/
def frameRegion {v : _} (hv : v ∈ F.partData.values) : Fin F.partData.values.ncard :=
  X.frameRegionEquiv F ⟨v, hv⟩

open Classical in
/-- **The record of a frame**: the code of the frame with the regions of the diagram of the frame,
the base point in the outer one and the free curves directed as the components of the link. -/
def ofFrame : OrientedTangleDiagram [] where
  numCrossings := X.numCrossings
  arcs := X.arcs
  oddOver := X.oddOver
  regions := F.partData.values.ncard
  region x := X.frameRegion F (F.partData.sideValue_mem (dartOf x))
  base c := c.elim (X.frameRegion F (Set.mem_insert _ _))
    fun c => X.frameRegion F (F.partData.sideValue_mem ((c, (0 : ZMod 4))))
  sides l := s(X.frameRegion F (F.partData.innerValue_mem l),
    X.frameRegion F (F.partData.outerValue_mem l))
  isRegions := by
    refine ⟨X.isRegions.1, fun x => ?_, ⟨fun q => q.elim0, fun c p hp => ?_⟩,
        fun f hf hs r r' => ?_,
      ?_⟩
    · refine congrArg (X.frameRegionEquiv F) (Subtype.ext ?_)
      show F.partData.sideValue (dartOf (ArcDiagram.rotPerm _ _ _ (X.arcs.pair x))) =
        F.partData.sideValue (dartOf x)
      refine Eq.trans (congrArg _ ?_) (F.partData.sideValue_rot_edge (dartOf x))
      show dartOf _ = ((dartOf (X.arcs.pair (Sum.inr ⟨(dartOf x).1, (dartOf x).2⟩))).1,
        (dartOf (X.arcs.pair (Sum.inr ⟨(dartOf x).1, (dartOf x).2⟩))).2 + 1)
      rw [inr_dartOf]
      rcases X.arcs.pair x with q | ⟨a, i⟩
      · exact q.elim0
      · exact congrArg dartOf (ArcDiagram.rotPerm_inr_dart a i)
    · obtain rfl : p = 0 := Fin.ext hp
      rfl
    · suffices ∀ r, f r = f (X.frameRegion F (Set.mem_insert _ _)) from (this r).trans
        (this r').symm
      intro r
      obtain ⟨⟨v, hv⟩, rfl⟩ := (X.frameRegionEquiv F).surjective r
      have key := F.partData.eq_of_colouring
        (fun w => if hw : w ∈ F.partData.values then f (X.frameRegion F hw) else false)
        (fun d => ?_) (fun l => ?_) v hv
      · simp only [hv, dif_pos, show (0 : _) ∈ F.partData.values from Set.mem_insert _ _] at key
        exact key
      · simp only [F.partData.sideValue_mem, dif_pos]
        exact hf (Sum.inr ⟨d.1, d.2⟩)
      · simp only [F.partData.innerValue_mem, F.partData.outerValue_mem, dif_pos]
        have h := hs l
        rw [Sym2.map_mk, Sym2.mk_isDiag_iff] at h
        exact h
    · have h := F.partData.card_values
      rw [Fintype.card_coe] at h
      have hfaces : X.arcs.numFaces = Nat.card (Quotient (Equiv.Perm.SameCycle.setoid
          (X.toCode.1.toRaw.rotPerm * X.toCode.1.toRaw.edgePerm))) := by
        rw [ArcDiagram.numFaces, Diagram.numCycles, Fintype.card_eq_nat_card]
        let e : ArcEnd (Fin X.numCrossings) (fun _ => 4) 0 ≃ X.toCode.1.toRaw.Dart :=
          { toFun := dartOf
            invFun := fun d => Sum.inr ⟨d.1, d.2⟩
            left_inv := inr_dartOf
            right_inv := fun d => rfl }
        have he : ∀ x, e ((ArcDiagram.rotPerm (Fin X.numCrossings) (fun _ => 4) 0 *
            X.arcs.pairPerm : Equiv.Perm _) x) =
            (X.toCode.1.toRaw.rotPerm * X.toCode.1.toRaw.edgePerm) (e x) := by
          intro x
          show dartOf (ArcDiagram.rotPerm _ _ _ (X.arcs.pair x)) =
            ((dartOf (X.arcs.pair (Sum.inr ⟨(dartOf x).1, (dartOf x).2⟩))).1,
              (dartOf (X.arcs.pair (Sum.inr ⟨(dartOf x).1, (dartOf x).2⟩))).2 + 1)
          rw [inr_dartOf]
          rcases X.arcs.pair x with q | ⟨a, i⟩
          · exact q.elim0
          · exact congrArg dartOf (ArcDiagram.rotPerm_inr_dart a i)
        refine Nat.card_congr (Quotient.congr e fun x y => ?_)
        constructor
        · intro hxy
          obtain ⟨n, rfl⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq hxy
          clear hxy
          induction n with
          | zero => exact Equiv.Perm.SameCycle.refl _ _
          | succ n ih =>
            rw [pow_succ', Equiv.Perm.mul_apply]
            exact (Equiv.Perm.sameCycle_apply_right.2 ih).trans ((he _).symm.sameCycle _)
        · intro hxy
          obtain ⟨n, hn⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq hxy
          refine ⟨n, e.injective ?_⟩
          rw [zpow_natCast, ← hn]
          clear hn hxy
          induction n with
          | zero => rfl
          | succ n ih =>
            rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply]
            exact (he _).trans (congrArg _ ih)
      have hp : X.arcs.numPieces = (Finset.univ.image fun x : ArcEnd (Fin X.numCrossings)
          (fun _ => 4) 0 => X.arcs.ball (ArcDiagram.circle x)
            (Fintype.card (Fin X.numCrossings))).card := rfl
      omega
  start := X.start
  start_pair := X.start_pair
  start_opp := X.start_opp
  start_outer := X.start_outer
  left l :=
    if ∀ᶠ ε : ℝ in 𝓝[>] 0, F.complexDrawing.curve (F.partData.free l) 0 +
        ε * (F.complexDrawing.velocity (F.partData.free l) 0 * Complex.I) ∈
          Jordan.inside (F.partData.loopSet l)
    then X.frameRegion F (F.partData.innerValue_mem l)
    else X.frameRegion F (F.partData.outerValue_mem l)
  left_mem l := by
    split_ifs
    exacts [Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _]

/-- The record of a frame has the code of the frame. -/
theorem toCode_ofFrame : (X.ofFrame F).toCode = X.toCode := rfl

/-- The frame, placed on the record of the frame. -/
def frameOfFrame : Knot.Frame (X.ofFrame F).toCode := F

theorem mk_frameOfFrame :
    (⟨(X.ofFrame F).toCode, X.frameOfFrame F⟩ :
        Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z) = ⟨X.toCode, F⟩ := rfl

end BarNatan.OrientedTangleDiagram

end
