/-
The shift between the sites at a puncture and at a marked point, in the marked surface.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedMuPaths
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedSitePaths
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.ShiftUnitLoop

/-!
# The shift of the two sites

In the marked surface glued from the punctured surface and the marked plane, the isotopy that
carries a disc from the marked point to the puncture is a shift between the two sites; carrying the
disc round at either end, beside the other member, gives the loops of the two sites.

* `FactorizationHomology.Bridge.markedMuSite`: the shift.
* `markedMuLoopPaths`: it respects the loops.
-/

universe w

open CategoryTheory Set Topology InfinityCat InfinityCat.OperadicNerve
open scoped unitInterval

noncomputable section

namespace FactorizationHomology.Bridge

open FactorizationHomology.Surface MarkedPointSurface IncreasingMap DiskFunctor

/-- A relation that holds along two pairs of paths holds along the composites. -/
theorem trans_rel {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {a b c : X}
    {a' b' c' : Y} (R : X → Y → Prop) {p : Path a b} {q : Path b c} {p' : Path a' b'}
    {q' : Path b' c'} (hp : ∀ t, R (p t) (p' t)) (hq : ∀ t, R (q t) (q' t)) (t : I) :
    R ((p.trans q) t) ((p'.trans q') t) := by
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs
  exacts [hp _, hq _]

/-- A property that holds along two paths holds along the composite. -/
theorem trans_prop {X : Type*} [TopologicalSpace X] {a b c : X} (P : X → Prop) {p : Path a b}
    {q : Path b c} (hp : ∀ t, P (p t)) (hq : ∀ t, P (q t)) (t : I) : P ((p.trans q) t) :=
  trans_rel (fun x (_ : Unit) => P x) (p' := Path.refl ()) (q' := Path.refl ()) hp hq t

variable {D : Surface.{w + 1} false}

theorem inBeside_inertTo_zero (A : MarkedPointSurface.{w + 1})
    (f : Surface.plane.{w + 1} false ⟶ Surface.plane.{w + 1} false) (hf0)
    (g : D ⟶ puncturedPlane) (h : InSeparated f g) :
    inBeside A f hf0 g h ≫ inertTo (markedPair A markedPlane) (0 : Fin 2) =
      keepFirstTwo A (unmarked D) markedPlane ≫
        inertTo (markedPair A (unmarked D)) (0 : Fin 2) :=
  (joinLast_inertTo_zero _ _ _ _ _).trans (keepFirstTwo_inertTo_zero _ _ _).symm

theorem inBeside_inertTo_one (A : MarkedPointSurface.{w + 1})
    (f : Surface.plane.{w + 1} false ⟶ Surface.plane.{w + 1} false) (hf0)
    (g : D ⟶ puncturedPlane) (h : InSeparated f g) :
    inBeside A f hf0 g h ≫ inertTo (markedPair A markedPlane) (1 : Fin 2) =
      (keepLastTwo A (unmarked D) markedPlane ≫ crossHom (unmarked D) markedPlane) ≫
        inHom f hf0 g h :=
  (joinLast_inertTo_one _ _ _ _ _ (disjoint_markedEnd_discIn hf0 h).symm
    fun _ hq => Or.inr ⟨ModelDisk.ofPlane 0, hf0.trans (Finset.mem_singleton.1 hq).symm⟩).trans
      ((congrArg (keepLastTwo _ _ _ ≫ ·) (crossHom_comp_pairTo _ _ _ _ _ _).symm).trans
        (Category.assoc _ _ _).symm)

variable {S S' : Surface.{w + 1} false} {e : Surface.plane.{w + 1} false ⟶ S} {j : S' ⟶ S}
  (hr : range ((Surface.forget false).map j) =
    {(Surface.forget false).map e (ModelDisk.ofPlane 0)}ᶜ)

theorem outBeside_inertTo_zero (C : MarkedPointSurface.{w + 1}) (d : RadialDepth)
    (g : D ⟶ puncturedPlane) (h : OutSeparated d g) :
    outBeside hr C d g h ≫ inertTo (markedPair (unmarked S') C) (0 : Fin 2) =
      keepFirstTwo (unmarked S') (unmarked D) C ≫ outHom hr d g h :=
  joinFirst_inertTo_zero _ _ _ _ _ _ _

theorem outBeside_inertTo_one (C : MarkedPointSurface.{w + 1}) (d : RadialDepth)
    (g : D ⟶ puncturedPlane) (h : OutSeparated d g) :
    outBeside hr C d g h ≫ inertTo (markedPair (unmarked S') C) (1 : Fin 2) =
      inertTo (markedTriple (unmarked S') (unmarked D) C) (2 : Fin 3) :=
  joinFirst_inertTo_one _ _ _ _ _

theorem outTurnBeside_inertTo_zero (t : I) :
    outTurnBeside hr t ≫ inertTo (markedPair (unmarked S') markedPlane) (0 : Fin 2) =
      keepFirstTwo (unmarked S') MarkedPointSurface.plane markedPlane ≫ insLoopPath hr t := by
  let R := fun (F : markedTriple (unmarked S') MarkedPointSurface.plane markedPlane ⟶
      markedPair (unmarked S') markedPlane)
      (G : markedPair (unmarked S') MarkedPointSurface.plane ⟶ markedOne (unmarked S')) =>
    F ≫ inertTo (markedPair (unmarked S') markedPlane) (0 : Fin 2) =
      keepFirstTwo (unmarked S') MarkedPointSurface.plane markedPlane ≫ G
  refine trans_rel R (trans_rel R (fun t => ?_) fun t => ?_) (fun t => ?_) t
  · exact outBeside_inertTo_zero hr _ _ _ (outSeparated_insPath _)
  · exact ((congrArg (· ≫ _) (discBeside_glueOutBesideMarked hr _)).trans
      (outBeside_inertTo_zero hr _ _ _ _)).trans
        (congrArg (_ ≫ ·) (pairMap_outHom hr _ _ _ outSeparated_glueOut).symm)
  · exact outBeside_inertTo_zero hr _ _ _ (outSeparated_insPath _)

theorem outTurnBeside_inertTo_one (t : I) :
    outTurnBeside hr t ≫ inertTo (markedPair (unmarked S') markedPlane) (1 : Fin 2) =
      inertTo (markedTriple (unmarked S') MarkedPointSurface.plane markedPlane) (2 : Fin 3) := by
  let P := fun F : markedTriple (unmarked S') MarkedPointSurface.plane markedPlane ⟶
      markedPair (unmarked S') markedPlane =>
    F ≫ inertTo (markedPair (unmarked S') markedPlane) (1 : Fin 2) =
      inertTo (markedTriple (unmarked S') MarkedPointSurface.plane markedPlane) (2 : Fin 3)
  refine trans_prop P (trans_prop P (fun t => ?_) fun t => ?_) (fun t => ?_) t
  · exact outBeside_inertTo_one hr _ _ _ (outSeparated_insPath _)
  · exact (congrArg (· ≫ _) (discBeside_glueOutBesideMarked hr _)).trans
      (outBeside_inertTo_one hr _ _ _ _)
  · exact outBeside_inertTo_one hr _ _ _ (outSeparated_insPath _)

theorem inTurnBeside_inertTo_zero (t : I) :
    inTurnBeside S' t ≫ inertTo (markedPair (unmarked S') markedPlane) (0 : Fin 2) =
      keepFirstTwo (unmarked S') MarkedPointSurface.plane markedPlane ≫
        inertTo (markedPair (unmarked S') MarkedPointSurface.plane) (0 : Fin 2) := by
  let P := fun F : markedTriple (unmarked S') MarkedPointSurface.plane markedPlane ⟶
      markedPair (unmarked S') markedPlane =>
    F ≫ inertTo (markedPair (unmarked S') markedPlane) (0 : Fin 2) =
      keepFirstTwo (unmarked S') MarkedPointSurface.plane markedPlane ≫
        inertTo (markedPair (unmarked S') MarkedPointSurface.plane) (0 : Fin 2)
  have h : ∀ t, P (((dotPushBeside (unmarked S')).trans (dotSpreadBeside _)) t) :=
    trans_prop P (fun t => inBeside_inertTo_zero _ _ _ _ (inSeparated_attachSector.radial
      (isInward_range_planeProd (squeeze_of_nonpos le_rfl) rfl) _
      fun _ _ h => mix_id_lt t squeeze_lt_innerRadial h)) fun t =>
        inBeside_inertTo_zero _ _ _ _ (inSeparated_radial _ squeeze_lt_innerRadial _ _)
  have hd : ∀ t, P (dotBesidePath S' t) := fun t => h (unitInterval.symm t)
  exact trans_prop P (trans_prop P (fun t => hd (unitInterval.symm t)) fun t =>
    (congrArg (· ≫ _) (discBeside_glueInBesideSurface S' _)).trans
      (inBeside_inertTo_zero _ _ _ _ _)) hd t

theorem inTurnBeside_inertTo_one (t : I) :
    inTurnBeside S' t ≫ inertTo (markedPair (unmarked S') markedPlane) (1 : Fin 2) =
      (keepLastTwo (unmarked S') MarkedPointSurface.plane markedPlane ≫
        crossHom MarkedPointSurface.plane markedPlane) ≫ dotLoopPath t := by
  let R := fun (F : markedTriple (unmarked S') MarkedPointSurface.plane markedPlane ⟶
      markedPair (unmarked S') markedPlane)
      (G : markedPair markedPlane MarkedPointSurface.plane ⟶ markedOne markedPlane) =>
    F ≫ inertTo (markedPair (unmarked S') markedPlane) (1 : Fin 2) =
      (keepLastTwo (unmarked S') MarkedPointSurface.plane markedPlane ≫
        crossHom MarkedPointSurface.plane markedPlane) ≫ G
  have h : ∀ t, R (((dotPushBeside (unmarked S')).trans (dotSpreadBeside _)) t)
      ((dotPushPath.trans dotSpreadPath) t) :=
    trans_rel R (fun t => inBeside_inertTo_one _ _ _ _ (inSeparated_attachSector.radial
      (isInward_range_planeProd (squeeze_of_nonpos le_rfl) rfl) _
      fun _ _ h => mix_id_lt t squeeze_lt_innerRadial h)) fun t =>
        inBeside_inertTo_one _ _ _ _ (inSeparated_radial _ squeeze_lt_innerRadial _ _)
  have hd : ∀ t, R (dotBesidePath S' t) (dotPath t) := fun t => h (unitInterval.symm t)
  exact trans_rel R (trans_rel R (fun t => hd (unitInterval.symm t)) fun t =>
    ((congrArg (· ≫ _) (discBeside_glueInBesideSurface S' _)).trans
      (inBeside_inertTo_one _ _ _ _ _)).trans
        (congrArg (_ ≫ ·) (pairMap_inHom _ _ _ _ inSeparated_glueIn).symm)) hd t

variable {k : Type w} [Field k] {𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrTensor.PrOp.{w} k}
  (h : 𝔾 ≫ PrTensor.PrOp.proj k = (Mkd2Op.{w + 1}).2)
  (hG : IsSymMonFunctor (Mkd2Op.{w + 1}).2 (PrTensor.PrOp.proj k) 𝔾)
  (β : Path planesMulHom.{w + 1}
    (crossHom MarkedPointSurface.plane MarkedPointSurface.plane ≫ planesMulHom))

/-- The site at the marked point, with its isotopies. -/
abbrev muInSite : AttachSite (planeOperations h hG β) :=
  markedInSite h hG β dotAssocPath dotUnitPath dotLoopPath

/-- The site at the puncture, with its isotopies. -/
abbrev muOutSite : AttachSite (planeOperations h hG β) :=
  markedOutSite h hG β hr (insAssocPath hr) (insUnitPath hr) (insLoopPath hr)

/-- **The shift** from the marked point to the puncture. -/
def markedMuSite : ShiftSite (muOutSite hr h hG β) (muInSite h hG β) where
  target := ⟨markedOne (ofChart e), trivial⟩
  both := ⟨markedPair (unmarked S') markedPlane, trivial⟩
  pairBoth := pairPairing h hG (unmarked S') markedPlane
  glue := glueMu hr
  source := ⟨markedTriple (unmarked S') MarkedPointSurface.plane markedPlane, trivial⟩
  split := triplePairing h hG (unmarked S') MarkedPointSurface.plane markedPlane
  outMap := insBeside hr markedPlane
  outMap_fst := outBeside_inertTo_zero hr _ _ _ _
  outMap_snd := outBeside_inertTo_one hr _ _ _ _
  inDisc := keepLastTwo (unmarked S') MarkedPointSurface.plane markedPlane ≫
    crossHom MarkedPointSurface.plane markedPlane
  inDisc_fst := (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (crossHom_inertTo_zero _ _)).trans (keepLastTwo_inertTo_one _ _ _))
  inDisc_snd := (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (crossHom_inertTo_one _ _)).trans
      ((keepLastTwo_inertTo_zero _ _ _).trans (keepFirstTwo_inertTo_one _ _ _).symm))
  inMap := dotBeside (unmarked S')
  inMap_fst := inBeside_inertTo_zero _ _ _ _ _
  inMap_snd := inBeside_inertTo_one _ _ _ _ _
  shiftPath := muShiftPath hr

/-- The shift carries the loop at the marked point to the loop at the puncture. -/
def markedMuLoopPaths : (markedMuSite hr h hG β).LoopPaths where
  outLoop := outTurnBeside hr
  outLoop_fst := outTurnBeside_inertTo_zero hr
  outLoop_snd := outTurnBeside_inertTo_one hr
  inLoop := inTurnBeside S'
  inLoop_fst := inTurnBeside_inertTo_zero
  inLoop_snd := inTurnBeside_inertTo_one
  homotopic := muShiftPath_loop hr

end FactorizationHomology.Bridge

end
