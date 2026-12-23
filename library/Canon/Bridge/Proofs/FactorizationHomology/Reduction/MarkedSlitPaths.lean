/-
A disc in the slit carried to the two attachments, beside the other member.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedMuShift
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedRoundAttachments

/-!
# The slit in the marked surface glued

Beside the other member, the disc attached at either end is carried back to a disc in the slit,
glued. Through these paths the interchange of the two sides at that disc is the shift.

* `FactorizationHomology.Bridge.discBeside_inertTo`: a disc beside the two others, picked.
* `slitInBeside`, `slitOutBeside`: the paths; their two parts.
* `slitInBeside_trans_interchange`: the interchange at the slit is the shift.
-/

universe w

open CategoryTheory Set Topology InfinityCat InfinityCat.OperadicNerve
open scoped unitInterval

noncomputable section

namespace FactorizationHomology.Bridge

open FactorizationHomology.Surface MarkedPointSurface IncreasingMap DiskFunctor

variable {D D' : Surface.{w + 1} false}

/-- A disc beside two members that stay, picked. -/
theorem discBeside_inertTo (A C : MarkedPointSurface.{w + 1}) (g : D ⟶ D') :
    discBeside A C g ≫ inertTo (markedTriple A (unmarked D') C) (0 : Fin 3) =
        inertTo (markedTriple A (unmarked D) C) (0 : Fin 3) ∧
      discBeside A C g ≫ inertTo (markedTriple A (unmarked D') C) (1 : Fin 3) =
          inertTo (markedTriple A (unmarked D) C) (1 : Fin 3) ≫ unmarkedOne.map g ∧
        discBeside A C g ≫ inertTo (markedTriple A (unmarked D') C) (2 : Fin 3) =
          inertTo (markedTriple A (unmarked D) C) (2 : Fin 3) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (comp_inertTo (i := (0 : Fin 3)) (j := (0 : Fin 3)) (discBeside A C g) rfl
      (fun _ h => Option.some_injective _ h) ⟨𝟙 A, hits_id A⟩
      (slot_eq (discBeside A C g).1 (i := (0 : Fin 3)) (j := (0 : Fin 3)) rfl
        (f := 𝟙 A) rfl).symm).trans
          ((congrArg (_ ≫ ·) (coveredSingle.map_id ⟨A⟩)).trans (Category.comp_id _))
  · exact comp_inertTo (i := (1 : Fin 3)) (j := (1 : Fin 3)) (discBeside A C g) rfl
      (fun _ h => Option.some_injective _ h) _
      (slot_eq (discBeside A C g).1 (i := (1 : Fin 3)) (j := (1 : Fin 3)) rfl
        (f := unmarkedFunctor.map g) rfl).symm
  · exact (comp_inertTo (i := (2 : Fin 3)) (j := (2 : Fin 3)) (discBeside A C g) rfl
      (fun _ h => Option.some_injective _ h) ⟨𝟙 C, hits_id C⟩
      (slot_eq (discBeside A C g).1 (i := (2 : Fin 3)) (j := (2 : Fin 3)) rfl
        (f := 𝟙 C) rfl).symm).trans
          ((congrArg (_ ≫ ·) (coveredSingle.map_id ⟨C⟩)).trans (Category.comp_id _))

/-- Two paths back from one square: the second side conjugated is the first. -/
theorem homotopic_of_square {X : Type*} [TopologicalSpace X] {a b c d a' b' : X} (p : Path a b)
    (q : Path b a') (i : Path a c) (i' : Path b d) (p' : Path c d) {e : X} (s : Path d e)
    (q' : Path e b') (hsq : (p.trans i').Homotopic (i.trans p')) :
    ((p.trans q).symm.trans i).Homotopic
      (((q.symm.trans (i'.trans s)).trans q').trans ((p'.trans s).trans q').symm) := by
  rw [Path.trans_symm, Path.trans_symm, Path.trans_symm]
  refine Path.Homotopic.Quotient.exact ?_
  replace hsq := Path.Homotopic.Quotient.eq.2 hsq
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc] at hsq ⊢
  rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk q'),
    Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans,
    ← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk s),
    Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]
  refine congrArg ((Path.Homotopic.Quotient.mk q).symm.trans ·) ?_
  generalize Path.Homotopic.Quotient.mk p = P, Path.Homotopic.Quotient.mk i = J,
    Path.Homotopic.Quotient.mk i' = J', Path.Homotopic.Quotient.mk p' = P' at hsq ⊢
  rw [← Path.Homotopic.Quotient.refl_trans J', ← Path.Homotopic.Quotient.symm_trans P,
    Path.Homotopic.Quotient.trans_assoc P.symm, hsq, Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.trans_refl]

variable {S S' : Surface.{w + 1} false} {e : Surface.plane.{w + 1} false ⟶ S} {j : S' ⟶ S}
  (hr : range ((Surface.forget false).map j) =
    {(Surface.forget false).map e (ModelDisk.ofPlane 0)}ᶜ)

/-- The attached disc at the marked point, carried back to the slit, beside the punctured
surface. -/
def slitInBeside (S' : Surface.{w + 1} false) :
    Path (dotBeside (unmarked S')) (inDiscGlue (slitHom.{w + 1} 0)) :=
  ((slitEast.map (continuous_discGlue (glueInBesideSurface S'))).trans (dotBesidePath S')).symm

/-- The attached disc at the puncture, carried back to the slit, beside the marked plane. -/
def slitOutBeside : Path (insBeside hr markedPlane) (outDiscGlue hr (slitHom.{w + 1} 0)) :=
  ((slitWest.map (continuous_discGlue (glueOutBesideMarked hr))).trans (insBesidePath hr)).symm

theorem slitInBeside_inertTo_zero (t : I) :
    slitInBeside S' t ≫ inertTo (markedPair (unmarked S') markedPlane) (0 : Fin 2) =
      dotBeside (unmarked S') ≫ inertTo (markedPair (unmarked S') markedPlane) (0 : Fin 2) := by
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
  refine (trans_prop P (fun t => ?_) hd (unitInterval.symm t)).trans
    (inBeside_inertTo_zero _ _ _ _ _).symm
  exact (congrArg (· ≫ _) (discBeside_glueInBesideSurface S' _)).trans
    (inBeside_inertTo_zero _ _ _ _ _)

theorem slitInBeside_inertTo_one (t : I) :
    slitInBeside S' t ≫ inertTo (markedPair (unmarked S') markedPlane) (1 : Fin 2) =
      (keepLastTwo (unmarked S') MarkedPointSurface.plane markedPlane ≫
        crossHom MarkedPointSurface.plane markedPlane) ≫ inSlitPath.symm t := by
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
  refine trans_rel R (p' := slitEast.map (continuous_besideGlue markedPlane glueIn))
    (fun t => ?_) hd (unitInterval.symm t)
  exact ((congrArg (· ≫ _) (discBeside_glueInBesideSurface S' _)).trans
    (inBeside_inertTo_one _ _ _ _ _)).trans
      (congrArg (_ ≫ ·) (pairMap_inHom _ _ _ _ inSeparated_glueIn).symm)

theorem slitOutBeside_inertTo_zero (t : I) :
    slitOutBeside hr t ≫ inertTo (markedPair (unmarked S') markedPlane) (0 : Fin 2) =
      keepFirstTwo (unmarked S') MarkedPointSurface.plane markedPlane ≫
        (outSlitPath hr).symm t := by
  let R := fun (F : markedTriple (unmarked S') MarkedPointSurface.plane markedPlane ⟶
      markedPair (unmarked S') markedPlane)
      (G : markedPair (unmarked S') MarkedPointSurface.plane ⟶ markedOne (unmarked S')) =>
    F ≫ inertTo (markedPair (unmarked S') markedPlane) (0 : Fin 2) =
      keepFirstTwo (unmarked S') MarkedPointSurface.plane markedPlane ≫ G
  refine trans_rel R (p' := slitWest.map (continuous_besideGlue (unmarked S') (glueOut hr)))
    (q' := insPath hr) (fun t => ?_)
    (fun t => outBeside_inertTo_zero hr _ _ _ (outSeparated_insPath _)) (unitInterval.symm t)
  exact ((congrArg (· ≫ _) (discBeside_glueOutBesideMarked hr _)).trans
    (outBeside_inertTo_zero hr _ _ _ _)).trans
      (congrArg (_ ≫ ·) (pairMap_outHom hr _ _ _ outSeparated_glueOut).symm)

theorem slitOutBeside_inertTo_one (t : I) :
    slitOutBeside hr t ≫ inertTo (markedPair (unmarked S') markedPlane) (1 : Fin 2) =
      insBeside hr markedPlane ≫ inertTo (markedPair (unmarked S') markedPlane) (1 : Fin 2) := by
  let P := fun F : markedTriple (unmarked S') MarkedPointSurface.plane markedPlane ⟶
      markedPair (unmarked S') markedPlane =>
    F ≫ inertTo (markedPair (unmarked S') markedPlane) (1 : Fin 2) =
      inertTo (markedTriple (unmarked S') MarkedPointSurface.plane markedPlane) (2 : Fin 3)
  refine (trans_prop P (fun t => ?_)
    (fun t => outBeside_inertTo_one hr _ _ _ (outSeparated_insPath _)) (unitInterval.symm t)).trans
      (outBeside_inertTo_one hr _ _ _ _).symm
  exact (congrArg (· ≫ _) (discBeside_glueOutBesideMarked hr _)).trans
    (outBeside_inertTo_one hr _ _ _ _)

/-- **Through the two paths the interchange at the slit is the shift.** -/
theorem slitInBeside_trans_interchange :
    (((slitInBeside S').map (muGlue hr).continuous).trans
        (interchangeAt hr (slitHom.{w + 1} 0))).Homotopic
      ((muShiftPath hr).trans ((slitOutBeside hr).map (muGlue hr).continuous)) := by
  have hsq : (((slitEast.map (continuous_discGlue (glueInBesideSurface S'))).map
        (muGlue hr).continuous).trans (interchangeAt hr attachSector)).Homotopic
      ((interchangeAt hr (slitHom.{w + 1} 0)).trans
        ((slitEast.map (continuous_discGlue (glueOutBesideMarked hr))).map
          (muGlue hr).continuous)) :=
    Canon.trans_homotopic_trans_of_square
      ⟨fun p => discBeside (unmarked S') markedPlane (slitEast p.1) ≫
          (interchangePath hr).symm p.2,
        (coveringClass.continuous_comp _ _ _).comp (((continuous_discBeside _ _).comp
          (slitEast.continuous.comp continuous_fst)).prodMk
            ((interchangePath hr).symm.continuous.comp continuous_snd))⟩
      _ _ _ _
      (fun _ => (Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (interchangePath hr).symm.source.symm))
      (fun _ => (Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (interchangePath hr).symm.target.symm))
      (fun s => congrArg (fun f => discBeside (unmarked S') markedPlane f ≫
        (interchangePath hr).symm s) slitEast.source.symm)
      (fun s => congrArg (fun f => discBeside (unmarked S') markedPlane f ≫
        (interchangePath hr).symm s) slitEast.target.symm)
  simp only [slitInBeside, slitOutBeside, muShiftPath, slitWest, Path.map_trans, ← Path.map_symm]
  exact homotopic_of_square _ _ _ _ _ _ _ hsq

end FactorizationHomology.Bridge

end
