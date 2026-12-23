/-
The extension to unions of marked and unmarked planes sends the morphisms that keep one member to
projections.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Families.Pieces.Marked
import Canon.Bridge.Proofs.FactorizationHomology.Families.Pieces.Selections
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedProjections

/-!
# Projections in the extension to unions of marked and unmarked planes

The planes over the morphism that keeps one member of a family are selected planes of the same
kinds, so data that read selections as selections extend to data that send these morphisms to
projections.

* `PiecesPseudo.toMarkedPseudo_hasMarkedProjections`: the extension has projections.
-/

open CategoryTheory InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge

universe w

open PrTensor PrTensor.PrOp.Fam MarkedPointSurface FamPseudoOn

variable (D : coveringClass.{w + 1}.In MarkedPointSurface.IsDiskUnion) (i : Fin D.1.fam.1)

/-- The family of one member of a family of unions of marked and unmarked planes. -/
abbrev markedMemberFam : coveringClass.{w + 1}.In MarkedPointSurface.IsDiskUnion :=
  discSingle (discMember D i)

/-- The planes of a member, among those of its family. -/
def markedMemberPlane (b : Fin (markedCutting.flatCard (markedMemberFam D i))) :
    Fin (markedCutting.flatCard D) :=
  markedCutting.place D ⟨i, ((markedCutting.place (markedMemberFam D i)).symm b).2⟩

theorem markedMemberPlane_place (a : Fin (markedCutting.memberCard D i)) :
    markedMemberPlane D i (markedCutting.place (markedMemberFam D i) ⟨(0 : Fin 1), a⟩) =
      markedCutting.place D ⟨i, a⟩ :=
  congrArg (fun p : Σ j, Fin (markedCutting.memberCard (markedMemberFam D i) j) =>
      markedCutting.place D ⟨i, p.2⟩)
    ((markedCutting.place (markedMemberFam D i)).symm_apply_apply ⟨(0 : Fin 1), a⟩)

/-- A plane of a member has its kind in either family. -/
theorem flatColour_markedMemberPlane
    (b : Fin (markedCutting.flatCard (markedMemberFam D i))) :
    markedCutting.flatColour D (markedMemberPlane D i b) =
      markedCutting.flatColour (markedMemberFam D i) b := by
  obtain ⟨⟨j, a⟩, rfl⟩ := (markedCutting.place (markedMemberFam D i)).surjective b
  obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  exact ((congrArg (markedCutting.flatColour D) (markedMemberPlane_place D i a)).trans
    (markedCutting.flatColour_place D i a)).trans
      (markedCutting.flatColour_place (markedMemberFam D i) (0 : Fin 1) a).symm

/-- Over the morphism that keeps a member each plane of the member stays. -/
theorem lift_inertTo_place (a : Fin (markedCutting.memberCard D i)) :
    (isSeparated_markedCutting.lift (X := D) (Y := markedMemberFam D i) (inertTo D.1 i)).1.1
        (markedCutting.place D ⟨i, a⟩) =
      Sum.inr ⟨markedCutting.place (markedMemberFam D i) ⟨(0 : Fin 1), a⟩,
        eqToHom (congrArg markedPiece ((markedCutting.flatColour_place D i a).trans
          (markedCutting.flatColour_place (markedMemberFam D i) (0 : Fin 1) a).symm))⟩ := by
  have hii : Fam.Hom.index (inertTo D.1 i).1 i = some (0 : Fin 1) := index_inertTo_eq_some.2 rfl
  have hF : (isSeparated_markedCutting.unionHom D ≫ inertTo D.1 i).1.1
        (markedCutting.place D ⟨i, a⟩) =
      Sum.inr ⟨(0 : Fin 1), eqToHom (congrArg markedPiece (markedCutting.flatColour_place D i a)) ≫
        markedCutting.incl _ (D.2 i) a⟩ :=
    (Fam.compComponent_eq_inr_iff _ _ _ _).2 ⟨i, _, _, markedCutting.union_place D i a,
      slot_spec (inertTo D.1 i).1 hii, by
      rw [slot_inertTo]
      exact (Category.comp_id _)⟩
  refine (congrArg (isSeparated_markedCutting.toPieces (markedCutting.flatColour D)
    (markedMemberFam D i) (markedCutting.place D ⟨i, a⟩)) hF).trans ?_
  refine (isSeparated_markedCutting.toPieces_factor (markedCutting.flatColour D)
    (markedMemberFam D i) _ (0 : Fin 1) a _).trans ?_
  exact congrArg Sum.inr (congrArg (Sigma.mk _) (eqToHom_trans _ _))

/-- A morphism that is the identity of a plane is so at an equal plane. -/
theorem component_eq_of_eq {m n : ℕ} {c : Fin m → Bool} {d : Fin n → Bool}
    (f : coveringClass.{w + 1}.pieces markedPiece c ⟶ coveringClass.{w + 1}.pieces markedPiece d)
    {l l' : Fin m} (e : l' = l) {z : Fin n} (h : c l' = d z) (h' : c l = d z)
    (hf : f.1.1 l = Sum.inr ⟨z, eqToHom (congrArg markedPiece h')⟩) :
    f.1.1 l' = Sum.inr ⟨z, eqToHom (congrArg markedPiece h)⟩ := by
  subst e
  exact hf

/-- Over the morphism that keeps a member the planes are selected. -/
theorem lift_inertTo_selects :
    (∀ b, (isSeparated_markedCutting.lift (X := D) (Y := markedMemberFam D i)
        (inertTo D.1 i)).1.1 (markedMemberPlane D i b) =
      Sum.inr ⟨b, eqToHom (congrArg markedPiece (flatColour_markedMemberPlane D i b))⟩) ∧
    ∀ l b, Fam.Hom.index (isSeparated_markedCutting.lift (X := D) (Y := markedMemberFam D i)
      (inertTo D.1 i)).1 l = some b → l = markedMemberPlane D i b := by
  refine ⟨fun b => ?_, fun l b h => ?_⟩
  · obtain ⟨⟨j, a⟩, rfl⟩ := (markedCutting.place (markedMemberFam D i)).surjective b
    obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact component_eq_of_eq _ (markedMemberPlane_place D i a) (flatColour_markedMemberPlane D i _)
      ((markedCutting.flatColour_place D i a).trans
        (markedCutting.flatColour_place (markedMemberFam D i) (0 : Fin 1) a).symm)
      (lift_inertTo_place D i a)
  · obtain ⟨⟨j, a⟩, rfl⟩ := (markedCutting.place D).surjective l
    obtain rfl : j = i := by
      have e := isSeparated_markedCutting.index_lift (X := D) (Y := markedMemberFam D i)
        (inertTo D.1 i) (markedCutting.place D ⟨j, a⟩)
      rw [(markedCutting.place D).symm_apply_apply] at e
      exact index_inertTo_eq_some.1
        (((congrArg (Option.map _) h).symm.trans e).symm)
    have e := (Fam.Hom.index_of_eq_inr _ (lift_inertTo_place D j a)).symm.trans h
    rw [← Option.some_injective _ e]
    exact (markedMemberPlane_place D j a).symm

namespace PiecesPseudo

variable {k : Type w} [CommRing k] {A : Bool → Pr.{w, w, w+1} k}
  (V : PiecesPseudo k coveringClass.{w + 1} markedPiece.{w + 1} A)

/-- Selecting the planes of a member before its leg is the leg before the projection. -/
theorem selection_comp_markedLeg :
    (Functor.pi' fun b => Pi.eval
        (fun l => (piecesValue A (markedCutting.flatColour D)).cat l) (markedMemberPlane D i b) ⋙
          carrierCast (congrArg A (flatColour_markedMemberPlane D i b))) ⋙
      PrOp.Fam.Hom.functor (markedCutting.leg A (markedMemberFam D i)) =
    PrOp.Fam.Hom.functor (markedCutting.leg A D) ⋙
      PrOp.Fam.Hom.functor (PrOp.Fam.Hom.proj (V.toMarkedPseudo.obj D) i) :=
  Functor.pi_ext _ _ fun j => by
    obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    have e : Functor.pi' (fun a : Fin (markedCutting.memberCard D i) =>
          (Pi.eval (fun l => (piecesValue A (markedCutting.flatColour D)).cat l)
              (markedMemberPlane D i
                (markedCutting.place (markedMemberFam D i) ⟨(0 : Fin 1), a⟩)) ⋙
            carrierCast (congrArg A (flatColour_markedMemberPlane D i
              (markedCutting.place (markedMemberFam D i) ⟨(0 : Fin 1), a⟩)))) ⋙
          carrierCast (congrArg A
            (markedCutting.flatColour_place (markedMemberFam D i) (0 : Fin 1) a))) =
        Functor.pi' fun a : Fin (markedCutting.memberCard D i) =>
          Pi.eval (fun l => (piecesValue A (markedCutting.flatColour D)).cat l)
              (markedCutting.place D ⟨i, a⟩) ⋙
            carrierCast (congrArg A (markedCutting.flatColour_place D i a)) :=
      congrArg Functor.pi' (funext fun a =>
        eval_comp_carrierCast (A := A) (markedCutting.flatColour D)
          (markedMemberPlane_place D i a)
          (congrArg A (flatColour_markedMemberPlane D i
            (markedCutting.place (markedMemberFam D i) ⟨(0 : Fin 1), a⟩)))
          (congrArg A (markedCutting.flatColour_place (markedMemberFam D i) (0 : Fin 1) a))
          (congrArg A (markedCutting.flatColour_place D i a)))
    refine (congrArg ((Functor.pi' fun b => Pi.eval
        (fun l => (piecesValue A (markedCutting.flatColour D)).cat l) (markedMemberPlane D i b) ⋙
          carrierCast (congrArg A (flatColour_markedMemberPlane D i b))) ⋙ ·)
      (markedCutting.functor_leg_eval A (markedMemberFam D i) (0 : Fin 1))).trans ?_
    refine Eq.trans ?_ (markedCutting.functor_leg_eval A D i).symm
    refine (Functor.assoc _ _ _).symm.trans (congrArg
      (fun F => F ⋙ markedCutting.unionFunctor A (D.1.fam.2 i) (D.2 i)) ?_)
    refine Eq.trans ?_ e
    rfl

/-- **The extension of coherent data on families of marked and unmarked planes that read
selections as selections sends the morphisms that keep one member to projections.** -/
theorem toMarkedPseudo_hasMarkedProjections (hV : V.HasSelections) :
    V.toMarkedPseudo.HasMarkedProjections := fun D i => by
  let S := markedMemberFam D i
  let g : V.toMarkedPseudo.obj D ⟶ V.toMarkedPseudo.obj S :=
    (V.toMarkedPseudo.val D S).obj ⟨inertTo D.1 i⟩
  let g' : V.toMarkedPseudo.obj D ⟶ V.toMarkedPseudo.obj S :=
    PrOp.Fam.Hom.proj (V.toMarkedPseudo.obj D) i
  have hidx : PrOp.Fam.Hom.index g = PrOp.Fam.Hom.index g' :=
    (V.toMarkedPseudo.index_val (X := D) (Y := S) (inertTo D.1 i)).trans (funext fun l =>
      (congrFun (index_inertTo D.1 i) l).trans
        (PrOp.Fam.Hom.index_proj (V.toMarkedPseudo.obj D) i l).symm)
  let c : markedCutting.leg A D ≫ g ⟶
      (V.liftVal isSeparated_markedCutting D S).obj ⟨inertTo D.1 i⟩ ≫ markedCutting.leg A S :=
    V.extendCell isSeparated_markedCutting (X := D) (Y := S) (inertTo D.1 i)
  obtain ⟨e⟩ := hV _ (markedMemberPlane D i) (flatColour_markedMemberPlane D i)
    (lift_inertTo_selects D i).1 (lift_inertTo_selects D i).2
  let j : PrOp.Fam.Hom.functor (markedCutting.leg A D ≫ g) ≅
      PrOp.Fam.Hom.functor (markedCutting.leg A D ≫ g') :=
    c.1 ≪≫ Functor.isoWhiskerRight e (PrOp.Fam.Hom.functor (markedCutting.leg A S)) ≪≫
      eqToIso (V.selection_comp_markedLeg D i)
  obtain ⟨b, -⟩ := (markedCutting.isUniversalHom_leg A D).exists_cell hidx
    (cellOfIso (funext fun l => (PrOp.Fam.Hom.index_comp _ g l).trans
      ((congrArg _ hidx).trans (PrOp.Fam.Hom.index_comp _ g' l).symm)) j)
  exact ⟨Functor.isoWhiskerRight b.1 (V.toMarkedPseudo.discEval (discMember D i))⟩

end PiecesPseudo

end FactorizationHomology.Bridge

end
