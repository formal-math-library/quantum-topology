/-
The extension to unions of planes sends the projections to members to projections.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Families.Pieces.PlanesComparison
import Canon.Bridge.Proofs.FactorizationHomology.Families.Squares

/-!
# Projections in the extension to unions of planes

The planes over the projection of a family to a member are selected planes, so data that read
selections as selections extend to data that send these projections to projections.

* `PlanesPseudo.hasProjections_toDiskPseudo`: the extension has projections.
-/

universe w

open CategoryTheory InfinityCat OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam FamPseudo

namespace PlanesPseudo

variable {k : Type w} [CommRing k] {A : Pr.{w, w, w+1} k} (V : PlanesPseudo A)

/-- The family of one member of a family of unions of planes. -/
abbrev memberFam (X : DiskFam.{w}) (i : Fin X.1.1) : DiskFam.{w} :=
  diskSingle ⟨X.1.2 i, X.2 i⟩

/-- The planes of a member, among those of its family. -/
def memberPlane (X : DiskFam.{w}) (i : Fin X.1.1)
    (b : Fin (diskCutting.flatCard (cutFam (memberFam X i)))) :
    Fin (diskCutting.flatCard (cutFam X)) :=
  diskCutting.place (cutFam X) ⟨i, ((diskCutting.place (cutFam (memberFam X i))).symm b).2⟩

theorem memberPlane_place (X : DiskFam.{w}) (i : Fin X.1.1)
    (a : Fin (diskCutting.memberCard (cutFam X) i)) :
    memberPlane X i (diskCutting.place (cutFam (memberFam X i)) ⟨(0 : Fin 1), a⟩) =
      diskCutting.place (cutFam X) ⟨i, a⟩ :=
  congrArg (fun p : Σ j, Fin (diskCutting.memberCard (cutFam (memberFam X i)) j) =>
      diskCutting.place (cutFam X) ⟨i, p.2⟩)
    ((diskCutting.place (cutFam (memberFam X i))).symm_apply_apply ⟨(0 : Fin 1), a⟩)

/-- Over the projection to a member each plane of the member stays. -/
theorem cutLift_inertHom_place (X : DiskFam.{w}) (i : Fin X.1.1)
    (a : Fin (diskCutting.memberCard (cutFam X) i)) :
    (cutLift (Y := memberFam X i) (inertHom X.1 i)).1 (diskCutting.place (cutFam X) ⟨i, a⟩) =
      Sum.inr ⟨diskCutting.place (cutFam (memberFam X i)) ⟨(0 : Fin 1), a⟩,
        𝟙 (Surface.plane.{w + 1} false)⟩ := by
  have hF : (cutUnion X ≫ inertHom X.1 i).1 (diskCutting.place (cutFam X) ⟨i, a⟩) =
      Sum.inr ⟨(0 : Fin 1), 𝟙 (Surface.plane.{w + 1} false) ≫
        diskCutting.incl _ (X.2 i) a⟩ :=
    (Fam.compComponent_eq_inr_iff _ _ _ _).2 ⟨i, _, _, diskCutting.union_place (cutFam X) i a,
      slot_spec (inertHom X.1 i) (index_inertHom_self X.1 i), by
      rw [slot_inertHom]
      exact (Category.comp_id _)⟩
  refine (congrArg (isSeparated_diskCutting.toPieces (diskCutting.flatColour (cutFam X))
    (cutFam (memberFam X i)) (diskCutting.place (cutFam X) ⟨i, a⟩)) hF).trans ?_
  refine (isSeparated_diskCutting.toPieces_factor (diskCutting.flatColour (cutFam X))
    (cutFam (memberFam X i)) _ (0 : Fin 1) a (𝟙 _)).trans ?_
  exact congrArg Sum.inr (congrArg (Sigma.mk _) (Category.id_comp _))

/-- Over the projection to a member the planes are selected. -/
theorem cutLift_inertHom_selects (X : DiskFam.{w}) (i : Fin X.1.1) :
    (∀ b, (cutLift (Y := memberFam X i) (inertHom X.1 i)).1 (memberPlane X i b) =
      Sum.inr ⟨b, 𝟙 (Surface.plane.{w + 1} false)⟩) ∧
    ∀ l b, OperadicNerve.Fam.Hom.index (cutLift (Y := memberFam X i) (inertHom X.1 i)) l = some b →
      l = memberPlane X i b := by
  refine ⟨fun b => ?_, fun l b h => ?_⟩
  · obtain ⟨⟨j, a⟩, rfl⟩ := (diskCutting.place (cutFam (memberFam X i))).surjective b
    obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rw [memberPlane_place]
    exact cutLift_inertHom_place X i a
  · obtain ⟨⟨j, a⟩, rfl⟩ := (diskCutting.place (cutFam X)).surjective l
    obtain rfl : j = i := by
      have e := isSeparated_diskCutting.index_lift (X := cutFam X) (Y := cutFam (memberFam X i))
        ⟨inertHom X.1 i, trivial⟩ (diskCutting.place (cutFam X) ⟨j, a⟩)
      rw [(diskCutting.place (cutFam X)).symm_apply_apply] at e
      by_contra hne
      have e' := ((congrArg (Option.map _) h).symm.trans e).trans
        ((congrFun (index_inertHom X.1 i) j).trans (if_neg hne))
      exact Option.some_ne_none _ e'
    have e := (OperadicNerve.Fam.Hom.index_of_eq_inr _ (cutLift_inertHom_place X j a)).symm.trans h
    rw [← Option.some_injective _ e]
    exact (memberPlane_place X j a).symm

/-- Selecting the planes of a member before its leg is the leg before the projection. -/
theorem selection_comp_leg (X : DiskFam.{w}) (i : Fin X.1.1) :
    (Functor.pi' fun b => Pi.eval
        (fun l => (planesPower A (diskCutting.flatCard (cutFam X))).cat l) (memberPlane X i b)) ⋙
      PrOp.Fam.Hom.functor (diskCutting.leg (fun _ => A) (cutFam (memberFam X i))) =
    PrOp.Fam.Hom.functor (diskCutting.leg (fun _ => A) (cutFam X)) ⋙
      PrOp.Fam.Hom.functor (PrOp.Fam.Hom.proj (V.toDiskPseudo.obj X) i) :=
  Functor.pi_ext _ _ fun j => by
    obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    have e : Functor.pi' (fun a : Fin (diskCutting.card (X.1.2 i) (X.2 i)) => Pi.eval
          (fun _ : Fin (diskCutting.flatCard (cutFam X)) => A.carrier)
          (memberPlane X i (diskCutting.place (cutFam (memberFam X i)) ⟨(0 : Fin 1), a⟩))) =
        Functor.pi' fun a : Fin (diskCutting.card (X.1.2 i) (X.2 i)) => Pi.eval
          (fun _ : Fin (diskCutting.flatCard (cutFam X)) => A.carrier)
          (diskCutting.place (cutFam X) ⟨i, a⟩) :=
      congrArg Functor.pi' (funext fun a => congrArg
        (Pi.eval fun _ : Fin (diskCutting.flatCard (cutFam X)) => A.carrier)
        (memberPlane_place X i a))
    exact congrArg (fun F => F ⋙ diskCutting.unionFunctor (fun _ => A) (X.1.2 i) (X.2 i)) e

/-- The extension to unions of planes sends the projections to projections. -/
theorem hasProjections_toDiskPseudo (hV : V.HasSelections) :
    V.toDiskPseudo.HasProjections := fun X i => by
  let S := memberFam X i
  let g : V.toDiskPseudo.obj X ⟶ V.toDiskPseudo.obj S :=
    (V.toDiskPseudo.val X S).obj ⟨inertHom X.1 i⟩
  let g' : V.toDiskPseudo.obj X ⟶ V.toDiskPseudo.obj S :=
    PrOp.Fam.Hom.proj (V.toDiskPseudo.obj X) i
  have hidx : PrOp.Fam.Hom.index g = PrOp.Fam.Hom.index g' :=
    (V.toDiskPseudo.index_val (X := X) (Y := S) (inertHom X.1 i)).trans (funext fun l =>
      (congrFun (index_inertHom X.1 i) l).trans
        (PrOp.Fam.Hom.index_proj (V.toDiskPseudo.obj X) i l).symm)
  let c : V.legTo (X := X) rfl ≫ g ⟶
      (V.val _ _).obj ⟨cutLift (inertHom X.1 i)⟩ ≫ V.legTo (X := S) rfl :=
    V.cellTo (X := X) (Y := S) rfl rfl (inertHom X.1 i)
  obtain ⟨e⟩ := hV _ (memberPlane X i) (cutLift_inertHom_selects X i).1
    (cutLift_inertHom_selects X i).2
  let j : PrOp.Fam.Hom.functor (V.legTo (X := X) rfl ≫ g) ≅
      PrOp.Fam.Hom.functor (V.legTo (X := X) rfl ≫ g') :=
    c.1 ≪≫ Functor.isoWhiskerRight e
        (PrOp.Fam.Hom.functor (diskCutting.leg (fun _ => A) (cutFam S))) ≪≫
      eqToIso (V.selection_comp_leg X i)
  obtain ⟨b, -⟩ := (V.isUniversalHom_legTo (X := X) rfl).exists_cell hidx
    (cellOfIso (funext fun l => by rw [PrOp.Fam.Hom.index_comp, PrOp.Fam.Hom.index_comp, hidx]) j)
  exact ⟨Functor.isoWhiskerRight b.1 (V.toDiskPseudo.eval ⟨X.1.2 i, X.2 i⟩)⟩

end PlanesPseudo

end FactorizationHomology.Bridge

end
