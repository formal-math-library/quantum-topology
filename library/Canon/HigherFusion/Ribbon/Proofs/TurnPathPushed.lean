import Canon.HigherFusion.Ribbon.Proofs.SectionTurns
import Canon.Lemmas.HigherFusion.Ribbon.SectionPostcomp

/-!
# The paths of the turns in pushed sections

A strict map of the diagrams of values carries the isomorphisms between vertices of a pseudosection
to those of the pushed one, and so the paths of the turns to those of the pushed one.

## Main results

* `HigherFusion.PseudoSection.edge_postcomp`, `HigherFusion.GapTurning.path_postcomp`.
-/

universe v u

open CategoryTheory Opposite HigherBord

noncomputable section

namespace HigherFusion

namespace PseudoSection

variable {P : BoxCellᵒᵖ ⥤ Type} {M M' : (Fin 3 → SimplexCategory)ᵒᵖ ⥤ Cat.{v, u}} (η : M ⟶ M')
  (φ : PseudoSection P (indexed M)) {e : BoxCell}

/-- The pushed section reads moves of parameters as the images. -/
theorem read_postcomp {a b : ParamElement e P} (f : a ⟶ b) :
    Conjugate (((postcomp (Functor.whiskerLeft BoxCell.toIndex.op η)).obj φ).read.map f)
      ((η.app (op (BoxCell.toIndex.obj e))).toFunctor.map (φ.read.map f)) := by
  let F := (η.app (op (BoxCell.toIndex.obj e))).toFunctor
  refine Conjugate.trans ?_ (Conjugate.of_eq (F.map_comp _ _).symm)
  refine Conjugate.comp ?_ (Conjugate.of_eq (eqToHom_map F _).symm)
  refine Conjugate.trans ?_ (Conjugate.of_eq (F.map_comp _ _).symm)
  have conjugate_eqToHom_left : ∀ {C : Cat.{v, u}} {x y z : C} (p : x = y) (f : y ⟶ z),
      Conjugate (eqToHom p ≫ f) f := fun p f =>
    ⟨p, rfl, (congrArg (eqToHom p ≫ ·) (Category.comp_id f)).symm⟩
  exact ((conjugate_eqToHom_left _ _).trans (conjugate_eqToHom_left
    (map_obj_app_obj (Functor.whiskerLeft BoxCell.toIndex.op η)
      (paramOp a.param b.param f.reparam f.param_eq).op _) _)).trans
    (((Conjugate.of_eq (congrArg (· ≫ _) (eqToHom_map F _))).trans
      (conjugate_eqToHom_left _ _)).symm)

/-- A morphism conjugate to the image of an isomorphism has the image of the inverse as inverse. -/
theorem conjugate_inv_map {C D : Type*} [Category C] [Category D] (F : C ⥤ D) {x y : C}
    {g : x ⟶ y}
    [IsIso g] {x' y' : D} {f : x' ⟶ y'} [IsIso f] (h : Conjugate f (F.map g)) :
    Conjugate (inv f) (F.map (inv g)) := by
  obtain ⟨p, q, rfl⟩ := h
  subst p q
  simp [Conjugate.refl]

/-- **The isomorphisms between vertices of the pushed section are the images.** -/
theorem edge_postcomp (a : ParamElement e P) (i j : Fin (a.dim + 1)) :
    Conjugate (((postcomp (Functor.whiskerLeft BoxCell.toIndex.op η)).obj φ).edge a i j).hom
      ((η.app (op (BoxCell.toIndex.obj e))).toFunctor.map (φ.edge a i j).hom) := by
  let F := (η.app (op (BoxCell.toIndex.obj e))).toFunctor
  let ψ := (postcomp (Functor.whiskerLeft BoxCell.toIndex.op η)).obj φ
  have hi := φ.isIso_read_map (a.vertexHom i)
  have hi' := ψ.isIso_read_map (a.vertexHom i)
  refine Conjugate.trans ?_ (Conjugate.of_eq (F.map_comp _ _).symm)
  refine Conjugate.comp ?_ (read_postcomp η φ (a.vertexHom j))
  exact conjugate_inv_map F (read_postcomp η φ (a.vertexHom i))

end PseudoSection

namespace GapTurning

variable {P : BoxCellᵒᵖ ⥤ Type} (T : GapTurning P)
  {M M' : (Fin 3 → SimplexCategory)ᵒᵖ ⥤ Cat.{v, u}} (η : M ⟶ M')
  (φ : PseudoSection P (indexed M)) {e : BoxCell}

/-- **The paths commute with maps of the diagrams of values.** -/
theorem path_postcomp (he : HasOneGap e) (i : Fin (e.cell.dim + 1))
    (x : P.obj (op (e.param (OrderHom.const (Fin 1) i)))) :
    Conjugate
      (T.path ((PseudoSection.postcomp (Functor.whiskerLeft BoxCell.toIndex.op η)).obj φ) he i
        x).hom
      ((η.app (op (BoxCell.toIndex.obj e))).toFunctor.map (T.path φ he i x).hom) :=
  ((T.path_conjugate_edge _ he i x).trans
    (PseudoSection.edge_postcomp η φ (T.turn he i x) (0 : Fin 2) (1 : Fin 2))).trans
      (Conjugate.map _ (T.path_conjugate_edge φ he i x)).symm

end GapTurning

end HigherFusion

end
