import Canon.HigherFusion.Ribbon.Proofs.TransportCocycle

/-!
# Sections on pictures read on framed pictures

A pseudosection on all pictures restricts to the framed ones.  A morphism of the restrictions
commutes with the isomorphisms between vertices of framed pictures.

## Main definitions

* `HigherFusion.framedInclusion X`: the framed pictures among the pictures.
* `HigherFusion.framedShift`: restriction to framed pictures.
* `HigherFusion.ParamElement.forgetFrame`: a framed element as an element.
* `HigherFusion.ParamElement.rotateLoop`: a framed element after a family of loops.

## Main results

* `HigherFusion.PseudoSection.edge_framedApp`
-/

universe v u

open CategoryTheory Opposite HigherBord HigherCat

noncomputable section

namespace HigherFusion

/-- The framed pictures into a cell among all pictures. -/
def framedInclusion (X : FramedPictureCell) :
    framedSet X ⟶ pictureSet (FramedPictureCell.incl.obj X) where
  app d := ↾fun x => ULift.up (FramedPictureCell.incl.map x.down.unop).op
  naturality d d' f := by
    ext x
    rfl

/-- Restriction of pseudosections to framed pictures. -/
abbrev framedShift {M : (Fin 3 → SimplexCategory)ᵒᵖ ⥤ Cat.{v, u}} (X : FramedPictureCell) :
    PseudoSection (pictureSet (FramedPictureCell.incl.obj X)) (indexed M) ⥤
      PseudoSection (framedSet X) (indexed M) :=
  PseudoSection.precomp (framedInclusion X)

/-- A framed picture out of a restriction of a cell. -/
abbrev FramedElement (e : BoxCell) (X : FramedPictureCell) : Type :=
  ParamElement e (framedSet X)

namespace ParamElement

variable {e : BoxCell} {X : FramedPictureCell}

/-- A framed element as an element. -/
abbrev forgetFrame (a : FramedElement e X) : ParamPicture e (FramedPictureCell.incl.obj X) :=
  ⟨a.dim, a.param, (framedInclusion X).app _ a.element⟩

/-- An arrow of framed elements as an arrow. -/
abbrev forgetFrameHom {a b : FramedElement e X} (f : a ⟶ b) : a.forgetFrame ⟶ b.forgetFrame :=
  ⟨f.reparam, f.param_eq, congrArg ((framedInclusion X).app (op (e.param b.param))) f.element_eq⟩

/-- A framed picture after a family of loops of frames. -/
abbrev rotateLoop (a : FramedElement e X) (H : FramePath a.dim) (h : H.rot = 1) :
    FramedElement e X :=
  ⟨a.dim, a.param, ULift.up
    (FramePath.loopPicture (J := FramedPictureCell.mk (e.cell.restrictParam a.param)) H h ≫
      a.element.down.unop).op⟩

end ParamElement

namespace PseudoSection

variable {M : (Fin 3 → SimplexCategory)ᵒᵖ ⥤ Cat.{v, u}} {X : FramedPictureCell}
  {φ ψ : PseudoSection (pictureSet (FramedPictureCell.incl.obj X)) (indexed M)} {e : BoxCell}

/-- The restriction reads framed elements as the section does. -/
theorem read_restrictFramed {a b : FramedElement e X} (f : a ⟶ b) :
    ((framedShift X).obj φ).read.map f = φ.read.map (ParamElement.forgetFrameHom f) := by
  have key : ∀ (q : (framedSet X).obj (op (e.param b.param)))
      (hq : (framedSet X).map (paramOp a.param b.param f.reparam f.param_eq).op a.element = q),
      ((framedShift X).obj φ).paramHom f.reparam f.param_eq a.element ≫
          eqToHom (congrArg _ hq) =
        φ.paramHom f.reparam f.param_eq ((framedInclusion X).app _ a.element) ≫
          eqToHom (congrArg (φ.paramVal b.param) (congrArg ((framedInclusion X).app _) hq)) := by
    rintro q rfl
    exact congrArg (· ≫ _) (congrArg (eqToHom _ ≫ ·) (Category.comp_id _))
  exact key _ f.element_eq

/-- The morphism at a framed element of a morphism of restrictions. -/
abbrev framedApp (β : (framedShift X).obj φ ⟶ (framedShift X).obj ψ) (a : FramedElement e X) :
    φ.read.obj a.forgetFrame ⟶ ψ.read.obj a.forgetFrame :=
  (readHom β).app a

/-- A morphism of restrictions commutes with restriction along parameters. -/
theorem read_map_framedApp (β : (framedShift X).obj φ ⟶ (framedShift X).obj ψ)
    {a b : FramedElement e X} (f : a ⟶ b) :
    φ.read.map (ParamElement.forgetFrameHom f) ≫ framedApp β b =
      framedApp β a ≫ ψ.read.map (ParamElement.forgetFrameHom f) := by
  rw [← read_restrictFramed, ← read_restrictFramed]
  exact (readHom β).naturality f

/-- **It commutes with the isomorphisms between vertices.** -/
theorem edge_framedApp (β : (framedShift X).obj φ ⟶ (framedShift X).obj ψ)
    (a : FramedElement e X) (i j : Fin (a.dim + 1)) :
    (φ.edge a.forgetFrame i j).hom ≫ framedApp β (a.vertex j) =
      framedApp β (a.vertex i) ≫ (ψ.edge a.forgetFrame i j).hom := by
  have h := fun k => read_map_framedApp β (a.vertexHom k)
  change (inv (φ.read.map (ParamElement.forgetFrameHom (a.vertexHom i))) ≫
      φ.read.map (ParamElement.forgetFrameHom (a.vertexHom j))) ≫ framedApp β (a.vertex j) =
    framedApp β (a.vertex i) ≫ inv (ψ.read.map (ParamElement.forgetFrameHom (a.vertexHom i))) ≫
      ψ.read.map (ParamElement.forgetFrameHom (a.vertexHom j))
  rw [Category.assoc, h j, IsIso.inv_comp_eq, reassoc_of% h i]
  simp

end PseudoSection

end HigherFusion

end
