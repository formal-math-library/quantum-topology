import Canon.HigherFusion.Ribbon.Proofs.FramedReading
import Canon.HigherFusion.Ribbon.Proofs.TransportHom

/-!
# Lifts of loops of frames to sections on framed pictures

A loop of frames acts on the framed pictures into a cell.  A lift of it to a section is a morphism
to the restriction along this action that is the transport along the loop wherever the section
agrees with a twisted section on all pictures.

## Main definitions

* `HigherFusion.framedLoopMap`, `HigherFusion.framedMap`: the maps of framed pictures.
* `HigherFusion.IsLoopLift`: the lifts.
* `HigherFusion.HasLoopLift`: their existence.
-/

open CategoryTheory MonoidalCategory Opposite HigherBord HigherCat

noncomputable section

namespace HigherFusion

/-- A constant family of loops is one of loops. -/
theorem FramePath.constFamily_rot {η : FramePath 0} (hη : η.rot = 1) (n : ℕ) :
    (η.constFamily n).rot = 1 :=
  congrArg (fun r : C(ExtSimplex 0, Matrix.rotationGroup 3) => r.comp
    ⟨ExtSimplex.map (OrderHom.const (Fin (n + 1)) (0 : Fin 1)), ExtSimplex.continuous_map _⟩) hη

/-- A loop of frames put in front of all framed pictures into a cell. -/
def framedLoopMap (η : FramePath 0) (hη : η.rot = 1) (X : FramedPictureCell) :
    framedSet X ⟶ framedSet X where
  app d := ↾fun x => ULift.up (FramePath.loopPicture
    (J := FramedPictureCell.mk d.unop.cell) (η.constFamily _) (FramePath.constFamily_rot hη _) ≫
      x.down.unop).op
  naturality d d' f := by
    ext x
    exact (ULift.ext _ _ (congrArg Quiver.Hom.op (Subtype.ext
      (η.toPicture_comp_constFamily f.unop x.down.unop.1)))).symm

/-- Forgetting the frames carries the action of a loop to that of the path. -/
theorem framedLoopMap_comp_framedInclusion (η : FramePath 0) (hη : η.rot = 1)
    (X : FramedPictureCell) :
    framedLoopMap η hη X ≫ framedInclusion X =
      framedInclusion X ≫ rotateMap η (FramedPictureCell.incl.obj X) :=
  rfl

/-- The loops along a product act as the one and then the other. -/
theorem framedLoopMap_comp {p q : FramePath 0} (hp : p.rot = 1) (hq : q.rot = 1)
    (hqp : (q * p).rot = 1) (X : FramedPictureCell) :
    framedLoopMap q hq X ≫ framedLoopMap p hp X = framedLoopMap (q * p) hqp X := by
  ext d x
  exact ULift.ext _ _ (congrArg Quiver.Hom.op (Subtype.ext ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ x.down.unop.1) (FramePath.picture_comp (J := d.unop.cell)
      (p.constFamily _) (q.constFamily _))))))

/-- The constant loop acts trivially. -/
theorem framedLoopMap_one (h : (1 : FramePath 0).rot = 1) (X : FramedPictureCell) :
    framedLoopMap 1 h X = 𝟙 _ := by
  ext d x
  exact ULift.ext _ _ (congrArg Quiver.Hom.op (Subtype.ext
    ((congrArg (· ≫ x.down.unop.1) (FramePath.picture_one (J := d.unop.cell))).trans
      (Category.id_comp _))))

/-- A framed picture carries the framed pictures into its source to those into its target. -/
def framedMap {X Y : FramedPictureCell} (g : Y ⟶ X) : framedSet Y ⟶ framedSet X :=
  Functor.whiskerLeft BoxCell.toFramed.op (corepresented.map.{0} g.op)

/-- The actions of loops commute with framed pictures. -/
theorem framedLoopMap_comp_framedMap {X Y : FramedPictureCell} (g : Y ⟶ X) (η : FramePath 0)
    (hη : η.rot = 1) : framedLoopMap η hη Y ≫ framedMap g = framedMap g ≫ framedLoopMap η hη X := by
  ext d x
  exact ULift.ext _ _ (congrArg Quiver.Hom.op (Category.assoc _ _ _))

variable {E : Type} [SmallCategory E] [MonoidalCategory E] [BraidedCategory E] (θ : 𝟭 E ≅ 𝟭 E)
  {X : FramedPictureCell} (σ : PseudoSection (framedSet X) (cellGroupoids E))

/-- A morphism to the restriction along the action of a loop lifts it when it is the transport
along the loop through every morphism from a twisted section. -/
def IsLoopLift (η : FramePath 0) (hη : η.rot = 1)
    (F : σ ⟶ (PseudoSection.precomp (framedLoopMap η hη X)).obj σ) : Prop :=
  ∀ ⦃Y : FramedPictureCell⦄ (g : Y ⟶ X)
    (ψ : TwistedSection θ (FramedPictureCell.incl.obj Y))
    (β : (framedShift Y).obj ψ.obj ⟶ (PseudoSection.precomp (framedMap g)).obj σ)
    {e : BoxCell} (k : Fin (e.cell.dim + 1))
    (x : (framedSet Y).obj (op (e.param (OrderHom.const (Fin 1) k)))),
    Conjugate
      (PseudoSection.Hom.app (ψ.obj.transportHom η) ((framedInclusion Y).app _ x) ≫
        PseudoSection.Hom.app β ((framedLoopMap η hη Y).app _ x))
      (PseudoSection.Hom.app β x ≫ PseudoSection.Hom.app F ((framedMap g).app _ x))

/-- The loop has a lift. -/
def HasLoopLift (η : FramePath 0) : Prop :=
  ∀ hη : η.rot = 1, ∃ F, IsLoopLift θ σ η hη F

end HigherFusion

end
