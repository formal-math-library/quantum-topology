import Canon.HigherFusion.Ribbon.Proofs.LiftProbe
import Canon.HigherFusion.Ribbon.Proofs.TwistTransfer

/-!
# The value of a lift at the turn

A lift of the loop of one turn to a section on framed pictures is the transport along the turn
wherever the section agrees with a twisted one.  At the cell of one point it does so for every
picture, once the calculus holds there and every object is the value of a twisted section.  So at
the cell of one point the path of the turn is the twist and the lift.

## Main results

* `HigherFusion.IsLoopLift.map_turn_path`
-/

universe v u

open scoped Real

open CategoryTheory MonoidalCategory Opposite HigherBord HigherCat

noncomputable section

namespace HigherFusion

/-- The turn is a loop. -/
theorem turnForward_rot : turnForward.rot = 1 :=
  ContinuousMap.ext fun s => Subtype.ext (Subtype.ext (by
    change axisMatrix (2 * π) = 1
    simp [axisMatrix, ← Matrix.one_fin_three]))

section Paths

variable {M : (Fin 3 → SimplexCategory)ᵒᵖ ⥤ Cat.{v, u}} {X Y : FramedPictureCell} {e : BoxCell}

/-- The paths of framed turns in a restriction along a framed picture. -/
theorem path_precomp_framedMap (σ : PseudoSection (framedSet X) (indexed M)) (g : Y ⟶ X)
    (he : HasOneGap e) (i : Fin (e.cell.dim + 1))
    (x : (framedSet Y).obj (op (e.param (OrderHom.const (Fin 1) i)))) :
    Conjugate ((framedTurning Y).path ((PseudoSection.precomp (framedMap g)).obj σ) he i x).hom
      ((framedTurning X).path σ he i ((framedMap g).app _ x)).hom := by
  have h : ((framedTurning Y).turn he i x).mapAlong (framedMap g) =
      (framedTurning X).turn he i ((framedMap g).app _ x) :=
    congrArg (fun q => (⟨1, _, q⟩ : FramedElement e X))
      (ULift.ext _ _ (congrArg Quiver.Hom.op (Category.assoc _ _ _)))
  exact (((framedTurning Y).path_conjugate_edge _ he i x).trans
    ((σ.edge_precomp (framedMap g) _ _ _).trans (σ.edge_conjugate_congr h rfl rfl))).trans
      ((framedTurning X).path_conjugate_edge σ he i _).symm

variable {C : Type*} [Category C] (S : (indexed M).obj (op e) ⥤ C)
  [IsGroupoid ((indexed M).obj (op e))]

/-- A section that agrees with one whose framed path of the turn is `t` and the transport has as
path `t` and the morphism that agrees with the transport. -/
theorem map_path_of_agrees (t : 𝟭 C ≅ 𝟭 C) (he : HasOneGap e) (i : Fin (e.cell.dim + 1))
    {σ : PseudoSection (framedSet X) (indexed M)}
    (F : σ ⟶ (PseudoSection.precomp (turnShift X)).obj σ) (g : Y ⟶ X)
    {ψ : PseudoSection (pictureSet (FramedPictureCell.incl.obj Y)) (indexed M)}
    (β : (framedShift Y).obj ψ ⟶ (PseudoSection.precomp (framedMap g)).obj σ)
    (x : (framedSet Y).obj (op (e.param (OrderHom.const (Fin 1) i))))
    (y : (framedSet X).obj (op (e.param (OrderHom.const (Fin 1) i))))
    (hy : (framedMap g).app _ x = y)
    (hF : Conjugate
      (PseudoSection.Hom.app (ψ.transportHom turnForward) ((framedInclusion Y).app _ x) ≫
        PseudoSection.Hom.app β ((turnShift Y).app _ x))
      (PseudoSection.Hom.app β x ≫ PseudoSection.Hom.app F ((framedMap g).app _ x)))
    (ht : S.map ((framedTurning Y).path ((framedShift Y).obj ψ) he i x).hom =
      t.hom.app (S.obj (ψ.paramVal (OrderHom.const (Fin 1) i) ((framedInclusion Y).app _ x))) ≫
        S.map (PseudoSection.Hom.app (ψ.transportHom turnForward)
          (d := op (e.param (OrderHom.const (Fin 1) i))) ((framedInclusion Y).app _ x))) :
    S.map ((framedTurning X).path σ he i y).hom =
      t.hom.app (S.obj (σ.paramVal (OrderHom.const (Fin 1) i) y)) ≫
        S.map (PseudoSection.Hom.app F (d := op (e.param (OrderHom.const (Fin 1) i))) y) := by
  subst hy
  let β₀ := (PseudoSection.readHom β).app (GapTurning.point i x)
  have hq : (framedMap g).app _ ((turnShift Y).app _ x) =
      (turnShift X).app (op (e.param (OrderHom.const (Fin 1) i))) ((framedMap g).app _ x) :=
    ULift.ext _ _ (congrArg Quiver.Hom.op (Category.assoc _ _ _))
  let β₁ := (PseudoSection.readHom β).app (GapTurning.point i ((turnShift Y).app _ x)) ≫
    eqToHom (congrArg (σ.paramVal (OrderHom.const (Fin 1) i)) hq)
  let T : ((framedShift Y).obj ψ).paramVal (OrderHom.const (Fin 1) i) x ⟶
      ((framedShift Y).obj ψ).paramVal (OrderHom.const (Fin 1) i) ((turnShift Y).app _ x) :=
    PseudoSection.Hom.app (ψ.transportHom turnForward)
      (d := op (e.param (OrderHom.const (Fin 1) i))) ((framedInclusion Y).app _ x)
  have hp : ((framedTurning Y).path ((framedShift Y).obj ψ) he i x).hom ≫ β₁ =
      β₀ ≫ ((framedTurning X).path σ he i ((framedMap g).app _ x)).hom :=
    Conjugate.eq ((((Conjugate.refl _).comp (Conjugate.comp_eqToHom _ _)).trans
      (Conjugate.of_eq (GapTurning.path_naturality (framedTurning Y) _ β he i x))).trans
        ((Conjugate.refl _).comp (path_precomp_framedMap σ g he i x)))
  have hT : T ≫ β₁ = β₀ ≫ PseudoSection.Hom.app F
      (d := op (e.param (OrderHom.const (Fin 1) i))) ((framedMap g).app _ x) :=
    Conjugate.eq (((Conjugate.refl _).comp (Conjugate.comp_eqToHom _ _)).trans hF)
  have : IsIso β₀ := IsGroupoid.all_isIso β₀
  have : IsIso (S.map β₀) := Functor.map_isIso S β₀
  refine (cancel_epi (S.map β₀)).1 ?_
  refine ((S.map_comp _ _).symm.trans (congrArg S.map hp.symm)).trans ?_
  refine (S.map_comp _ _).trans ((congrArg (· ≫ S.map β₁) ht).trans ?_)
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) ((S.map_comp T β₁).symm.trans ((congrArg S.map hT).trans
    (S.map_comp _ _)))).trans ?_
  refine ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (t.hom.naturality (S.map β₀)).symm
    ).trans (Category.assoc _ _ _)))

end Paths

variable {E : Type} [SmallCategory E] [MonoidalCategory E] [BraidedCategory E]

/-- Twisted sections that show every object at the cell of one point show every grid there. -/
theorem hasTwistedValues_squareBox {θ : 𝟭 E ≅ 𝟭 E}
    (hm : ∀ z : E, ∃ ψ : TwistedSection θ (PictureCell.mk (squareCell 0)),
      Nonempty ((squareValue E).obj
        ((TwistedSection.value θ (J := squareBox 0) (𝟙 _)).obj ψ) ≅ z)) :
    HasTwistedValues θ (squareBox 0) :=
  hasTwistedValues_of_squares (funext fun i => by fin_cases i <;> rfl) fun z => by
    obtain ⟨ψ, ι⟩ := hm z
    refine ⟨ψ, fun (r s t : Fin 1) => ?_⟩
    rw [Subsingleton.elim r 0, Subsingleton.elim s 0, Subsingleton.elim t 0]
    exact ι

/-- **At the cell of one point the path of the turn is the twist and a lift of the turn.** -/
theorem IsLoopLift.map_turn_path {θ : 𝟭 E ≅ 𝟭 E} {X : FramedPictureCell}
    {σ : PseudoSection (framedSet X) (cellGroupoids E)} {h : turnForward.rot = 1}
    {F : σ ⟶ (PseudoSection.precomp (framedLoopMap turnForward h X)).obj σ}
    (hF : IsLoopLift θ σ turnForward h F)
    (hc : HasCalculusAt (gridDelooping E) (squareBox 0))
    (hm : ∀ z : E, ∃ ψ : TwistedSection θ (PictureCell.mk (squareCell 0)),
      Nonempty ((squareValue E).obj
        ((TwistedSection.value θ (J := squareBox 0) (𝟙 _)).obj ψ) ≅ z))
    (x : (framedSet X).obj (op ((squareBox 0).param (OrderHom.const (Fin 1) (0 : Fin 1))))) :
    (squareValue E).map ((framedTurning X).path σ hasOneGap_squareBox (0 : Fin 1) x).hom =
      θ.hom.app ((squareValue E).obj (σ.paramVal (e := squareBox 0)
        (OrderHom.const (Fin 1) (0 : Fin 1)) x)) ≫
          (squareValue E).map (PseudoSection.Hom.app F
            (d := op ((squareBox 0).param (OrderHom.const (Fin 1) (0 : Fin 1)))) x) := by
  let g : BoxCell.toFramed.obj (squareBox 0) ⟶ X := x.down.unop
  obtain ⟨ψ, ⟨β⟩⟩ := exists_liftProbe hc (hasTwistedValues_squareBox hm) σ x
  let x₀ : (framedSet (BoxCell.toFramed.obj (squareBox 0))).obj
      (op ((squareBox 0).param (OrderHom.const (Fin 1) (0 : Fin 1)))) :=
    identityElement (squareBox 0)
  have hx : (framedMap g).app _ x₀ = x :=
    ULift.ext _ _ (congrArg Quiver.Hom.op (Category.id_comp g))
  exact map_path_of_agrees (squareValue E) θ hasOneGap_squareBox (0 : Fin 1) F g β x₀ x hx
    (hF g ψ β (e := squareBox 0) (0 : Fin 1) x₀)
    ((turnsBy_iff_framed θ (X := BoxCell.toFramed.obj (squareBox 0)) ψ.obj x₀).1 (ψ.property _))

end HigherFusion

end
