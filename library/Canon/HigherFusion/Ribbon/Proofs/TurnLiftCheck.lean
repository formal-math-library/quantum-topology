import Canon.HigherFusion.Ribbon.Proofs.LoopLiftClosure
import Canon.HigherFusion.Ribbon.Proofs.LoopLiftUnique
import Canon.HigherFusion.Ribbon.Proofs.TurnCandidateTwisted

/-!
# A morphism with the candidates at unit squares lifts the turn

Both sides of the equation of a lift are morphisms of sections on framed pictures, and such
morphisms are determined on the cells of one gap and one height over a point.  There the equation
is the naturality of the candidate and its value in a twisted section.

## Main results

* `HigherFusion.isLoopLift_of_unitSquares`: a lift from its equation on these cells.
* `HigherFusion.isLoopLift_of_candidate`: a morphism with the candidates lifts the turn.
-/

open CategoryTheory MonoidalCategory Opposite HigherBord HigherCat

noncomputable section

namespace HigherFusion

open PseudoSection

/-- The component of a composite through an equality of sections. -/
theorem PseudoSection.app_comp_eqToHom_comp {D : Type} [SmallCategory D] {P : D ⥤ Type}
    {K : D ⥤ Cat.{0, 0}} {a b c z : PseudoSection P K} (f : a ⟶ b) (h : b = c) (g : c ⟶ z) {d : D}
    (x : P.obj d) (p : b.obj x = c.obj x) :
    Hom.app (f ≫ eqToHom h ≫ g) x = Hom.app f x ≫ eqToHom p ≫ Hom.app g x := by
  subst h
  rw [eqToHom_refl, Category.id_comp, eqToHom_refl, Category.id_comp]
  rfl

/-- The component of a composite that ends in an equality of sections. -/
theorem PseudoSection.app_comp_comp_eqToHom {D : Type} [SmallCategory D] {P : D ⥤ Type}
    {K : D ⥤ Cat.{0, 0}} {a b c z : PseudoSection P K} (f : a ⟶ b) (g : b ⟶ c) (h : c = z) {d : D}
    (x : P.obj d) (p : c.obj x = z.obj x) :
    Hom.app (f ≫ g ≫ eqToHom h) x = Hom.app f x ≫ Hom.app g x ≫ eqToHom p := by
  subst h
  rw [eqToHom_refl, Category.comp_id, eqToHom_refl, Category.comp_id]
  rfl

variable {E : Type} [SmallCategory E] [MonoidalCategory E] [BraidedCategory E]

variable {θ : 𝟭 E ≅ 𝟭 E} {X : FramedPictureCell}
  {σ : PseudoSection (framedSet X) (cellGroupoids E)}
  {η : FramePath 0} {hη : η.rot = 1}

/-- **A morphism is a lift when it satisfies the equation on the cells of one gap and one height
over a point.** -/
theorem isLoopLift_of_unitSquares {F : σ ⟶ (precomp (framedLoopMap η hη X)).obj σ}
    (h : ∀ (J : BoxCell), J.cell.dim = 0 → J.cell.len = ![1, 1, 0] →
      ∀ ⦃Y : FramedPictureCell⦄ (g : Y ⟶ X)
      (ψ : TwistedSection θ (FramedPictureCell.incl.obj Y))
      (β : (framedShift Y).obj ψ.obj ⟶ (precomp (framedMap g)).obj σ)
      (y : (framedSet Y).obj (op J)),
      Conjugate
        (Hom.app (ψ.obj.transportHom η) ((framedInclusion Y).app _ y) ≫
          Hom.app β ((framedLoopMap η hη Y).app _ y))
        (Hom.app β y ≫ Hom.app F ((framedMap g).app _ y))) :
    IsLoopLift θ σ η hη F := by
  intro Y g ψ β e k x
  have hL : (precomp (framedInclusion Y)).obj
      ((precomp (rotateMap η (FramedPictureCell.incl.obj Y))).obj ψ.obj) =
        (precomp (framedLoopMap η hη Y)).obj ((framedShift Y).obj ψ.obj) :=
    (congrArg (·.obj ψ.obj) (precomp_comp (framedInclusion Y) (rotateMap η _))).symm.trans
      ((congrArg (fun a => (precomp (K := cellGroupoids E) a).obj ψ.obj)
        (framedLoopMap_comp_framedInclusion η hη Y).symm).trans
          (congrArg (·.obj ψ.obj) (precomp_comp (framedLoopMap η hη Y) (framedInclusion Y))))
  have hR : (precomp (framedMap g)).obj ((precomp (framedLoopMap η hη X)).obj σ) =
      (precomp (framedLoopMap η hη Y)).obj ((precomp (framedMap g)).obj σ) :=
    (congrArg (·.obj σ) (precomp_comp (framedMap g) (framedLoopMap η hη X))).symm.trans
      ((congrArg (fun a => (precomp (K := cellGroupoids E) a).obj σ)
        (framedLoopMap_comp_framedMap g η hη).symm).trans
          (congrArg (·.obj σ) (precomp_comp (framedLoopMap η hη Y) (framedMap g))))
  let T := (precomp (framedInclusion Y)).map (ψ.obj.transportHom η)
  let B := (precomp (framedLoopMap η hη Y)).map β
  let G := (precomp (framedMap g)).map F
  let L := T ≫ eqToHom hL ≫ B
  let R := β ≫ G ≫ eqToHom hR
  have hl : ∀ {J : BoxCellᵒᵖ} (y : (framedSet Y).obj J),
      Conjugate (Hom.app L y) (Hom.app (ψ.obj.transportHom η) ((framedInclusion Y).app _ y) ≫
        Hom.app β ((framedLoopMap η hη Y).app _ y)) := fun y =>
    (Conjugate.of_eq (app_comp_eqToHom_comp T hL B y rfl)).trans
      ((Conjugate.refl _).comp (Conjugate.id_comp _ (Conjugate.eqToHom_id rfl)))
  have hr : ∀ {J : BoxCellᵒᵖ} (y : (framedSet Y).obj J),
      Conjugate (Hom.app R y) (Hom.app β y ≫ Hom.app F ((framedMap g).app _ y)) := fun y =>
    (Conjugate.of_eq (app_comp_comp_eqToHom β G hR y (congrArg (fun z => z.obj y) hR))).trans
      ((Conjugate.refl _).comp (Conjugate.comp_id _ (Conjugate.eqToHom_id _)))
  have e' : L = R := hom_ext_unitSquares fun c k hlen y =>
    ((hl y).trans ((h (c.param (OrderHom.const (Fin 1) k)) rfl hlen g ψ β y).trans (hr y).symm)).eq
  exact (hl x).symm.trans ((Conjugate.of_eq (congrArg (fun f => Hom.app f x) e')).trans (hr x))

/-- **A morphism that is the candidate on the cells of one gap and one height over a point lifts
the turn.** -/
theorem isLoopLift_of_candidate {h : turnForward.rot = 1}
    {F : σ ⟶ (precomp (framedLoopMap turnForward h X)).obj σ}
    (hF : ∀ (J : BoxCell), J.cell.dim = 0 → ∀ (hJ : J.cell.len = ![1, 1, 0])
      (y : (framedSet X).obj (op J)),
      Hom.app F y = turnCandidate θ σ (hasOneGap_of_len hJ) y) :
    IsLoopLift θ σ turnForward h F :=
  isLoopLift_of_unitSquares fun J hd hJ Y g ψ β y => by
    refine Conjugate.trans ?_ ((Conjugate.refl (Hom.app β y)).comp
      ((turnCandidate_precomp g (hasOneGap_of_len hJ) y).trans
        (Conjugate.of_eq (hF J hd hJ _).symm)))
    exact ((IsTwisted.turnCandidate_conjugate ψ.property hJ y).symm.comp (Conjugate.refl _)).trans
      (Conjugate.of_eq (turnCandidate_naturality β (hasOneGap_of_len hJ) y))

end HigherFusion

end
