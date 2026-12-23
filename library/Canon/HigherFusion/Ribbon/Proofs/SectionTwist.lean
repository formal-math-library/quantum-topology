import Canon.HigherFusion.Ribbon.Proofs.SectionExistence
import Canon.HigherFusion.Ribbon.Proofs.TwistTransfer

/-!
# The twist of the extension of a loop action

If at the cell of one point the morphism of an action along the turn composed with `θ` is the path
of the turn, the extension to all pictures turns by `θ`.

## Main results

* `HigherFusion.LoopAction.isTwisted_extension`
-/

open CategoryTheory Opposite HigherBord HigherCat

noncomputable section

namespace HigherFusion

variable {E : Type} [SmallCategory E] [MonoidalCategory E] [BraidedCategory E] (θ : 𝟭 E ≅ 𝟭 E)
  {X : FramedPictureCell} {σ : PseudoSection (framedSet X) (cellGroupoids E)}
  (S : LoopAction σ)

/-- **The extension turns by `θ`** when at every framed picture of the cell of one point the path
of the turn is `θ` and the morphism along the turn. -/
theorem LoopAction.isTwisted_extension (h : turnForward.rot = 1)
    (hS : ∀ x : (framedSet X).obj (op ((squareBox 0).param (OrderHom.const (Fin 1) (0 : Fin 1)))),
      (squareValue E).map ((framedTurning X).path σ hasOneGap_squareBox (0 : Fin 1) x).hom =
        θ.hom.app ((squareValue E).obj (σ.paramVal (e := squareBox 0)
          (OrderHom.const (Fin 1) (0 : Fin 1)) x)) ≫
            (squareValue E).map (PseudoSection.Hom.app (S.app turnForward h) x)) :
    IsTwisted θ S.extension := by
  refine isTwisted_of_framed θ fun x => ?_
  let R := S.restrictExtensionIso.hom
  let Rx := PseudoSection.Hom.app R x
  let Ry := PseudoSection.Hom.app R ((framedLoopMap turnForward h X).app _ x)
  let Q := squareValue E
  let φ := (framedShift X).obj S.extension
  have hp : ((framedTurning X).path φ hasOneGap_squareBox (0 : Fin 1) x).hom ≫ Ry =
      Rx ≫ ((framedTurning X).path σ hasOneGap_squareBox (0 : Fin 1) x).hom :=
    (framedTurning X).path_naturality φ R hasOneGap_squareBox (0 : Fin 1) x
  have ht : PseudoSection.Hom.app (S.extension.transportHom turnForward)
        ((framedInclusion X).app _ x) ≫ Ry = Rx ≫ PseudoSection.Hom.app (S.app turnForward h) x :=
    Conjugate.eq (S.transportHom_extension turnForward h (e := squareBox 0) (0 : Fin 1) x)
  have hh : ∀ {C : Type} [Category.{0} C] {D : Type} [Category.{0} D] (G : C ⥤ D)
      (t : ∀ Y : D, Y ⟶ Y) (_ : ∀ {A B : D} (f : A ⟶ B), f ≫ t B = t A ≫ f)
      {a b c d : C} {p T : a ⟶ b} {r : a ⟶ c} {r' : b ⟶ d} (_ : IsIso r') {p' T' : c ⟶ d},
      p ≫ r' = r ≫ p' → T ≫ r' = r ≫ T' → G.map p' = t (G.obj c) ≫ G.map T' →
        G.map p = t (G.obj a) ≫ G.map T := by
    intro C _ D _ G t ht a b c d p T r r' _ p' T' h₁ h₂ h₃
    rw [← cancel_mono (G.map r'), Category.assoc, ← G.map_comp, ← G.map_comp, h₁, h₂, G.map_comp,
      G.map_comp, h₃, ← Category.assoc, ← Category.assoc, ht]
  exact hh Q (fun Y => θ.hom.app Y) (fun f => θ.hom.naturality f) (IsGroupoid.all_isIso _) hp ht
    (hS x)

end HigherFusion

end
