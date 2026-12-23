import Canon.Bridge.Proofs.HigherCat.RestrictionTower.Strict
import Canon.HigherFusion.Ribbon.Proofs.Completion.Homotopy
import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction

/-!
# Strict models of restricted coherent transformations

Strict maps out of the left Kan extension of a diagram are those out of the diagram into the
restriction, and strict maps out of a bar resolution are coherent transformations.  So strict
maps out of the extension of a resolution are the coherent transformations into the restriction.

## Main definitions

* `StatementNotions.RibbonCompletion.barHom`: the bar resolution of a map.

## Main results

* `StatementNotions.RibbonCompletion.nonempty_arrowIso_lan_map`
* `StatementNotions.RibbonCompletion.nonempty_arrowIso_barHom`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open Canon (mapSpace)

universe u

noncomputable section

namespace StatementNotions.RibbonCompletion

variable {C D : Type} [SmallCategory C] [SmallCategory D] (F : C ⥤ D)

/-- Tensoring on the right is left adjoint to the internal maps. -/
def tensorRightAdjunction (K : SSet.{u}) : tensorRight K ⊣ ihom K :=
  (ihom.adjunction K).ofNatIsoLeft (BraidedCategory.tensorLeftIsoTensorRight K)

/-- Restriction of strict maps out of a left Kan extension. -/
def lanRestrict (P : C ⥤ SSet.{0}) (Z : D ⥤ SSet.{0}) :
    mapSpace (F.lan.obj P) Z ⟶ mapSpace P (F ⋙ Z) where
  app _ := ↾fun φ => Functor.whiskerRight (F.lanUnit.app P) _ ≫ Functor.whiskerLeft F φ
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ => rfl

/-- Restriction of strict maps out of a left Kan extension loses nothing. -/
theorem isIso_lanRestrict (P : C ⥤ SSet.{0}) (Z : D ⥤ SSet.{0}) : IsIso (lanRestrict F P Z) := by
  have : ∀ l, IsIso ((lanRestrict F P Z).app l) := fun l => by
    refine (isIso_iff_bijective _).2 ?_
    let K : SSet.{0} := SSet.stdSimplex.obj l.unop
    let aD := Adjunction.whiskerRight D (tensorRightAdjunction K)
    let aC := Adjunction.whiskerRight C (tensorRightAdjunction K)
    refine Function.Bijective.of_comp_iff' (aC.homEquiv P (F ⋙ Z)).bijective _ |>.1 ?_
    refine ((F.lanAdjunction SSet.{0}).homEquiv P (Z ⋙ ihom K)).bijective.comp
      (aD.homEquiv (F.lan.obj P) Z).bijective |>
        (congrArg Function.Bijective (funext fun φ => ?_)).mpr
    refine (aC.homEquiv_naturality_left (F.lanUnit.app P) (Functor.whiskerLeft F φ)).trans ?_
    refine Eq.trans ?_ ((F.lanAdjunction SSet.{0}).homEquiv_unit P _
      (aD.homEquiv (F.lan.obj P) Z φ)).symm
    rw [Functor.lanAdjunction_unit]
    rfl
  exact NatIso.isIso_of_isIso_app _

/-- Restriction along the extension of a map is restriction along the map into the restricted
diagram. -/
theorem nonempty_arrowIso_lan_map {P P' : C ⥤ SSet.{0}} (f : P ⟶ P') (Z : D ⥤ SSet.{0}) :
    Nonempty (Arrow.mk (mapSpace.precomp (F.lan.map f) Z) ≅
      Arrow.mk (mapSpace.precomp f (F ⋙ Z))) :=
  have := isIso_lanRestrict F P Z
  have := isIso_lanRestrict F P' Z
  ⟨Arrow.isoMk (asIso (lanRestrict F P' Z)) (asIso (lanRestrict F P Z))
    (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun φ => NatTrans.ext (funext fun c =>
      congrArg (fun g => g ▷ _ ≫ φ.app (F.obj c))
        (NatTrans.congr_app (F.lanUnit.naturality f) c)))⟩

/-- The bar resolution of a map of diagrams. -/
def barHom {P P' : C ⥤ SSet.{u}} (f : P ⟶ P') : coherentBar P ⟶ coherentBar P' where
  app d :=
    { app := fun Δ => ↾fun a => ⟨a.chain, (f.app a.chain.left).app Δ a.val, a.arrow⟩
      naturality := fun Δ Δ' θ => ConcreteCategory.hom_ext _ _ fun a => by
        refine congrArg (fun v => (⟨_, v, _⟩ : coherentBar.Simplex P' d Δ')) ?_
        refine (ConcreteCategory.congr_hom (NatTrans.congr_app (f.naturality _) Δ') _).trans ?_
        exact congrArg ((P'.map _).app Δ')
          (NatTrans.naturality_apply (f.app a.chain.left) θ a.val) }
  naturality _ _ _ := SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl

/-- Restriction along the resolution of a map is restriction of coherent transformations. -/
theorem nonempty_arrowIso_barHom {P P' : C ⥤ SSet.{u}} (f : P ⟶ P') (Z : C ⥤ SSet.{u}) :
    Nonempty (Arrow.mk (mapSpace.precomp (barHom f) Z) ≅
      Arrow.mk (coherentNat.precomp f Z)) :=
  ⟨(Arrow.isoMk (Bridge.barMapIso P' Z) (Bridge.barMapIso P Z)
    (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)).symm⟩

end StatementNotions.RibbonCompletion

end
