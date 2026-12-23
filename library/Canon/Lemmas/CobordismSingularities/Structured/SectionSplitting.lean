import Canon.Lemmas.CobordismLow.Equivariant.OrbitLift
import Canon.Lemmas.HigherCat.HomotopyFiberProduct

/-!
# Restriction along a map with an equivariant section

When an equivariant map has an equivariant section, restriction of equivariant maps along it has
a left inverse, restriction along the section, so loses nothing; and a map of homotopy fibre
products with monomorphisms at the three corners is a monomorphism. So forgetting smoothings
loses nothing on pairs where smoothings can be chosen equivariantly.

## Main results

* `HigherCat.equivariantHom.isSplitMono_precomp_equivariantVertex`
* `HigherCat.hoPullback.mono_map`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

universe u

namespace HigherCat

/-- Restriction of equivariant maps along an equivariant map `v` with an equivariant section `w`
is a split monomorphism, with left inverse the restriction along `w`. -/
theorem equivariantHom.isSplitMono_precomp_equivariantVertex {G P P' Y : SSet.{u}} [GrpObj G]
    [ModObj G P] [ModObj G P'] [ModObj G Y] (v : P' ⟶ P) (w : P ⟶ P') [IsModHom G v]
    [IsModHom G w] (h : w ≫ v = 𝟙 P) :
    IsSplitMono (equivariantHom.precomp (Y := Y) (CobordismLow.equivariantVertex (G := G) v)) := by
  refine IsSplitMono.mk' ⟨equivariantHom.precomp (CobordismLow.equivariantVertex (G := G) w), ?_⟩
  ext n y
  refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
  ext p
  exact congrArg (y.1.app c b) (ConcreteCategory.congr_hom (NatTrans.congr_app h c) p)

/-- A map of homotopy fibre products given by monomorphisms at the three corners is a
monomorphism. -/
theorem hoPullback.mono_map {X X' Y Y' Z Z' : SSet.{u}} {f : X ⟶ Z} {g : Y ⟶ Z} {f' : X' ⟶ Z'}
    {g' : Y' ⟶ Z'} (α : X ⟶ X') (β : Y ⟶ Y') (γ : Z ⟶ Z') [Mono α] [Mono β] [Mono γ]
    (hf : f ≫ γ = α ≫ f') (hg : g ≫ γ = β ≫ g') : Mono (hoPullback.map α β γ hf hg) where
  right_cancellation {K} a b h := by
    refine hoPullback.hom_ext ((cancel_mono α).1 ?_) ((cancel_mono β).1 ?_)
      ((cancel_mono ((ihom Δ[1]).map γ)).1 ?_)
    · simpa using congrArg (· ≫ hoPullback.fst f' g') h
    · simpa using congrArg (· ≫ hoPullback.snd f' g') h
    · simpa using congrArg (· ≫ hoPullback.path f' g') h

end HigherCat
