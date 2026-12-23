import Canon.AlgebraicTopology.Quasicategory.TwoCategory.Correspondence.Classes
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.Limits.Yoneda

open CategoryTheory Limits AlgebraicGeometry Opposite

namespace HT.Witnesses.AlgebraicTopology.Quasicategory.TwoCategory.Correspondence.Classes

/-- Sets with all maps vertical and horizontal (`Type` has all fibre products).
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §1.1.1 (read in `Type`). -/
def typeClasses : CorrespondenceClasses (Type) where
  vert := ⊤
  horiz := ⊤

/-- Schemes with all maps vertical and horizontal and the proper maps admissible.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §1.1.1 and Ch. 5 (`Sch` with `adm = proper`), read
in Mathlib's `Scheme`. -/
def schemeTriple : AdmissibleTriple Scheme.{0} where
  vert := ⊤
  horiz := ⊤
  adm := @IsProper
  adm_le_vert := le_top
  adm_le_horiz := le_top
  adm_isStableUnderBaseChangeAgainst_vert :=
    (MorphismProperty.isStableUnderBaseChangeAgainst_top_iff _).2 IsProper.isStableUnderBaseChange
  adm_isStableUnderBaseChangeAgainst_horiz :=
    (MorphismProperty.isStableUnderBaseChangeAgainst_top_iff _).2 IsProper.isStableUnderBaseChange
  adm_hasOfPostcompProperty := ⟨fun f g hg hfg => by
    have := hg; have := hfg; exact IsProper.of_comp f g⟩

/-- The two-element set `Bool` as an object of the (2,1)-category of correspondences of sets.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §1.2 (`Corr(C)_{all;all}`, read in `Type`). -/
def corrBool : Corr typeClasses := ⟨Bool⟩

/-- The two-element set `Bool`, as an object of the homotopy category `HoCorr typeClasses` of
correspondences of sets.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §1.2 (`Corr(C)_{all;all}`, read in `Type`). -/
def hoCorrBool : HoCorr typeClasses := ⟨Bool⟩

/-- The corepresentable functor `X ↦ (Bool → X)` on sets preserves all maps and all pullbacks, so it
preserves the classes `vert = horiz = all`.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 8, §1.1.2 (a functor keeping the Cartesian squares). -/
theorem powTwoPreserves :
    typeClasses.Preserves typeClasses (coyoneda.obj (op Bool)) where
  map_vert _ := trivial
  map_horiz _ := trivial
  map_isPullback h _ _ := (coyoneda.obj (op Bool)).map_isPullback h

end HT.Witnesses.AlgebraicTopology.Quasicategory.TwoCategory.Correspondence.Classes

