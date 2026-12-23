import Canon.AlgebraicGeometry.Spectral.AbelianVariety.Biextension
import Canon.Lemmas.ComplementaryLemmas.Spectral.FiniteSets.FiniteGroup
import Canon.Lemmas.ComplementaryLemmas.Spectral.FiniteSets.PicardSpaces
import Canon.Lemmas.ComplementaryLemmas.Spectral.FiniteSets.TwoVectorSpaces
import Canon.Lemmas.ComplementaryLemmas.Spectral.PairingAddition
import Canon.Lemmas.ComplementaryLemmas.Spectral.PointsCMon
import Canon.Lemmas.ComplementaryLemmas.Spectral.SpectralPoints
import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence
import Canon.Lemmas.FurtherNotions.MappingSpectrum.ClassifyingFunctor

noncomputable section BiextensionTests

universe u

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Simplicial SSet InfinityFoundations AlgebraicGeometry.Spectral ComplementaryLemmas.Spectral
  FurtherNotions.MappingSpectrum

namespace ComplementaryLemmas.Spectral.BiextensionSanity

/-- The points of a space of maps over a base are the maps over the base. -/
def mapsOverEquiv {K T Q : SSet.{u}} (Z : T ⟶ Q) (g : K ⟶ Q) :
    (pullback ((ihom K).map Z) (curry (fst K (Δ[0] : SSet.{u}) ≫ g))) _⦋0⦌ ≃
      {f : K ⟶ T // f ≫ Z = g} :=
  yonedaEquiv.symm.trans
    { toFun := fun w => ⟨lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) ≫
          uncurry (w ≫ pullback.fst _ _), by
        rw [Category.assoc, ← uncurry_natural_right, Category.assoc, pullback.condition,
          ← Category.assoc, uncurry_natural_left, uncurry_curry, whiskerLeft_fst_assoc,
          lift_fst_assoc, Category.id_comp]⟩
      invFun := fun f => pullback.lift (curry (fst _ _ ≫ f.1)) (𝟙 _) (by
        rw [← curry_natural_right, Category.assoc, f.2, Category.id_comp])
      left_inv := fun w => pullback.hom_ext (by
        rw [pullback.lift_fst]
        apply uncurry_injective
        rw [uncurry_curry, ← Category.assoc]
        convert Category.id_comp _
        exact CartesianMonoidalCategory.hom_ext _ _ (by simp)
          (stdSimplex.isTerminalObj₀.hom_ext _ _)) (stdSimplex.isTerminalObj₀.hom_ext _ _)
      right_inv := fun f => Subtype.ext (by
        change lift _ _ ≫ uncurry (pullback.lift _ _ _ ≫ pullback.fst _ _) = f.1
        rw [pullback.lift_fst, uncurry_curry, lift_fst_assoc, Category.id_comp]) }

end ComplementaryLemmas.Spectral.BiextensionSanity

end BiextensionTests
