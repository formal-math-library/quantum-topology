import Canon.AlgebraicGeometry.Spectral.AbelianVariety.FourierMukai
import Canon.AlgebraicGeometry.Spectral.AbelianVariety.Biextension
import Canon.Lemmas.ComplementaryLemmas.DualHopf.HopfMonoid
import Canon.Lemmas.ComplementaryLemmas.Spectral.InducedHopf
import Canon.Lemmas.ComplementaryLemmas.Spectral.UnderlyingBundle

/-!
# The transform of the structure sheaf when all line bundles are trivial

Take a geometry in which all stacks are spectra, all line bundles are trivial and all abelian
varieties are groups. There the transform of the structure sheaf is the counit of the dual Hopf
algebra, followed by the unit.
-/

universe u

open CategoryTheory Limits MonoidalCategory Simplicial SSet MonObj ComonObj
open AlgebraicGeometry.Spectral

noncomputable section

namespace ComplementaryLemmas.Spectral.TrivialBundles

/-- The counit of a bialgebra, followed by the unit of another one, is a map of bialgebras. -/
theorem isBimonHom_counit_one {𝒞 : Type*} [Category* 𝒞] [MonoidalCategory 𝒞] [BraidedCategory 𝒞]
    {A B : 𝒞} [BimonObj A] [BimonObj B] : IsBimonHom (ε[A] ≫ η[B]) where
  one_hom := by simp
  mul_hom := by
    rw [Bimon.mul_counit_assoc, ← tensorHom_comp_tensorHom, Category.assoc, tensorHom_def' η η,
      Category.assoc, one_mul, leftUnitor_naturality]
  hom_counit := by simp
  hom_comul := by
    rw [Category.assoc, Bimon.one_comul, ← tensorHom_comp_tensorHom, tensorHom_def ε ε,
      Category.assoc, counit_comul_assoc, ← leftUnitor_inv_naturality_assoc]

/-- The transform whose kernel is the unit of a tensor product is a map of bialgebras. -/
theorem isBimonHom_fourierMukaiOfKernel {𝒞 : Type*} [Category* 𝒞] [MonoidalCategory 𝒞]
    [BraidedCategory 𝒞] {A B : 𝒞} [HasRightDual A] [BimonObj Aᘁ] [BimonObj B] {a : 𝟙_ 𝒞 ⟶ A}
    (h : ε[Aᘁ] = (ρ_ Aᘁ).inv ≫ Aᘁ ◁ a ≫ ε_ A Aᘁ) :
    IsBimonHom (fourierMukaiOfKernel ((λ_ _).inv ≫ (a ⊗ₘ η[B]))) := by
  have e : fourierMukaiOfKernel ((λ_ _).inv ≫ (a ⊗ₘ η[B])) = ε[Aᘁ] ≫ η[B] := by
    rw [h, fourierMukaiOfKernel, MonoidalCategory.tensorHom_def]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, leftUnitor_naturality]
    monoidal
  rw [e]
  exact isBimonHom_counit_one

end ComplementaryLemmas.Spectral.TrivialBundles
