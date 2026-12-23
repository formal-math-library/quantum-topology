import Canon.AlgebraicGeometry.IndCoh.DerivedFiberProduct
import Mathlib.CategoryTheory.Limits.Preserves.Filtered
import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
import Mathlib.CategoryTheory.Sites.Grothendieck

universe v u v₁ u₁

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

namespace AlgebraicGeometry.SheafFormalism

variable {C : Type u} [Category.{v} C] (F : SheafFormalism.{v, u, v₁, u₁} C)

/-- A line bundle on a space `Z` (a map `Z → pt/𝔾_m`): an object `L` of `D(Z)` (`QCoh(Z)`) that is
invertible for the tensor product and locally isomorphic to the structure sheaf `O_Z`, for a
topology `J` on the category of spaces: the Zariski topology for schemes, and for prestacks the one
in which a family covers when it is surjective locally for the Zariski topology.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture V: the multiplicity one
theorem, §8.1.1, unnumbered.
Catalogue: rt-def-fourier-mukai-transform. -/
structure LineBundle (J : GrothendieckTopology C) (Z : C) where
  /-- The line bundle `L`. -/
  obj : F.D Z
  /-- `L` has an inverse: `L ⊗ L⁻¹ ≅ O_Z`. -/
  exists_inv : ∃ inv : F.D Z, Nonempty (obj ⊗ inv ≅ F.unit Z)
  /-- `L` is trivial on the members of a cover of `Z`. -/
  exists_cover : ∃ S ∈ J Z, ∀ ⦃U : C⦄ (f : U ⟶ Z), S f →
    Nonempty ((F.pull f).obj obj ≅ F.unit U)

variable [CartesianMonoidalCategory C] {F} {J : GrothendieckTopology C} {Y₁ Y₂ : C}

/-- The Fourier–Mukai functor `FM_{Y₁→Y₂} : D(Y₁) ⥤ D(Y₂)`, `M ↦ (p₂)_*(L₁,₂ ⊗ p₁^*M)`, of a line
bundle `L₁,₂` on `Y₁ × Y₂` with projections `p₁`, `p₂`.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture V: the multiplicity one
theorem, §8.1.1, unnumbered.
Catalogue: rt-def-fourier-mukai-transform. -/
def fourierMukai (L : F.LineBundle J (Y₁ ⊗ Y₂)) : F.D Y₁ ⥤ F.D Y₂ :=
  F.pull (fst Y₁ Y₂) ⋙ (F.tensor _).obj L.obj ⋙ F.push (snd Y₁ Y₂)

/-- The map `Y₁ × Y₂ → pt/𝔾_m` classified by a line bundle `L₁,₂` is of Fourier–Mukai type: `(p₂)_*`
is continuous (preserves filtered colimits), and `FM_{Y₁→Y₂}` is an equivalence of categories.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture V: the multiplicity one
theorem, §8.1.1, unnumbered.
Catalogue: rt-def-fourier-mukai-transform. -/
structure IsFourierMukaiType (L : F.LineBundle J (Y₁ ⊗ Y₂)) : Prop where
  /-- The standing hypothesis: `(p₂)_* : D(Y₁ × Y₂) ⥤ D(Y₂)` is continuous. -/
  continuous : PreservesFilteredColimits (F.push (snd Y₁ Y₂))
  /-- `FM_{Y₁→Y₂}` is an equivalence. -/
  isEquivalence : (fourierMukai L).IsEquivalence

end AlgebraicGeometry.SheafFormalism
