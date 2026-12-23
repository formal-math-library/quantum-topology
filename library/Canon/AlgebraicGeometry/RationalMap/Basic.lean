import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.CategoryTheory.Subobject.Lattice

universe u

open CategoryTheory Limits Opposite

namespace AlgebraicGeometry

variable {X B : Scheme.{u}} (p : X ⟶ B)

/-- A *family of finite subschemes of `X`* parametrised by a scheme `s : S ⟶ B` over `B`: a
subobject `Z ↪ S ×_B X` whose arrow is a closed immersion and whose projection `Z → S` is finite,
flat and of finite presentation. `Z` need not be reduced.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§4.3.11, unnumbered.
Catalogue: rt-def-scheme-finite-subschemes-x. -/
def IsFiniteSubschemeFamily {S : Scheme.{u}} (s : S ⟶ B) (Z : Subobject (pullback s p)) : Prop :=
  IsClosedImmersion Z.arrow ∧ IsFinite (Z.arrow ≫ pullback.fst s p) ∧
    Flat (Z.arrow ≫ pullback.fst s p) ∧ LocallyOfFinitePresentation (Z.arrow ≫ pullback.fst s p)

/-- `Σ`, the *scheme of finite subschemes of `X`* (the Hilbert scheme of points; for a curve, the
disjoint union of the symmetric powers of `X`): a scheme `Σ` over `B` with a family
`𝒟 ↪ Σ ×_B X` of finite subschemes, universal among families over affine test schemes: for every
affine `S` over `B` and every family `Z ↪ S ×_B X` there is a unique `f : S ⟶ Σ` over `B` such
that `Z` is the pullback of `𝒟` along `f × id_X`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§4.3.11, unnumbered.
Catalogue: rt-def-scheme-finite-subschemes-x. -/
structure HilbertSchemeOfPoints where
  /-- The scheme `Σ`. -/
  carrier : Scheme.{u}
  /-- The structure map `Σ ⟶ B`. -/
  toBase : carrier ⟶ B
  /-- The universal family `𝒟 ↪ Σ ×_B X`. -/
  family : Subobject (pullback toBase p)
  isFiniteSubschemeFamily_family : IsFiniteSubschemeFamily p toBase family
  existsUnique_classifying : ∀ (S : Scheme.{u}) [IsAffine S] (s : S ⟶ B)
    (Z : Subobject (pullback s p)), IsFiniteSubschemeFamily p s Z →
    ∃! f : {f : S ⟶ carrier // f ≫ toBase = s},
      (Subobject.pullback (pullback.map s p toBase p f.1 (𝟙 X) (𝟙 B)
        (by simp only [Category.comp_id, f.2])
        (by simp only [Category.comp_id, Category.id_comp]))).obj family = Z

namespace Scheme.Opens

/-- `V := Y − U` *with an arbitrary scheme structure*: a scheme `V` with a closed immersion
`V ⟶ Y` whose image is exactly the complement of the open `U`.
See more: Gaitsgory, The contractibility of the space of rational maps, p. 42, prose (§3.4.2).
Catalogue: rt-def-complement-scheme-v-u-affine-space-closed-embedding-maps-it. -/
structure ComplementSubscheme {Y : Scheme.{u}} (U : Y.Opens) where
  /-- The scheme `V`. -/
  carrier : Scheme.{u}
  /-- The closed immersion `V ⟶ Y`. -/
  ι : carrier ⟶ Y
  isClosedImmersion : IsClosedImmersion ι
  range_eq : Set.range ι = (U : Set Y)ᶜ

end Scheme.Opens

end AlgebraicGeometry
