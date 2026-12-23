import Canon.AlgebraicGeometry.RationalMap.Basic
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
import Mathlib.CategoryTheory.Subobject.Basic

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry

variable {X B : Scheme.{u}} (p : X ⟶ B)

/-- A *family of length-`n` subschemes of `X`* parametrised by a scheme `s : S ⟶ B` over `B`: a
family of finite subschemes `Z ↪ S ×_B X` (`IsFiniteSubschemeFamily`: the arrow is a closed
immersion and the projection `Z → S` is finite, flat and of finite presentation) whose
projection has constant rank `n` at every point of `S`. `Z` need not be reduced; for `n = 0`
only the empty subscheme qualifies.
See more: de Cataldo–Migliorini, The decomposition theorem, perverse sheaves and the topology of
algebraic maps, §4.8, unnumbered, p. 79, prose.
Catalogue: rt-def-nested-hilbert-scheme. -/
def IsLengthSubschemeFamily {S : Scheme.{u}} (s : S ⟶ B) (n : ℕ)
    (Z : Subobject (pullback s p)) : Prop :=
  IsFiniteSubschemeFamily p s Z ∧ ∀ t : S, Scheme.Hom.finrank (Z.arrow ≫ pullback.fst s p) t = n

/-- The *nested Hilbert scheme* `X^{[n,n+1]}` of `p : X ⟶ B`: a scheme `H` over `B` with a nested
pair `𝒵 ⊆ 𝒵' ↪ H ×_B X` of families of length-`n` and length-`(n + 1)` subschemes, universal
among such pairs: for every scheme `s : S ⟶ B` and every pair `Z ⊆ Z' ↪ S ×_B X` of families of
lengths `n` and `n + 1` there is a unique `f : S ⟶ H` over `B` such that `Z` and `Z'` are the
pullbacks of `𝒵` and `𝒵'` along `f × id_X`. Its points are the couples `(Z, Z')` with `Z ⊆ Z'`.
See more: de Cataldo–Migliorini, The decomposition theorem, perverse sheaves and the topology of
algebraic maps, §4.8, unnumbered, p. 79, prose.
Catalogue: rt-def-nested-hilbert-scheme. -/
structure NestedHilbertScheme (n : ℕ) where
  /-- The scheme `X^{[n,n+1]}`. -/
  carrier : Scheme.{u}
  /-- The structure map `X^{[n,n+1]} ⟶ B`. -/
  toBase : carrier ⟶ B
  /-- The universal length-`n` family `𝒵 ↪ X^{[n,n+1]} ×_B X`. -/
  small : Subobject (pullback toBase p)
  /-- The universal length-`(n + 1)` family `𝒵' ↪ X^{[n,n+1]} ×_B X`. -/
  large : Subobject (pullback toBase p)
  small_le_large : small ≤ large
  isLengthSubschemeFamily_small : IsLengthSubschemeFamily p toBase n small
  isLengthSubschemeFamily_large : IsLengthSubschemeFamily p toBase (n + 1) large
  existsUnique_classifying : ∀ (S : Scheme.{u}) (s : S ⟶ B) (Z Z' : Subobject (pullback s p)),
    Z ≤ Z' → IsLengthSubschemeFamily p s n Z → IsLengthSubschemeFamily p s (n + 1) Z' →
    ∃! f : {f : S ⟶ carrier // f ≫ toBase = s},
      (Subobject.pullback (pullback.map s p toBase p f.1 (𝟙 X) (𝟙 B)
        (by simp only [Category.comp_id, f.2])
        (by simp only [Category.comp_id, Category.id_comp]))).obj small = Z ∧
      (Subobject.pullback (pullback.map s p toBase p f.1 (𝟙 X) (𝟙 B)
        (by simp only [Category.comp_id, f.2])
        (by simp only [Category.comp_id, Category.id_comp]))).obj large = Z'

end AlgebraicGeometry
