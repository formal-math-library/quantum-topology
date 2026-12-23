import Canon.CategoryTheory.Triangulated.Subcategory
import Mathlib.CategoryTheory.Generator.Basic
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.Data.ENat.Basic
import Mathlib.RingTheory.Spectrum.Prime.Defs
import Mathlib.Topology.Order

open CategoryTheory Limits MonoidalCategory Pretriangulated

namespace CategoryTheory

section Generators

variable {C : Type*} [Category* C] [HasShift C ℤ]

/-- An object `G` of a category with a `ℤ`-shift is a *weak generator* if it detects isomorphisms:
a morphism `f` inducing a bijection `[G⟦n⟧, X] → [G⟦n⟧, Y]` for every `n ∈ ℤ` (i.e. on `[G, -]_*`)
is an isomorphism. Formally: the family of shifts `G⟦n⟧`, `n ∈ ℤ`, is detecting.
See more: Schwede, Symmetric spectra, Remark 7.11.
Catalogue: ht-def-weak-generator-2. -/
def IsWeakGenerator (G : C) : Prop :=
  (ObjectProperty.ofObj fun n : ℤ => G⟦n⟧).IsDetecting

/-- An object `G` of a category with a `ℤ`-shift is a *(strong) generator* (the source's name),
detecting morphisms, if two morphisms `f g : X ⟶ Y` agreeing after every `G⟦n⟧ ⟶ X`, `n ∈ ℤ`, are
equal; in the additive case: `f` inducing zero on `[G, -]_*` is zero. Freyd's generating
hypothesis concerns the sphere being a generator in this sense.
This is not Mathlib's `ObjectProperty.IsStrongGenerator` (separating and every subobject through
which all maps from the family factor is `⊤`), a different notion.
See more: Schwede, Symmetric spectra, Remark 7.11.
Catalogue: ht-def-strong-generator-of-a-triangulated-category-detecting-morphi. -/
def IsShiftSeparator (G : C) : Prop :=
  (ObjectProperty.ofObj fun n : ℤ => G⟦n⟧).IsSeparating

end Generators

section Support

variable {C : Type*} [Category* C] [Preadditive C] [HasShift C ℤ] [MonoidalCategory C]

/-- The *support* of `X` for a family `K` of objects indexed by heights `n ∈ ℤ_{≥0} ∪ {∞}`: the
heights with `K(n)_*(X) = π_*(K(n) ⊗ X) ≠ 0`, i.e. some `k ∈ ℤ` and a nonzero map
`𝟙⟦k⟧ ⟶ K n ⊗ X`. With `K` the Morava K-theories (`K(∞) = HF_p`) in the stable homotopy
category with its smash product this is the chromatic support.
See more: Barthel–…, Chromatic structures in stable homotopy theory, §2.3, unnumbered, prose.
Catalogue: ht-def-chromatic-support. -/
def chromaticSupport (K : ℕ∞ → C) (X : C) : Set ℕ∞ :=
  {n | ∃ (k : ℤ) (f : (𝟙_ C)⟦k⟧ ⟶ K n ⊗ X), f ≠ 0}

/-- The subcategory `C_n` of finite spectra supported above height `n`: the objects `X` of `F`
(the finite spectra `Sp^ω`) with `supp(X) ⊆ {n, n+1, …, ∞}`; `C_0 = F`.
See more: Barthel–…, Chromatic structures in stable homotopy theory, §2.3, unnumbered, prose.
Catalogue: ht-def-thick-subcategories-c-n-of-finite-spectra-supported-above-he. -/
def chromaticThickSubcategory (F : ObjectProperty C) (K : ℕ∞ → C) (n : ℕ) :
    ObjectProperty C :=
  fun X => F X ∧ chromaticSupport K X ⊆ Set.Ici (n : ℕ∞)

end Support

section Balmer

variable (C : Type*) [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, Functor.Additive (shiftFunctor C n)] [Pretriangulated C] [MonoidalCategory C]

/-- A point of the *Balmer spectrum* `Spc(C)` of a tensor triangulated category `C`: a prime
thick ⊗-ideal, i.e. a thick subcategory `P` with `X ⊗ Y, Y ⊗ X ∈ P` for `X ∈ P`, not containing
the unit, and with `X ⊗ Y ∈ P` only if `X ∈ P` or `Y ∈ P`. In the sources `C = T^c`.
See more: Barthel–…, Chromatic structures in stable homotopy theory, §2.1, unnumbered, prose.
Catalogue: ht-def-balmer-spectrum. -/
structure BalmerSpectrum where
  /-- The prime thick ⊗-ideal. -/
  carrier : ObjectProperty C
  /-- `P` is thick. -/
  isThick : carrier.IsThick
  /-- `P` is a right ⊗-ideal. -/
  tensor_left {X : C} (Y : C) : carrier X → carrier (X ⊗ Y)
  /-- `P` is a left ⊗-ideal. -/
  tensor_right (X : C) {Y : C} : carrier Y → carrier (X ⊗ Y)
  /-- `P` is proper. -/
  not_unit : ¬ carrier (𝟙_ C)
  /-- `P` is prime. -/
  prime {X Y : C} : carrier (X ⊗ Y) → carrier X ∨ carrier Y

/-- The topology of `Spc(C)`: the sets `U(X) = {P | X ∈ P}` are a basis of open sets, so the
closed sets are the intersections of the supports `supp(X) = {P | X ∉ P}`.
See more: Barthel–…, Chromatic structures in stable homotopy theory, §2.1, unnumbered, prose.
Catalogue: ht-def-balmer-spectrum. -/
instance BalmerSpectrum.instTopologicalSpace : TopologicalSpace (BalmerSpectrum C) :=
  .generateFrom (Set.range fun X : C => {P : BalmerSpectrum C | P.carrier X})

variable {C}

/-- Balmer's comparison map `ρ : Spc(C) → Spec(R)` for a ring map `φ : R → End(𝟙)` (for spectra
the identification `ℤ ≅ [S⁰, S⁰]`): `ρ(P) = {r | cone(φ r) ∉ P}`. The law fixes `ρ`; its
existence, i.e. that this set is a prime ideal, is Balmer's theorem.
See more: Barthel–…, Chromatic structures in stable homotopy theory, §2.1, unnumbered, prose.
Catalogue: ht-con-balmer-s-comparison-map-from-spc-sp-to-spec-z. -/
structure BalmerSpectrum.ComparisonMap {R : Type*} [CommRing R] (φ : R →+* End (𝟙_ C)) where
  /-- The map `ρ`. -/
  toFun : BalmerSpectrum C → PrimeSpectrum R
  /-- `r ∈ ρ(P)` iff the cone of `φ r` is not in `P`. -/
  mem_iff (P : BalmerSpectrum C) (r : R) : r ∈ (toFun P).asIdeal ↔
    ∃ (Z : C) (g : 𝟙_ C ⟶ Z) (h : Z ⟶ (𝟙_ C)⟦(1 : ℤ)⟧),
      Triangle.mk (φ r) g h ∈ distTriang C ∧ ¬ P.carrier Z

end Balmer

end CategoryTheory
