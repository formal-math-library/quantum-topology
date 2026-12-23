/-
Symmetric monoidal homomorphisms with all their axioms, and symmetric monoidal transformations.
-/
import Canon.CategoryTheory.Bicategory.Biequivalence
import Canon.CategoryTheory.Bicategory.Monoidal.Homomorphism
import Canon.CategoryTheory.Bicategory.Monoidal.SymBicat
import Canon.CategoryTheory.Bicategory.Monoidal.SymMonBicat
import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricComposite
import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricIdentity

/-!
# Symmetric monoidal homomorphisms and transformations

The weak notions of Schommer-Pries's thesis, Chapter 2, between the bundled symmetric monoidal
bicategories `SymMonBicat`.

* `SymmetricMonoidalHomomorphism M M'`: a sylleptic monoidal homomorphism `(H, χ, ι, ω, γ, δ, u)`
  between symmetric monoidal bicategories.
* `SymmetricMonoidalTransformation H₁ H₂`: `(θ, Π, M)` with (MBTA1)–(MBTA3), (BTA1).
* `SymMonBicat.toSymmetricMonoidalBicat`: the structure of a `SymMonBicat` in the bundle
  `SymmetricMonoidalBicat`, which has the constituents of the monoidal part as fields.
-/

universe w v u w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory

namespace SymMonBicat

/-- `M` in the bundle that has the constituents of the monoidal part as separate fields. -/
def toSymmetricMonoidalBicat (M : SymMonBicat.{w, v, u}) : SymmetricMonoidalBicat.{w, v, u} where
  carrier := M.carrier
  tensor := M.monoidal.toTensorAssociator
  pentagonator := M.monoidal.pentagonator
  associahedron := M.monoidal.associahedron
  unit := M.monoidal.tensorUnit
  coherentUnitors :=
    ⟨M.monoidal.twoUnitors, M.monoidal.unitPrism₂, M.monoidal.unitPrism₃⟩
  str := M.symmetric

end SymMonBicat

/-- A *symmetric monoidal homomorphism* `H : M → M′` between symmetric monoidal bicategories:
a sylleptic monoidal homomorphism between the underlying sylleptic monoidal bicategories, that
is, a homomorphism `H` of the underlying bicategories, adjoint equivalences
`χ : H(a) ⊗′ H(b) → H(a ⊗ b)` (a transformation) and `ι : 1′ → H(1)`, invertible modifications
`ω`, `γ`, `δ` (associativity, left and right unit constraints) and `u` (braiding constraint,
comparing `χ_{b,a} ∘ β′` with `H(β) ∘ χ_{a,b}`), subject to the monoidal axioms (HTA1), (HTA2),
the braided axioms (BHA1), (BHA2) and the symmetric axiom (SHA1). The symmetry of `M` and `M′`
adds neither data nor axioms.

See more: schommer-pries-thesis-2d-extended-tqft p.118
See more: schommer-pries-thesis-2d-extended-tqft p.119
See more: carqueville-runkel-introductory-lectures-tqft p.35
Convention: composition is written in diagrammatic order; the cells `ω`, `γ` are stored in the direction inverse to Schommer-Pries's Figure 2.5, and `δ` is typed for a right unitor `a ⊗ 1 → a`. -/
structure SymmetricMonoidalHomomorphism (M : SymMonBicat.{w₁, v₁, u₁})
    (M' : SymMonBicat.{w₂, v₂, u₂}) extends
    BraidedMonoidalHomomorphism M.sylleptic.toBraidedMonoidalBicategory
      M'.sylleptic.toBraidedMonoidalBicategory,
    toSylleptic : SyllepticMonoidalBicategory.Homomorphism M.sylleptic M'.sylleptic

variable {M : SymMonBicat.{w₁, v₁, u₁}} {M' : SymMonBicat.{w₂, v₂, u₂}}

/-- The cells of the braided monoidal homomorphism under a symmetric monoidal homomorphism. -/
abbrev SymmetricMonoidalHomomorphism.toBraidedMonoidalHomomorphismData
    (H : SymmetricMonoidalHomomorphism M M') :
    BraidedMonoidalHomomorphismData M.sylleptic.toBraidedMonoidalBicategory
      M'.sylleptic.toBraidedMonoidalBicategory :=
  H.toBraidedMonoidalHomomorphism.toBraidedMonoidalHomomorphismData

/-- A *symmetric monoidal transformation* `θ : H₁ → H₂` between symmetric monoidal
homomorphisms: a braided monoidal transformation between them, that is, a transformation `θ` of
the underlying homomorphisms with invertible modifications `Π_{a,b}`, comparing
`χ₂ ∘ (θ_a ⊗′ θ_b)` with `θ_{a ⊗ b} ∘ χ₁`, and `M`, comparing `ι₂` with `θ_1 ∘ ι₁`, subject to
the three axioms (MBTA1)–(MBTA3) of a monoidal transformation and to the braiding axiom (BTA1).
No axiom involves the syllepsis.

See more: schommer-pries-thesis-2d-extended-tqft p.120
See more: schommer-pries-thesis-2d-extended-tqft p.121
See more: schommer-pries-thesis-2d-extended-tqft p.122
Convention: composition is written in diagrammatic order; `Π` and `M` are stored as isomorphisms, `M` from `θ_1 ∘ ι₁` to `ι₂`. -/
structure SymmetricMonoidalTransformation (H₁ H₂ : SymmetricMonoidalHomomorphism M M') extends
    Pseudofunctor.StrongTrans H₁.toPseudofunctor H₂.toPseudofunctor,
    MonoidalTransformation H₁.toMonoidalHomomorphism H₂.toMonoidalHomomorphism,
    BraidedMonoidalTransformation H₁.toBraidedMonoidalHomomorphism
      H₂.toBraidedMonoidalHomomorphism

end CategoryTheory.Bicategory
