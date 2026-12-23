/-
Symmetric monoidal bicategories, bundled with their carrier.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Defs.MonoidalBicategory
import Canon.CategoryTheory.Bicategory.Monoidal.Symmetric

/-!
# Symmetric monoidal bicategories

`SymMonBicat` bundles a bicategory with a monoidal structure that satisfies the unit axioms
(`MonoidalBicategory`) and a symmetric structure over it
(`SyllepticMonoidalBicategory` and `Syllepsis.Symmetric`): the fully weak notion, in the form of Definitions C.1 to C.5
of Appendix C of Schommer-Pries's thesis, where both unitors remove the unit.
-/

universe w v u

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory

/-- A *symmetric monoidal bicategory*, bundled: a bicategory `M` with

* a monoidal structure: the tensor homomorphism `⊗ : M × M → M`, the unit object `I`, adjoint
  equivalences `a : (A ⊗ B) ⊗ C → A ⊗ (B ⊗ C)`, `l : I ⊗ A → A` and `r : A ⊗ I → A`,
  pseudonatural in the objects, invertible modifications `π` and `λ`, `μ`, `ρ`, and the
  associahedron and unit axioms;
* a braiding over it: an adjoint equivalence `b : A ⊗ B → B ⊗ A` with the two hexagonators
  `R`, `S`, subject to the three shuffle axioms and the Breen polytope;
* a syllepsis `v : b_{A,B} ≅ b•_{B,A}`, compatible with `R` and with `S`, for which the two
  full twists satisfy the triangle identity (axiom SM7).

See more: schommer-pries-thesis-2d-extended-tqft p.298
See more: schommer-pries-thesis-2d-extended-tqft p.301
See more: schommer-pries-thesis-2d-extended-tqft p.308
Convention: Definitions C.1–C.5 of the thesis's appendix, whose right unitor is `A ⊗ I → A`; the unit axioms imposed are (SM2.i) and (SM2.ii), the other two being redundant as p.301 notes. -/
structure SymMonBicat where
  /-- The type of objects. -/
  carrier : Type u
  /-- The bicategory structure on the objects. -/
  [bicategory : Bicategory.{w, v} carrier]
  /-- The monoidal structure, with the associahedron axiom and the unit axioms. -/
  monoidal : MonoidalBicategory carrier
  /-- The braiding, the hexagonators and the syllepsis, with their axioms. -/
  sylleptic : SyllepticMonoidalBicategory monoidal.toTensorAssociator monoidal.pentagonator
    monoidal.associahedron monoidal.tensorUnit monoidal.twoUnitors
  /-- The axiom (SM7) on the syllepsis. -/
  isSymmetric : sylleptic.syllepsis.Symmetric

namespace SymMonBicat

instance : CoeSort SymMonBicat.{w, v, u} (Type u) :=
  ⟨carrier⟩

instance (M : SymMonBicat.{w, v, u}) : Bicategory.{w, v} M.carrier :=
  M.bicategory

/-- The symmetric structure of `M`: the sylleptic structure together with the axiom (SM7). -/
abbrev symmetric (M : SymMonBicat.{w, v, u}) :
    SymmetricMonoidalBicategory M.monoidal.toTensorAssociator M.monoidal.pentagonator
      M.monoidal.associahedron M.monoidal.tensorUnit M.monoidal.twoUnitors :=
  { M.sylleptic with symmetric := M.isSymmetric }

end SymMonBicat

end CategoryTheory.Bicategory
