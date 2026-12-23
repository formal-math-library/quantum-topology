import Canon.CategoryTheory.Monoidal.TensorCategory.Component
import Canon.RingTheory.ZPlusRing.Grading
import Mathlib.Combinatorics.Quiver.Subquiver

noncomputable section

universe w v u

namespace CategoryTheory

open MonoidalCategory Limits

section Abelian

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C]

/-- The fusion rule of `C`: the multiplication of `Gr(C)` with
`X_i X_j = [X_i ⊗ X_j] = Σ_k [X_i ⊗ X_j : X_k] X_k` on the basis of simple classes, extended
biadditively.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §4.5, unnumbered formula (4.7).
Catalogue: qt-con-fusion-rules-of-a-multiring-category. -/
def SimpleGrothendieckGroup.fusionMul :
    SimpleGrothendieckGroup C →+ SimpleGrothendieckGroup C →+ SimpleGrothendieckGroup C :=
  Finsupp.liftAddHom fun i => zmultiplesHom _ <|
    Finsupp.liftAddHom fun j => zmultiplesHom _ (SimpleGrothendieckGroup.of (i.1.out ⊗ j.1.out))

/-- `O_i(C)`: the simple classes `L` with `FPdim(L) = d_i`, where `d₁ < d₂ < ⋯` are the distinct
Frobenius–Perron dimensions of the simple objects; that is, exactly `i - 1` of these dimensions
lie below `FPdim(L)`. `O_0(C) = ∅`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, proof of Proposition 4.2.10,
  unnumbered, prose.
Catalogue: qt-not-o-i-c-simple-objects-of-a-fixed-frobenius-perron-dimension. -/
def MonoidalCategory.simpleClassesOfFrobeniusPerronIndex (i : ℕ) : Set (SimpleClass C) :=
  {L | (Set.range (frobeniusPerronDimSimple (C := C)) ∩
    Set.Iio (frobeniusPerronDimSimple L)).encard + 1 = i}

end Abelian

/-- A **categorification** over a field `k` of the based ring `R`, on a multifusion category
`C`: an isomorphism of based rings from `R` to the Grothendieck ring of `C`. In detail, it is a
ring isomorphism `R ≅ Gr(C)` together with a bijection from the index set of the distinguished
basis to the isomorphism classes of simple objects, such that each basis element goes to the
class of the corresponding simple object and the involution `i ↦ i*` goes to duality of objects.

Convention: the basis elements occurring in `1` are not matched separately, since a ring isomorphism carrying the basis onto the simple classes carries them to the simple constituents of `𝟙`.

See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Definition 4.10.1.

See more: egno-tensor-categories p.95; egno-tensor-categories p.95 -/
structure _root_.BasedRing.Categorification {ι A : Type*} [Ring A] (R : BasedRing ι A)
    (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Abelian C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
    [IsMultifusionCategory k C] where
  /-- The ring isomorphism `R ≅ Gr(C)`. -/
  ringEquiv : A ≃+* GrothendieckRing C
  /-- The matching of basis indices with simple classes. -/
  basisEquiv : ι ≃ SimpleClass C
  /-- `bᵢ ↦ [X_i]`. -/
  ringEquiv_basis : ∀ i, ringEquiv (R.basis i) = GrothendieckRing.cls (basisEquiv i).1.out
  /-- The simple object matched with `i*` is the dual of the one matched with `i`. -/
  basisEquiv_dual : ∀ i,
    Nonempty ((basisEquiv (R.dual i)).1.out ≅ ((basisEquiv i).1.out)ᘁ)

/-- The product groupoid `G(X)` on `X`: Mathlib's codiscrete category `Codiscrete X`, with one
morphism `x ⟶ y` for each pair `(x, y) ∈ X × X` (source the first projection, target the
second); the inverse of `x ⟶ y` is `y ⟶ x`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §4.13, unnumbered example (2), p. 82
  prose.
See more: Kashaev, Quantization of Teichmüller spaces and the quantum dilogarithm, §1.1,
  unnumbered.
Catalogue: qt-def-product-groupoid. -/
instance Codiscrete.groupoid (X : Type u) : Groupoid (Codiscrete X) :=
  Groupoid.ofHomUnique fun {a b} => Codiscrete.uniqueHom a b

end CategoryTheory
