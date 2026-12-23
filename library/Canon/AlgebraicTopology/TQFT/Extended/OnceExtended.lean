import Canon.Bordism.BordismBicat
import Canon.Bordism.CornerTQFT
import Canon.CategoryTheory.Bicategory.Monoidal.EndUnit
import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricHomomorphism.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Once-extended topological field theories

A once-extended theory of dimension `m + 2` extending an unextended one is a symmetric monoidal
homomorphism out of the oriented bordism bicategory of dimensions `m`, `m + 1`, `m + 2`, with an
identification of its restriction to the endomorphisms of the empty manifold with the unextended
theory.

## Main definitions

* `OnceExtendedTFT.restriction`: the restriction of a homomorphism to endomorphisms of the units.
* `OnceExtendedTFT`: the once-extended theories extending a given theory.
-/

universe w v u x

open CategoryTheory Bicategory
open scoped MonoidalCategory

noncomputable section

namespace OnceExtendedTFT

/-- The restriction of a symmetric monoidal homomorphism `E` to the endomorphisms of the units:
a closed manifold `f` goes to `ι ≫ E f ≫ ι⁻¹`, where `ι` is the comparison `1 ≌ E ∅`. -/
def restriction {m : ℕ} {C : SymMonBicat.{w, v, u}}
    (E : SymmetricMonoidalHomomorphism (BordismB.BordismBicat m) C) :
    EndMonoidal (BordismB.BordismBicat m).monoidal.tensorUnit.unit ⥤
      EndMonoidal C.monoidal.tensorUnit.unit :=
  E.toPseudofunctor.endFunctor _ ⋙ E.ι.endFunctor

instance {m : ℕ} {C : SymMonBicat.{w, v, u}}
    (E : SymmetricMonoidalHomomorphism (BordismB.BordismBicat m) C) :
    (restriction E).Monoidal :=
  inferInstanceAs (E.toPseudofunctor.endFunctor _ ⋙ E.ι.endFunctor).Monoidal

end OnceExtendedTFT

/-- A *once-extended topological field theory* of dimension `m + 2` extending the theory `Z`,
with values in the symmetric monoidal bicategory `C`. Fixed are

* a functor `Φ` from the endomorphisms of the unit of `C`, monoidal for composition, to the
  vector spaces over `k`, which is to be a symmetric monoidal equivalence;
* the unextended theory `Z`: a monoidal functor to vector spaces on the category of closed
  oriented `(m + 1)`-manifolds and classes of bordisms between them, these being the 1-cells and
  2-cells from the empty manifold to itself in the bordism bicategory and composition being
  disjoint union.

An extension consists of a symmetric monoidal homomorphism `E` from the oriented bordism
bicategory to `C` and a monoidal natural isomorphism between its restriction to closed
manifolds, followed by `Φ`, and `Z`. It is required that `Φ` is an equivalence and carries the
interchange of two endomorphisms of the unit to the symmetry of vector spaces, and that `Z` carries
every twist of two closed manifolds to the symmetry, so that both are symmetric monoidal.

See more: dsps-dualizable-tensor-categories p.9
See more: dsps-dualizable-tensor-categories p.9
Convention: tangential structure: orientations; `n` is `m + 2`, so `n ≥ 2`; `Bord_{n,n-1}` is the category of endomorphisms of the empty manifold; the interchange is formed with some isomorphism between the left and right unitors at the unit, the choice of which is existentially quantified. -/
structure OnceExtendedTFT {k : Type x} [Field k] {m : ℕ} {C : SymMonBicat.{w, v, u}}
    (Φ : EndMonoidal C.monoidal.tensorUnit.unit ⥤ ModuleCat.{x} k) [Φ.Monoidal]
    (Z : EndMonoidal (BordismB.BordismBicat m).monoidal.tensorUnit.unit ⥤ ModuleCat.{x} k)
    [Z.Monoidal] where
  /-- The symmetric monoidal homomorphism `E`. -/
  toHomomorphism : SymmetricMonoidalHomomorphism (BordismB.BordismBicat m) C
  /-- The identification of the restriction of `E` with `Z`. -/
  restrictionIso : OnceExtendedTFT.restriction toHomomorphism ⋙ Φ ≅ Z
  /-- The identification is monoidal. -/
  restrictionIso_isMonoidal : NatTrans.IsMonoidal restrictionIso.hom
  /-- The fixed functor is an equivalence. -/
  isEquivalence : Φ.IsEquivalence
  /-- The fixed functor carries the interchange to the symmetry. -/
  map_endSwap : ∃ θ : C.monoidal.tensorUnit.lApp C.monoidal.tensorUnit.unit ≅
      C.monoidal.tensorUnit.rApp C.monoidal.tensorUnit.unit,
    ∀ f g : EndMonoidal C.monoidal.tensorUnit.unit,
      Functor.LaxMonoidal.μ Φ f g ≫ Φ.map (C.monoidal.tensorUnit.endSwap θ f g).hom =
        (β_ (Φ.obj f) (Φ.obj g)).hom ≫ Functor.LaxMonoidal.μ Φ g f
  /-- The unextended theory carries every twist to the symmetry. -/
  map_twist : ∀ {f g : EndMonoidal (BordismB.BordismBicat m).monoidal.tensorUnit.unit}
    (η : f ⊗ g ⟶ g ⊗ f), Oriented.CobBicat.IsTwist η →
      Functor.LaxMonoidal.μ Z f g ≫ Z.map η =
        (β_ (Z.obj f) (Z.obj g)).hom ≫ Functor.LaxMonoidal.μ Z g f
