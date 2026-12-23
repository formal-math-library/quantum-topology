/-
Four-dimensional theories which are restrictions of once-extended ones.
-/
import Canon.AlgebraicTopology.TQFT.Extended.OnceExtended
import Canon.Bordism.Ends
import Canon.Bordism.TQFT
import Canon.Lemmas.Checks.MonoidalBicategory.UnitRedundancy
import Canon.Lemmas.Supplements.UnitorsIso
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric

/-!
# Restrictions of once-extended theories

The oriented bordism bicategory of dimensions 2, 3 and 4 has closed 3-manifolds as the 1-cells
from the empty surface to itself, charted over the half space, and compact 4-dimensional bordisms
between them as 2-cells, charted with corners.  A theory on `BordismB.ClosedOrientedManifold 3` is
the restriction of a symmetric monoidal homomorphism out of this bicategory when the two agree
through diffeomorphisms of the manifolds.

## Main definitions

* `HandleCalculus.IsCellOfBordism W V eM eN`: the 2-bordism `V` is the bordism `W`.
* `HandleCalculus.IsRestrictionOf Z E Φ`: `Z` is the restriction of `E`, read through `Φ`.
* `HandleCalculus.IsOnceExtendable Z C`: `Z` is the restriction of some homomorphism to `C`.
-/

open CategoryTheory Bicategory
open scoped Manifold ContDiff

noncomputable section

universe w v u x

namespace HandleCalculus

open BordismB Checks.MonoidalBicategory MonoidalCategory Functor.LaxMonoidal

/-- The bordism with corners `V` between the closed 3-manifolds `f`, `g`, which are bordisms of
empty surfaces, is the bordism `W` from `M` to `N`: a diffeomorphism of the 4-manifolds preserves
orientation and carries the incoming end to the source face as `eM` identifies `M` with `f`, and
the outgoing end to the target face as `eN` does. -/
def IsCellOfBordism {M N : ClosedOrientedManifold 3} (W : BordismB M N)
    {f g : BordismB (ClosedOrientedManifold.empty 2) (ClosedOrientedManifold.empty 2)}
    (V : TwoBordism f g) (eM : M.carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ f.carrier)
    (eN : N.carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ g.carrier) : Prop :=
  ∃ ψ : W.carrier ≃ₘ^∞⟮𝓡∂ 4, (𝓡∂ 1).prod (𝓡∂ 3)⟯ V.carrier,
    W.orientation.Preserves V.orientation ψ ∧
      (∀ p, ψ (W.inEnd p) = V.sourceCollar (Manifold.halfLineMk 0, eM p)) ∧
      ∀ q, ψ (W.outEnd q) = V.targetCollar (Manifold.halfLineMk 0, eN q)

variable {k : Type x} [Field k] {C : SymMonBicat.{w, v, u}}

/-- The theory `Z` **is the restriction** to the endomorphisms of the empty surface of the
homomorphism `E` out of the bordism bicategory of dimensions 2, 3 and 4, the endomorphisms of the
unit of the target being read as vector spaces by `Φ`: whenever a 1-cell is identified with `M`
preserving orientation, its value is identified with `Z(M)`, so that
* for a bordism and a 2-cell which is that bordism the values correspond;
* the identity 1-cell, as the empty manifold, corresponds to the unit of `Z`;
* a composite of two 1-cells, as the disjoint union, corresponds to the tensor product.

The unit of the target is its `monoidalUnit`, which satisfies all four unit equations.

See more: reutter-semisimple-4-dimensional p.11
Convention: the closed 3-manifolds of both theories are identified by all orientation-preserving diffeomorphisms, compatibly, which the source leaves implicit; `Φ` may be any monoidal functor, that it reads the endomorphisms of the unit as vector spaces being asked in `IsOnceExtendable`. -/
def IsRestrictionOf (Z : TQFT 3 (ModuleCat.{x} k))
    (E : SymmetricMonoidalHomomorphism (BordismBicat 2) C)
    (Φ : EndMonoidal (monoidalUnit C.monoidal).unit ⥤ ModuleCat.{x} k) [Φ.Monoidal] : Prop :=
  ∃ α : ∀ (M : ClosedOrientedManifold 3)
      (f : BordismB (ClosedOrientedManifold.empty 2) (ClosedOrientedManifold.empty 2))
      (e : M.carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ f.carrier), M.orientation.Preserves f.orientation e →
        ((OnceExtendedTFT.restriction E ⋙ Φ).obj f ≅ Z.obj M),
    (∀ (M N : ClosedOrientedManifold 3)
      (f g : BordismB (ClosedOrientedManifold.empty 2) (ClosedOrientedManifold.empty 2))
      eM eN hM hN (W : BordismB M N) (V : TwoBordism f g), IsCellOfBordism W V eM eN →
        (OnceExtendedTFT.restriction E ⋙ Φ).map (X := f) (Y := g) (TwoBordism.Class.mk V) ≫
            (α N g eN hN).hom =
          (α M f eM hM).hom ≫ Z.map (Hom.mk W : M ⟶ N)) ∧
    (∀ (e : (ClosedOrientedManifold.empty 3).carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯
        (show BordismB (ClosedOrientedManifold.empty 2) (ClosedOrientedManifold.empty 2) from
          𝟙_ (EndMonoidal (BordismBicat 2).monoidal.tensorUnit.unit)).carrier) he,
      ε (OnceExtendedTFT.restriction E ⋙ Φ) ≫ (α (ClosedOrientedManifold.empty 3) _ e he).hom =
        ε Z.toFunctor) ∧
    ∀ (M N : ClosedOrientedManifold 3)
      (f g : BordismB (ClosedOrientedManifold.empty 2) (ClosedOrientedManifold.empty 2))
      eM eN hM hN (e : (M.sum N).carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ (glue f g).carrier) he,
      (∀ p, e (Sum.inl p) = glueL f g (eM p)) → (∀ q, e (Sum.inr q) = glueR f g (eN q)) →
        μ (OnceExtendedTFT.restriction E ⋙ Φ) f g ≫ (α (M.sum N) (glue f g) e he).hom =
          ((α M f eM hM).hom ⊗ₘ (α N g eN hN).hom) ≫ μ Z.toFunctor M N

/-- The theory `Z` is the restriction of a **once-extended theory** with values in `C`: the
endomorphisms of the unit of `C` are equivalent, as a symmetric monoidal category, to the vector
spaces over `k` or to the finite-dimensional ones, by a functor `Φ`, and `Z` is then the
restriction of some symmetric monoidal homomorphism from the bordism bicategory of dimensions 2, 3
and 4 to `C`.

See more: reutter-semisimple-4-dimensional p.11
Convention: `Vect_k` is all spaces for the Morita target, the finite-dimensional ones for linear categories (p. 12), so either counts; `Φ` is symmetric for `f ≫ g ≅ g ≫ f`, formed by the canonical `l ≅ r` of the 2-unitors; `C` has no linear structure of its own, `Φ` gives it. -/
def IsOnceExtendable (Z : TQFT 3 (ModuleCat.{x} k)) (C : SymMonBicat.{w, v, u}) : Prop :=
  ∃ (Φ : EndMonoidal C.monoidal.tensorUnit.unit ⥤ ModuleCat.{x} k) (_ : Φ.Monoidal),
    Φ.Full ∧ Φ.Faithful ∧ (Φ.EssSurj ∨ ∀ V : ModuleCat.{x} k, Φ.essImage V ↔ Module.Finite k V) ∧
    (∀ f g : EndMonoidal C.monoidal.tensorUnit.unit,
      μ Φ f g ≫
          Φ.map (C.monoidal.tensorUnit.endSwap C.monoidal.twoUnitors.unitorsIso f g).hom =
        (β_ (Φ.obj f) (Φ.obj g)).hom ≫ μ Φ g f) ∧
    ∃ E : SymmetricMonoidalHomomorphism (BordismBicat 2) C, IsRestrictionOf Z E Φ

end HandleCalculus
