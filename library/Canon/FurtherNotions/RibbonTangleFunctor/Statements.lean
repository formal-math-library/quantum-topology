import Canon.CategoryTheory.Monoidal.Functor.Strong
import Canon.TensorCat.Ribbon
import Canon.TensorCat.StrictMonoidal
import Canon.Topology.Knot.RibbonTangle.Functor.Elementary
import Mathlib.CategoryTheory.Comma.Arrow

/-!
# The Reshetikhin–Turaev functor of a strict ribbon category: statement

The ribbon tangles coloured by the objects of a strict ribbon category `V` form a strict ribbon
category, and one functor from it to `V` preserves the tensor product and has the prescribed values
on the positive crossings, the positive full twists, the cups and the caps (Turaev, Theorem I.2.5,
for ribbon graphs without coupons).
-/

open CategoryTheory MonoidalCategory

universe v u

namespace ComparisonTheorems.RibbonTangleFunctor

/-- **The Reshetikhin–Turaev functor of a strict ribbon category.**

Let `V` be a strict ribbon category: a strict monoidal category with a braiding `β`, a twist `θ` and
a compatible duality, in which `Xᘁ` is the dual of `X`, with coevaluation `η` and evaluation `ε`.
Ribbons are coloured by objects of `V`. A letter `(X, false)` is an end of a ribbon that is directed
downwards, of sign `+1`, and `(X, true)` is an end of a ribbon that is directed upwards, of sign
`-1`.

The ribbon tangles form a strict ribbon category `T`: its objects are the words of letters, its
morphisms are the isotopy classes of ribbon tangles, tangles are composed by stacking, and the
tensor product puts words and tangles side by side (`R`, with identities for the identifications of
`⊗` with concatenation). In `T` the braiding of two letters is the class of the crossing of sign
`true`, the twist `φ` of a letter is the class of the positive full twist, and the dual of a letter
is the letter of the same colour and the opposite direction, with the cup as coevaluation and the
cap as evaluation.

There is exactly one functor `F` from `T` to `V` that preserves the tensor product, sends
`(X, false)` to `X` and `(X, true)` to `Xᘁ`, and sends, as arrows of `V`,

* the positive crossing of two downward ribbons of the colours `X` and `Y` to the braiding of `X`
  and `Y`,
* the positive full twist of a downward ribbon of the colour `X` to the twist of `X`,
* the cup from the empty word to `(X, false) (X, true)` to the coevaluation of `X`, and the cap to
  the empty word from `(X, true) (X, false)` to the evaluation of `X`.

Its other values are these: a crossing of sign `true` of any two letters `x` and `y` goes to the
braiding of `F x` and `F y`, and one of sign `false` to the inverse of the braiding of `F y` and
`F x`; a positive full twist of any letter `x` goes to the twist of `F x`; the cup to
`(X, true) (X, false)` goes to `(Xᘁ ◁ θ_X) ∘ β_{X, Xᘁ} ∘ η_X`, and the cap from
`(X, false) (X, true)` to `ε_X ∘ β_{X, Xᘁ} ∘ (θ_X ▷ Xᘁ)`.

Catalogue: qt-thm-w-std-bridge-rt-functor
First proved or stated (we believe): Reshetikhin, Turaev (1990), Ribbon graphs and their invariants derived from quantum groups; Turaev (1994), Quantum Invariants of Knots and 3-Manifolds. -/
theorem exists_ribbonCategory_existsUnique_functor (V : Type u) [Category.{v} V]
    [MonoidalCategory V] [TensorCat.IsStrictMonoidal V] [BraidedCategory V] [RightRigidCategory V]
    (θ : 𝟭 V ≅ 𝟭 V) (hθ : TensorCat.IsRibbon θ) :
    ∃ (T : Type u) (_ : Category.{u} T) (_ : MonoidalCategory T) (_ : BraidedCategory T)
      (_ : RightRigidCategory T) (φ : 𝟭 T ≅ 𝟭 T) (R : RibbonTangleCategory V T),
      TensorCat.IsStrictMonoidal T ∧ (∃ h, R.unit = eqToIso h) ∧ (∀ s t, ∃ h, R.μ s t = eqToIso h) ∧
      TensorCat.IsRibbon φ ∧
      (∀ K x y, IsCrossing K true x y →
        Arrow.mk (R.toHom K) = Arrow.mk (β_ (R.obj [x]) (R.obj [y])).hom) ∧
      (∀ K x, IsFullTwist K x → Arrow.mk (R.toHom K) = Arrow.mk (φ.hom.app (R.obj [x]))) ∧
      (∀ K x, IsCup K x → Arrow.mk (R.toHom K) = Arrow.mk (η_ (R.obj [x]) (R.obj [x])ᘁ)) ∧
      (∀ K x, IsCap K x → Arrow.mk (R.toHom K) = Arrow.mk (ε_ (R.obj [x]) (R.obj [x])ᘁ)) ∧
      ∃ F : T ⥤ V,
        (∀ G : T ⥤ V, G = F ↔
          (∃ _ : G.Monoidal, Functor.Monoidal.IsStrict G) ∧
          (∀ X, G.obj (R.obj [(X, false)]) = X ∧ G.obj (R.obj [(X, true)]) = Xᘁ) ∧
          (∀ K X Y, IsCrossing K true (X, false) (Y, false) →
            Arrow.mk (G.map (R.toHom K)) = Arrow.mk (β_ X Y).hom) ∧
          (∀ K X, IsFullTwist K (X, false) →
            Arrow.mk (G.map (R.toHom K)) = Arrow.mk (θ.hom.app X)) ∧
          (∀ K X, IsCup K (X, false) → Arrow.mk (G.map (R.toHom K)) = Arrow.mk (η_ X Xᘁ)) ∧
          ∀ K X, IsCap K (X, false) → Arrow.mk (G.map (R.toHom K)) = Arrow.mk (ε_ X Xᘁ)) ∧
        (∀ K x y, IsCrossing K true x y → Arrow.mk (F.map (R.toHom K)) =
          Arrow.mk (β_ (F.obj (R.obj [x])) (F.obj (R.obj [y]))).hom) ∧
        (∀ K x y, IsCrossing K false x y → Arrow.mk (F.map (R.toHom K)) =
          Arrow.mk (β_ (F.obj (R.obj [y])) (F.obj (R.obj [x]))).inv) ∧
        (∀ K x, IsFullTwist K x → Arrow.mk (F.map (R.toHom K)) =
          Arrow.mk (θ.hom.app (F.obj (R.obj [x])))) ∧
        (∀ K X, IsCup K (X, true) → Arrow.mk (F.map (R.toHom K)) =
          Arrow.mk (η_ X Xᘁ ≫ (β_ X Xᘁ).hom ≫ Xᘁ ◁ θ.hom.app X)) ∧
        ∀ K X, IsCap K (X, true) → Arrow.mk (F.map (R.toHom K)) =
          Arrow.mk (θ.hom.app X ▷ Xᘁ ≫ (β_ X Xᘁ).hom ≫ ε_ X Xᘁ) := sorry

end ComparisonTheorems.RibbonTangleFunctor
