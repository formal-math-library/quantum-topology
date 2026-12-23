/-
The twists of a braided category along a parity.
-/
import Canon.TensorCat.CocycleTwist
import Canon.Lemmas.AbelianCocycle.Cyclic
import Canon.Lemmas.TensorCat.BraidedTwist

/-!
# Twists along a parity

Tuba and Wenzl pass from a braided category of orthogonal or symplectic type, with its parity of
tensor powers of the generator, to a twisted one whose braiding eigenvalues are multiplied by a
fourth root of unity.

## Main definitions

* `TubaWenzl.ParityTwist γ ξ hξ`: the twist of a braided category along the parity `γ` by `ξ`.
-/

noncomputable section

open CategoryTheory MonoidalCategory TensorCat groupCohomology

namespace TubaWenzl

universe w v u

variable {k : Type w} [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]

/-- The **twist** of a braided linear monoidal category along a parity `γ`, a grading by the
group with two elements, by a scalar `ξ` with `ξ ^ 4 = 1`: the same objects, morphisms and
tensor product, the associativity isomorphism of homogeneous objects multiplied by `ξ ^ 2` when
all three are odd, and their braiding multiplied by `ξ` when both are odd.  For `ξ = i` or
`ξ = -i` these are `(-1) ^ {abc}` and `i ^ {ab}`, with the chosen square root of `-1`: the
monoidal category underneath is then the one written `D⁻`.

See more: tuba-wenzl-braided p.29
Convention: wider than the source, any scalar ring, any parity and any fourth root of unity; the twist is the tuple of the type of objects and its structures. -/
def ParityTwist (γ : Grading (Multiplicative (ZMod 2)) C) (ξ : kˣ) (hξ : ξ ^ 4 = 1) :
    (D : Type u) × (_ : Category.{v} D) × (_ : Preadditive D) × (_ : Linear k D) ×
      (_ : MonoidalCategory D) × BraidedCategory D :=
  ⟨C, inferInstance, inferInstance, inferInstance,
    γ.twistMonoidal (cyclicAssoc ξ) (isAbelianMulCocycle₃_cyclic (n := 2) ξ hξ hξ).1,
    γ.twistBraided (isAbelianMulCocycle₃_cyclic (n := 2) ξ hξ hξ)⟩

namespace ParityTwist

variable (γ : Grading (Multiplicative (ZMod 2)) C) (ξ : kˣ) (hξ : ξ ^ 4 = 1)

instance instCategory : Category.{v} (ParityTwist γ ξ hξ).1 :=
  (ParityTwist γ ξ hξ).2.1

instance instPreadditive : Preadditive (ParityTwist γ ξ hξ).1 :=
  (ParityTwist γ ξ hξ).2.2.1

instance instLinear : Linear k (ParityTwist γ ξ hξ).1 :=
  (ParityTwist γ ξ hξ).2.2.2.1

instance instMonoidalCategory : MonoidalCategory (ParityTwist γ ξ hξ).1 :=
  (ParityTwist γ ξ hξ).2.2.2.2.1

instance instBraidedCategory : BraidedCategory (ParityTwist γ ξ hξ).1 :=
  (ParityTwist γ ξ hξ).2.2.2.2.2

instance instMonoidalPreadditive : MonoidalPreadditive (ParityTwist γ ξ hξ).1 where
  whiskerLeft_zero := MonoidalPreadditive.whiskerLeft_zero (C := C)
  zero_whiskerRight := MonoidalPreadditive.zero_whiskerRight (C := C)
  whiskerLeft_add _ _ := MonoidalPreadditive.whiskerLeft_add (C := C) _ _
  add_whiskerRight _ _ := MonoidalPreadditive.add_whiskerRight (C := C) _ _

instance instMonoidalLinear : MonoidalLinear k (ParityTwist γ ξ hξ).1 where
  whiskerLeft_smul X _ _ r f := MonoidalLinear.whiskerLeft_smul (C := C) X r f
  smul_whiskerRight r _ _ f X := MonoidalLinear.smul_whiskerRight (C := C) r f X

end ParityTwist

end TubaWenzl

end
