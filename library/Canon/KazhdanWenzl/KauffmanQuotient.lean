/-
Semisimple quotients of the Kauffman tangle category and of the Brauer category.
-/
import Canon.BraidRep.Basic
import Canon.Diagram.Sliced
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Preadditive.Basic
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Quotients of the Kauffman tangle category by negligible morphisms

The Kauffman skein category has as objects the numbers of points and as morphisms the linear
combinations of framed unoriented tangles, modulo the skein relation
`σ - σ⁻¹ = z (id - cup ∘ cap)`, the kink relation `σ ∘ cup = r⁻¹ cup` and loop value `d`.
For `z = q - q⁻¹ ≠ 0` the loop value is `1 + (r - r⁻¹) / z`; for `z = 0`, `r = q = ±1` it is
free and the category is the Brauer category with the crossing multiplied by `q`.  The semisimple
categories made from the quotients of this category by its negligible morphisms are described
here by properties of their generator.

## Main definitions

* `TubaWenzl.tangleValue`: the morphism between tensor powers of a self-dual object of a braided
  category that a sliced tangle diagram draws.
* `TubaWenzl.IsKauffmanQuotient`: a generator of a braided category that makes it the category of
  direct sums and summands of the quotient of tangles modulo the Kauffman relations by the
  negligible combinations.
-/

open CategoryTheory MonoidalCategory

namespace TubaWenzl

universe w v u

section

variable {D : Type u} [Category.{v} D] [MonoidalCategory D] [BraidedCategory D] {V : D}

/-- The value of a row of elementary pieces, read from its bottom ends to its top ends: vertical
strands are identities, `crossPos` is the braiding of `V` with itself, `crossNeg` its inverse,
`max` the cap and `min` the cup of the pairing, side by side from left to right. -/
def rowValue (p : ExactPairing V V) : (s : List Diagram.Elementary) →
    (BraidRep.tensorPow V (Diagram.simpleEnds s false) ⟶
      BraidRep.tensorPow V (Diagram.simpleEnds s true))
  | [] => 𝟙 (𝟙_ D)
  | .id :: s =>
    eqToHom (congrArg (BraidRep.tensorPow V) (Nat.add_comm 1 (Diagram.simpleEnds s false))) ≫
      V ◁ rowValue p s ≫
      eqToHom (congrArg (BraidRep.tensorPow V) (Nat.add_comm (Diagram.simpleEnds s true) 1))
  | .crossPos :: s =>
    eqToHom (congrArg (BraidRep.tensorPow V) (Nat.add_comm 2 (Diagram.simpleEnds s false))) ≫
      V ◁ V ◁ rowValue p s ≫
      (BraidRep.braidFirst V (BraidRep.tensorPow V (Diagram.simpleEnds s true))).hom ≫
      eqToHom (congrArg (BraidRep.tensorPow V) (Nat.add_comm (Diagram.simpleEnds s true) 2))
  | .crossNeg :: s =>
    eqToHom (congrArg (BraidRep.tensorPow V) (Nat.add_comm 2 (Diagram.simpleEnds s false))) ≫
      V ◁ V ◁ rowValue p s ≫
      (BraidRep.braidFirst V (BraidRep.tensorPow V (Diagram.simpleEnds s true))).inv ≫
      eqToHom (congrArg (BraidRep.tensorPow V) (Nat.add_comm (Diagram.simpleEnds s true) 2))
  | .max :: s =>
    eqToHom (congrArg (BraidRep.tensorPow V) (Nat.add_comm 2 (Diagram.simpleEnds s false))) ≫
      ((α_ V V (BraidRep.tensorPow V (Diagram.simpleEnds s false))).inv ≫
        p.evaluation' ▷ BraidRep.tensorPow V (Diagram.simpleEnds s false) ≫
        (λ_ (BraidRep.tensorPow V (Diagram.simpleEnds s false))).hom) ≫ rowValue p s ≫
      eqToHom (congrArg (BraidRep.tensorPow V) (Nat.zero_add (Diagram.simpleEnds s true)).symm)
  | .min :: s =>
    eqToHom (congrArg (BraidRep.tensorPow V) (Nat.zero_add (Diagram.simpleEnds s false))) ≫
      rowValue p s ≫ ((λ_ (BraidRep.tensorPow V (Diagram.simpleEnds s true))).inv ≫
        p.coevaluation' ▷ BraidRep.tensorPow V (Diagram.simpleEnds s true) ≫
        (α_ V V (BraidRep.tensorPow V (Diagram.simpleEnds s true))).hom) ≫
      eqToHom (congrArg (BraidRep.tensorPow V) (Nat.add_comm (Diagram.simpleEnds s true) 2))

/-- The **value of a tangle diagram** in a braided category with a self-dual object `V`: a diagram
with `b` ends below and `t` ends above gives a morphism from the `b`th to the `t`th tensor power
of `V`, the composite of the values of its rows from the bottom one up. -/
def tangleValue (p : ExactPairing V V) : (w : List (List Diagram.Elementary)) → (b t : ℕ) →
    Diagram.IsSliced w b t → (BraidRep.tensorPow V b ⟶ BraidRep.tensorPow V t)
  | [], _, _, h => eqToHom (congrArg (BraidRep.tensorPow V) h)
  | s :: w, b, _, h => tangleValue p w b _ h.2 ≫ rowValue p s ≫
      eqToHom (congrArg (BraidRep.tensorPow V) h.1)

end

/-- The object `V` of the braided category `D` makes `D` the **semisimplification of the Kauffman
tangle category by (9.1)** with skein parameter `z`, kink value `r⁻¹` and loop value `d`: as a
linear braided category `D` is equivalent to the category of framed tangles modulo (9.1) and the
negligible morphisms, with sums and summands added, and one point goes to `V`
(`TubaWenzl.isKauffmanQuotient_iff`).  This is given by properties: `r ≠ 0`,
`r - r⁻¹ = z (d - 1)`; `V` is self-dual, the cup and cap satisfy `σ - σ⁻¹ = z (1 - cup ∘ cap)`,
`σ ∘ cup = r⁻¹ cup`, loop `= d`, and tangle values span all maps between powers of `V`; no non-zero
morphism is negligible (asked out of the unit, enough in a rigid category); `D` has finite sums and
split idempotents, each object a summand of a sum of powers of `V`, and only scalar endomorphisms
of the unit.  For `z = q - q⁻¹ ≠ 0` the loop value is `1 + (r - r⁻¹) / z`.  At `d = 0` the strand is
negligible, so `V` is zero; this is the case that section 9.1 (b) sets apart for a simple `V`.

See more: tuba-wenzl-braided p.27
See more: tuba-wenzl-braided p.28
Convention: T̄(n,m)₊ of 9.1 with sums and summands, up to braided equivalence, given by the properties that fix it (9.2 is its parity twist, a separate notion); tangles are sliced diagrams with blackboard framing, crossPos the braiding; d forced if z ≠ 0, free at z = 0, r = ±1; d = 0 gives V = 0. -/
structure IsKauffmanQuotient (k : Type w) [Field k] {D : Type u} [Category.{v} D]
    [Preadditive D] [Linear k D] [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D]
    [BraidedCategory D] (V : D) (z r d : k) : Prop where
  /-- The kink value is invertible. -/
  kink_ne_zero : r ≠ 0
  /-- The loop value is the one that the skein relation forces. -/
  loop_relation : r - r⁻¹ = z * (d - 1)
  /-- The endomorphisms of the unit object are the scalars. -/
  finrank_unit : Module.finrank k (𝟙_ D ⟶ 𝟙_ D) = 1
  /-- The self-duality of `V`, the skein relations, and fullness. -/
  exists_pairing : ∃ p : ExactPairing V V,
    (β_ V V).hom - (β_ V V).inv = z • (𝟙 (V ⊗ V) - p.evaluation' ≫ p.coevaluation') ∧
    p.coevaluation' ≫ (β_ V V).hom = r⁻¹ • p.coevaluation' ∧
    (β_ V V).hom ≫ p.evaluation' = r⁻¹ • p.evaluation' ∧
    p.coevaluation' ≫ p.evaluation' = d • 𝟙 (𝟙_ D) ∧
    ∀ n m : ℕ, Submodule.span k (Set.range fun T : { w // Diagram.IsSliced w n m } =>
      tangleValue p T.1 n m T.2) = ⊤
  /-- There are finite direct sums. -/
  hasFiniteBiproducts : Limits.HasFiniteBiproducts D
  /-- Idempotents split. -/
  isIdempotentComplete : IsIdempotentComplete D
  /-- Every object is a direct summand of a finite direct sum of tensor powers of `V`. -/
  exists_retract : ∀ Y : D, ∃ (l : ℕ) (e : Fin l → ℕ)
    (ι : ∀ j, Y ⟶ BraidRep.tensorPow V (e j)) (π : ∀ j, BraidRep.tensorPow V (e j) ⟶ Y),
    ∑ j, ι j ≫ π j = 𝟙 Y
  /-- A non-zero morphism out of the unit object has a non-zero composite back to it. -/
  nondegenerate : ∀ {Y : D} (f : 𝟙_ D ⟶ Y), f ≠ 0 → ∃ g : Y ⟶ 𝟙_ D, f ≫ g ≠ 0

end TubaWenzl
