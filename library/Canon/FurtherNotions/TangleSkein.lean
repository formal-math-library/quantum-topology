/-
The Homfly skein algebra of oriented tangles over a commutative ring, after Aiston and Morton,
Idempotents of Hecke algebras of type A, section 2.
-/
import Canon.Hecke.Algebra
import Canon.Homfly.SkeinCategory
import Canon.Lemmas.BraidRep.Basic
import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# The Homfly skein algebra of oriented tangles over a commutative ring

Oriented `n`-tangles are put on top of each other.  Their linear combinations with coefficients in a
commutative ring, modulo the framed Homfly relations, form the skein algebra of the rectangle with
`n` points on its lower and on its upper side.  For invertible `z` it is the Hecke algebra of type
`A`, by the theorem of Morton and Traczyk, `ComparisonTheorems.TangleSkein.heckeEquiv`.  Over a field it
is the algebra `MixedLemmas.Homfly.TangleAlgebra`, by `ComparisonTheorems.TangleSkein.fieldEquiv`.

## Main definitions

* `ComparisonTheorems.TangleSkein.SkeinRelation`: the framed Homfly relations.
* `ComparisonTheorems.TangleSkein.TangleAlgebra`: the skein algebra of oriented `n`-tangles.
* `ComparisonTheorems.TangleSkein.TangleAlgebra.ofTangle`: the class of a tangle.
* `ComparisonTheorems.TangleSkein.TangleAlgebra.ofBraid`: the class of a braid.
* `ComparisonTheorems.TangleSkein.IsStandardIso`: an isomorphism onto the Hecke algebra is the standard
  one.
-/

open CategoryTheory MonoidalCategory TangleB

universe w

noncomputable section

namespace ComparisonTheorems.TangleSkein

/-- The upward point. -/
abbrev up : FT := FT.of [false]

/-- The row of `n` upward points. -/
abbrev upRow (n : ℕ) : FT := BraidRep.tensorPow up n

variable {R : Type w} [CommRing R]

/-- The oriented `n`-tangle that shows `c` in a box, as a linear combination with one term.  The
strands `p` pass the box on the left and the strands `q` on the right; the part of the tangle below
them is `f`, the part above them is `g`. -/
def placed {n : ℕ} {p q X Y : FT} (f : upRow n ⟶ p ⊗ X ⊗ q) (c : X ⟶ Y)
    (g : p ⊗ Y ⊗ q ⟶ upRow n) : MonoidAlgebra R (End (upRow n)) :=
  MonoidAlgebra.of R (End (upRow n)) (f ≫ p ◁ c ▷ q ≫ g)

/-- The framed Homfly relations between linear combinations of oriented `n`-tangles that differ in
one box.  There they show

* a positive crossing, a negative crossing and their oriented smoothing, with
  `x⁻¹ L₊ - x L₋ = z L₀`;
* a positive kink and a straight strand, the first being `x v⁻¹` times the second;
* a trivial circle and nothing, with `z (D ⊔ O) = (v⁻¹ - v) D`.

Convention: strands run upwards, where the source has them run downwards; a kink is a full positive turn of the ribbon; the relation of the circle is cleared of the denominator `z` and holds beside every tangle, the empty one included.

See more: aiston-morton-idempotents-hecke p.4
See more: aiston-morton-idempotents-hecke p.3 -/
inductive SkeinRelation (x v : Rˣ) (z : R) (n : ℕ) :
    MonoidAlgebra R (End (upRow n)) → MonoidAlgebra R (End (upRow n)) → Prop
  | crossing {p q : FT} (f : upRow n ⟶ p ⊗ (up ⊗ up) ⊗ q) (g : p ⊗ (up ⊗ up) ⊗ q ⟶ upRow n) :
      SkeinRelation x v z n
        ((↑x⁻¹ : R) • placed f (β_ up up).hom g - (x : R) • placed f (β_ up up).inv g)
        (z • placed f (𝟙 (up ⊗ up)) g)
  | kink {p q : FT} (f : upRow n ⟶ p ⊗ up ⊗ q) (g : p ⊗ up ⊗ q ⟶ upRow n) :
      SkeinRelation x v z n (placed f (FT.twist.hom.app up) g)
        (((x : R) * (↑v⁻¹ : R)) • placed f (𝟙 up) g)
  | circle {p q : FT} (f : upRow n ⟶ p ⊗ FT.of [] ⊗ q) (g : p ⊗ FT.of [] ⊗ q ⟶ upRow n) :
      SkeinRelation x v z n (z • placed f Homfly.circle g)
        (((↑v⁻¹ : R) - v) • placed f (𝟙 (FT.of [])) g)

variable (R) in
/-- The framed Homfly skein algebra of oriented `n`-tangles over the commutative ring `R`, with the
parameters `x`, `v` and `z`.  Its elements are the linear combinations, with coefficients in `R`, of
framed oriented tangles in which `n` arcs lead from a row of `n` points below to a row of `n` points
above and any number of closed curves may occur, up to isotopy and modulo the relations
`ComparisonTheorems.TangleSkein.SkeinRelation`.  The product `a * b` is the tangle `a` put above `b`.

The source's coefficient ring is the ring `Λ` of `Homfly.IsCoefficientRing`, in which `z` is
invertible, so that there a trivial circle has the value `(v⁻¹ - v) / z`.

Convention: all arcs run upwards, where the source has them run downwards: reversing all strands changes no relation; framed tangles up to isotopy stand for diagrams up to the second and third Reidemeister moves; `z` is any element of the ring, invertible or not.

See more: aiston-morton-idempotents-hecke p.4
See more: aiston-morton-idempotents-hecke p.3 -/
def TangleAlgebra (x v : Rˣ) (z : R) (n : ℕ) : Type w :=
  RingQuot (SkeinRelation x v z n)
deriving Ring, Algebra R

namespace TangleAlgebra

variable (x v : Rˣ) (z : R) {n : ℕ}

/-- The class of an oriented `n`-tangle in the skein algebra, as a homomorphism of monoids. -/
def ofTangle : End (upRow n) →* TangleAlgebra R x v z n :=
  (RingQuot.mkAlgHom R (SkeinRelation x v z n)).toMonoidHom.comp
    (MonoidAlgebra.of R (End (upRow n)))

/-- The class of a braid in the skein algebra of tangles, as a homomorphism of monoids from the
braid group: the Artin generator `σ i` goes to the positive crossing of the strands `i` and
`i + 1`. -/
def ofBraid : Braid.BraidGroup n →* TangleAlgebra R x v z n :=
  (ofTangle x v z).comp ((Aut.toEnd (upRow n)).comp (BraidRep.rep up n))

end TangleAlgebra

/-- `IsStandardIso s φ` says that the isomorphism `φ` of algebras over the commutative ring `R` from
the skein algebra of oriented `n`-tangles with parameters `x`, `v`, `z` onto the Hecke algebra on
`n` strands with quadratic relation `g ^ 2 = (q - 1) g + q` is the standard one for the unit `s`:
the parameters satisfy `z = s - s⁻¹` and `q = s ^ 2`, and `φ` sends the positive crossing `σ i` of
the strands `i` and `i + 1` to `x s⁻¹ g_i`, where `g_i = T i`.

See more: aiston-morton-idempotents-hecke p.5 -/
def IsStandardIso {x v : Rˣ} {z q : R} {n : ℕ} (s : Rˣ)
    (φ : TangleAlgebra R x v z n ≃ₐ[R] HeckeAlgebraB R (q - 1) q n) : Prop :=
  z = s - ↑s⁻¹ ∧ q = s ^ 2 ∧ ∀ i : Fin (n - 1),
    φ (TangleAlgebra.ofBraid x v z (Braid.BraidGroup.σ i)) =
      ((x : R) * ↑s⁻¹) • HeckeAlgebraB.T (q - 1) q i

end ComparisonTheorems.TangleSkein

end
