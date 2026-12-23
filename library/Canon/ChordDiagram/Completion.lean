/-
Connected sums and products in the graded completions of the spaces of chord diagrams.
-/
import Canon.ChordDiagram.Algebra
import Canon.ChordDiagram.CompletedSpace
import Canon.Lemmas.RingTheory.GradedCompletionRing
import Mathlib.Algebra.Algebra.Rat

/-!
# Connected sums and products of series of chord diagrams

The connected sum along a circle extends to the graded completions of the spaces of chord
diagrams by collecting the terms of equal degree, and for one circle this product makes the
completion a commutative algebra.

## Main definitions

* `ChordDiagram.Completed.connectedSum i`, `ChordDiagram.Space.Completed.connectedSum i`: the
  connected sum along the `i`-th circle with a completed sum of diagrams on one circle.
* the commutative algebra structures on `Completed R 1` and `Space.Completed R 1`.
* `ChordDiagram.Completed.IsRational`, `ChordDiagram.Space.Completed.IsRational`: every term is
  a rational combination of diagrams.

Lemmas are in `Canon.Lemmas.ChordDiagram.Completion`.
-/

noncomputable section

namespace ChordDiagram

variable {k : ℕ}

variable {R : Type*} [CommRing R]

/-- The connected sum along the `i`-th circle on the completed spaces of unframed chord diagrams:
for formal sums `a` of diagrams on one circle and `x` of diagrams on `k` circles, the term of
degree `n` of the result is the sum of the connected sums `a_p # x_q` over `p + q = n`.

See more: le-murakami-universal-vk p.12
See more: cdm-vassiliev-book p.159
See more: cdm-vassiliev-book p.478
Convention: the connected sum of chord diagrams is extended to series by collecting the terms of equal degree, the term of degree `n` being the sum of the connected sums of the terms of degrees `p` and `q` with `p + q = n`; coefficients in any commutative ring. -/
def Completed.connectedSum (i : Fin k) :
    Completed R 1 →ₗ[R] Completed R k →ₗ[R] Completed R k :=
  GradedBilin.extend (ReducedSpace.degree R 1) (ReducedSpace.degree R k)
    (ReducedSpace.degree R k) (ReducedSpace.connectedSum i)
    fun _ _ _ ha _ hx => ReducedSpace.connectedSum_mem_degree i ha hx

/-- The connected sum along the `i`-th circle on the completed spaces of framed chord diagrams:
for formal sums `a` of diagrams on one circle and `x` of diagrams on `k` circles, the term of
degree `n` of the result is the sum of the connected sums `a_p # x_q` over `p + q = n`.

See more: cdm-vassiliev-book p.159
See more: cdm-vassiliev-book p.263
See more: cdm-vassiliev-book p.478
Convention: the connected sum of chord diagrams is extended to series by collecting the terms of equal degree, the term of degree `n` being the sum of the connected sums of the terms of degrees `p` and `q` with `p + q = n`; coefficients in any commutative ring. -/
def Space.Completed.connectedSum (i : Fin k) :
    Space.Completed R 1 →ₗ[R] Space.Completed R k →ₗ[R] Space.Completed R k :=
  GradedBilin.extend (Space.degree R 1) (Space.degree R k) (Space.degree R k)
    (Space.connectedSum i) fun _ _ _ ha _ hx => Space.connectedSum_mem_degree i ha hx

/-- The completed algebra of unframed chord diagrams on a circle: formal sums are multiplied by
collecting the products (connected sums) of terms of equal total degree, and the unit is the
diagram without chords. -/
instance Completed.instCommRing : CommRing (Completed R 1) :=
  { (inferInstance : AddCommGroup (Completed R 1)) with
    mul := fun a b => GradedBilin.cauchyMul (ReducedSpace.degree R 1) a b
    one := GradedBilin.cauchyOne (ReducedSpace.degree R 1)
    mul_assoc := GradedBilin.cauchyMul_assoc _
    one_mul := GradedBilin.cauchyOne_mul _
    mul_one := fun a => (GradedBilin.cauchyMul_comm _ a _).trans (GradedBilin.cauchyOne_mul _ a)
    left_distrib := fun a b c => map_add (GradedBilin.cauchyMul _ a) b c
    right_distrib := fun a b c => LinearMap.map_add₂ (GradedBilin.cauchyMul _) a b c
    zero_mul := fun a => LinearMap.map_zero₂ (GradedBilin.cauchyMul _) a
    mul_zero := fun a => map_zero (GradedBilin.cauchyMul _ a)
    mul_comm := GradedBilin.cauchyMul_comm _ }

/-- The completed algebra of unframed chord diagrams is an algebra over the coefficients. -/
instance Completed.instAlgebra : Algebra R (Completed R 1) :=
  Algebra.ofModule
    (fun r a b => LinearMap.map_smul₂ (GradedBilin.cauchyMul (ReducedSpace.degree R 1)) r a b)
    (fun r a b => map_smul (GradedBilin.cauchyMul (ReducedSpace.degree R 1) a) r b)

/-- The completed algebra of framed chord diagrams on a circle: formal sums are multiplied by
collecting the products (connected sums) of terms of equal total degree, and the unit is the
diagram without chords. -/
instance Space.Completed.instCommRing : CommRing (Space.Completed R 1) :=
  { (inferInstance : AddCommGroup (Space.Completed R 1)) with
    mul := fun a b => GradedBilin.cauchyMul (Space.degree R 1) a b
    one := GradedBilin.cauchyOne (Space.degree R 1)
    mul_assoc := GradedBilin.cauchyMul_assoc _
    one_mul := GradedBilin.cauchyOne_mul _
    mul_one := fun a => (GradedBilin.cauchyMul_comm _ a _).trans (GradedBilin.cauchyOne_mul _ a)
    left_distrib := fun a b c => map_add (GradedBilin.cauchyMul _ a) b c
    right_distrib := fun a b c => LinearMap.map_add₂ (GradedBilin.cauchyMul _) a b c
    zero_mul := fun a => LinearMap.map_zero₂ (GradedBilin.cauchyMul _) a
    mul_zero := fun a => map_zero (GradedBilin.cauchyMul _ a)
    mul_comm := GradedBilin.cauchyMul_comm _ }

/-- The completed algebra of framed chord diagrams is an algebra over the coefficients. -/
instance Space.Completed.instAlgebra : Algebra R (Space.Completed R 1) :=
  Algebra.ofModule
    (fun r a b => LinearMap.map_smul₂ (GradedBilin.cauchyMul (Space.degree R 1)) r a b)
    (fun r a b => map_smul (GradedBilin.cauchyMul (Space.degree R 1) a) r b)

/-- An element of the completed space of unframed chord diagrams is rational when each of its
terms is a linear combination, with rational coefficients, of classes of chord diagrams: the term
of degree `d` is the sum of `c D • [D]` over the diagrams `D` for some finitely supported rational
function `c` on the diagrams with `d` chords.

See more: cdm-vassiliev-book p.310
See more: cdm-vassiliev-book p.315
See more: le-murakami-universal-vk p.15
Convention: rational coefficients in a basis of chord diagrams are stated without a basis, as membership of each term in the rational span of the classes of the diagrams of its order; `R` is any commutative algebra over the rational numbers, the sources take the complex numbers. -/
def Completed.IsRational [Algebra ℚ R] (x : Completed R k) : Prop :=
  ∀ d : ℕ, ∃ c : OnCircles k →₀ ℚ, (∀ D ∈ c.support, D.order = d) ∧
    (x d : ReducedSpace R k) = c.sum fun D q => algebraMap ℚ R q • ReducedSpace.of R D

/-- An element of the completed space of framed chord diagrams is rational when each of its
terms is a linear combination, with rational coefficients, of classes of chord diagrams: the term
of degree `d` is the sum of `c D • [D]` over the diagrams `D` for some finitely supported rational
function `c` on the diagrams with `d` chords.

See more: le-murakami-universal-vk p.15
See more: le-murakami-universal-vk p.14
Convention: the source takes the chord diagrams over the rational numbers inside those over the complex numbers; here each term is asked to lie in the rational span of the classes of the diagrams of its order, in the space of framed chord diagrams over any commutative algebra `R` over the rational numbers. -/
def Space.Completed.IsRational [Algebra ℚ R] (x : Space.Completed R k) : Prop :=
  ∀ d : ℕ, ∃ c : OnCircles k →₀ ℚ, (∀ D ∈ c.support, D.order = d) ∧
    (x d : Space R k) = c.sum fun D q => algebraMap ℚ R q • Space.of R D

end ChordDiagram

end
