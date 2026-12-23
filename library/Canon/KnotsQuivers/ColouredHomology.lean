/-
Reduced HOMFLY-PT homology coloured by symmetric powers, and its Poincaré polynomials.
-/
import Canon.Braid.Closure
import Canon.Braid.ExponentSum
import Canon.KnotsQuivers.CabledWord
import Canon.KnotsQuivers.SymmetrizerFamily
import Canon.KnotsQuivers.RefinedField
import Canon.Lemmas.Soergel.HochschildOperators
import Canon.Lemmas.Soergel.Symmetrizer.TorusComplex
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Reduced coloured HOMFLY-PT homology of knots

For a knot that is the closure of a braid word, the complex of the `r`-cable of the word, times
the finite symmetrizer on the first block of `r` strands, is closed on the strands outside the
block by Hochschild cohomology; on the block only the part of Hochschild degree zero is kept, a
variable of the block is set to zero, and then the homology is taken.

* `KnotsQuivers.ReducedBlockHomology M r a j b`: this homology in one tridegree.
* `KnotsQuivers.IsReducedSymmetricSuperpolynomial K P`: `P r` is the Poincaré polynomial of the
  reduced homology of the knot `K` coloured by the `r`-th symmetric power, computed from one
  braid for all colours.
-/

noncomputable section

namespace KnotsQuivers

open Soergel
open scoped Manifold

section Block

variable {k : Type} [CommRing k] {n : ℕ} (M : BimoduleComplex k n) (r : ℕ)

/-- The variables outside the block of the first `r`. -/
def outsideBlock (n r : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i => r ≤ i.val

/-- The part of Hochschild degree zero with respect to the block of the first `r` variables: the
classes, for the variables outside the block, on which each variable of the block acts alike from
the left and from the right. -/
def blockInvariants : Submodule k (M.HochschildTotal (outsideBlock n r)) :=
  ⨅ (i : Fin n) (_ : i.val < r),
    LinearMap.ker (M.hochschildEnd (outsideBlock n r) ⟨M.theta i, M.theta_mem_biCentralizer i⟩)

/-- The multiples of the first variable among the invariant classes of the block. -/
def blockMultiples : Submodule k (M.HochschildTotal (outsideBlock n r)) :=
  ⨆ (i : Fin n) (_ : i.val = 0),
    (blockInvariants M r).map (TwistedAction.hochschildX M (outsideBlock n r) i)

/-- The invariant classes of the tridegree `(a, j, b)` that are cycles modulo the multiples of
the first variable. -/
def blockCycles (a j b : ℤ) : Submodule k (M.HochschildTotal (outsideBlock n r)) :=
  M.hochschildPiece (outsideBlock n r) a j b ⊓ blockInvariants M r ⊓
    (blockMultiples M r).comap (M.hochschildDifferential (outsideBlock n r))

/-- The boundaries modulo the multiples of the first variable. -/
def blockBoundaries : Submodule k (M.HochschildTotal (outsideBlock n r)) :=
  (blockInvariants M r).map (M.hochschildDifferential (outsideBlock n r)) ⊔ blockMultiples M r

set_option backward.inferInstanceAs.wrap false in
/-- The reduced homology at the block of the first `r` variables, in internal degree `a`,
Hochschild degree `j` and homological degree `b`, of a complex of graded bimodules: apply to
every term Hochschild cohomology in the variables outside the block and then, in the variables of
the block, Hochschild cohomology of degree zero; divide by the multiples of the first variable;
take homology. For `r = 1` and the complex of a braid word that closes to a knot this is the
reduced homology at the first strand, and for a symmetrizer alone, the unknot, it is one
dimensional: reducing a coloured theory keeps degree zero on the coloured base strand and sets its
variable to zero. The degrees are not normalised. -/
def ReducedBlockHomology (a j b : ℤ) : Type :=
  ↥(blockCycles M r a j b) ⧸ (blockBoundaries M r).submoduleOf (blockCycles M r a j b)
deriving AddCommGroup, Module k

end Block

/-- The complex of the `r`-cable of a braid word with one box on the first `r` strands: the tensor
product with the `r`-th member of a family of symmetrizers, which is the projector of the colour
reduced by its endomorphisms `u_2, …, u_r`. -/
def colouredComplex (K : (l : ℕ) → BimoduleComplex ℚ l) (r : ℕ) {n : ℕ}
    (w : List (Fin (n - 1) × Bool)) : BimoduleComplex ℚ (n * r) :=
  (rouquierEH ℚ (n * r) (cableWord r w)).tensor ((K r).extendTo (n * r))

/-- The monomial `a ^ A q ^ Q t ^ T` that a class of internal degree `a'`, Hochschild degree `j`
and homological degree `b` gives to the Poincaré polynomial, for a word on `n` strands with
exponent sum `e`, in the colour `r`: `A = r (n - 1) - r e - 2 j`,
`Q = -(a' + 2 j + r (n - 1) + r (r - 1) (e + 1))` and `T = a' + j + b + r (n - 1 - e)`. -/
def colouredMonomial (n : ℕ) (e : ℤ) (r : ℕ) (a' j b : ℤ) : AQTField :=
  AQTField.a ^ ((r : ℤ) * (n - 1) - r * e - 2 * j) *
      AQTField.q ^ (-(a' + 2 * j + r * (n - 1) + r * (r - 1) * (e + 1))) *
    AQTField.t ^ (a' + j + b + r * ((n : ℤ) - 1 - e))

/-- `P r (a, q, t)` is, for every `r`, the Poincaré polynomial of the reduced HOMFLY-PT homology of
`K` coloured by the `r`-th symmetric power: `P 0 = 1`; finite symmetrizers `K_r` exist; and a braid
word closes to `K` such that for `r ≥ 1` and any symmetrizers (unique up to homotopy) the reduced
block homology is finite-dimensional, in finitely many tridegrees, of graded dimension `P r` in the
framing zero gradings. The value does not depend on the braid, the unknot has `1`, and at `t = -1`
it is the reduced HOMFLY-PT invariant coloured by `S^r`.

Killing `u_1, …, u_r` on the projector `P_r` leaves `K_r` with one variable killed; killing the
base strand's exterior generators as well divides by the unknot's series.  `a` is the Hochschild
degree, `q` the quantum one, `t` the homological degree `t_c` less the quantum one, which in the
quadruply graded theory is `t_r` less the fourth degree `Q`.  At `t = -1` the skein relation is that
of the factor `(a - a⁻¹) / (q - q⁻¹)` of the unknot, so the `3₁` of the source's p.9, positive in
`a`, is the left-handed trefoil.  Colour one's homological grading is recovered at `(a, q t, t)`,
where the degrees are `(-a, -q, -t)` in those of `Soergel.reducedPiece`.  With the variables
`q = Q²`, `a = A Q⁻²`, `t = T² Q⁻²` of Elias–Hogancamp at `(t² / q², a⁻² / t, q²)`, their
right-handed trefoil `a (t q)^(-1/2) (q + t + a)` is the value here in the colour one.

See more: krss-knots-quivers-correspondence p.8
See more: hogancamp-mellit-torus-link-homology p.18
See more: elias-hogancamp-torus-link-homology p.28
Convention: putative `H^{S^r}` is cabled homology reduced: box `K_r` (`P_r` less `u_2…u_r`), `x_1` killed, HH⁰ on it (unknot 1), one braid for all r; `t` is homological less q-degree: p.9's `t_r` is this at `(a, qt, t)` if r = 1, differs by degree `Q` if r ≥ 2; `aP₊-a⁻¹P₋=(q-q⁻¹)P₀` at t = -1: 3₁ left-handed. -/
def IsReducedSymmetricSuperpolynomial (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
    (P : ℕ → AQTField) : Prop :=
  P 0 = 1 ∧ (∃ S : (l : ℕ) → BimoduleComplex ℚ l, IsSymmetrizerFamily S) ∧
    ∃ (n : ℕ) (w : List (Fin (n - 1) × Bool)),
      Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) K ∧
      ∀ r : ℕ, 1 ≤ r → ∀ S : (l : ℕ) → BimoduleComplex ℚ l, IsSymmetrizerFamily S →
        (∀ a j b, Module.Finite ℚ (ReducedBlockHomology (colouredComplex S r w) r a j b)) ∧
        {x : ℤ × ℤ × ℤ |
          Nontrivial (ReducedBlockHomology (colouredComplex S r w) r x.1 x.2.1 x.2.2)}.Finite ∧
        P r = ∑ᶠ x : ℤ × ℤ × ℤ,
          Module.finrank ℚ (ReducedBlockHomology (colouredComplex S r w) r x.1 x.2.1 x.2.2) •
            colouredMonomial n (Multiplicative.toAdd (Braid.BraidGroup.exponentSum n
              (Braid.BraidGroup.mk n (FreeGroup.mk w)))) r x.1 x.2.1 x.2.2

end KnotsQuivers
