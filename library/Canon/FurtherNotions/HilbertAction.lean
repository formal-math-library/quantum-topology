/-
The action of the elliptic Hall algebra on the K-theory of the Hilbert schemes of the plane.
-/
import Canon.EllipticHall.MacdonaldRepresentation
import Canon.FurtherNotions.HilbertAction.Correspondence
import Canon.FurtherNotions.HilbertAction.TangentSpaces

/-!
# The geometric action on the K-theory of the Hilbert schemes

Half of the elliptic Hall algebra acts on the localised equivariant K-theory of the Hilbert schemes
of points of the plane, by products with classes of the tautological bundle and by the
correspondences of the nested Hilbert schemes of the pairs of ideals `I ⊃ J` with `dim I / J = 1`.
By the localisation theorem the classes of the skyscraper sheaves at the fixed points are a basis of
the K-theory, and the action is written in this basis.

## Main definitions

* `FurtherNotions.HilbertAction.IsTautologicalProduct q t k T`: `T` is the product with a class of the
  tautological bundle.
* `FurtherNotions.HilbertAction.IsNestedCorrespondence q t m P`: `P` is the correspondence with a power
  of the line bundle.
* `FurtherNotions.HilbertAction.IsGeometricAction q t A`: `A` is the geometric action.

## Conventions

The text of the source is not followed to the letter in these points:
* the source describes the operators of all slopes, by the schemes of longer flags of ideals.  The
  matrix coefficient that p. 14 prints for `P_(N,M)` has one factor `χ` too many for each box; it is
  that of `P_(N,M+N)`, as p. 15, where `P_(n,0)` multiplies by `p_n`, and p. 25, where
  `P_(n,1) 1 = e_n`, show;
* the generator `u_(0,k)` has the sign of `k` and no constant term, as on p. 11; the constant of
  p. 14 belongs to `P_(0,k)`;
* `q` and `t` are the characters of the axes of points of the plane, so that the weights `q^j t^i`
  of the source belong to the duals of the tautological bundle and of the line bundle;
* the parameters of the algebra are `q⁻¹` and `t`; with them `(q - 1) u_(1,0)` is the multiplication
  by `p₁ / (1 - t⁻¹)` under the isomorphism of the K-theory with the symmetric functions (p. 15).
-/

noncomputable section

namespace FurtherNotions.HilbertAction

open CategoryTheory EllipticHall EllipticHall.HallAlgebra Supplements Supplements.HilbertKTheory

variable {K : Type*} [Field K] (q t : K)

/-- `T` is the product with the class `ψ^k [V^∨]` on the K-theory of the Hilbert schemes of points
of the plane, where the tautological bundle `V` has the fibre `ℂ[x, y] / I` at `I`: the class of the
skyscraper sheaf at a fixed point is multiplied with the class of the fibre there. -/
def IsTautologicalProduct (k : ℤ) (T : Module.End K (HilbertKTheory q t)) : Prop :=
  ∀ μ : YoungDiagram, T (fixedPointClass q t μ) =
    adamsClass q t (quotientPart ⊤ (fixedIdeal μ)) k • fixedPointClass q t μ

/-- `P` is the operator `c ↦ p⁺_*(L ^ m ⊗ p⁻^*(c))` on the K-theory of the Hilbert schemes of the
plane: a class is pulled back from `I` to the nested Hilbert scheme of the pairs `I ⊃ J` with
`dim I / J = 1`, multiplied with the `m`-th power of the line bundle `L` with the fibres `I / J` and
pushed forward to `J`.  The pull-back takes the class of every equivariant vector bundle to that of
its pull-back, by `FurtherNotions.HilbertAction.isNestedCorrespondence_iff_pullBack`.

If `q` and `t` are algebraically independent, the tensor powers of the dual of the tautological
bundle span the K-theory, so they determine the pull-back, which takes them to the same powers over
the pairs.  As `q` and `t` are the characters of the axes of points of the plane, the weights
`q^i t^j` of the source are those of the dual of `L`: the weights of `L` are their inverses.

See more: gorsky-negut-refined-knot-invariants p.14
Convention: the case k = n = 1 of the formula for P_(kn,km); the pull-back of classes is given by that of the tensor powers of the dual of the tautological bundle, which span K; q and t are the characters of the axes of points, so the source's weights q^i t^j are those of the dual of L. -/
def IsNestedCorrespondence (m : ℤ) (P : Module.End K (HilbertKTheory q t)) : Prop :=
  ∀ d : ℕ, ∃ (pull : KTheory q t {d} →ₗ[K] KTheory q t {d, d + 1})
    (L : KTheory q t {d, d + 1} ≃ₗ[K] KTheory q t {d, d + 1})
    (push : KTheory q t {d, d + 1} →ₗ[K] KTheory q t {d + 1}),
    (∀ k, pull (sheafClass q t ((forms d)^[k] (structureSheaf _))) =
      sheafClass q t ((forms d)^[k] (structureSheaf _))) ∧
    (∀ F, IsCoherent F → L (sheafClass q t (lineForms d F)) = sheafClass q t F ∧
      push (sheafClass q t F) = ∑ᶠ i : ℕ, (-1 : ℤ) ^ i • sheafClass q t (directImage i F)) ∧
    ∀ c, P (.of _ d c) = .of _ (d + 1) (push ((L ^ m) (pull c)))

variable [CharZero K]

/-- `A` is the geometric action of half of the elliptic Hall algebra on the localised equivariant
K-theory of the Hilbert schemes of points of the plane.  By the localisation theorem the classes
`I_μ` of the skyscraper sheaves at the fixed points are a basis of the K-theory, and `A a` is the
matrix in this basis of the operator by which `a` acts.

The generator `u_(0,k)` multiplies with a class of the tautological bundle, and `q u_(1,m)` is the
correspondence of the nested Hilbert schemes with the `m`-th power of the dual of their line bundle.
These elements generate the algebra, so they determine the action.  By
`FurtherNotions.HilbertAction.isGeometricAction_iff_forall_slopeGenerator` this is the action of the
source: `A` is geometric exactly if the generators of all slopes have the matrix coefficients of the
schemes of flags of ideals.

See more: gorsky-negut-refined-knot-invariants p.12
See more: gorsky-negut-refined-knot-invariants p.13
See more: gorsky-negut-refined-knot-invariants p.14
Convention: only the generators u_(0,k), u_(1,m) of E^≥ are prescribed, the other P_(n,m) follow; p. 14 prints for P_(N,M) the coefficient of P_(N,M+N); the weights q^i t^j are those of the duals of T and L; P_(1,m) = q u_(1,m), P_(0,k) = ±u_(0,k) + a constant; parameters (q⁻¹, t) for P(q; t⁻¹). -/
structure IsGeometricAction
    (A : nonnegative q⁻¹ t →ₐ[K] Module.End K (YoungDiagram →₀ K)) : Prop where
  /-- The characters of the torus are independent. -/
  independent : AlgebraicIndependent ℚ ![q, t]
  /-- The classes of the fixed points are a basis of the K-theory.  On the K-theory `u_(0,k)`, with
  the sign of `k`, multiplies with a class of the tautological bundle, and `q u_(1,m)` is the
  correspondence of the nested Hilbert schemes with the `m`-th power of the dual of their line
  bundle. -/
  exists_basis : ∃ b : Module.Basis YoungDiagram K (HilbertKTheory q t), ⇑b = fixedPointClass q t ∧
    ∀ (x : Index) (hx : 0 ≤ (x : ℤ × ℤ).1),
      let u := b.repr.symm.conj (A (nonnegativeU q⁻¹ t x hx))
      ((x : ℤ × ℤ).1 = 0 → IsTautologicalProduct q t (x : ℤ × ℤ).2 ((x : ℤ × ℤ).2.sign • u)) ∧
      ((x : ℤ × ℤ).1 = 1 → IsNestedCorrespondence q t (-(x : ℤ × ℤ).2) (q • u))

end FurtherNotions.HilbertAction

end
