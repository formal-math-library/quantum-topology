/-
The coloured HOMFLYPT invariants of the iterated algebraic cables of the unknot.
-/
import Canon.Homfly.IteratedCable

/-!
# Coloured HOMFLYPT invariants of iterated algebraic cables

A framed knot in space is given by a tubular neighbourhood: an embedding of the thickened annulus
which takes the core to the knot and the annulus to a band along its framing.  An algebraic cable
of a framed knot runs on a torus around it and is framed by this torus.  Starting from the 0-framed
unknot one gets the framed knots `K(m, n)` of Morton and Samuelson, whose coloured invariants are
taken in the skein of space.

## Main definitions

* `FurtherTheorems.MortonSamuelson.IsAlgebraicCable x j j'`: the framed knot of `j'` is the algebraic
  `x` cable of that of `j`.
* `FurtherTheorems.MortonSamuelson.IsIteratedCable xs j`: the framed knot of `j` is `K(m, n)`.
* `FurtherTheorems.MortonSamuelson.IsHomflyptInvariant v s xs μ J`: the scalar `J` is the invariant
  `J^H` of `K(m, n)` coloured by `μ`.
-/

noncomputable section

namespace FurtherTheorems.MortonSamuelson

open scoped ContDiff Manifold
open Skein Homfly Homfly.FramedAnnulus

/-- The framed knot with the tubular neighbourhood `j'` is the algebraic `(m, n)` cable of the
framed knot with the tubular neighbourhood `j`: it runs on a torus around this knot, homologous to
`m L + n M` for the longitude `L` of the framing and the meridian `M`, and is framed by the torus.
Both neighbourhoods are read as thickened annuli by the framings, and that of the cable lies in
that of the knot by `Homfly.FramedAnnulus.cableInclusion`.

See more: morton-samuelson-homflypt-skein-algebra p.29
Convention: M is P_(0,1), by the identification of p. 31; with the eigenvalues of p. 30 it has linking number -1 with the knot, so n > 0 gives mirror images of algebraic knots (against p. 29's aside); a framed knot is given by a tubular neighbourhood, and of the isotopic curves on parallel tori one is named. -/
def IsAlgebraicCable {M : Type*} (x : ℤ × ℤ) (j j' : (Circle × ℝ) × ℝ → M) : Prop :=
  ∃ γ : Matrix.SpecialLinearGroup (Fin 2) ℤ, (γ 0 0, γ 1 0) = x ∧ j' = j ∘ cableInclusion γ

/-- The framed knot in space with the tubular neighbourhood `j` is the iterated cable `K(m, n)` of
the unknot for the sequence `(m₁, n₁), …, (m_k, n_k)`: without pairs it is the 0-framed unknot, the
unit circle of the horizontal plane with a band in this plane, and with a last pair `(m, n)` more it
is the algebraic `(m, n)` cable of the one before.

See more: morton-samuelson-homflypt-skein-algebra p.29
Convention: space is ℝ³ in place of S³; the empty sequence is allowed and gives the unknot. -/
inductive IsIteratedCable : List (ℤ × ℤ) → ((Circle × ℝ) × ℝ → EuclideanSpace ℝ (Fin 3)) → Prop
  /-- The 0-framed unknot. -/
  | unknot : IsIteratedCable [] unknotTube
  /-- One more cabling. -/
  | cable {xs : List (ℤ × ℤ)} {x : ℤ × ℤ} {j j' : (Circle × ℝ) × ℝ → EuclideanSpace ℝ (Fin 3)}
      (h : IsIteratedCable xs j) (hx : IsAlgebraicCable x j j') : IsIteratedCable (xs ++ [x]) j'

variable {K : Type*} [Field K]

/-- The scalar `J` is the coloured HOMFLYPT invariant `J^H(m, n, λ; v, s)`: the value in the skein
of space of the iterated cable `K(m, n)` coloured by `Q_λ`.  That is, the element `Q_λ` of the skein
of the solid torus, placed in a tubular neighbourhood of the framed knot `K(m, n)`, is `J` times the
empty link.  It may equally be read in the 3-sphere of the source:
`FurtherTheorems.MortonSamuelson.isHomflyptInvariant_iff_sphere`.

See more: morton-samuelson-homflypt-skein-algebra p.29
Convention: any field with units v, s and s - s⁻¹ ≠ 0 in place of the source's ring; space is ℝ³ in place of S³; a relation in J, which has at most one solution. -/
def IsHomflyptInvariant (v s : Kˣ) (xs : List (ℤ × ℤ)) (μ : YoungDiagram) (J : K) : Prop :=
  (s : K) - ↑s⁻¹ ≠ 0 ∧ ∃ (j : (Circle × ℝ) × ℝ → EuclideanSpace ℝ (Fin 3))
    (hj : ContMDiff (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ j)
    (hinj : Function.Injective j)
    (ho : (thickenedOrientation annulusOrientation).Preserves (Manifold.Orientation.euclidean 3) j)
    (Q : AnnulusAlgebra v s), IsIteratedCable xs j ∧ IsIdempotentClosure v s μ Q ∧
      FramedSkein.map _ _ _ hj hinj ho Q =
        J • FramedSkein.mk _ _ _ _ Fin.elim0 (IsBandFamily.of_fin_zero _)

end FurtherTheorems.MortonSamuelson

end
