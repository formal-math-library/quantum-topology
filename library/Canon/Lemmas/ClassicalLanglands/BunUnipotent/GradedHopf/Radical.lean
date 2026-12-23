import Canon.ClassicalLanglands.BorelTorus
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.GradedHopf.Positive

/-!
# The unipotent radical of a Borel subgroup, graded by its maximal torus

The maximal torus lies in the Borel subgroup, so it normalises the unipotent radical and acts on
it by conjugation. In characteristic zero the functions on the radical are then graded by the
characters, positively for every cocharacter that is positive on the weights of its Lie algebra.

## Main results

* `HopfAlgebra.BorelTorus.isNormalised_radical`: the torus normalises the radical.
* `HopfAlgebra.BorelTorus.character_separating`: the characters are separated by the points.
* `HopfAlgebra.BorelTorus.isPositiveGrading_radical`: positivity from the weights.
-/

noncomputable section

universe u

namespace HopfAlgebra.BorelTorus

open PositiveGradedBialgebra

variable {k H X : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (P : BorelTorus k H X)

/-- The points of the torus kill the ideal of the Borel subgroup. -/
theorem torusPoint_apply_eq_zero {R : Type u} [CommRing R] [Algebra k R]
    (t : Multiplicative X →* R) {a : H} (ha : a ∈ P.borel) :
    (HopfAlgebra.torusPoint (P.torus : H →ₐ[k] AddMonoidAlgebra k X) t).val.ofConv a = 0 := by
  have : (P.torus : H →ₐ[k] AddMonoidAlgebra k X) a = 0 := P.borel_le_ker_torus ha
  change AddMonoidAlgebra.lift k R X t ((P.torus : H →ₐ[k] AddMonoidAlgebra k X) a) = 0
  rw [this, map_zero]

/-- The maximal torus normalises the unipotent radical. -/
theorem isNormalised_radical : CharacterAction.IsNormalised P.torus P.radical :=
  fun R _ _ t g hg a ha => P.isUnipotentRadical.1.2.2.1 R
    (HopfAlgebra.torusPoint (P.torus : H →ₐ[k] AddMonoidAlgebra k X) t) g
    (fun _ hb => P.torusPoint_apply_eq_zero t hb) hg a ha

variable [CharZero k]

omit [IsAlgClosed k] [Module.Finite ℤ X] in
/-- The characters are separated by the rational points of the torus. -/
theorem character_separating (x y : X) (h : ∀ s : Multiplicative X →* k,
    s (Multiplicative.ofAdd x) = s (Multiplicative.ofAdd y)) : x = y :=
  eq_of_forall_character h

variable [DecidableEq X] [P.radical.IsHopfIdeal k] [Algebra.FiniteType k H]

/-- If a cocharacter is positive on the weights of the Lie algebra of the radical, the grading
of the functions on the radical by the characters is positive for it. -/
theorem isPositiveGrading_radical {deg : X →+ ℤ}
    (hw : ∀ x, deg x ≤ 0 →
      degreeDerivations (CharacterAction.conjugation P.isNormalised_radical).grading x = ⊥) :
    IsPositiveGrading deg (CharacterAction.conjugation P.isNormalised_radical).grading := by
  have : ConnectedSpace (PrimeSpectrum (H ⧸ P.radical)) := P.isUnipotentRadical.1.2.1.2.2
  have : Algebra.FiniteType k (H ⧸ P.radical) :=
    .of_surjective (Ideal.Quotient.mkₐ k P.radical) (Ideal.Quotient.mkₐ_surjective k P.radical)
  exact (CharacterAction.conjugation P.isNormalised_radical).isPositiveGrading_of_weights
    character_separating hw

end HopfAlgebra.BorelTorus
