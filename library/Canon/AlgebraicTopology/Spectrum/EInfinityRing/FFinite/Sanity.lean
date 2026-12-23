import Canon.AlgebraicTopology.Spectrum.EInfinityRing.FFinite
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.FieldTheory.Finite.Basic

universe u

open Polynomial

namespace PthRootAlgebraSanity

variable (p : ℕ) [Fact p.Prime]

/-- Test (Lurie EC II, Notation 3.3.5): for `R = 𝔽_p`, `R^{1/p}` is `𝔽_p` and `φ_R` is the
identity, since `x ^ p = x` for every `x ∈ 𝔽_p`: `𝔽_p^{1/p} ≃ 𝔽_p` as `𝔽_p`-algebras by
`x^{1/p} ↦ x`. -/
theorem zmod_algEquiv :
    ∃ e : PthRootAlgebra (ZMod p) p ≃ₐ[ZMod p] ZMod p,
      ∀ x : ZMod p, e (PthRootAlgebra.root (ZMod p) p x) = x :=
  ⟨{ (PthRootAlgebra.root (ZMod p) p).symm with commutes' := fun x => ZMod.pow_card x },
    fun _ => rfl⟩

/-- Agreement with Mathlib: when `R` has characteristic `p`, the Frobenius `φ_R` making `R^{1/p}`
an `R`-algebra is Mathlib's `frobenius R p`. -/
theorem frobeniusHom_eq_frobenius (R : Type u) [CommRing R] [Algebra (ZMod p) R] [CharP R p] :
    PthRootAlgebra.frobeniusHom R p = frobenius R p :=
  RingHom.ext fun _ => rfl

/-- Characterisation (Lurie EC II, Notation 3.3.5): the structure map `R → R^{1/p}` sends `x` to
`(x^{1/p}) ^ p`, i.e. it is the Frobenius `x ↦ x ^ p` of the underlying ring. -/
theorem root_pow (R : Type u) [CommRing R] [Algebra (ZMod p) R] (x : R) :
    PthRootAlgebra.root R p x ^ p = algebraMap R (PthRootAlgebra R p) x :=
  rfl

/-- Non-instance: for the non-perfect `𝔽_p`-algebra `𝔽_p[X]` the structure map
`𝔽_p[X] → 𝔽_p[X]^{1/p}` is not surjective: `X^{1/p}` is not in its image, since `X` is not a
`p`-th power in `𝔽_p[X]` (degrees). So `R^{1/p}` is not `R` with the identity structure map. -/
theorem not_surjective_algebraMap_polynomial :
    ¬ Function.Surjective (algebraMap (ZMod p)[X] (PthRootAlgebra (ZMod p)[X] p)) := by
  intro h
  obtain ⟨Y, hY⟩ := h (PthRootAlgebra.root (ZMod p)[X] p X)
  have hY' : Y ^ p = X := hY
  have hdeg := congrArg natDegree hY'
  rw [natDegree_pow, natDegree_X] at hdeg
  exact (Fact.out : p.Prime).not_dvd_one ⟨_, hdeg.symm⟩

end PthRootAlgebraSanity

