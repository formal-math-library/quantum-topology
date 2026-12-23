/-
The standard isomorphism of the skein algebra of oriented tangles with the Hecke algebra.
-/
import Canon.Lemmas.ComparisonTheorems.TangleSkein.MortonTraczyk
import Canon.Lemmas.Hecke.Seminormal.BaseChange

/-!
# The standard isomorphism over a commutative ring

## Main results

* `ComparisonTheorems.TangleSkein.standardIso`: the isomorphism, for a unit `s` with `s - s⁻¹` invertible.
* `ComparisonTheorems.TangleSkein.isStandardIso_standardIso`: it is standard.
-/

open MixedLemmas.Homfly

universe w

noncomputable section

namespace ComparisonTheorems.TangleSkein

variable {R : Type w} [CommRing R] (x v s : Rˣ) (hs : IsUnit ((s : R) - ↑s⁻¹)) (n : ℕ)

/-- **The standard isomorphism** of the skein algebra of oriented `n`-tangles with the Hecke
algebra, for a unit `s` of the coefficient ring with `s - s⁻¹` invertible. -/
def standardIso : MixedLemmas.Homfly.TangleAlgebra R x v ((s : R) - ↑s⁻¹) n ≃ₐ[R]
    HeckeAlgebraB R ((s : R) ^ 2 - 1) ((s : R) ^ 2) n :=
  ((heckeEquiv x v hs n).symm.trans (HeckeAlgebraB.rescale n s _ 1)).trans
    (HeckeAlgebraB.congrParam n (by rw [mul_sub, Units.mul_inv, pow_two]) (mul_one _))

/-- The value at a crossing. -/
theorem standardIso_ofBraid (i : Fin (n - 1)) :
    standardIso x v s hs n (MixedLemmas.Homfly.TangleAlgebra.ofBraid x v _ (Braid.BraidGroup.σ i)) =
      ((x : R) * ↑s⁻¹) • HeckeAlgebraB.T ((s : R) ^ 2 - 1) ((s : R) ^ 2) i := by
  have h : MixedLemmas.Homfly.TangleAlgebra.ofBraid x v ((s : R) - ↑s⁻¹) (Braid.BraidGroup.σ i) =
      heckeEquiv x v hs n ((x : R) • HeckeAlgebraB.T _ 1 i) := by
    rw [map_smul, heckeEquiv_T, smul_smul, Units.mul_inv, one_smul]
  rw [h]
  change HeckeAlgebraB.congrParam n _ _ (HeckeAlgebraB.rescaleHom n s _ 1
    ((heckeEquiv x v hs n).symm (heckeEquiv x v hs n _))) = _
  rw [AlgEquiv.symm_apply_apply, map_smul, HeckeAlgebraB.rescaleHom_T, smul_smul, map_smul,
    HeckeAlgebraB.congrParam_apply_T]

/-- The standard isomorphism is standard. -/
theorem isStandardIso_standardIso :
    MixedLemmas.Homfly.IsStandardIso (s : R) (standardIso x v s hs n) :=
  ⟨s, rfl, rfl, rfl, standardIso_ofBraid x v s hs n⟩

end ComparisonTheorems.TangleSkein

end
