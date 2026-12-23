import Mathlib.Algebra.Lie.UniversalEnveloping
import Mathlib.Algebra.Polynomial.AlgebraMap

universe u v

attribute [local instance 100] LieRing.ofAssociativeRing

open Polynomial

namespace UniversalEnvelopingAlgebra

variable (R : Type u) (L : Type v) [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The Rees algebra `Uℏ` of the universal enveloping algebra `U = U(g)` with respect to its PBW
filtration `U_{≤ n} = (R·1 ⊔ ι(g)) ^ n`: the `R`-subalgebra `⊕ₙ U_{≤ n} ℏⁿ` of `U[ℏ]` of the
polynomials `∑ uₙ ℏⁿ` with `uₙ ∈ U_{≤ n}`. The `x ℏ` (`x ∈ g`) and `ℏ` generate `Uℏ` and
satisfy `(xℏ)(yℏ) - (yℏ)(xℏ) = ℏ · [x, y]ℏ` over any `R`; `Uℏ` is presented by this relation
only when PBW holds (`R` a field, or `L` free over `R`), and in general it is a quotient of the
presented algebra.
See more: Bezrukavnikov–Finkelberg, *Equivariant Satake category and Kostant–Whittaker reduction*,
§2.2.
Catalogue: rt-def-rees-algebra-universal-enveloping-algebra. -/
def reesAlgebra : Subalgebra R (UniversalEnvelopingAlgebra R L)[X] where
  carrier := {f | ∀ n, f.coeff n ∈ (1 ⊔ LinearMap.range (ι R (L := L)).toLinearMap) ^ n}
  mul_mem' {f g} hf hg n := by
    show (f * g).coeff n ∈ _
    rw [coeff_mul]
    refine Submodule.sum_mem _ fun ij hij => ?_
    rw [← Finset.mem_antidiagonal.mp hij, pow_add]
    exact Submodule.mul_mem_mul (hf ij.1) (hg ij.2)
  add_mem' {f g} hf hg n := by
    show (f + g).coeff n ∈ _
    rw [coeff_add]; exact add_mem (hf n) (hg n)
  algebraMap_mem' r n := by
    show (algebraMap R (UniversalEnvelopingAlgebra R L)[X] r).coeff n ∈ _
    rw [algebraMap_apply, coeff_C]
    split_ifs with h
    · subst h; rw [pow_zero]; exact Submodule.mem_one.2 ⟨r, rfl⟩
    · exact zero_mem _

end UniversalEnvelopingAlgebra
