import Canon.Algebra.Homology.MatrixFactorization.Duplex
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.CliffordAlgebra.Grading
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic

/-!
# The Koszul factorization of a module with a vector and a linear form

For a module `N` over a commutative ring `R`, a linear map `α : R → N` and a linear form
`β : N → R`, the odd endomorphism `x ↦ α(1) ∧ x + β ⌋ x` of the exterior algebra `ΛN` squares to
multiplication by `β(α(1))`. Restricted to the even and odd parts of `ΛN` it gives the
factorization `{α, β} : Λ^even N → Λ^odd N → Λ^even N` of Khovanov and Rozansky
(`Duplex.exteriorKoszulFactorization`).
-/

universe v u

variable {R : Type u} [CommRing R] {N : Type v} [AddCommGroup N] [Module R N]

variable (R N) in
/-- The even part `Λ^even N = ⊕ᵢ Λ^{2i} N` (for `i = 0`) and the odd part
`Λ^odd N = ⊕ᵢ Λ^{2i+1} N` (for `i = 1`) of the exterior algebra. -/
def ExteriorAlgebra.evenOddPart (i : ZMod 2) : Submodule R (ExteriorAlgebra R N) :=
  CliffordAlgebra.evenOdd (0 : QuadraticForm R N) i

namespace CliffordAlgebra

/-- Contraction with a linear form exchanges the even and the odd part of `ΛN`. -/
theorem contractLeft_mem_evenOdd_zero (β : Module.Dual R N) {i j : ZMod 2} (hij : i + 1 = j)
    {x : ExteriorAlgebra R N} (hx : x ∈ evenOdd (0 : QuadraticForm R N) i) :
    contractLeft β x ∈ evenOdd (0 : QuadraticForm R N) j := by
  subst hij
  have hmul : ∀ {k l m : ZMod 2} {y z : ExteriorAlgebra R N},
      y ∈ evenOdd (0 : QuadraticForm R N) k → z ∈ evenOdd (0 : QuadraticForm R N) l → k + l = m →
        y * z ∈ evenOdd (0 : QuadraticForm R N) m
    | _, _, _, _, _, hy, hz, rfl => SetLike.mul_mem_graded hy hz
  induction x, hx using evenOdd_induction with
  | range_ι_pow v hv =>
    rcases (by decide : ∀ k : ZMod 2, k = 0 ∨ k = 1) i with rfl | rfl
    · change v ∈ LinearMap.range (ι (0 : QuadraticForm R N)) ^ 0 at hv
      obtain ⟨r, rfl⟩ := Submodule.mem_one.mp (by rwa [pow_zero] at hv)
      rw [contractLeft_algebraMap]
      exact zero_mem _
    · change v ∈ LinearMap.range (ι (0 : QuadraticForm R N)) ^ 1 at hv
      obtain ⟨n, rfl⟩ := LinearMap.mem_range.mp (by rwa [pow_one] at hv)
      rw [contractLeft_ι, show (1 + 1 : ZMod 2) = 0 by decide]
      exact one_le_evenOdd_zero _ (Submodule.algebraMap_mem _)
  | add x y _ _ hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | ι_mul_ι_mul m₁ m₂ x hx ih =>
    have h1 := ι_mem_evenOdd_one (0 : QuadraticForm R N)
    rw [mul_assoc, contractLeft_ι_mul, contractLeft_ι_mul]
    exact sub_mem (Submodule.smul_mem _ _ (hmul (h1 m₂) hx (add_comm _ _)))
      (hmul (h1 m₁) (sub_mem (Submodule.smul_mem _ _ hx)
        (hmul (h1 m₂) ih ((by decide : ∀ k : ZMod 2, 1 + (k + 1) = k) i))) (add_comm _ _))

/-- The map `x ↦ a ∧ x + β ⌋ x` exchanges the even and the odd part of `ΛN`. -/
theorem wedge_add_contract_mem_evenOddPart (a : N) (β : Module.Dual R N) {i j : ZMod 2}
    (hij : i + 1 = j) {x : ExteriorAlgebra R N} (hx : x ∈ ExteriorAlgebra.evenOddPart R N i) :
    (LinearMap.mulLeft R (ι (0 : QuadraticForm R N) a) + contractLeft β :
        ExteriorAlgebra R N →ₗ[R] ExteriorAlgebra R N) x ∈ ExteriorAlgebra.evenOddPart R N j := by
  subst hij
  rw [LinearMap.add_apply, LinearMap.mulLeft_apply]
  refine add_mem ?_ (contractLeft_mem_evenOdd_zero β rfl hx)
  have h := SetLike.mul_mem_graded (ι_mem_evenOdd_one (0 : QuadraticForm R N) a) hx
  rwa [add_comm] at h

/-- The map `x ↦ a ∧ x + β ⌋ x` squares to multiplication by `β(a)`. -/
theorem wedge_add_contract_sq (a : N) (β : Module.Dual R N) (x : ExteriorAlgebra R N) :
    (LinearMap.mulLeft R (ι (0 : QuadraticForm R N) a) + contractLeft β :
        ExteriorAlgebra R N →ₗ[R] ExteriorAlgebra R N)
      ((LinearMap.mulLeft R (ι (0 : QuadraticForm R N) a) + contractLeft β :
        ExteriorAlgebra R N →ₗ[R] ExteriorAlgebra R N) x) = β a • x := by
  simp only [LinearMap.add_apply, LinearMap.mulLeft_apply, map_add, contractLeft_ι_mul,
    contractLeft_contractLeft, ← mul_assoc, ι_sq_scalar, zero_apply, map_zero, zero_mul]
  abel

end CliffordAlgebra

namespace Duplex

open CliffordAlgebra

/-- The factorization `{α, β}` of a module `N` with a linear map `α : R → N` and a linear form
`β : N → R`: the `(R, β(α(1)))`-duplex `Λ^even N → Λ^odd N → Λ^even N` whose two maps are both
`x ↦ α(1) ∧ x + β ⌋ x`, wedge with `α(1)` plus contraction with `β`.
Here `N` is any `R`-module; the source takes `N` free of finite rank. Wedge and contraction are
both taken on the left.
See more: khovanov-rozansky-matrix-factorizations-i p.16
See more: khovanov-rozansky-matrix-factorizations-i p.17 -/
def exteriorKoszulFactorization (α : R →ₗ[R] N) (β : Module.Dual R N) :
    Duplex.{max u v} R (β (α 1)) where
  X₀ := ModuleCat.of R (ExteriorAlgebra.evenOddPart R N 0)
  X₁ := ModuleCat.of R (ExteriorAlgebra.evenOddPart R N 1)
  d₀ := (LinearMap.mulLeft R (ι (0 : QuadraticForm R N) (α 1)) + contractLeft β :
      ExteriorAlgebra R N →ₗ[R] ExteriorAlgebra R N).restrict fun _ hx =>
    wedge_add_contract_mem_evenOddPart (α 1) β (i := 0) (j := 1) (by decide) hx
  d₁ := (LinearMap.mulLeft R (ι (0 : QuadraticForm R N) (α 1)) + contractLeft β :
      ExteriorAlgebra R N →ₗ[R] ExteriorAlgebra R N).restrict fun _ hx =>
    wedge_add_contract_mem_evenOddPart (α 1) β (i := 1) (j := 0) (by decide) hx
  d₁_comp_d₀ := LinearMap.ext fun x => Subtype.ext (wedge_add_contract_sq (α 1) β x)
  d₀_comp_d₁ := LinearMap.ext fun x => Subtype.ext (wedge_add_contract_sq (α 1) β x)

end Duplex
