import Canon.KZ.Monodromy
import Mathlib.Analysis.Analytic.Basic

/-!
# The Knizhnik–Zamolodchikov equations

Let `𝔤` be a complex Lie algebra with a tensor `t` in `𝔤 ⊗ 𝔤`, in the source symmetric and
invariant, and let `V` be a `𝔤`-module. The Knizhnik–Zamolodchikov equations for a function `F`
of `n` distinct complex points with values in `V^{⊗n}` are the `n` equations
`∂F/∂z_a = (ℏ/2πi) ∑_{b ≠ a} t_ab / (z_a - z_b) · F`, where `t_ab` is `t` acting on the factors
`a` and `b` of the tensor power.

## Main definitions

* `KZ.IsSolutionOn`: a function on a region of configurations of `n` distinct points is analytic
  and satisfies the Knizhnik–Zamolodchikov equations.
-/

namespace KZ

open scoped TensorProduct

variable {n : ℕ} {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
variable (V : Type*) [AddCommGroup V] [Module ℂ V] [LieRingModule 𝔤 V] [LieModule ℂ 𝔤 V]

/-- The function `F`, with values in the tensor power `V^{⊗n}` of a module `V` over the complex
Lie algebra `𝔤`, is a solution on `U` of the Knizhnik–Zamolodchikov equations of the tensor `t`
in `𝔤 ⊗ 𝔤` and of the complex number `ħ`: the set `U` of points `z = (z_1, …, z_n)` of `ℂ^n` is
open and the coordinates of each of its points are pairwise distinct, `F` is analytic on `U`, and
at every point of `U` and for every index `a`,
`∂F/∂z_a = (ħ/2πi) ∑_{b ≠ a} (z_a - z_b)⁻¹ t_ab F`,
where `t_ab` is the operator `KZ.leg` on `V^{⊗n}`: for `t = ∑ x_k ⊗ y_k` it lets `x_k` act on the
factor `a` and `y_k` on the factor `b`.

See more: egno-tensor-categories p.286
See more: egno-tensor-categories p.285
Convention: analyticity and the partial derivatives are those of the complex functions obtained by applying each linear functional to `F`, which for `V` of finite dimension is the usual meaning; a region is an open set, not asked to be connected; stated for every tensor `t`, every module `V` and every `n`, where the source's `t` is symmetric and invariant, its `V` of finite dimension and its `n` positive. -/
def IsSolutionOn (ħ : ℂ) (t : 𝔤 ⊗[ℂ] 𝔤) (U : Set (Fin n → ℂ))
    (F : (Fin n → ℂ) → ⨂[ℂ]^n V) : Prop :=
  IsOpen U ∧ (∀ z ∈ U, Function.Injective z) ∧
    ∀ φ : Module.Dual ℂ (⨂[ℂ]^n V), AnalyticOnNhd ℂ (fun z => φ (F z)) U ∧
      ∀ z ∈ U, ∀ a : Fin n, deriv (fun w => φ (F (Function.update z a w))) (z a) =
        φ ((ħ / (2 * Real.pi * Complex.I)) •
          ∑ b ∈ Finset.univ.erase a, (z a - z b)⁻¹ • leg V t a b (F z))

end KZ
