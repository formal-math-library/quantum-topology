/-
The braiding on the lifted twisted skyscraper category `Sky_τ[t]`.
-/
import Canon.TensorCat.VecG.Braided
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Bundle
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-!
# The braiding on the lifted twisted skyscraper category

Let `T` be a torus with Lie algebra `t` and lattice `P`, the kernel of the exponential map, so
that `t = ℝ ⊗ P` and `T = t / P`. A class `τ` in `H⁴(BT; ℤ)` is a symmetric bilinear form
`⟨·,·⟩` on `P` with integer values and `⟨π, π⟩` even; it is non-degenerate when the form is.
The category `Sky_τ[t]` of twisted skyscraper sheaves on `t` has a trivialized tensor structure:
its objects are the finite-dimensional vector spaces graded by the additive group of `t`, the
skyscraper `ℂ_ξ` being the line of degree `ξ`, with `ℂ_ξ ⊗ ℂ_ξ' ≅ ℂ_{ξ + ξ'}` and trivial
associativity isomorphisms. Its braiding multiplies the exchange `ℂ_ξ ⊗ ℂ_ξ' ⟶ ℂ_ξ' ⊗ ℂ_ξ`
by the scalar `σ(ξ, ξ') = exp(-πi⟨ξ, ξ'⟩)`, the form being extended `ℝ`-bilinearly to `t`.

## Main definitions

* `TwistedSkyscraper.liftedSection B`: the section `σ(ξ, ξ') = exp(-πi B(ξ, ξ'))` of the trivial
  line bundle over `V × V`, for a real bilinear form `B` on `V`.
* `TwistedSkyscraper.liftedCocycle B`: the abelian 3-cocycle `(1, σ)` on the additive group
  of `V`.
* `TwistedSkyscraper.liftedFormBraiding B`: the braiding given by `σ` on the category of
  `V`-graded vector spaces with trivial associator.
* `TwistedSkyscraper.liftedSkyBraiding form`: the braiding on `Sky_τ[t]` for the torus with
  lattice `P` and the twisting with form `form`.
-/

universe w

open CategoryTheory MonoidalCategory groupCohomology

open scoped TensorProduct

namespace TwistedSkyscraper

section Form

variable {V : Type w} [AddCommGroup V] [Module ℝ V]

/-- The section `σ` of the trivial complex line bundle over `V × V` given by a real bilinear
form `B` on `V`: its value at `(ξ, ξ')` is `exp(-πi B(ξ, ξ'))`. -/
noncomputable def liftedSection (B : LinearMap.BilinForm ℝ V) (p : V × V) :
    Bundle.Trivial (V × V) ℂ p :=
  Complex.exp (-(Real.pi * Complex.I * (B p.1 p.2 : ℂ)))

/-- The value `σ(ξ, ξ') = exp(-πi B(ξ, ξ'))` of the section `σ`, as a unit of `ℂ`. -/
noncomputable def liftedSigma (B : LinearMap.BilinForm ℝ V) (ξ ξ' : V) : ℂˣ :=
  Units.mk0 (liftedSection B (ξ, ξ')) (Complex.exp_ne_zero _)

/-- The section `σ` is multiplicative in the first variable. -/
theorem liftedSigma_add_left (B : LinearMap.BilinForm ℝ V) (ξ₁ ξ₂ ξ' : V) :
    liftedSigma B (ξ₁ + ξ₂) ξ' = liftedSigma B ξ₁ ξ' * liftedSigma B ξ₂ ξ' := by
  refine Units.ext ?_
  simp only [liftedSigma, liftedSection, Units.val_mul, Units.val_mk0]
  rw [← Complex.exp_add]
  congr 1
  simp only [map_add, LinearMap.add_apply, Complex.ofReal_add]
  ring

/-- The section `σ` is multiplicative in the second variable. -/
theorem liftedSigma_add_right (B : LinearMap.BilinForm ℝ V) (ξ ξ₁' ξ₂' : V) :
    liftedSigma B ξ (ξ₁' + ξ₂') = liftedSigma B ξ ξ₁' * liftedSigma B ξ ξ₂' := by
  refine Units.ext ?_
  simp only [liftedSigma, liftedSection, Units.val_mul, Units.val_mk0]
  rw [← Complex.exp_add]
  congr 1
  simp only [map_add, Complex.ofReal_add]
  ring

/-- The abelian 3-cocycle `(1, σ)` on the additive group of `V`, written multiplicatively: the
3-cocycle is trivial, and the two hexagon equations say that `σ` is multiplicative in each
variable. -/
noncomputable def liftedCocycle (B : LinearMap.BilinForm ℝ V) :
    mulAbelianCocycles₃ (Multiplicative V) ℂˣ :=
  ⟨(1, fun ξ ξ' => liftedSigma B ξ.toAdd ξ'.toAdd), isMulCocycle₃_one, fun g₁ g₂ g₃ => by
    simp only [Pi.one_apply, one_mul, toAdd_mul, liftedSigma_add_right, mul_comm],
    fun g₁ g₂ g₃ => by
      simp only [Pi.one_apply, inv_one, one_mul, mul_one, toAdd_mul, liftedSigma_add_left]⟩

/-- The braiding given by the section `σ` of a real bilinear form `B` on `V`, on the category of
finite-dimensional vector spaces graded by the additive group of `V` with trivial associator:
on the lines `δ_ξ`, `δ_ξ'` of degrees `ξ`, `ξ'` it is the exchange of the two factors multiplied
by `σ(ξ, ξ') = exp(-πi B(ξ, ξ'))`. -/
@[reducible] noncomputable def liftedFormBraiding (B : LinearMap.BilinForm ℝ V) :
    BraidedCategory (TensorCat.VecG ℂ (mulAbelianCocycles₃.toCocycle (liftedCocycle B))) :=
  TensorCat.VecG.braidedCategory (liftedCocycle B)

end Form

variable {P : Type w} [AddCommGroup P]

/-- **The braiding on `Sky_τ[t]`**, the lift to the Lie algebra `t` of the category of twisted
skyscraper sheaves on a torus `T`, for a non-degenerate twisting `τ` in `H⁴(BT; ℤ)`. The torus
has the lattice `P`, with `t = ℝ ⊗ P`, and `τ` is given by its symmetric bilinear form
`⟨·,·⟩ = form` on `P`, with `⟨π, π⟩` even, extended `ℝ`-bilinearly to `t`. With its trivialized
tensor structure `Sky_τ[t]` is the category of finite-dimensional vector spaces graded by the
additive group of `t`, the skyscraper `ℂ_ξ` being the line `δ_ξ` of degree `ξ`, with
`δ_ξ ⊗ δ_ξ' ≅ δ_{ξ + ξ'}` and trivial associator. The braiding
`β_{ξ,ξ'} : δ_ξ ⊗ δ_ξ' ⟶ δ_ξ' ⊗ δ_ξ` is the exchange of the two factors multiplied by
`σ(ξ, ξ') = exp(-πi⟨ξ, ξ'⟩)`; the scalars `σ` form the section `liftedSection` of the line
bundle `L` over `t × t`, which is trivial there, and they are multiplicative in each variable.
The form being symmetric, so is `σ`, and the double braiding of `δ_ξ` and `δ_ξ'` is
`exp(-2πi⟨ξ, ξ'⟩)`; as `⟨π, π⟩` is even, the self-braiding of `δ_π` is trivial for `π` in `P`.

See more: fhlt-tqft-compact-lie-groups p.23
Convention: the torus is given by its lattice `P` (`t = ℝ ⊗ P`, `T = t / P`), `τ` by its even symmetric form on `P`; in the fixed trivializations of `K` and `L` over `t × t`, `Sky_τ[t]` is the matrix model `TensorCat.VecG` of `t`-graded spaces with associator 1, and a section of `L` is a function. -/
@[reducible] noncomputable def liftedSkyBraiding [Module.Free ℤ P] [Module.Finite ℤ P]
    (form : LinearMap.BilinForm ℤ P) (_hsymm : form.IsSymm)
    (_heven : ∀ π : P, Even (form π π)) (_hnondeg : form.Nondegenerate) :
    BraidedCategory (TensorCat.VecG ℂ
      (mulAbelianCocycles₃.toCocycle (liftedCocycle (form.baseChange ℝ)))) :=
  liftedFormBraiding (form.baseChange ℝ)

end TwistedSkyscraper
