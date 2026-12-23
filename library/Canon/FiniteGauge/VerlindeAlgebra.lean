/-
The Verlinde ring and the Verlinde algebra of a finite group with a 3-cocycle.
-/
import Canon.TensorCat.DrinfeldCenter
import Canon.TensorCat.Grothendieck
import Canon.TensorCat.VecG
import Mathlib.Analysis.Complex.Circle
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# The Verlinde algebra of a finite gauge theory

A finite group `Γ` and a 3-cocycle `α` with values in the circle group give, in three-dimensional
gauge theory, the set `Φ` of irreducible corepresentations of the coalgebra of the circle. These
are the simple objects of the Drinfeld centre of the `Γ`-graded vector spaces twisted by `α`
(representations of the twisted quantum double), and the fusion coefficient `N^λ_{μν}` is the
multiplicity of `λ` in `μ ⊗ ν`. So the free abelian group on `Φ` with the product
`μ ν = ∑ N^λ_{μν} λ` is the Grothendieck ring of that centre.

## Main definitions

* `FiniteGauge.twistingCocycle α`: the cocycle `α` with its values read in `ℂˣ`.
* `FiniteGauge.VerlindeRing α`: the Verlinde ring.
* `FiniteGauge.VerlindeAlgebra α`: its complexification.
-/

open scoped TensorProduct

universe u

noncomputable section

namespace FiniteGauge

variable {Γ : Type u} [Group Γ]

/-- The cocycle `α` with its values read as nonzero complex numbers, through the inclusion of
the circle group. -/
def twistingCocycle (α : groupCohomology.mulCocycles₃ Γ Circle) :
    groupCohomology.mulCocycles₃ Γ ℂˣ :=
  ⟨fun a b c => Circle.toUnits (α.1 a b c),
    groupCohomology.mem_mulCocycles₃.2 fun a b c d => by
      simp only [← map_mul, groupCohomology.mem_mulCocycles₃.1 α.2 a b c d]⟩

variable [Finite Γ]

/-- The Verlinde ring `V = ℤ[Φ]` of the finite group `Γ` and the 3-cocycle `α`: the Grothendieck
ring of the Drinfeld centre of `Γ`-graded complex vector spaces twisted by `α`. Its basis is
formed by the isomorphism classes of simple objects of the centre, and the coefficient of `λ` in
`μ ν` is the fusion coefficient `dim Hom(λ, μ ⊗ ν)`. -/
def VerlindeRing (α : groupCohomology.mulCocycles₃ Γ Circle) : Type _ :=
  TensorCat.GrothendieckRing (TensorCat.DrinfeldCenter (TensorCat.VecG ℂ (twistingCocycle α)))
deriving Ring

/-- The **Verlinde algebra** `V_ℂ = ℂ ⊗_ℤ V` of a finite group `Γ` and a 3-cocycle `α` on it:
the complexification of the Verlinde ring `FiniteGauge.VerlindeRing α`, that is, the complex
vector space `ℂ[Φ]` on the simple objects `Φ` of the twisted quantum double, with the bilinear
product `μ ν = ∑ N^λ_{μν} λ` given by the fusion coefficients. It is a `ℂ`-algebra by Mathlib's
tensor product of algebras.

See more: freed-quinn-finite-gauge-group p.26
See more: freed-quinn-finite-gauge-group p.27
See more: freed-quinn-finite-gauge-group p.27
Convention: the values in ℝ/ℤ are read in the circle group by x ↦ exp(2πix); irreducible corepresentations of the circle's coalgebra are taken as simple objects of Z(Vec_Γ^α), fusion coefficients as multiplicities in tensor products; Γ is finite. -/
abbrev VerlindeAlgebra (α : groupCohomology.mulCocycles₃ Γ Circle) : Type _ :=
  ℂ ⊗[ℤ] VerlindeRing α

end FiniteGauge

end
