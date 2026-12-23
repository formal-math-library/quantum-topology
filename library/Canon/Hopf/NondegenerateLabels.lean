/-
The nondegeneracy axiom of a modular Hopf algebra: the matrix of the Hopf link is invertible.
-/
import Canon.Hopf.Ribbon
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Trace

/-!
# The nondegeneracy axiom of a modular Hopf algebra

Let `(A, R, v)` be a ribbon Hopf algebra over a commutative ring `k`, with Drinfeld element `u`
and balancing element `g = u v⁻¹`.  The Reshetikhin–Turaev functor sends a crossing of two
ribbons labelled by representations to the action of `R` followed by the flip, and closes a
ribbon by the quantum trace `x ↦ tr (g x)`.  The Hopf link with framings `0` and linking number
`+1`, its components labelled by representations `a` and `b`, is therefore sent to the scalar
`S_{ab} = (χ_a ⊗ χ_b)(R₂₁ R)`, the quantum characters of the two labels evaluated on the
monodromy `R₂₁ R`.  A modular Hopf algebra comes with a finite set of labels, and one of its
axioms asks that the matrix of these scalars be invertible.

## Main definitions

* `Hopf.hopfLinkScalar k R v ρ σ`: the scalar `S_{ab}` of the Hopf link labelled by the
  representations `ρ` and `σ`.
* `Hopf.IsNondegenerateLabelFamily k R v ρ`: the matrix `S` of a finite family `ρ` of labels is
  invertible.
-/

open TensorProduct

namespace Hopf

variable (k : Type*) {A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A]

/-- The scalar `S_{ab}` of the Hopf link whose two components are labelled by the
representations `ρ` and `σ` of `A` on finite free `k`-modules: the value
`(χ_ρ ⊗ χ_σ)(R₂₁ R)` on the monodromy `R₂₁ R` of the tensor product of the quantum characters
`χ_ρ x = tr (ρ (g x))` and `χ_σ y = tr (σ (g y))` at the balancing element `g = u v⁻¹` of the
two-tensor `R` and the element `v`. -/
noncomputable def hopfLinkScalar (R : A ⊗[k] A) (v : A) {V W : Type*} [AddCommGroup V]
    [Module k V] [Module.Free k V] [Module.Finite k V] [AddCommGroup W] [Module k W]
    [Module.Free k W] [Module.Finite k W] (ρ : A →ₐ[k] Module.End k V)
    (σ : A →ₐ[k] Module.End k W) : k :=
  LinearMap.mul' k k (TensorProduct.map
    (LinearMap.trace k V ∘ₗ ρ.toLinearMap ∘ₗ LinearMap.mul k A (balancingElement k R v))
    (LinearMap.trace k W ∘ₗ σ.toLinearMap ∘ₗ LinearMap.mul k A (balancingElement k R v))
    (TensorProduct.comm k A A R * R))

/-- The nondegeneracy axiom of a modular Hopf algebra, for a ribbon Hopf algebra `(A, R, v)`
over a commutative ring `k` and a finite family of labels, the representations `ρ a` of `A` on
finite free `k`-modules: the square matrix `S = (S_{ab})` is invertible over `k`.  Its entry
`S_{ab}` is the scalar by which the Reshetikhin–Turaev functor of `(A, R, v)` makes the Hopf
link act on the trivial representation, the link of two unknotted ribbons with framings `0` and
linking number `+1` of which the first is labelled by `ρ a` and the second by `ρ b`; it is
`Hopf.hopfLinkScalar`, the value `(χ_a ⊗ χ_b)(R₂₁ R)` of the quantum characters of the two
labels on the monodromy `R₂₁ R`, by which the double braiding of the two labels acts.

See more: standard textbooks
Convention: the labels are a family indexed by a finite type, and a label that occurs twice makes `S` singular; the trivial representation is not asked to be among them; `R` and `v` are plain data, the source's case being a ribbon element `v` for a universal R-matrix `R` (`Hopf.IsRibbonElement`); a positive crossing acts as `R` followed by the flip, so that linking number `+1` gives `R₂₁ R` and linking number `-1` its inverse. -/
def IsNondegenerateLabelFamily (R : A ⊗[k] A) (v : A) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : ι → Type*} [∀ a, AddCommGroup (V a)] [∀ a, Module k (V a)] [∀ a, Module.Free k (V a)]
    [∀ a, Module.Finite k (V a)] (ρ : ∀ a, A →ₐ[k] Module.End k (V a)) : Prop :=
  IsUnit (Matrix.of fun a b => hopfLinkScalar k R v (ρ a) (ρ b))

end Hopf
