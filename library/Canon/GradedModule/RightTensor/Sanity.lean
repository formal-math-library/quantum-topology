import Canon.GradedModule.RightTensor

/-!
# Test for the tensor product with a graded bimodule

The tensor of homogeneous elements has the sum of their degrees.
-/

namespace RightTensorSanity

open MulOpposite RightGradedModuleCat

universe u v w

variable {k : Type w} [CommRing k] {A B : Type u} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  {𝒜 : ℤ → Submodule k A} {ℬ : ℤ → Submodule k B} {Λ : Type v} [AddCommGroupWithOne Λ]
  [DecidableEq Λ]

/-- The tensor of homogeneous elements has the sum of their degrees. -/
theorem tmul_mem [GradedAlgebra 𝒜] (G : GradedBimodule 𝒜 ℬ Λ) (M : RightGradedModuleCat 𝒜 Λ)
    {a b : Λ} {m : M} {p : G.carrier} (hm : m ∈ M.deg a) (hp : p ∈ G.deg b) :
    GradedBimodule.tmulHom m p ∈ (G.tensor.obj M).deg (a + b) :=
  AddSubgroup.subset_closure ⟨a, b, m, hm, p, hp, rfl, rfl⟩

end RightTensorSanity
