import Canon.AGS.ModuliAlgebra

/-!
# The element of a Dehn twist

The quantum characters of the monodromy of a circle `x` on a surface span a Verlinde algebra.
Its projections `χ^K` are combinations of the characters with coefficients from the S-matrix,
and `ĥ(x) = ∑_K v_K⁻¹ χ^K` is the element of the Dehn twist about `x`.

## Main definitions

* `DefectTQFT.dehnTwistElement k θ M`: the element `ĥ` of the monodromy `M`.
-/

universe w v u

open CategoryTheory MonoidalCategory TensorCat AGS

namespace DefectTQFT

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C]

/-- The element `ĥ(x) = ∑_K v_K⁻¹ χ^K(x)` of the monodromy `M` of a circle `x`, from which the
Dehn twist about `x` is built: the combination of the projections of `M` with the twists as
coefficients.

See more: alekseev-schomerus-representation-theory-chern p.17
Convention: the ribbon element `v` acts on a simple object by the inverse of its twist, so `v_K⁻¹` is the twist scalar; the source's category is modular, elsewhere the sum of the non-zero terms, `0` if infinitely many. -/
noncomputable def dehnTwistElement (θ : 𝟭 C ≅ 𝟭 C) {A : C} (M : Monodromy A) : 𝟙_ C ⟶ A :=
  ∑ᶠ a : TensorCat.SimpleClass C, twistScalar k θ a.out • characterProjection k θ M a

end DefectTQFT
