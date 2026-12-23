import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp

universe w v u

namespace CategoryTheory

open Limits MonoidalCategory CartesianMonoidalCategory MonObj

namespace GrpObj

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  (X : C) [GrpObj X] [IsCommMonObj X] {I : Type w} [HasProduct fun _ : I => X]

/-- The iterated multiplication `μ_J : X^I ⟶ X` of a commutative group object `X` along a finite
subset `J ⊆ I`: the projection `π_J : X^I ⟶ X^J` followed by the multiplication of the factors
indexed by `J`. So `μ_J(a) = ∏_{j ∈ J} a_j` (for `J = {2, 3}`: `μ_23(a₁, a₂, a₃, …) = a₂ a₃`),
written as the product `∏_{j ∈ J} π_j` in the commutative group `X^I ⟶ X`. For `J = ∅` it is the
unit `toUnit ≫ η`, the identity section composed with the structure map.
See more: ahs-sigma-orientation-hinfty, §2.1, unnumbered, prose.
Catalogue: ht-not-iterated-multiplication-notation-j-j-for-commutative-group-o. -/
noncomputable def piMul (J : Finset I) : ∏ᶜ (fun _ : I => X) ⟶ X :=
  ∏ j ∈ J, Pi.π (fun _ : I => X) j

/-- The map `μ̂_J = μ_J × π̂_J : X^I ⟶ X × X^(I \ J)` of a commutative group object `X` along a
finite subset `J ⊆ I`: it multiplies the factors indexed by `J` into the first factor and keeps the
factors outside `J` (for `J = {2, 3}`: `μ̂_23(a₁, a₂, a₃, …) = (a₂ a₃, (a₁, a₄, …))`; AHS write the
product in the place of the merged factors).
See more: ahs-sigma-orientation-hinfty, §2.1, unnumbered, prose.
Catalogue: ht-not-iterated-multiplication-notation-j-j-for-commutative-group-o. -/
noncomputable def piMulHat (J : Finset I) [HasProduct fun _ : ↥(↑J : Set I)ᶜ => X] :
    ∏ᶜ (fun _ : I => X) ⟶ X ⊗ ∏ᶜ (fun _ : ↥(↑J : Set I)ᶜ => X) :=
  lift (piMul X J) (Pi.map' Subtype.val fun _ => 𝟙 X)

/-- The iterated multiplication over the empty set is the unit `1 = toUnit ≫ η` of `X^I ⟶ X`.
See more: ahs-sigma-orientation-hinfty, §2.1, unnumbered, prose.
Catalogue: ht-not-iterated-multiplication-notation-j-j-for-commutative-group-o. -/
@[simp]
lemma piMul_empty : piMul X (∅ : Finset I) = 1 :=
  Finset.prod_empty

end GrpObj

end CategoryTheory
