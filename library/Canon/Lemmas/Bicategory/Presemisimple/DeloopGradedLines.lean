/-
The one-object bicategory of graded lines: squared norms and dimensions.
-/
import Canon.Lemmas.CategoryTheory.Bicategory.SquaredNorm
import Canon.Lemmas.GradedLines.Deloop
import Mathlib.Tactic.LinearCombination

/-!
# Dimensions in the one-object bicategory of graded lines

In the one-object bicategory of the `A`-graded lines over a field `k`, for an abelian group `A`,
every 1-morphism is simple and invertible, so has squared norm `1`.  Hence, for finite `A`, the
category of 1-morphisms has dimension the number of elements of `A`, and the bicategory has
dimension the inverse of that number.

## Main results

* `GradedLines.Deloop.squaredNorm_eq_one`: every 1-morphism has squared norm `1`.
* `GradedLines.Deloop.homDim_eq_card`: the category of 1-morphisms has dimension `|A|`.
* `GradedLines.Deloop.dim_eq_inv_card`: the bicategory has dimension `1 / |A|`.
-/

namespace GradedLines.Deloop

open CategoryTheory Bicategory

universe u w

variable {A : Type u} [AddCommGroup A] {k : Type w} [Field k] {χ : A →+ A →+ Additive kˣ}

attribute [local instance] MonoidalSingleObj.preadditiveHom MonoidalSingleObj.linearHom

variable {a b : MonoidalSingleObj (Lines χ)}

/-- The scalar of a 2-endomorphism of a 1-morphism of the graded lines is its scalar in `k`. -/
theorem endScalar_eq_scalar {f : a ⟶ b} (x : f ⟶ f) : endScalar k x = scalar x := by
  have h : 𝟙 f ≠ 0 ∧ ∃ c : k, x = c • 𝟙 f :=
    ⟨fun h => one_ne_zero (congrArg scalar h), scalar x, hom_ext (mul_one _).symm⟩
  rw [endScalar, dif_pos h]
  exact ((congrArg scalar h.2.choose_spec).trans (mul_one _)).symm

/-- Every choice of adjunctions `f ⊣ g ⊣ h` and of a 2-isomorphism `f ≅ h` of graded lines gives
the squared norm `1`. -/
theorem squaredNormWith_eq_one {f : a ⟶ b} {g : b ⟶ a} {h : a ⟶ b} (adj₁ : f ⊣ g)
    (adj₂ : g ⊣ h) (i : f ≅ h) : squaredNormWith k adj₁ adj₂ i = 1 := by
  have h₁ := scalar_unit_mul_scalar_counit adj₁
  have h₂ := scalar_unit_mul_scalar_counit adj₂
  have h₃ : scalar i.hom * scalar i.inv = 1 :=
    (scalar_comp _ _).symm.trans ((congrArg scalar i.hom_inv_id).trans (scalar_id _))
  rw [squaredNormWith, endScalar_eq_scalar, endScalar_eq_scalar]
  simp only [scalar_comp, scalar_whiskerLeft, scalar_whiskerRight]
  linear_combination (scalar adj₂.unit * scalar adj₂.counit * scalar i.hom * scalar i.inv) * h₁ +
    (scalar i.hom * scalar i.inv) * h₂ + h₃

/-- Every 1-morphism of the bicategory of graded lines has squared norm `1`. -/
theorem squaredNorm_eq_one (g : a ⟶ b) : squaredNorm k g = 1 :=
  squaredNorm_eq_of_forall k (adjNeg g) (adjNeg (neg g)) (negNegIso g) fun _ _ adj₁ adj₂ i =>
    squaredNormWith_eq_one adj₁ adj₂ i

/-- The category of 1-morphisms of the bicategory of `A`-graded lines has dimension the number
of elements of `A`: its simple objects, one for each element of `A`, have squared norm `1`. -/
theorem homDim_eq_card [Fintype A] (a b : MonoidalSingleObj (Lines χ)) :
    homDim k a b = (Fintype.card A : k) := by
  let e : {x : Quotient (isIsomorphicSetoid (a ⟶ b)) // Simple x.out} ≃ A :=
    (Equiv.ofBijective (fun x => x.1.out) ⟨fun x y h => Subtype.ext (Quotient.out_inj.1 h),
      fun g => ⟨⟨Quotient.mk _ g, Lines.simple _⟩,
        Lines.eq_of_iso (Quotient.mk_out (s := isIsomorphicSetoid _) g).some⟩⟩).trans
      (Lines.degEquiv χ)
  rw [homDim]
  refine (finsum_comp_equiv e
    (f := fun x : A => squaredNorm k (show a ⟶ b from Lines.of χ x))).trans ?_
  simp only [squaredNorm_eq_one, finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one]

/-- The bicategory of graded lines has one component. -/
instance uniqueSimpleComponents : Unique (SimpleComponents (MonoidalSingleObj (Lines χ))) where
  default := Quot.mk _ ⟨MonoidalSingleObj.star _, isSimple _⟩
  uniq q := Quot.inductionOn q fun _ => congrArg (Quot.mk _) (Subtype.ext rfl)

/-- The bicategory of `A`-graded lines has dimension `1 / |A|`: it has one component, whose
simple object has a category of endomorphisms of dimension `|A|`. -/
theorem dim_eq_inv_card [Fintype A] :
    dim (MonoidalSingleObj (Lines χ)) k = (Fintype.card A : k)⁻¹ := by
  rw [dim, finsum_unique, componentDim_eq k fun X _ => homDim_eq_card X.1 X.1]

end GradedLines.Deloop
