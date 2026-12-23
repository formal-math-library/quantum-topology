import Canon.CategoryTheory.Bicategory.Monoidal.DualPair
import Canon.Lemmas.Bicategory.ChaoticSymmetric
import Canon.Lemmas.Bicategory.LocallyDiscreteMonoidal
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

/-!
# Dual pairs in two model monoidal bicategories

* `CategoryTheory.LocallyDiscrete.dualPairOfExactPairing X Y`: a duality of a monoidal category
  `C` (an exact pairing of `X` with `Y`) is a dual pair of the locally discrete monoidal
  bicategory of `C`, with evaluation `ε : Y ⊗ X ⟶ 𝟙` and coevaluation `η : 𝟙 ⟶ X ⊗ Y`; the cusp
  isomorphisms are the two triangle identities.
* `CategoryTheory.LocallyDiscrete.planeDualPair`: the plane `ℚ²` and its dual as a dual pair of
  rational vector spaces, with the contraction as evaluation.
* `contractLeft_comm_coevaluation`: the canonical element of `W ⊗ W*`, with its two factors
  interchanged and then contracted, is the dimension of `W`; `planeDualPair_dimension` is the case
  of the plane, where the coevaluation, the symmetry and the evaluation compose to `2`.
* `CategoryTheory.Bicategory.ChaoticSymmetric.monoidalBicategory t a` and
  `CategoryTheory.Bicategory.ChaoticSymmetric.dualPairOfElements t a e c`: the chaotic bicategory
  of a monoid `M` (one object, the elements of `M` as 1-cells composed by the product, one 2-cell
  between any two 1-cells) as a monoidal bicategory, in which any two elements `e`, `c` are the
  evaluation and the coevaluation of a dual pair.
-/

universe v u

open CategoryTheory Bicategory MonoidalCategory

open TensorProduct in
/-- The canonical element of `W ⊗ W*` of a finite-dimensional vector space, with its two factors
interchanged and then contracted, is the dimension of `W`. -/
theorem contractLeft_comm_coevaluation (K W : Type*) [Field K] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] :
    contractLeft K W ((TensorProduct.comm K W (Module.Dual K W)) (coevaluation K W 1)) =
      (Module.finrank K W : K) := by
  rw [coevaluation_apply_one, map_sum, map_sum]
  have h : ∀ i : Module.Basis.ofVectorSpaceIndex K W,
      contractLeft K W ((TensorProduct.comm K W (Module.Dual K W))
        ((Module.Basis.ofVectorSpace K W) i ⊗ₜ[K] (Module.Basis.ofVectorSpace K W).coord i)) =
        1 := by
    intro i
    rw [TensorProduct.comm_tmul, contractLeft_apply, Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_eq_same]
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_const, Finset.card_univ,
    Module.finrank_eq_card_basis (Module.Basis.ofVectorSpace K W)]
  simp

namespace CategoryTheory.LocallyDiscrete

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

/-- The dual pair of the locally discrete monoidal bicategory of `C` given by an exact pairing of
`X` with `Y`: the objects are `Y` and `X`, the evaluation is `ε : Y ⊗ X ⟶ 𝟙`, the coevaluation
is `η : 𝟙 ⟶ X ⊗ Y`, and the cusp isomorphisms are the triangle identities. -/
def dualPairOfExactPairing (X Y : C) [ExactPairing X Y] : (monoidalBicategory C).DualPair where
  left := ⟨Y⟩
  right := ⟨X⟩
  ev := ⟨ε_ X Y⟩
  coev := ⟨η_ X Y⟩
  cuspLeft := isoOfEq (by
    show (ρ_ Y).inv ≫ (𝟙 Y ⊗ₘ η_ X Y) ≫ (α_ Y X Y).inv ≫ (ε_ X Y ⊗ₘ 𝟙 Y) ≫ (λ_ Y).hom = 𝟙 Y
    rw [id_tensorHom, tensorHom_id, ExactPairing.coevaluation_evaluation_assoc]
    simp)
  cuspRight := isoOfEq (by
    show (λ_ X).inv ≫ (η_ X Y ⊗ₘ 𝟙 X) ≫ (α_ X Y X).hom ≫ (𝟙 X ⊗ₘ ε_ X Y) ≫ (ρ_ X).hom = 𝟙 X
    rw [id_tensorHom, tensorHom_id, ExactPairing.evaluation_coevaluation_assoc]
    simp)

/-- The plane `ℚ²` and its dual `(ℚ²)*` as a dual pair of the locally discrete monoidal
bicategory of finite-dimensional rational vector spaces: `left` is `(ℚ²)*`, `right` is `ℚ²`, the
evaluation is the contraction `(ℚ²)* ⊗ ℚ² ⟶ ℚ` and the coevaluation is the canonical element. -/
noncomputable abbrev planeDualPair : (monoidalBicategory (FGModuleCat ℚ)).DualPair :=
  dualPairOfExactPairing (FGModuleCat ℚ) (FGModuleCat.of ℚ (Fin 2 → ℚ))
    (FGModuleCat.FGModuleCatDual ℚ (FGModuleCat.of ℚ (Fin 2 → ℚ)))

/-- For the plane, the coevaluation followed by the symmetry and the evaluation is multiplication
by `2`, the dimension of the plane. -/
theorem planeDualPair_dimension :
    (show ℚ from (η_ (FGModuleCat.of ℚ (Fin 2 → ℚ))
        (FGModuleCat.FGModuleCatDual ℚ (FGModuleCat.of ℚ (Fin 2 → ℚ))) ≫
      (β_ (FGModuleCat.of ℚ (Fin 2 → ℚ))
        (FGModuleCat.FGModuleCatDual ℚ (FGModuleCat.of ℚ (Fin 2 → ℚ)))).hom ≫
      ε_ (FGModuleCat.of ℚ (Fin 2 → ℚ))
        (FGModuleCat.FGModuleCatDual ℚ (FGModuleCat.of ℚ (Fin 2 → ℚ)))).hom.hom (1 : ℚ)) = 2 := by
  have h := contractLeft_comm_coevaluation ℚ (Fin 2 → ℚ)
  rw [Module.finrank_fin_fun] at h
  exact h.trans (by norm_num)

end CategoryTheory.LocallyDiscrete

namespace CategoryTheory.Bicategory.ChaoticSymmetric

variable {M : Type} [Monoid M] (t : M → M → M) (a : M)

/-- The chaotic bicategory of `M` as a monoidal bicategory, with tensor `t` and associator
component `a`. -/
def monoidalBicategory : MonoidalBicategory (MonoidalSingleObj (ChaoticMonoid M)) where
  toTensorAssociator := assoc t a
  pentagonator := pentagonator t a
  associahedron := associahedron t a
  tensorUnit := unit t a
  twoUnitors := twoUnitors t a
  unitPrism₂ := fun _ _ _ => twoCell_eq _ _
  unitPrism₃ := fun _ _ _ => twoCell_eq _ _

/-- In the chaotic monoidal bicategory of `M`, any two elements `e` and `c` are the evaluation
and the coevaluation of a dual pair. -/
def dualPairOfElements (e c : M) : (monoidalBicategory t a).DualPair where
  left := MonoidalSingleObj.star _
  right := MonoidalSingleObj.star _
  ev := cell e
  coev := cell c
  cuspLeft := twoCellIso _ _
  cuspRight := twoCellIso _ _

end CategoryTheory.Bicategory.ChaoticSymmetric
