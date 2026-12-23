import Canon.Bridge.Proofs.FactorizationHomology.GluingAlgebra.CoendDictionary
import Canon.CategoryTheory.Monoidal.Module.Opposite
import Canon.TensorCat.Ribbon
import Canon.Other.Proofs.Category.BalancedBraided
import Canon.Other.Proofs.Category.RigidCompactlyGenerated
import Canon.Other.Proofs.Lemmas.Category.Coend.Existence

/-!
# Tensor categories in `Pr_c` with duals as rigid compactly generated categories

The hypotheses on the coefficients of factorization homology of surfaces are given here in the
form in which the universal property of the modules over the algebra of a gluing pattern uses
them: a locally finitely presentable tensor category all of whose compact objects have both duals
is `Canon.IsRigidCompactlyGenerated`, and a twist is a `Canon.BalancedBraided` structure.

## Main results

* `FactorizationHomology.Bridge.monoidalPreadditive`,
  `FactorizationHomology.Bridge.monoidalLinear`: the tensor product is bilinear.
* `FactorizationHomology.Bridge.isRigidCompactlyGenerated`: the category is rigid and compactly
  generated.
* `FactorizationHomology.Bridge.isLeftAdjoint_tensorLeft`: tensoring with an object is a left
  adjoint.
* `FactorizationHomology.Bridge.nonempty_coendAlgebra`: there is a coend algebra.
-/

universe w

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace FactorizationHomology.Bridge

variable {k : Type w} [Field k] {A : Pr.{w, w, w + 1} k}
  [IsLocallyFinitelyPresentable.{w} A.carrier] [MonoidalCategory A.carrier]

/-- Tensoring on the left with an object of a tensor category is additive, linear and
cocontinuous. -/
theorem tensorLeft_props (hA : LFPCat.IsTensorCategory (⟨⟨A.carrier⟩⟩ : LFPCat.{w, w, w + 1} k))
    (X : A.carrier) : ∃ _ : (tensorLeft X).Additive,
      (tensorLeft X).Linear k ∧ PreservesColimitsOfSize.{w, w} (tensorLeft X) :=
  hA.toIsTensorCategory.isBilinearCocontinuous_tensor.1 X

/-- Tensoring on the right with an object of a tensor category is additive, linear and
cocontinuous. -/
theorem tensorRight_props (hA : LFPCat.IsTensorCategory (⟨⟨A.carrier⟩⟩ : LFPCat.{w, w, w + 1} k))
    (X : A.carrier) : ∃ _ : (tensorRight X).Additive,
      (tensorRight X).Linear k ∧ PreservesColimitsOfSize.{w, w} (tensorRight X) :=
  hA.toIsTensorCategory.isBilinearCocontinuous_tensor.2 X

/-- The tensor product of a tensor category is additive in each variable. -/
theorem monoidalPreadditive
    (hA : LFPCat.IsTensorCategory (⟨⟨A.carrier⟩⟩ : LFPCat.{w, w, w + 1} k)) :
    MonoidalPreadditive A.carrier where
  whiskerLeft_zero {X Y Z} := by
    obtain ⟨h, -⟩ := tensorLeft_props hA X
    exact (tensorLeft X).map_zero Y Z
  zero_whiskerRight {X Y Z} := by
    obtain ⟨h, -⟩ := tensorRight_props hA X
    exact (tensorRight X).map_zero Y Z
  whiskerLeft_add {X Y Z} f g := by
    obtain ⟨h, -⟩ := tensorLeft_props hA X
    exact (tensorLeft X).map_add
  add_whiskerRight {X Y Z} f g := by
    obtain ⟨h, -⟩ := tensorRight_props hA X
    exact (tensorRight X).map_add

/-- The tensor product of a tensor category is linear in each variable. -/
theorem monoidalLinear (hA : LFPCat.IsTensorCategory (⟨⟨A.carrier⟩⟩ : LFPCat.{w, w, w + 1} k)) :
    haveI := monoidalPreadditive hA
    MonoidalLinear k A.carrier :=
  haveI := monoidalPreadditive hA
  { whiskerLeft_smul := fun X _ _ r f => by
      obtain ⟨h, hl, -⟩ := tensorLeft_props hA X
      exact hl.map_smul f r
    smul_whiskerRight := fun r _ _ f X => by
      obtain ⟨h, hl, -⟩ := tensorRight_props hA X
      exact hl.map_smul f r }

/-- Tensoring with an object of a tensor category is a left adjoint. -/
theorem isLeftAdjoint_tensorLeft
    (hA : LFPCat.IsTensorCategory (⟨⟨A.carrier⟩⟩ : LFPCat.{w, w, w + 1} k)) (X : A.carrier) :
    (tensorLeft X).IsLeftAdjoint :=
  have := (tensorLeft_props hA X).choose_spec.2
  Canon.isLeftAdjoint_tensorLeft X

variable [BraidedCategory A.carrier]

/-- A tensor category in `Pr_c` whose compact objects have both duals is rigid and compactly
generated. -/
theorem isRigidCompactlyGenerated
    (hA : LFPCat.IsTensorCategory (⟨⟨A.carrier⟩⟩ : LFPCat.{w, w, w + 1} k))
    (hrigid : ∀ x : A.carrier, IsFinitelyPresentable.{w} x →
      Nonempty (HasRightDual x) ∧ Nonempty (HasLeftDual x)) :
    haveI := monoidalPreadditive hA
    haveI := monoidalLinear hA
    Canon.IsRigidCompactlyGenerated k A.carrier :=
  haveI := monoidalPreadditive hA
  haveI := monoidalLinear hA
  { isLocallyFinitelyPresentable := inferInstance
    preservesColimits_tensorLeft := fun X => (tensorLeft_props hA X).choose_spec.2
    preservesColimits_tensorRight := fun X => (tensorRight_props hA X).choose_spec.2
    isFinitelyPresentable_unit := hA.isFinitelyPresentable_tensorUnit
    isFinitelyPresentable_tensor := fun _ _ hX hY =>
      hA.isFinitelyPresentable_tensorObj hX hY
    hasDuals_of_compact := fun x hx => ⟨(hrigid x hx).2, (hrigid x hx).1⟩ }

/-- A twist as a balancing. -/
@[reducible] def balancedBraided {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier} (hθ : TensorCat.IsTwist θ) :
    Canon.BalancedBraided A.carrier where
  twist X := θ.app X
  twist_naturality f := θ.hom.naturality f
  twist_tensor := hθ

/-- A tensor category in `Pr_c` has a coend algebra. -/
theorem nonempty_coendAlgebra
    (hA : LFPCat.IsTensorCategory (⟨⟨A.carrier⟩⟩ : LFPCat.{w, w, w + 1} k)) :
    Nonempty (BraidedCategory.CoendAlgebra A.carrier) :=
  have := fun X : A.carrier => (tensorLeft_props hA X).choose_spec.2
  (Canon.nonempty_coendAlgebra hA.isFinitelyPresentable_tensorUnit).map coendOfOther

end FactorizationHomology.Bridge
