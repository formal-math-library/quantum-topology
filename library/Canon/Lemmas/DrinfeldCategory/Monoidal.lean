import Canon.DrinfeldCategory.Monoidal

/-!
# The tensor structure of topologically free modules for the trivial associator

For the series `Φ = 1` the constraints of `TopologicallyFreeLieModule.drinfeldStruct` are the
constant series of the reassociation and unit identifications of tensor products of `k`-modules.
They make the category of topologically free modules of a Lie algebra a monoidal category.

## Main results

* `TopologicallyFreeLieModule.exists_monoidalCategory_one`: the structure of `Φ = 1` is that of a
  monoidal category.
-/

universe u

open CategoryTheory MonoidalCategory
open scoped TensorProduct

attribute [local instance] LieRing.ofAssociativeRing

namespace TopologicallyFreeLieModule

variable {k : Type u} [CommRing k] {g : Type u} [LieRing g] [LieAlgebra k g]

/-- The structure attached to a series depends on the series only through the invertible
invariant series used for the associativity constraint. -/
theorem drinfeldStruct_eq_of_assocUnit_eq
    {Φ Φ' : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)}
    (h : assocUnit Φ = assocUnit Φ') : drinfeldStruct k g Φ = drinfeldStruct k g Φ' := by
  have ha : associator Φ = associator Φ' := by
    funext X Y Z
    refine Iso.ext (Subtype.ext ?_)
    change assocSeries Φ X Y Z = assocSeries Φ' X Y Z
    rw [assocSeries, assocSeries, h]
  unfold drinfeldStruct
  rw [ha]

/-- For a series that is not invertible, or that has a coefficient that is not invariant, the
structure is that of the series `1`. -/
theorem drinfeldStruct_of_not {Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)}
    (h : ¬ (IsUnit Φ ∧
      ∀ n, PowerSeries.coeff n Φ ∈ UniversalEnvelopingAlgebra.invariants k g 3)) :
    drinfeldStruct k g Φ = drinfeldStruct k g 1 :=
  drinfeldStruct_eq_of_assocUnit_eq <| by
    rw [assocUnit_of_not h]
    exact (Units.ext assocUnit_one).symm

variable (k g) in
/-- The monoidal category of topologically free modules with the trivial associativity
constraint, that of the series `Φ = 1`. -/
@[instance_reducible]
noncomputable def monoidalOne : MonoidalCategory (TopologicallyFreeLieModule k g) where
  toMonoidalCategoryStruct := drinfeldStruct k g 1
  tensorHom_def _ _ := rfl
  id_tensorHom_id X Y := Subtype.ext <| by
    change FormalHom.comp (FormalHom.lTensor X.V (FormalHom.const LinearMap.id))
      (FormalHom.rTensor Y.V (FormalHom.const LinearMap.id)) = FormalHom.const LinearMap.id
    rw [FormalHom.rTensor_const_id, FormalHom.lTensor_const_id, FormalHom.const_id_comp]
  tensorHom_comp_tensorHom {X₁ Y₁ Z₁ X₂ Y₂ Z₂} f₁ f₂ g₁ g₂ := Subtype.ext <| by
    change FormalHom.comp (FormalHom.comp (FormalHom.lTensor Z₁.V g₂.1)
        (FormalHom.rTensor Y₂.V g₁.1))
      (FormalHom.comp (FormalHom.lTensor Y₁.V f₂.1) (FormalHom.rTensor X₂.V f₁.1)) =
      FormalHom.comp (FormalHom.lTensor Z₁.V (FormalHom.comp g₂.1 f₂.1))
        (FormalHom.rTensor X₂.V (FormalHom.comp g₁.1 f₁.1))
    rw [FormalHom.lTensor_comp, FormalHom.rTensor_comp, FormalHom.comp_assoc,
      ← FormalHom.comp_assoc (FormalHom.rTensor Y₂.V g₁.1), FormalHom.rTensor_comp_lTensor,
      FormalHom.comp_assoc, FormalHom.comp_assoc]
  whiskerLeft_id X Y := Subtype.ext FormalHom.lTensor_const_id
  id_whiskerRight X Y := Subtype.ext FormalHom.rTensor_const_id
  associator_naturality {X₁ X₂ X₃ Y₁ Y₂ Y₃} f₁ f₂ f₃ := Subtype.ext <| by
    change FormalHom.comp (assocSeries 1 Y₁ Y₂ Y₃)
        (FormalHom.comp (FormalHom.lTensor (Y₁.V ⊗[k] Y₂.V) f₃.1)
          (FormalHom.rTensor X₃.V
            (FormalHom.comp (FormalHom.lTensor Y₁.V f₂.1) (FormalHom.rTensor X₂.V f₁.1)))) =
      FormalHom.comp
        (FormalHom.comp
          (FormalHom.lTensor Y₁.V
            (FormalHom.comp (FormalHom.lTensor Y₂.V f₃.1) (FormalHom.rTensor X₃.V f₂.1)))
          (FormalHom.rTensor (X₂.V ⊗[k] X₃.V) f₁.1))
        (assocSeries 1 X₁ X₂ X₃)
    rw [assocSeries_one, assocSeries_one, FormalHom.rTensor_comp, FormalHom.lTensor_comp,
      ← FormalHom.comp_assoc, FormalHom.assoc_lTensor, FormalHom.comp_assoc,
      ← FormalHom.comp_assoc (FormalHom.const _), FormalHom.assoc_rTensor_lTensor,
      FormalHom.comp_assoc, FormalHom.assoc_rTensor_rTensor, FormalHom.comp_assoc,
      FormalHom.comp_assoc]
  leftUnitor_naturality {X Y} f := Subtype.ext (FormalHom.lid_lTensor f.1)
  rightUnitor_naturality {X Y} f := Subtype.ext (FormalHom.rid_rTensor f.1)
  pentagon W X Y Z := Subtype.ext <| by
    change FormalHom.comp
        (FormalHom.comp (FormalHom.lTensor W.V (assocSeries 1 X Y Z))
          (assocSeries 1 W (tensorObj X Y) Z))
        (FormalHom.rTensor Z.V (assocSeries 1 W X Y)) =
      FormalHom.comp (assocSeries 1 W X (tensorObj Y Z)) (assocSeries 1 (tensorObj W X) Y Z)
    rw [assocSeries_one, assocSeries_one, assocSeries_one, assocSeries_one, assocSeries_one]
    exact FormalHom.pentagon_const.symm
  triangle X Y := Subtype.ext <| by
    change FormalHom.comp (FormalHom.lTensor X.V
        (FormalHom.const (TensorProduct.lid k Y.V).toLinearMap))
        (assocSeries 1 X (unit k g) Y) =
      FormalHom.rTensor Y.V (FormalHom.const (TensorProduct.rid k X.V).toLinearMap)
    rw [assocSeries_one]
    exact FormalHom.triangle_const

/-- The coefficients of the series `1` are invariant. -/
theorem coeff_one_mem_invariants (n : ℕ) :
    PowerSeries.coeff n (1 : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) ∈
      UniversalEnvelopingAlgebra.invariants k g 3 := by
  rw [PowerSeries.coeff_one]
  split_ifs
  · exact Subalgebra.one_mem _
  · exact Subalgebra.zero_mem _

/-- The structure of `Φ = 1` is that of a monoidal category. -/
theorem exists_monoidalCategory_one :
    ∃ M : MonoidalCategory (TopologicallyFreeLieModule k g),
      M.toMonoidalCategoryStruct = drinfeldStruct k g 1 :=
  ⟨monoidalOne k g, rfl⟩

end TopologicallyFreeLieModule
