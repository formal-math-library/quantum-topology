import Mathlib.CategoryTheory.Monoidal.Category
import Canon.DrinfeldCategory.Constraint
import Canon.Lemmas.DrinfeldCategory.Constraint
import Canon.Lemmas.DrinfeldCategory.Pentagon

/-!
# The monoidal category of an associator on topologically free modules

An invertible invariant series `Φ` in `U(g)^{⊗ 3}[[ℏ]]` that satisfies the pentagon relation and
that the counit in the middle factor sends to `1` makes the category of topologically free
modules of the Lie algebra `g` a monoidal category, with `Φ` as associativity constraint.

## Main definitions

* `TopologicallyFreeLieModule.drinfeldStruct`: the tensor product, the unit and the constraints
  attached to a series `Φ`.
* `TopologicallyFreeLieModule.monoidalOfPentagon`: the monoidal category of `Φ`, with its laws
  proved.
* `TopologicallyFreeLieModule.IsDrinfeldMonoidal`: `Φ` is the associator of a quasi-bialgebra on
  `U(g)[[ℏ]]` and a monoidal structure on the category is the one built from it.
-/

universe u

open CategoryTheory
open scoped TensorProduct

attribute [local instance] LieRing.ofAssociativeRing

namespace TopologicallyFreeLieModule

variable {k : Type u} [CommRing k] {g : Type u} [LieRing g] [LieAlgebra k g]

variable (k g) in
/-- The tensor product, the unit and the constraints on the category of topologically free
`g`-modules attached to a series `Φ` in `U(g)^{⊗ 3}[[ℏ]]`: the data of a monoidal structure,
without its laws.  The tensor product of `V[[ℏ]]` and `W[[ℏ]]` is `(V ⊗ W)[[ℏ]]` with `g` acting
through the coproduct, the tensor product of morphisms is the tensor product of series of linear
maps, and the unit is `k[[ℏ]]` with the zero action.  The associativity constraint
`(U ⊗ V) ⊗ W → U ⊗ (V ⊗ W)` sends `(u ⊗ v) ⊗ w` to `Φ · (u ⊗ (v ⊗ w))`, the three tensor factors
of `U(g)^{⊗ 3}` acting on `U`, `V` and `W`.  The unit constraints are the identifications of
`k ⊗ V` and `V ⊗ k` with `V`.  When `Φ` is not invertible or has a coefficient that is not
invariant, the associativity constraint is the one of `Φ = 1`. -/
@[instance_reducible]
noncomputable def drinfeldStruct
    (Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) :
    MonoidalCategoryStruct (TopologicallyFreeLieModule k g) :=
  ⟨tensorObj, fun X _ _ f => lTensorHom X f, fun f Y => rTensorHom f Y,
    fun f f' => rTensorHom f _ ≫ lTensorHom _ f', unit k g, associator Φ, lid, rid⟩

/-- The monoidal category of topologically free modules with the associativity constraint of an
invertible invariant series `Φ` that satisfies the pentagon relation and that the counit in the
middle factor sends to `1`.  Its laws are proved, none is a hypothesis: the constraints are natural
as every morphism commutes with the action of `U(g)^{⊗ 3}[[ℏ]]`, the pentagon identity follows from
the pentagon relation and the triangle identity from the condition on the counit. -/
@[instance_reducible]
noncomputable def monoidalOfPentagon
    {Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)} (h₁ : IsUnit Φ)
    (h₂ : ∀ n, PowerSeries.coeff n Φ ∈ UniversalEnvelopingAlgebra.invariants k g 3)
    (hp : PowerSeries.map (UniversalEnvelopingAlgebra.legs k g (Fin.succEmb 3)).toRingHom Φ *
        PowerSeries.map (UniversalEnvelopingAlgebra.comulAt k g 1).toRingHom Φ *
        PowerSeries.map (UniversalEnvelopingAlgebra.legs k g Fin.castSuccEmb).toRingHom Φ =
      PowerSeries.map (UniversalEnvelopingAlgebra.comulAt k g 2).toRingHom Φ * PowerSeries.map (UniversalEnvelopingAlgebra.comulAt k g 0).toRingHom Φ)
    (hc : PowerSeries.map (UniversalEnvelopingAlgebra.counitAt k g 1).toRingHom Φ = 1) :
    MonoidalCategory (TopologicallyFreeLieModule k g) where
  toMonoidalCategoryStruct := drinfeldStruct k g Φ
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
    change FormalHom.comp (assocSeries Φ Y₁ Y₂ Y₃)
        (FormalHom.comp (FormalHom.lTensor (Y₁.V ⊗[k] Y₂.V) f₃.1)
          (FormalHom.rTensor X₃.V
            (FormalHom.comp (FormalHom.lTensor Y₁.V f₂.1) (FormalHom.rTensor X₂.V f₁.1)))) =
      FormalHom.comp
        (FormalHom.comp
          (FormalHom.lTensor Y₁.V
            (FormalHom.comp (FormalHom.lTensor Y₂.V f₃.1) (FormalHom.rTensor X₃.V f₂.1)))
          (FormalHom.rTensor (X₂.V ⊗[k] X₃.V) f₁.1))
        (assocSeries Φ X₁ X₂ X₃)
    exact assocSeries_naturality Φ f₁.2 f₂.2 f₃.2
  leftUnitor_naturality {X Y} f := Subtype.ext (FormalHom.lid_lTensor f.1)
  rightUnitor_naturality {X Y} f := Subtype.ext (FormalHom.rid_rTensor f.1)
  pentagon W X Y Z := Subtype.ext <| by
    change FormalHom.comp
        (FormalHom.comp (FormalHom.lTensor W.V (assocSeries Φ X Y Z))
          (assocSeries Φ W (tensorObj X Y) Z))
        (FormalHom.rTensor Z.V (assocSeries Φ W X Y)) =
      FormalHom.comp (assocSeries Φ W X (tensorObj Y Z)) (assocSeries Φ (tensorObj W X) Y Z)
    exact pentagon_assocSeries h₁ h₂ hp W X Y Z
  triangle X Y := Subtype.ext <| by
    change FormalHom.comp (FormalHom.lTensor X.V
        (FormalHom.const (TensorProduct.lid k Y.V).toLinearMap))
        (assocSeries Φ X (unit k g) Y) =
      FormalHom.rTensor Y.V (FormalHom.const (TensorProduct.rid k X.V).toLinearMap)
    exact (triangle_assocSeries_iff h₁ h₂ X Y).2 (by rw [hc, map_one])

variable (k g) in
/-- The series `Φ` in `U(g)^{⊗ 3}[[ℏ]]` is the associator of a quasi-bialgebra on `U(g)[[ℏ]]`
with the usual coproduct and counit, and `M` is the monoidal category of its topologically free
modules.

The fields say that `Φ` commutes with
`x ⊗ 1 ⊗ 1 + 1 ⊗ x ⊗ 1 + 1 ⊗ 1 ⊗ x` for every `x` in `g`, which is quasi-coassociativity
(5.21) for the cocommutative coproduct `Δ x = x ⊗ 1 + 1 ⊗ x`; that it satisfies the pentagon
relation (5.22) in `U(g)^{⊗ 4}[[ℏ]]`; that the counit in its middle factor sends it to `1`,
which is (5.24); and that it is invertible, `M` being the category `monoidalOfPentagon` built
from these four properties.  Its pentagon and triangle identities are proved there from (5.22)
and (5.24), so that they are no assumption on `M`, and a series with the four properties has
exactly one such `M`.

See more: egno-tensor-categories p.128
Convention: `Φ` is any associator of the quasi-bialgebra `H = U(g)[[ℏ]]` (Drinfeld's, of a tensor `t`, satisfy also `LieAlgebra.IsDrinfeldAssociator`) over any commutative ring `k`; tensor powers of `H` are completed and `Rep(H)` is taken on the topologically free modules. -/
structure IsDrinfeldMonoidal
    (Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g))
    (M : MonoidalCategory (TopologicallyFreeLieModule k g)) : Prop where
  /-- The coefficients of `Φ` are invariant under the diagonal adjoint action of `g`. -/
  invariant : ∀ n, PowerSeries.coeff n Φ ∈ UniversalEnvelopingAlgebra.invariants k g 3
  /-- The pentagon relation (5.22). -/
  pentagon :
    PowerSeries.map (UniversalEnvelopingAlgebra.legs k g (Fin.succEmb 3)).toRingHom Φ *
        PowerSeries.map (UniversalEnvelopingAlgebra.comulAt k g 1).toRingHom Φ *
        PowerSeries.map (UniversalEnvelopingAlgebra.legs k g Fin.castSuccEmb).toRingHom Φ =
      PowerSeries.map (UniversalEnvelopingAlgebra.comulAt k g 2).toRingHom Φ *
        PowerSeries.map (UniversalEnvelopingAlgebra.comulAt k g 0).toRingHom Φ
  /-- The counit in the middle factor sends `Φ` to `1`, which is (5.24). -/
  map_counitAt : PowerSeries.map (UniversalEnvelopingAlgebra.counitAt k g 1).toRingHom Φ = 1
  /-- `Φ` is invertible and `M` is the monoidal category that these properties of `Φ` give, with
  the action of `Φ` as associativity constraint, as in (5.25). -/
  constraints : ∃ h : IsUnit Φ, M = monoidalOfPentagon h invariant pentagon map_counitAt

/-- The series of an `IsDrinfeldMonoidal` is invertible. -/
theorem IsDrinfeldMonoidal.isUnit
    {Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)}
    {M : MonoidalCategory (TopologicallyFreeLieModule k g)}
    (h : IsDrinfeldMonoidal k g Φ M) : IsUnit Φ :=
  h.constraints.1

/-- The tensor product, the unit and the constraints of an `IsDrinfeldMonoidal` are those
attached to its series. -/
theorem IsDrinfeldMonoidal.struct
    {Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)}
    {M : MonoidalCategory (TopologicallyFreeLieModule k g)}
    (h : IsDrinfeldMonoidal k g Φ M) :
    M.toMonoidalCategoryStruct = drinfeldStruct k g Φ := by
  obtain ⟨-, -, -, -, rfl⟩ := h
  rfl

/-- A monoidal category whose tensor product, unit and constraints are those attached to an
invertible invariant series with the pentagon and counit laws is the one built from the series:
a monoidal category is determined by its data. -/
theorem IsDrinfeldMonoidal.of_struct
    {Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)}
    {M : MonoidalCategory (TopologicallyFreeLieModule k g)} (hu : IsUnit Φ)
    (hi : ∀ n, PowerSeries.coeff n Φ ∈ UniversalEnvelopingAlgebra.invariants k g 3)
    (hp : PowerSeries.map (UniversalEnvelopingAlgebra.legs k g (Fin.succEmb 3)).toRingHom Φ *
        PowerSeries.map (UniversalEnvelopingAlgebra.comulAt k g 1).toRingHom Φ *
        PowerSeries.map (UniversalEnvelopingAlgebra.legs k g Fin.castSuccEmb).toRingHom Φ =
      PowerSeries.map (UniversalEnvelopingAlgebra.comulAt k g 2).toRingHom Φ *
        PowerSeries.map (UniversalEnvelopingAlgebra.comulAt k g 0).toRingHom Φ)
    (hc : PowerSeries.map (UniversalEnvelopingAlgebra.counitAt k g 1).toRingHom Φ = 1)
    (hM : M.toMonoidalCategoryStruct = drinfeldStruct k g Φ) :
    IsDrinfeldMonoidal k g Φ M := by
  refine ⟨hi, hp, hc, hu, ?_⟩
  obtain ⟨S, _⟩ := M
  subst hM
  rfl

end TopologicallyFreeLieModule
