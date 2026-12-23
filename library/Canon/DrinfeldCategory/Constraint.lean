import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Canon.DrinfeldCategory.Tensor
import Canon.Lemmas.PowerSeries.Extend

/-!
# The associativity constraint of a series on topologically free modules

The third tensor power of `U(g)`, and series in `ℏ` with coefficients in it, act on threefold
tensor products of topologically free modules of a Lie algebra `g`.  An invertible invariant
series `Φ` in `U(g)^{⊗ 3}[[ℏ]]` then gives an isomorphism `(U ⊗ V) ⊗ W ≅ U ⊗ (V ⊗ W)`.  The
tensor products of morphisms with objects and the unit constraints are defined here as well.

## Main definitions

* `TopologicallyFreeLieModule.actSeries₃`: the action of `U(g)^{⊗ 3}[[ℏ]]` on three factors.
* `TopologicallyFreeLieModule.associator`: the associativity constraint attached to a series.
* `TopologicallyFreeLieModule.unit`, `lid`, `rid`: the unit object and its constraints.
-/

universe u

open CategoryTheory
open scoped TensorProduct

attribute [local instance] LieRing.ofAssociativeRing

namespace TopologicallyFreeLieModule

variable {k : Type u} [CommRing k] {g : Type u} [LieRing g] [LieAlgebra k g]

variable (k g) in
/-- The unit object: the module `k[[ℏ]]` on which `g` acts by zero. -/
noncomputable def unit : TopologicallyFreeLieModule k g :=
  ofFormalAction k 0

theorem unit_ρ_apply (x : g) : (unit k g).ρ x = 0 :=
  LieHom.congr_fun (ρ_ofFormalAction k (0 : g →ₗ⁅k⁆ PowerSeries (Module.End k k))) x

theorem isEquivariant_rTensor {X X' : TopologicallyFreeLieModule k g}
    (Y : TopologicallyFreeLieModule k g) {f : ℕ → (X.V →ₗ[k] X'.V)}
    (hf : IsEquivariant X X' f) :
    IsEquivariant (tensorObj X Y) (tensorObj X' Y) (FormalHom.rTensor Y.V f) := fun x => by
  rw [tensorObj_ρ_apply, tensorObj_ρ_apply]
  exact FormalHom.rTensor_intertwines (Y.ρ x) (hf x)

theorem isEquivariant_lTensor (X : TopologicallyFreeLieModule k g)
    {Y Y' : TopologicallyFreeLieModule k g} {f : ℕ → (Y.V →ₗ[k] Y'.V)}
    (hf : IsEquivariant Y Y' f) :
    IsEquivariant (tensorObj X Y) (tensorObj X Y') (FormalHom.lTensor X.V f) := fun x => by
  rw [tensorObj_ρ_apply, tensorObj_ρ_apply]
  exact FormalHom.lTensor_intertwines (X.ρ x) (hf x)

/-- The morphism `f ⊗ id` of tensor products. -/
def rTensorHom {X X' : TopologicallyFreeLieModule k g} (f : X ⟶ X')
    (Y : TopologicallyFreeLieModule k g) : tensorObj X Y ⟶ tensorObj X' Y :=
  ⟨FormalHom.rTensor Y.V f.1, isEquivariant_rTensor Y f.2⟩

/-- The morphism `id ⊗ f` of tensor products. -/
def lTensorHom (X : TopologicallyFreeLieModule k g) {Y Y' : TopologicallyFreeLieModule k g}
    (f : Y ⟶ Y') : tensorObj X Y ⟶ tensorObj X Y' :=
  ⟨FormalHom.lTensor X.V f.1, isEquivariant_lTensor X f.2⟩

/-- The three commuting actions of `U(g)` on `(V ⊗ (W ⊗ Z))[[ℏ]]`, through each factor. -/
noncomputable def actLeg₃ (X Y Z : TopologicallyFreeLieModule k g) :
    Fin 3 → (UniversalEnvelopingAlgebra k g →ₐ[k]
      PowerSeries (Module.End k (X.V ⊗[k] (Y.V ⊗[k] Z.V)))) :=
  ![(PowerSeries.mapAlgHom (Module.End.rTensorAlgHom k X.V (Y.V ⊗[k] Z.V))).comp X.act,
    (PowerSeries.mapAlgHom (Module.End.lTensorAlgHom k (Y.V ⊗[k] Z.V) X.V)).comp
      (actLeg₂ Y Z 0),
    (PowerSeries.mapAlgHom (Module.End.lTensorAlgHom k (Y.V ⊗[k] Z.V) X.V)).comp
      (actLeg₂ Y Z 1)]

theorem actLeg₃_commute (X Y Z : TopologicallyFreeLieModule k g) :
    Pairwise fun i j => ∀ a b, Commute (actLeg₃ X Y Z i a) (actLeg₃ X Y Z j b) := by
  have k01 : ∀ a b, Commute (actLeg₃ X Y Z 0 a) (actLeg₃ X Y Z 1 b) := fun a b =>
    FormalHom.commute_mapAlgHom_rTensor_lTensor _ _
  have k02 : ∀ a b, Commute (actLeg₃ X Y Z 0 a) (actLeg₃ X Y Z 2 b) := fun a b =>
    FormalHom.commute_mapAlgHom_rTensor_lTensor _ _
  have k12 : ∀ a b, Commute (actLeg₃ X Y Z 1 a) (actLeg₃ X Y Z 2 b) := fun a b =>
    (actLeg₂_commute Y Z (by decide : (0 : Fin 2) ≠ 1) a b).map
      (PowerSeries.mapAlgHom (Module.End.lTensorAlgHom k (Y.V ⊗[k] Z.V) X.V))
  intro i j hij a b
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact k01 a b
  · exact k02 a b
  · exact (k01 b a).symm
  · exact absurd rfl hij
  · exact k12 a b
  · exact (k02 b a).symm
  · exact (k12 b a).symm
  · exact absurd rfl hij

/-- The action of `U(g) ⊗ U(g) ⊗ U(g)` on `(V ⊗ (W ⊗ Z))[[ℏ]]`, factor by factor. -/
noncomputable def act₃ (X Y Z : TopologicallyFreeLieModule k g) :
    (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g) →ₐ[k]
      PowerSeries (Module.End k (X.V ⊗[k] (Y.V ⊗[k] Z.V))) :=
  PiTensorProduct.liftCommute (actLeg₃ X Y Z) (actLeg₃_commute X Y Z)

theorem act₃_diag (X Y Z : TopologicallyFreeLieModule k g) (x : g) :
    act₃ X Y Z (UniversalEnvelopingAlgebra.diag k g 3 x) =
      PowerSeries.mapAlgHom (Module.End.rTensorAlgHom k X.V (Y.V ⊗[k] Z.V)) (X.ρ x) +
        PowerSeries.mapAlgHom (Module.End.lTensorAlgHom k (Y.V ⊗[k] Z.V) X.V)
          (PowerSeries.mapAlgHom (Module.End.rTensorAlgHom k Y.V Z.V) (Y.ρ x) +
            PowerSeries.mapAlgHom (Module.End.lTensorAlgHom k Z.V Y.V) (Z.ρ x)) := by
  rw [UniversalEnvelopingAlgebra.diag, UniversalEnvelopingAlgebra.legSum_apply,
    Fin.sum_univ_three, map_add, map_add, UniversalEnvelopingAlgebra.legι_apply,
    UniversalEnvelopingAlgebra.legι_apply, UniversalEnvelopingAlgebra.legι_apply, act₃,
    PiTensorProduct.liftCommute_single, PiTensorProduct.liftCommute_single,
    PiTensorProduct.liftCommute_single, map_add, add_assoc]
  change PowerSeries.mapAlgHom (Module.End.rTensorAlgHom k X.V (Y.V ⊗[k] Z.V))
      (X.act (UniversalEnvelopingAlgebra.ι k x)) +
    (PowerSeries.mapAlgHom (Module.End.lTensorAlgHom k (Y.V ⊗[k] Z.V) X.V)
        (PowerSeries.mapAlgHom (Module.End.rTensorAlgHom k Y.V Z.V)
          (Y.act (UniversalEnvelopingAlgebra.ι k x))) +
      PowerSeries.mapAlgHom (Module.End.lTensorAlgHom k (Y.V ⊗[k] Z.V) X.V)
        (PowerSeries.mapAlgHom (Module.End.lTensorAlgHom k Z.V Y.V)
          (Z.act (UniversalEnvelopingAlgebra.ι k x)))) = _
  rw [act_ι, act_ι, act_ι]

theorem tensorObj_tensorObj_ρ_apply (X Y Z : TopologicallyFreeLieModule k g) (x : g) :
    (tensorObj X (tensorObj Y Z)).ρ x =
      act₃ X Y Z (UniversalEnvelopingAlgebra.diag k g 3 x) := by
  rw [tensorObj_ρ_apply, tensorObj_ρ_apply]
  exact (act₃_diag X Y Z x).symm

/-- The action of `U(g)^{⊗ 3}[[ℏ]]` on `(V ⊗ (W ⊗ Z))[[ℏ]]`. -/
noncomputable def actSeries₃ (X Y Z : TopologicallyFreeLieModule k g) :
    PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g) →+*
      PowerSeries (Module.End k (X.V ⊗[k] (Y.V ⊗[k] Z.V))) :=
  PowerSeries.extend (act₃ X Y Z).toRingHom

/-- A series with invariant coefficients acts on a tensor product of three modules by a series
commuting with the action of `g`. -/
theorem actSeries₃_commute (X Y Z : TopologicallyFreeLieModule k g)
    {Ψ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)}
    (hΨ : ∀ n, PowerSeries.coeff n Ψ ∈ UniversalEnvelopingAlgebra.invariants k g 3) (x : g) :
    Commute (actSeries₃ X Y Z Ψ) ((tensorObj X (tensorObj Y Z)).ρ x) := by
  rw [tensorObj_tensorObj_ρ_apply]
  refine PowerSeries.extend_commute (act₃ X Y Z).toRingHom
    (d := UniversalEnvelopingAlgebra.diag k g 3 x) fun n => ?_
  have h := hΨ n
  rw [UniversalEnvelopingAlgebra.invariants, Subalgebra.mem_centralizer_iff] at h
  exact h _ ⟨x, rfl⟩

open Classical in
/-- The invertible invariant series used for the associativity constraint of `Φ`: the series `Φ`
itself when it is invertible and its coefficients are invariant, and `1` otherwise. -/
noncomputable def assocUnit (Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) :
    (PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g))ˣ :=
  if h : IsUnit Φ ∧ ∀ n, PowerSeries.coeff n Φ ∈ UniversalEnvelopingAlgebra.invariants k g 3
  then h.1.unit else 1

theorem assocUnit_of_isUnit {Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)}
    (h₁ : IsUnit Φ)
    (h₂ : ∀ n, PowerSeries.coeff n Φ ∈ UniversalEnvelopingAlgebra.invariants k g 3) :
    (assocUnit Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) = Φ := by
  rw [assocUnit, dif_pos ⟨h₁, h₂⟩]
  exact h₁.unit_spec

theorem coeff_assocUnit_mem
    (Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) (n : ℕ) :
    PowerSeries.coeff n
        (assocUnit Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) ∈
      UniversalEnvelopingAlgebra.invariants k g 3 := by
  unfold assocUnit
  split_ifs with h
  · rw [h.1.unit_spec]
    exact h.2 n
  · rw [Units.val_one, PowerSeries.coeff_one]
    split_ifs
    · exact Subalgebra.one_mem _
    · exact Subalgebra.zero_mem _

/-- The series of linear maps `((V ⊗ W) ⊗ Z) → (V ⊗ (W ⊗ Z))` attached to `Φ`: the reassociation
followed by the action of `Φ`. -/
noncomputable def assocSeries (Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g))
    (X Y Z : TopologicallyFreeLieModule k g) :
    ℕ → ((X.V ⊗[k] Y.V) ⊗[k] Z.V →ₗ[k] X.V ⊗[k] (Y.V ⊗[k] Z.V)) :=
  FormalHom.comp (FormalHom.ofSeries (actSeries₃ X Y Z (assocUnit Φ)))
    (FormalHom.const (TensorProduct.assoc k X.V Y.V Z.V).toLinearMap)

/-- The series of linear maps `(V ⊗ (W ⊗ Z)) → ((V ⊗ W) ⊗ Z)` attached to `Φ`: the action of
the inverse of `Φ` followed by the reassociation. -/
noncomputable def assocInvSeries
    (Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g))
    (X Y Z : TopologicallyFreeLieModule k g) :
    ℕ → (X.V ⊗[k] (Y.V ⊗[k] Z.V) →ₗ[k] (X.V ⊗[k] Y.V) ⊗[k] Z.V) :=
  FormalHom.comp (FormalHom.const (TensorProduct.assoc k X.V Y.V Z.V).symm.toLinearMap)
    (FormalHom.ofSeries (actSeries₃ X Y Z ((assocUnit Φ)⁻¹ : (PowerSeries _)ˣ)))

theorem assocInvSeries_comp_assocSeries
    (Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g))
    (X Y Z : TopologicallyFreeLieModule k g) :
    FormalHom.comp (assocInvSeries Φ X Y Z) (assocSeries Φ X Y Z) =
      FormalHom.const LinearMap.id := by
  rw [assocInvSeries, assocSeries, FormalHom.comp_assoc,
    ← FormalHom.comp_assoc (FormalHom.ofSeries _) (FormalHom.ofSeries _),
    ← FormalHom.ofSeries_mul, ← map_mul, Units.inv_mul, map_one, FormalHom.ofSeries_one,
    FormalHom.const_id_comp, FormalHom.const_comp_const]
  congr 1
  ext v
  simp

theorem assocSeries_comp_assocInvSeries
    (Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g))
    (X Y Z : TopologicallyFreeLieModule k g) :
    FormalHom.comp (assocSeries Φ X Y Z) (assocInvSeries Φ X Y Z) =
      FormalHom.const LinearMap.id := by
  rw [assocInvSeries, assocSeries, FormalHom.comp_assoc,
    ← FormalHom.comp_assoc (FormalHom.const _) (FormalHom.const _),
    FormalHom.const_comp_const]
  have h : (TensorProduct.assoc k X.V Y.V Z.V).toLinearMap ∘ₗ
      (TensorProduct.assoc k X.V Y.V Z.V).symm.toLinearMap = LinearMap.id := by
    ext v
    simp
  rw [h, FormalHom.const_id_comp, ← FormalHom.ofSeries_mul, ← map_mul, Units.mul_inv, map_one,
    FormalHom.ofSeries_one]

theorem isEquivariant_assocSeries
    (Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g))
    (X Y Z : TopologicallyFreeLieModule k g) :
    IsEquivariant (tensorObj (tensorObj X Y) Z) (tensorObj X (tensorObj Y Z))
      (assocSeries Φ X Y Z) := fun x => by
  have h₁ : FormalHom.comp (FormalHom.const (TensorProduct.assoc k X.V Y.V Z.V).toLinearMap)
      (FormalHom.ofSeries ((tensorObj (tensorObj X Y) Z).ρ x)) =
      FormalHom.comp (FormalHom.ofSeries ((tensorObj X (tensorObj Y Z)).ρ x))
        (FormalHom.const (TensorProduct.assoc k X.V Y.V Z.V).toLinearMap) := by
    rw [tensorObj_ρ_apply, tensorObj_ρ_apply, tensorObj_ρ_apply, tensorObj_ρ_apply]
    exact FormalHom.assoc_intertwines (X.ρ x) (Y.ρ x) (Z.ρ x)
  exact FormalHom.ofSeries_comp_intertwines h₁
    (actSeries₃_commute X Y Z (coeff_assocUnit_mem Φ) x).eq

theorem isEquivariant_assocInvSeries
    (Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g))
    (X Y Z : TopologicallyFreeLieModule k g) :
    IsEquivariant (tensorObj X (tensorObj Y Z)) (tensorObj (tensorObj X Y) Z)
      (assocInvSeries Φ X Y Z) := fun x =>
  FormalHom.comp_eq_comp_of_inverse (isEquivariant_assocSeries Φ X Y Z x)
    (assocInvSeries_comp_assocSeries Φ X Y Z) (assocSeries_comp_assocInvSeries Φ X Y Z)

/-- The associativity constraint of a series `Φ` in `U(g)^{⊗ 3}[[ℏ]]`: the isomorphism of
`g`-modules `(U ⊗ V) ⊗ W → U ⊗ (V ⊗ W)` that sends `(u ⊗ v) ⊗ w` to `Φ · (u ⊗ (v ⊗ w))`, the three
tensor factors of `U(g)^{⊗ 3}` acting on `U`, `V` and `W`, with inverse the action of `Φ⁻¹`.

See more: egno-tensor-categories p.128
See more: egno-tensor-categories p.285
Convention: (5.25) for the quasi-bialgebras `U(g)[[ℏ]]` of p.285 and their topologically free modules, so `Φ` invertible with invariant coefficients; for any other series, outside that domain, the constraint of `Φ = 1`. -/
noncomputable def associator (Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g))
    (X Y Z : TopologicallyFreeLieModule k g) :
    tensorObj (tensorObj X Y) Z ≅ tensorObj X (tensorObj Y Z) where
  hom := ⟨assocSeries Φ X Y Z, isEquivariant_assocSeries Φ X Y Z⟩
  inv := ⟨assocInvSeries Φ X Y Z, isEquivariant_assocInvSeries Φ X Y Z⟩
  hom_inv_id := Subtype.ext (assocInvSeries_comp_assocSeries Φ X Y Z)
  inv_hom_id := Subtype.ext (assocSeries_comp_assocInvSeries Φ X Y Z)

theorem isEquivariant_lid (X : TopologicallyFreeLieModule k g) :
    IsEquivariant (tensorObj (unit k g) X) X
      (FormalHom.const (TensorProduct.lid k X.V).toLinearMap) := fun x => by
  rw [tensorObj_ρ_apply, unit_ρ_apply]
  exact FormalHom.lid_intertwines (X.ρ x)

theorem isEquivariant_rid (X : TopologicallyFreeLieModule k g) :
    IsEquivariant (tensorObj X (unit k g)) X
      (FormalHom.const (TensorProduct.rid k X.V).toLinearMap) := fun x => by
  rw [tensorObj_ρ_apply, unit_ρ_apply]
  exact FormalHom.rid_intertwines (X.ρ x)

theorem const_lid_symm_comp (X : TopologicallyFreeLieModule k g) :
    FormalHom.comp (FormalHom.const (TensorProduct.lid k X.V).symm.toLinearMap)
      (FormalHom.const (TensorProduct.lid k X.V).toLinearMap) = FormalHom.const LinearMap.id := by
  rw [FormalHom.const_comp_const]
  congr 1
  ext v
  simp

theorem const_lid_comp_symm (X : TopologicallyFreeLieModule k g) :
    FormalHom.comp (FormalHom.const (TensorProduct.lid k X.V).toLinearMap)
      (FormalHom.const (TensorProduct.lid k X.V).symm.toLinearMap) =
        FormalHom.const LinearMap.id := by
  rw [FormalHom.const_comp_const]
  congr 1
  ext v
  simp

theorem const_rid_symm_comp (X : TopologicallyFreeLieModule k g) :
    FormalHom.comp (FormalHom.const (TensorProduct.rid k X.V).symm.toLinearMap)
      (FormalHom.const (TensorProduct.rid k X.V).toLinearMap) = FormalHom.const LinearMap.id := by
  rw [FormalHom.const_comp_const]
  congr 1
  ext v
  simp

theorem const_rid_comp_symm (X : TopologicallyFreeLieModule k g) :
    FormalHom.comp (FormalHom.const (TensorProduct.rid k X.V).toLinearMap)
      (FormalHom.const (TensorProduct.rid k X.V).symm.toLinearMap) =
        FormalHom.const LinearMap.id := by
  rw [FormalHom.const_comp_const]
  congr 1
  ext v
  simp

/-- The left unit constraint: the identification of `(k ⊗ V)[[ℏ]]` with `V[[ℏ]]`. -/
noncomputable def lid (X : TopologicallyFreeLieModule k g) :
    tensorObj (unit k g) X ≅ X where
  hom := ⟨FormalHom.const (TensorProduct.lid k X.V).toLinearMap, isEquivariant_lid X⟩
  inv := ⟨FormalHom.const (TensorProduct.lid k X.V).symm.toLinearMap, fun x =>
    FormalHom.comp_eq_comp_of_inverse (isEquivariant_lid X x) (const_lid_symm_comp X)
      (const_lid_comp_symm X)⟩
  hom_inv_id := Subtype.ext (const_lid_symm_comp X)
  inv_hom_id := Subtype.ext (const_lid_comp_symm X)

/-- The right unit constraint: the identification of `(V ⊗ k)[[ℏ]]` with `V[[ℏ]]`. -/
noncomputable def rid (X : TopologicallyFreeLieModule k g) :
    tensorObj X (unit k g) ≅ X where
  hom := ⟨FormalHom.const (TensorProduct.rid k X.V).toLinearMap, isEquivariant_rid X⟩
  inv := ⟨FormalHom.const (TensorProduct.rid k X.V).symm.toLinearMap, fun x =>
    FormalHom.comp_eq_comp_of_inverse (isEquivariant_rid X x) (const_rid_symm_comp X)
      (const_rid_comp_symm X)⟩
  hom_inv_id := Subtype.ext (const_rid_symm_comp X)
  inv_hom_id := Subtype.ext (const_rid_comp_symm X)

end TopologicallyFreeLieModule
