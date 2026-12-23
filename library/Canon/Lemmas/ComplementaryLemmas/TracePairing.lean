/-
The trace pairing of the representations of a finite group.
-/
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Trace
import Mathlib.RepresentationTheory.FDRep

/-!
# The trace pairing of the representations of a finite group

Let `G` be a finite group and `k` a field in which the order of `G` is invertible.  For two
finite-dimensional representations `X` and `Y`, the trace of the endomorphism `h ∘ u` of `Y` pairs
the arrows `h` from `X` to `Y` with the arrows `u` from `Y` to `X`.  This pairing is perfect: for a
linear map `φ` from `Y` to `X`, the average of the maps `g φ g⁻¹` is an arrow, and pairs with `h`
as `φ` does.  Since the trace is cyclic, the pairing is natural, so the identity is a Serre functor
of the category of finite-dimensional representations.

## Main definitions and results

* `ComplementaryLemmas.TracePairing.duality`: the duality of the arrows from `X` to `Y` with those from `Y`
  to `X`, and `ComplementaryLemmas.TracePairing.duality_apply`, its value.
* `ComplementaryLemmas.TracePairing.duality_naturality`: the duality is natural in both representations.
-/

open CategoryTheory Module

universe u v

noncomputable section

namespace ComplementaryLemmas.TracePairing

variable {k : Type u} [Field k] {G : Type v} [Group G] {X Y Z X' Y' : FDRep k G}

/-- The linear map of an arrow of representations. -/
def linearMap (X Y : FDRep k G) : (X ⟶ Y) →ₗ[k] X →ₗ[k] Y where
  toFun f := f.hom.hom.hom
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- An arrow is determined by its linear map. -/
theorem linearMap_injective : Function.Injective (linearMap X Y) := fun _ _ h =>
  Action.Hom.ext (InducedCategory.hom_ext (ModuleCat.hom_ext h))

/-- The linear map of a composite. -/
theorem linearMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    linearMap X Z (f ≫ g) = linearMap Y Z g ∘ₗ linearMap X Y f :=
  rfl

/-- The linear map of an arrow commutes with the group. -/
theorem linearMap_comp_ρ (f : X ⟶ Y) (g : G) :
    linearMap X Y f ∘ₗ X.ρ g = Y.ρ g ∘ₗ linearMap X Y f :=
  congrArg (fun φ => φ.hom.hom) (f.comm g)

section Average

variable [Fintype G]

/-- The average of the maps `g φ g⁻¹` over the group. -/
def averageMap (φ : Y →ₗ[k] X) : Y →ₗ[k] X :=
  (Fintype.card G : k)⁻¹ • ∑ g : G, X.ρ g ∘ₗ φ ∘ₗ Y.ρ g⁻¹

/-- The average commutes with the group. -/
theorem averageMap_comp_ρ (φ : Y →ₗ[k] X) (g : G) :
    averageMap φ ∘ₗ Y.ρ g = X.ρ g ∘ₗ averageMap φ := by
  refine LinearMap.ext fun y => ?_
  simp only [averageMap, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sum_apply, map_smul,
    map_sum]
  refine congrArg _ (Fintype.sum_equiv (Equiv.mulLeft g⁻¹) _ _ fun h => ?_)
  simp only [Equiv.coe_mulLeft, mul_inv_rev, inv_inv, map_mul, Module.End.mul_apply]
  rw [← Module.End.mul_apply (X.ρ g), ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]

/-- The average of a linear map over the group, as an arrow. -/
def average (φ : Y →ₗ[k] X) : Y ⟶ X where
  hom := InducedCategory.homMk (ModuleCat.ofHom (averageMap φ))
  comm g := InducedCategory.hom_ext (ModuleCat.hom_ext (averageMap_comp_ρ φ g))

/-- The linear map of the average. -/
theorem linearMap_average (φ : Y →ₗ[k] X) : linearMap Y X (average φ) = averageMap φ :=
  rfl

/-- An arrow pairs with the average of a linear map as with the linear map itself. -/
theorem trace_comp_averageMap (hG : (Fintype.card G : k) ≠ 0) (h : X ⟶ Y) (φ : Y →ₗ[k] X) :
    LinearMap.trace k Y (linearMap X Y h ∘ₗ averageMap φ) =
      LinearMap.trace k Y (linearMap X Y h ∘ₗ φ) := by
  have key (g : G) : LinearMap.trace k Y (linearMap X Y h ∘ₗ X.ρ g ∘ₗ φ ∘ₗ Y.ρ g⁻¹) =
      LinearMap.trace k Y (linearMap X Y h ∘ₗ φ) := by
    have h1 : linearMap X Y h ∘ₗ X.ρ g ∘ₗ φ ∘ₗ Y.ρ g⁻¹ =
        Y.ρ g * ((linearMap X Y h ∘ₗ φ) * Y.ρ g⁻¹) := by
      rw [← LinearMap.comp_assoc, linearMap_comp_ρ]
      rfl
    rw [h1, LinearMap.trace_mul_comm, mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]
  have h2 : linearMap X Y h ∘ₗ averageMap φ =
      (Fintype.card G : k)⁻¹ • ∑ g : G, linearMap X Y h ∘ₗ X.ρ g ∘ₗ φ ∘ₗ Y.ρ g⁻¹ :=
    LinearMap.ext fun y => by
      simp only [averageMap, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sum_apply,
        map_smul, map_sum]
  rw [h2, map_smul, map_sum, Finset.sum_congr rfl fun g _ => key g, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, smul_eq_mul, inv_mul_cancel_left₀ hG]

end Average

/-- The trace pairing of the arrows from `X` to `Y` with the arrows from `Y` to `X`. -/
def pairing (X Y : FDRep k G) : (X ⟶ Y) →ₗ[k] Dual k (Y ⟶ X) :=
  LinearMap.mk₂ k (fun h u => LinearMap.trace k Y (linearMap Y Y (u ≫ h)))
    (fun h h' u => by rw [Preadditive.comp_add, map_add, map_add])
    (fun r h u => by rw [Linear.comp_smul, map_smul, map_smul])
    (fun h u u' => by rw [Preadditive.add_comp, map_add, map_add])
    (fun r h u => by rw [Linear.smul_comp, map_smul, map_smul])

/-- The value of the trace pairing. -/
theorem pairing_apply (h : X ⟶ Y) (u : Y ⟶ X) :
    pairing X Y h u = LinearMap.trace k Y (linearMap Y Y (u ≫ h)) :=
  rfl

/-- The trace pairing is natural in both representations. -/
theorem pairing_naturality (f : X' ⟶ X) (g : Y ⟶ Y') (h : X ⟶ Y) (u : Y' ⟶ X') :
    pairing X' Y' (f ≫ h ≫ g) u = pairing X Y h (g ≫ u ≫ f) := by
  rw [pairing_apply, pairing_apply,
    show u ≫ f ≫ h ≫ g = (u ≫ f ≫ h) ≫ g by simp only [Category.assoc],
    show (g ≫ u ≫ f) ≫ h = g ≫ u ≫ f ≫ h by simp only [Category.assoc], linearMap_comp,
    linearMap_comp]
  exact LinearMap.trace_comp_comm' _ _

/-- The trace pairing is symmetric. -/
theorem pairing_comm (h : X ⟶ Y) (u : Y ⟶ X) : pairing X Y h u = pairing Y X u h := by
  rw [pairing_apply, pairing_apply, linearMap_comp, linearMap_comp]
  exact LinearMap.trace_comp_comm' _ _

/-- An arrow which pairs to zero with all arrows is zero. -/
theorem pairing_injective [Finite G] (hG : (Nat.card G : k) ≠ 0) (X Y : FDRep k G) :
    Function.Injective (pairing X Y) := by
  have := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card] at hG
  rw [injective_iff_map_eq_zero]
  intro h h0
  refine linearMap_injective (((LinearMap.ext fun x => ?_)).trans (map_zero (linearMap X Y)).symm)
  rw [LinearMap.zero_apply]
  refine (forall_dual_apply_eq_zero_iff k _).1 fun l => ?_
  have h1 := LinearMap.congr_fun h0 (average (l.smulRight x))
  rw [pairing_apply, linearMap_comp, linearMap_average, trace_comp_averageMap hG] at h1
  have h2 : linearMap X Y h ∘ₗ l.smulRight x = dualTensorHom k Y Y (l ⊗ₜ linearMap X Y h x) :=
    LinearMap.ext fun y => map_smul (linearMap X Y h) (l y) x
  rwa [h2, LinearMap.trace_eq_contract_apply, contractLeft_apply] at h1

/-- **The trace pairing is perfect**: the duality of the arrows from `X` to `Y` with the arrows from
`Y` to `X`, for a finite group whose order is invertible in the field. -/
def duality [Finite G] (hG : (Nat.card G : k) ≠ 0) (X Y : FDRep k G) :
    (X ⟶ Y) ≃ₗ[k] Dual k (Y ⟶ X) :=
  LinearEquiv.ofInjectiveOfFinrankEq (pairing X Y) (pairing_injective hG X Y)
    (le_antisymm (LinearMap.finrank_le_finrank_of_injective (pairing_injective hG X Y))
      ((Subspace.dual_finrank_eq.le.trans
        (LinearMap.finrank_le_finrank_of_injective (pairing_injective hG Y X))).trans
          Subspace.dual_finrank_eq.le))

/-- The value of the duality: the trace of the composite. -/
theorem duality_apply [Finite G] (hG : (Nat.card G : k) ≠ 0) (h : X ⟶ Y) (u : Y ⟶ X) :
    duality hG X Y h u = LinearMap.trace k Y (linearMap Y Y (u ≫ h)) :=
  rfl

/-- The duality is natural in both representations. -/
theorem duality_naturality [Finite G] (hG : (Nat.card G : k) ≠ 0) (f : X' ⟶ X) (g : Y ⟶ Y')
    (h : X ⟶ Y) (u : Y' ⟶ X') :
    duality hG X' Y' (f ≫ h ≫ g) u = duality hG X Y h (g ≫ u ≫ f) :=
  pairing_naturality f g h u

end ComplementaryLemmas.TracePairing
