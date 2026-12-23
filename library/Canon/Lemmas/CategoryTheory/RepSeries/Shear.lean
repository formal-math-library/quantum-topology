/-
A representation of the group with two elements, in characteristic two, that is an extension
of the unit representation by itself and not a direct sum.
-/
import Canon.Lemmas.CategoryTheory.RepSeries.UnitSums
import Canon.Lemmas.TensorCat.RepParity
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-!
# The sheared plane in characteristic two

Over a field `k` in which `2 = 0`, the group `ℤˣ` with two elements acts on the plane `k²` by
letting `-1` act by the shear `(x, y) ↦ (x + y, y)`.  This representation, `shearRep`, is the
middle term of a short exact sequence `0 ⟶ 𝟙 ⟶ shearRep ⟶ 𝟙 ⟶ 0` of finite-dimensional
representations (`shearComplex_shortExact`), and it is not a direct sum of copies of the unit
representation (`not_exists_iso_biproduct_unit_shearRep`), although every simple
representation of `ℤˣ` over `k` is isomorphic to the unit representation
(`nonempty_iso_unit_of_simple_of_two_eq_zero`).

This file supplies a tensor category that is not semisimple
for the tests of nilpotent tensor categories.
-/

open CategoryTheory MonoidalCategory Limits

namespace CategoryTheory.RepSeries

open TensorCat.RepParity

attribute [local instance] Abelian.hasFiniteBiproducts

section Unipotent

variable {k : Type} [Field k]

/-- The shear `(x, y) ↦ (x + y, y)` of the plane. -/
def shear : (Fin 2 → k) →ₗ[k] (Fin 2 → k) where
  toFun v := ![v 0 + v 1, v 1]
  map_add' v w := by
    ext i
    fin_cases i
    · simp only [Fin.isValue, Pi.add_apply, Fin.zero_eta, Matrix.cons_val_zero]
      ring
    · simp
  map_smul' c v := by
    ext i
    fin_cases i
    · simp only [Fin.isValue, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Matrix.cons_val_zero,
        RingHom.id_apply]
      ring
    · simp

/-- The value of the shear at a vector. -/
theorem shear_apply (v : Fin 2 → k) : shear v = ![v 0 + v 1, v 1] := rfl

/-- In characteristic two the shear is an involution. -/
theorem shear_mul_self (h2 : (2 : k) = 0) :
    (shear : (Fin 2 → k) →ₗ[k] (Fin 2 → k)) * shear = 1 := by
  refine LinearMap.ext fun v => funext fun i => ?_
  rw [Module.End.mul_apply, Module.End.one_apply, shear_apply, shear_apply]
  fin_cases i
  · simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta]
    linear_combination v 1 * h2
  · simp

/-- In characteristic two, the representation of the group `ℤˣ` with two elements on the plane
in which `-1` acts by the shear `(x, y) ↦ (x + y, y)`. -/
def shearRho (h2 : (2 : k) = 0) : ℤˣ →* ((Fin 2 → k) →ₗ[k] (Fin 2 → k)) where
  toFun u := if u = 1 then 1 else shear
  map_one' := if_pos rfl
  map_mul' a b := by
    rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl
    · simp
    · simp
    · simp
    · have h : ((-1 : ℤˣ) * -1 = 1) := by decide
      have h' : ¬ ((-1 : ℤˣ) = 1) := by decide
      rw [h, if_pos rfl, if_neg h', shear_mul_self h2]

/-- In the representation on the sheared plane, `-1` acts by the shear. -/
theorem shearRho_neg_one (h2 : (2 : k) = 0) : shearRho h2 (-1) = shear := by
  change (if (-1 : ℤˣ) = 1 then 1 else shear) = shear
  rw [if_neg (by decide)]

/-- The sheared plane as a finite-dimensional representation of `ℤˣ`. -/
noncomputable def shearRep (h2 : (2 : k) = 0) : FDRep k ℤˣ := FDRep.of (shearRho h2)

/-- The inclusion of the line fixed by the shear, as a morphism from the unit representation
to the sheared plane. -/
noncomputable def shearIncl (h2 : (2 : k) = 0) : 𝟙_ (FDRep k ℤˣ) ⟶ shearRep h2 :=
  mkHom (V := 𝟙_ (FDRep k ℤˣ)) (W := shearRep h2)
    (LinearMap.toSpanSingleton k (Fin 2 → k) ![1, 0]) fun g c => by
      rcases Int.units_eq_one_or g with rfl | rfl
      · simp
      · change c • ![(1 : k), 0] = shearRho h2 (-1) (c • ![(1 : k), 0])
        rw [shearRho_neg_one, map_smul, shear_apply]
        simp

/-- The second coordinate, as a morphism from the sheared plane to the unit representation. -/
noncomputable def shearProj (h2 : (2 : k) = 0) : shearRep h2 ⟶ 𝟙_ (FDRep k ℤˣ) :=
  mkHom (V := shearRep h2) (W := 𝟙_ (FDRep k ℤˣ))
    (LinearMap.proj (R := k) (φ := fun _ : Fin 2 => k) 1) fun g v => by
      rcases Int.units_eq_one_or g with rfl | rfl
      · simp
      · change (shearRho h2 (-1) v) 1 = _
        rw [shearRho_neg_one]
        rfl

/-- The sequence `0 ⟶ 𝟙 ⟶ sheared plane ⟶ 𝟙 ⟶ 0`. -/
noncomputable def shearComplex (h2 : (2 : k) = 0) : ShortComplex (FDRep k ℤˣ) :=
  ShortComplex.mk (shearIncl h2) (shearProj h2) (by
    apply hom_ext_lin
    refine LinearMap.ext fun c => ?_
    change (c • ![(1 : k), 0]) 1 = 0
    simp)

/-- The sequence `0 ⟶ 𝟙 ⟶ sheared plane ⟶ 𝟙 ⟶ 0` is short exact. -/
theorem shearComplex_shortExact (h2 : (2 : k) = 0) : (shearComplex h2).ShortExact := by
  have hex : (shearComplex h2).Exact := by
    rw [← ShortComplex.exact_map_iff_of_faithful _ (Action.forget (FGModuleCat k) ℤˣ),
      ← ShortComplex.exact_map_iff_of_faithful _ (forget₂ (FGModuleCat k) (ModuleCat k)),
      ShortComplex.moduleCat_exact_iff]
    intro x hx
    have hx' : (x : Fin 2 → k) 1 = 0 := hx
    refine ⟨(x : Fin 2 → k) 0, ?_⟩
    change (x : Fin 2 → k) 0 • ![(1 : k), 0] = x
    refine funext fun i => ?_
    fin_cases i
    · simp
    · simpa using hx'.symm
  have hm : Mono (shearComplex h2).f := by
    have : Mono ((Action.forget (FGModuleCat k) ℤˣ ⋙ forget₂ (FGModuleCat k) (ModuleCat k)).map
        (shearComplex h2).f) := (ModuleCat.mono_iff_injective _).2 fun a b hab => by
      have key : ∀ c d : k, c • ![(1 : k), 0] = d • ![(1 : k), 0] → c = d := fun c d h => by
        simpa using congrFun h 0
      exact key a b hab
    exact (Action.forget (FGModuleCat k) ℤˣ ⋙ forget₂ (FGModuleCat k) (ModuleCat k)).mono_of_mono_map
      this
  have he : Epi (shearComplex h2).g := by
    have : Epi ((Action.forget (FGModuleCat k) ℤˣ ⋙ forget₂ (FGModuleCat k) (ModuleCat k)).map
        (shearComplex h2).g) := (ModuleCat.epi_iff_surjective _).2 fun c =>
      ⟨(![0, c] : Fin 2 → k), rfl⟩
    exact (Action.forget (FGModuleCat k) ℤˣ ⋙ forget₂ (FGModuleCat k) (ModuleCat k)).epi_of_epi_map
      this
  exact ShortComplex.ShortExact.mk' hex hm he

/-- The non-trivial element of `ℤˣ` does not act as the identity on the sheared plane. -/
theorem shearRep_ρ_ne_id (h2 : (2 : k) = 0) :
    Action.ρ (shearRep h2) (-1) ≠ 𝟙 (shearRep h2).V := by
  intro h
  have h1 : shearRho h2 (-1) ![0, 1] = ![0, 1] :=
    congrArg (fun t : (shearRep h2).V ⟶ (shearRep h2).V => t.hom.hom ![(0 : k), 1]) h
  rw [shearRho_neg_one, shear_apply] at h1
  have h3 := congrFun h1 0
  simp at h3

/-- The sheared plane is not a direct sum of copies of the unit representation. -/
theorem not_exists_iso_biproduct_unit_shearRep (h2 : (2 : k) = 0) :
    ¬ ∃ m : ℕ, Nonempty (shearRep h2 ≅ ⨁ fun _ : Fin m => 𝟙_ (FDRep k ℤˣ)) := by
  rintro ⟨m, ⟨e⟩⟩
  exact shearRep_ρ_ne_id h2 (ρ_eq_id_of_iso_biproduct_unit e (-1))

/-- In characteristic two every simple finite-dimensional representation of the group `ℤˣ`
with two elements is isomorphic to the unit representation. -/
theorem nonempty_iso_unit_of_simple_of_two_eq_zero (h2 : (2 : k) = 0)
    (X : Action (FGModuleCat k) ℤˣ) [Simple X] :
    Nonempty (X ≅ 𝟙_ (Action (FGModuleCat k) ℤˣ)) := by
  have hneg : X.ρ (-1) = 𝟙 X.V := by
    have hcomm : ∀ h : ℤˣ, X.ρ h ≫ X.ρ (-1) = X.ρ (-1) ≫ X.ρ h := fun h => by
      rw [← End.mul_def, ← End.mul_def, ← map_mul, ← map_mul, mul_comm]
    have hsq : X.ρ (-1) ≫ X.ρ (-1) = 𝟙 X.V := by
      rw [← End.mul_def, ← map_mul]
      have h : ((-1 : ℤˣ) * -1 = 1) := by decide
      rw [h, map_one]
      rfl
    rcases ρ_eq_id_or_eq_neg_id_of_simple X (-1) hcomm hsq with h | h
    · exact h
    · rw [h]
      have h3 : (2 : k) • 𝟙 X.V = 0 := by rw [h2, zero_smul]
      rw [two_smul] at h3
      exact neg_eq_of_add_eq_zero_left h3
  have hall : ∀ g : ℤˣ, X.ρ g = 𝟙 X.V := fun g => by
    rcases Int.units_eq_one_or g with rfl | rfl
    · rw [map_one]
      rfl
    · exact hneg
  obtain ⟨m, ⟨e⟩⟩ := exists_iso_biproduct_unit_of_forall_ρ_eq_id X hall
  exact nonempty_iso_unit_of_simple_of_iso_biproduct e

end Unipotent

end CategoryTheory.RepSeries
