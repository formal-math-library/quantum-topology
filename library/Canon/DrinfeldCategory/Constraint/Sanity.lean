import Canon.DrinfeldCategory.Constraint
import Canon.DrinfeldCategory.Braiding.Sanity
import Canon.Lie.InvariantTensor.Sanity
import Canon.Lemmas.DrinfeldCategory.Action
import Canon.DrinfeldCategory.Associator.Sanity
import Canon.Lemmas.DrinfeldCategory.Constraint
import Canon.Lemmas.DrinfeldCategory.Pentagon
import Canon.Lemmas.Lie.LegPair
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Tests for the associativity constraint of a series

The tests compute the constraint of a series `Φ`: its coefficients on `(u ⊗ v) ⊗ w` for series of
scalars (the reassociation multiplied by the series), for an abelian Lie algebra, and for the
series `1 + ℏ t₁₂` and `1 + ℏ t₂₃` of an invariant tensor `t = a ⊗ b`, which show which factor of
the third tensor power acts on which module and that `Φ` acts, not its inverse.  The inverse
constraint is the action of `Φ⁻¹`, the constraint is natural in the three modules, and a series
outside the domain gives the constraint of `1`.
-/

namespace TopologicallyFreeLieModule

universe u

open CategoryTheory Finset
open scoped TensorProduct

attribute [local instance] LieRing.ofAssociativeRing

variable {k : Type u} [CommRing k] {g : Type u} [LieRing g] [LieAlgebra k g]
variable (Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g))

/-- The action of a series of scalars on a threefold tensor product is the multiplication by
that series. -/
theorem actSeries₃_map_algebraMap (X Y Z : TopologicallyFreeLieModule k g) (s : PowerSeries k) :
    actSeries₃ X Y Z (PowerSeries.map
        (algebraMap k (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) s) =
      PowerSeries.map (algebraMap k (Module.End k (X.V ⊗[k] (Y.V ⊗[k] Z.V)))) s := by
  ext1 n
  rw [actSeries₃, PowerSeries.coeff_extend, Finset.sum_eq_single (n, 0)]
  · simp [PowerSeries.coeff_map, PowerSeries.algebraMap_apply]
  · rintro ⟨a, b⟩ hab hne
    have hb : b ≠ 0 := by
      rintro rfl
      simp only [mem_antidiagonal, add_zero] at hab
      exact hne (by rw [hab])
    simp [PowerSeries.coeff_map, PowerSeries.algebraMap_apply, PowerSeries.coeff_C, hb]
  · intro h
    simp at h

/-- The value of the associativity constraint of an invertible series `Φ` with invariant
coefficients: the coefficient of `ℏⁿ` is the reassociation followed by the coefficient of `ℏⁿ`
of the action of `Φ`, the sum over `i + j = n` of the coefficients of `ℏʲ` of the actions of the
coefficients of `ℏⁱ` of `Φ`. -/
theorem associator_hom_val (hΦ : IsUnit Φ)
    (hinv : ∀ n, PowerSeries.coeff n Φ ∈ UniversalEnvelopingAlgebra.invariants k g 3)
    (X Y Z : TopologicallyFreeLieModule k g) (n : ℕ) :
    (associator Φ X Y Z).hom.1 n =
      (∑ p ∈ antidiagonal n, PowerSeries.coeff p.2 (act₃ X Y Z (PowerSeries.coeff p.1 Φ))) ∘ₗ
        (TensorProduct.assoc k X.V Y.V Z.V).toLinearMap := by
  change assocSeries Φ X Y Z n = _
  rw [assocSeries, assocUnit_of_isUnit hΦ hinv, FormalHom.comp_const]
  change PowerSeries.coeff n (actSeries₃ X Y Z Φ) ∘ₗ _ = _
  rw [actSeries₃, PowerSeries.coeff_extend]
  rfl

/-- For an invertible series `s` of scalars, the associativity constraint is the reassociation
multiplied by `s`: its coefficient of `ℏⁿ` is the reassociation times the coefficient of `ℏⁿ`
of `s`. -/
theorem associator_hom_val_scalar (s : PowerSeries k) (hs : IsUnit s)
    (X Y Z : TopologicallyFreeLieModule k g) (n : ℕ) :
    (associator (PowerSeries.map
        (algebraMap k (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) s) X Y Z).hom.1 n =
      PowerSeries.coeff n s • (TensorProduct.assoc k X.V Y.V Z.V).toLinearMap := by
  have hΦ : IsUnit (PowerSeries.map
      (algebraMap k (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) s) := hs.map _
  have hinv : ∀ m, PowerSeries.coeff m (PowerSeries.map
      (algebraMap k (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) s) ∈
      UniversalEnvelopingAlgebra.invariants k g 3 := fun m => by
    rw [PowerSeries.coeff_map]
    exact Subalgebra.algebraMap_mem _ _
  change assocSeries _ X Y Z n = _
  rw [assocSeries, assocUnit_of_isUnit hΦ hinv, FormalHom.comp_const,
    actSeries₃_map_algebraMap]
  ext v
  simp [FormalHom.ofSeries_apply, PowerSeries.coeff_map, Module.algebraMap_end_apply]

/-- The constraint of the series `1 + ℏ f`, for an invariant element `f` of the third tensor
power of the enveloping algebra: its coefficient of `ℏ` is the reassociation followed by the
constant term of the action of `f`. -/
theorem associator_hom_val_one_add
    (f : ⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)
    (hf : f ∈ UniversalEnvelopingAlgebra.invariants k g 3)
    (X Y Z : TopologicallyFreeLieModule k g) :
    (associator (1 + PowerSeries.C f * PowerSeries.X) X Y Z).hom.1 1 =
      PowerSeries.coeff 0 (act₃ X Y Z f) ∘ₗ
        (TensorProduct.assoc k X.V Y.V Z.V).toLinearMap := by
  have hΦ : IsUnit (1 + PowerSeries.C f * PowerSeries.X :
      PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp
  have h0 : PowerSeries.coeff 0 (1 + PowerSeries.C f * PowerSeries.X :
      PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) = 1 := by
    simp
  have h1 : PowerSeries.coeff 1 (1 + PowerSeries.C f * PowerSeries.X :
      PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) = f := by
    simp [PowerSeries.coeff_one]
  have hinv : ∀ n, PowerSeries.coeff n (1 + PowerSeries.C f * PowerSeries.X :
      PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) ∈
      UniversalEnvelopingAlgebra.invariants k g 3 := by
    intro n
    rcases n with _ | _ | n
    · rw [h0]
      exact Subalgebra.one_mem _
    · rw [h1]
      exact hf
    · have h2 : PowerSeries.coeff (n + 1 + 1) (1 + PowerSeries.C f * PowerSeries.X :
          PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) = 0 := by
        simp [PowerSeries.coeff_one]
      rw [h2]
      exact Subalgebra.zero_mem _
  rw [associator_hom_val _ hΦ hinv, Finset.Nat.antidiagonal_succ,
    Finset.sum_cons, Finset.Nat.antidiagonal_zero]
  simp only [Finset.map_singleton, Finset.sum_singleton, Function.Embedding.prodMap,
    Function.Embedding.coeFn_mk, Prod.map, Function.Embedding.refl_apply, Nat.succ_eq_add_one,
    zero_add, h0, h1, map_one, PowerSeries.coeff_one]
  simp only [one_ne_zero, if_false, zero_add]
  rfl

/-- Which factor acts where, first case: for an invariant tensor `a ⊗ b`, the coefficient of
`ℏ` of the constraint of `1 + ℏ (a ⊗ b)₁₂` sends `(u ⊗ v) ⊗ w` to `a u ⊗ (b v ⊗ w)`, where `a`
and `b` act by the constant terms of their actions. -/
theorem associator_hom_val_legPair_zero_one (a b : g)
    (ht : ∀ x : g, ⁅x, a ⊗ₜ[k] b⁆ = 0) (X Y Z : TopologicallyFreeLieModule k g)
    (u : X.V) (v : Y.V) (w : Z.V) :
    (associator (1 + PowerSeries.C (UniversalEnvelopingAlgebra.legPair k g 3 0 1
        (a ⊗ₜ[k] b)) * PowerSeries.X) X Y Z).hom.1 1 ((u ⊗ₜ[k] v) ⊗ₜ[k] w) =
      PowerSeries.coeff 0 (X.ρ a) u ⊗ₜ[k] (PowerSeries.coeff 0 (Y.ρ b) v ⊗ₜ[k] w) := by
  have h := congrArg
    (fun F : (X.V ⊗[k] Y.V) ⊗[k] Z.V →ₗ[k] X.V ⊗[k] (Y.V ⊗[k] Z.V) => F ((u ⊗ₜ[k] v) ⊗ₜ[k] w))
    (associator_hom_val_one_add _
      (UniversalEnvelopingAlgebra.legPair_mem_invariants k g 3 0 1 ht) X Y Z)
  refine h.trans ?_
  change PowerSeries.coeff 0 (act₃ X Y Z (UniversalEnvelopingAlgebra.legPair k g 3 0 1
    (a ⊗ₜ[k] b))) (TensorProduct.assoc k X.V Y.V Z.V ((u ⊗ₜ[k] v) ⊗ₜ[k] w)) = _
  rw [UniversalEnvelopingAlgebra.legPair_tmul, map_mul, act₃_legι_zero, act₃_legι_one,
    PowerSeries.coeff_zero_eq_constantCoeff, map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff,
    FormalHom.coeff_mapAlgHom_rTensor, FormalHom.coeff_mapAlgHom_lTensor,
    FormalHom.coeff_mapAlgHom_rTensor]
  simp

/-- Which factor acts where, second case: for an invariant tensor `a ⊗ b`, the coefficient of
`ℏ` of the constraint of `1 + ℏ (a ⊗ b)₂₃` sends `(u ⊗ v) ⊗ w` to `u ⊗ (a v ⊗ b w)`. -/
theorem associator_hom_val_legPair_one_two (a b : g)
    (ht : ∀ x : g, ⁅x, a ⊗ₜ[k] b⁆ = 0) (X Y Z : TopologicallyFreeLieModule k g)
    (u : X.V) (v : Y.V) (w : Z.V) :
    (associator (1 + PowerSeries.C (UniversalEnvelopingAlgebra.legPair k g 3 1 2
        (a ⊗ₜ[k] b)) * PowerSeries.X) X Y Z).hom.1 1 ((u ⊗ₜ[k] v) ⊗ₜ[k] w) =
      u ⊗ₜ[k] (PowerSeries.coeff 0 (Y.ρ a) v ⊗ₜ[k] PowerSeries.coeff 0 (Z.ρ b) w) := by
  have h := congrArg
    (fun F : (X.V ⊗[k] Y.V) ⊗[k] Z.V →ₗ[k] X.V ⊗[k] (Y.V ⊗[k] Z.V) => F ((u ⊗ₜ[k] v) ⊗ₜ[k] w))
    (associator_hom_val_one_add _
      (UniversalEnvelopingAlgebra.legPair_mem_invariants k g 3 1 2 ht) X Y Z)
  refine h.trans ?_
  change PowerSeries.coeff 0 (act₃ X Y Z (UniversalEnvelopingAlgebra.legPair k g 3 1 2
    (a ⊗ₜ[k] b))) (TensorProduct.assoc k X.V Y.V Z.V ((u ⊗ₜ[k] v) ⊗ₜ[k] w)) = _
  rw [UniversalEnvelopingAlgebra.legPair_tmul, map_mul, act₃_legι_one, act₃_legι_two,
    PowerSeries.coeff_zero_eq_constantCoeff, map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff,
    FormalHom.coeff_mapAlgHom_lTensor, FormalHom.coeff_mapAlgHom_lTensor,
    FormalHom.coeff_mapAlgHom_rTensor, FormalHom.coeff_mapAlgHom_lTensor]
  simp

/-- In an abelian Lie algebra every tensor is invariant, so that the preceding value holds for
all `a` and `b`. -/
theorem associator_hom_val_legPair_of_isLieAbelian [IsLieAbelian g] (a b : g)
    (X Y Z : TopologicallyFreeLieModule k g) (u : X.V) (v : Y.V) (w : Z.V) :
    (associator (1 + PowerSeries.C (UniversalEnvelopingAlgebra.legPair k g 3 1 2
        (a ⊗ₜ[k] b)) * PowerSeries.X) X Y Z).hom.1 1 ((u ⊗ₜ[k] v) ⊗ₜ[k] w) =
      u ⊗ₜ[k] (PowerSeries.coeff 0 (Y.ρ a) v ⊗ₜ[k] PowerSeries.coeff 0 (Z.ρ b) w) :=
  associator_hom_val_legPair_one_two a b (fun x => by
    rw [TensorProduct.LieModule.lie_tmul_right, trivial_lie_zero, trivial_lie_zero,
      TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero]) X Y Z u v w

/-- For the series `1` the associativity constraint is the reassociation of tensor products of
`k`-modules. -/
theorem associator_one_hom_val (X Y Z : TopologicallyFreeLieModule k g) :
    (associator (1 : PowerSeries (⨂[k] (_ : Fin 3),
        UniversalEnvelopingAlgebra k g)) X Y Z).hom.1 =
      FormalHom.const (TensorProduct.assoc k X.V Y.V Z.V).toLinearMap :=
  assocSeries_one X Y Z

/-- The convention: a series that is not invertible, or has a coefficient that is not invariant,
gives the associativity constraint of the series `1`. -/
theorem associator_of_not
    (h : ¬ (IsUnit Φ ∧ ∀ n, PowerSeries.coeff n Φ ∈ UniversalEnvelopingAlgebra.invariants k g 3))
    (X Y Z : TopologicallyFreeLieModule k g) :
    associator Φ X Y Z = associator 1 X Y Z := by
  have hu : assocUnit Φ = assocUnit 1 := by
    rw [assocUnit, dif_neg h]
    exact (Units.ext assocUnit_one).symm
  refine Iso.ext (Subtype.ext ?_)
  change assocSeries Φ X Y Z = assocSeries 1 X Y Z
  rw [assocSeries, assocSeries, hu]

/-- The series `0` gives the associativity constraint of the series `1`. -/
theorem associator_zero (X Y Z : TopologicallyFreeLieModule k g) :
    associator (0 : PowerSeries (⨂[k] (_ : Fin 3),
        UniversalEnvelopingAlgebra k g)) X Y Z = associator 1 X Y Z := by
  by_cases h : IsUnit (0 : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) ∧
      ∀ n, PowerSeries.coeff n
        (0 : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) ∈
          UniversalEnvelopingAlgebra.invariants k g 3
  · have h01 : (0 : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) = 1 :=
      (isUnit_zero_iff.mp h.1)
    rw [h01]
  · exact associator_of_not 0 h X Y Z

/-- The inverse constraint is the action of the inverse series followed by the reassociation
backwards: for an invertible series `s` of scalars its coefficient of `ℏⁿ` is the inverse
reassociation times the coefficient of `ℏⁿ` of `s⁻¹`. -/
theorem associator_inv_val_scalar (s : (PowerSeries k)ˣ)
    (X Y Z : TopologicallyFreeLieModule k g) (n : ℕ) :
    (associator (PowerSeries.map
        (algebraMap k (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) s) X Y Z).inv.1 n =
      PowerSeries.coeff n ((s⁻¹ : (PowerSeries k)ˣ) : PowerSeries k) •
        (TensorProduct.assoc k X.V Y.V Z.V).symm.toLinearMap := by
  have hu : assocUnit (PowerSeries.map
      (algebraMap k (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) s) =
      Units.map (PowerSeries.map
        (algebraMap k (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g))).toMonoidHom s := by
    refine Units.ext (assocUnit_of_isUnit (s.isUnit.map _) fun m => ?_)
    rw [PowerSeries.coeff_map]
    exact Subalgebra.algebraMap_mem _ _
  change assocInvSeries _ X Y Z n = _
  rw [assocInvSeries, hu, Units.coe_map_inv, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe,
    FormalHom.const_comp, actSeries₃_map_algebraMap]
  ext v
  simp [FormalHom.ofSeries_apply, PowerSeries.coeff_map, Module.algebraMap_end_apply]

/-- The constraint is natural: it commutes with the tensor product of any three morphisms. -/
theorem associator_natural {X₁ X₂ X₃ Y₁ Y₂ Y₃ : TopologicallyFreeLieModule k g}
    (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) (f₃ : X₃ ⟶ Y₃) :
    (rTensorHom (rTensorHom f₁ X₂ ≫ lTensorHom Y₁ f₂) X₃ ≫ lTensorHom (tensorObj Y₁ Y₂) f₃) ≫
        (associator Φ Y₁ Y₂ Y₃).hom =
      (associator Φ X₁ X₂ X₃).hom ≫ rTensorHom f₁ (tensorObj X₂ X₃) ≫
        lTensorHom Y₁ (rTensorHom f₂ X₃ ≫ lTensorHom Y₂ f₃) := by
  refine Subtype.ext ?_
  exact assocSeries_naturality Φ f₁.2 f₂.2 f₃.2

/-- The constant term of the action of `(a ⊗ b)₁₂` on `u ⊗ (v ⊗ w)`. -/
theorem coeff_zero_act₃_legPair_zero_one (a b : g) (X Y Z : TopologicallyFreeLieModule k g)
    (u : X.V) (v : Y.V) (w : Z.V) :
    PowerSeries.coeff 0 (act₃ X Y Z
        (UniversalEnvelopingAlgebra.legPair k g 3 0 1 (a ⊗ₜ[k] b))) (u ⊗ₜ[k] (v ⊗ₜ[k] w)) =
      PowerSeries.coeff 0 (X.ρ a) u ⊗ₜ[k] (PowerSeries.coeff 0 (Y.ρ b) v ⊗ₜ[k] w) := by
  rw [UniversalEnvelopingAlgebra.legPair_tmul, map_mul, act₃_legι_zero, act₃_legι_one,
    PowerSeries.coeff_zero_eq_constantCoeff, map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff,
    FormalHom.coeff_mapAlgHom_rTensor, FormalHom.coeff_mapAlgHom_lTensor,
    FormalHom.coeff_mapAlgHom_rTensor]
  simp

section Casimir

variable {n : Type} [Fintype n] [DecidableEq n]

/-- An example for a Lie algebra that is not abelian: on the column vectors of the rational
`n × n` matrices, the Casimir tensor `∑ E i j ⊗ E j i` exchanges two factors, so that the
coefficient of `ℏ` of the constraint of `1 + ℏ t₁₂` sends `(eₚ ⊗ e_q) ⊗ e_r` to
`e_q ⊗ (eₚ ⊗ e_r)`. -/
theorem associator_hom_val_casimir (p q r : n) :
    (associator (1 + PowerSeries.C (UniversalEnvelopingAlgebra.legPair ℚ (Matrix n n ℚ) 3 0 1
        (∑ i : n, ∑ j : n, Matrix.single i j (1 : ℚ) ⊗ₜ[ℚ] Matrix.single j i (1 : ℚ))) *
          PowerSeries.X) (columnModule n) (columnModule n) (columnModule n)).hom.1 1
        (((Pi.single p (1 : ℚ) : n → ℚ) ⊗ₜ[ℚ] (Pi.single q (1 : ℚ) : n → ℚ)) ⊗ₜ[ℚ]
          (Pi.single r (1 : ℚ) : n → ℚ)) =
      (Pi.single q (1 : ℚ) : n → ℚ) ⊗ₜ[ℚ]
        ((Pi.single p (1 : ℚ) : n → ℚ) ⊗ₜ[ℚ] (Pi.single r (1 : ℚ) : n → ℚ)) := by
  have ht := (LieAlgebra.isSymmInvariantTensor_sum_single_tmul_single n ℚ).2
  have h := congrArg (fun F => F (((Pi.single p (1 : ℚ) : n → ℚ) ⊗ₜ[ℚ]
      (Pi.single q (1 : ℚ) : n → ℚ)) ⊗ₜ[ℚ] (Pi.single r (1 : ℚ) : n → ℚ)))
    (associator_hom_val_one_add _
      (UniversalEnvelopingAlgebra.legPair_mem_invariants ℚ (Matrix n n ℚ) 3 0 1 ht)
      (columnModule n) (columnModule n) (columnModule n))
  refine h.trans ?_
  have hρ : ∀ (A : Matrix n n ℚ) (v : n → ℚ),
      PowerSeries.coeff 0 ((columnModule n).ρ A) v = Matrix.toLin' A v := fun A v => by
    rw [columnModule_ρ]
    exact LinearMap.congr_fun (PowerSeries.coeff_zero_C (R := Module.End ℚ (n → ℚ)) _) v
  have hs : ∀ i j m : n, Matrix.toLin' (Matrix.single i j (1 : ℚ)) (Pi.single m 1) =
      if j = m then Pi.single i 1 else 0 := fun i j m => by
    rw [Matrix.toLin'_apply, Matrix.single_mulVec]
    split_ifs with hj <;> ext l <;> by_cases hl : l = i <;>
      simp [hj, hl]
  have hlin : ∀ i j : n, PowerSeries.coeff 0 (act₃ (columnModule n) (columnModule n) (columnModule n)
      (UniversalEnvelopingAlgebra.legPair ℚ (Matrix n n ℚ) 3 0 1
        (Matrix.single i j (1 : ℚ) ⊗ₜ[ℚ] Matrix.single j i (1 : ℚ))))
      ((Pi.single p (1 : ℚ) : n → ℚ) ⊗ₜ[ℚ]
        ((Pi.single q (1 : ℚ) : n → ℚ) ⊗ₜ[ℚ] (Pi.single r (1 : ℚ) : n → ℚ))) =
      (if j = p then (Pi.single i 1 : n → ℚ) else 0) ⊗ₜ[ℚ]
        ((if i = q then (Pi.single j 1 : n → ℚ) else 0) ⊗ₜ[ℚ] (Pi.single r (1 : ℚ) : n → ℚ)) := by
    intro i j
    refine (coeff_zero_act₃_legPair_zero_one _ _ (columnModule n) (columnModule n) (columnModule n)
      _ _ _).trans ?_
    exact congrArg₂ (fun a b : n → ℚ => a ⊗ₜ[ℚ] (b ⊗ₜ[ℚ] (Pi.single r (1 : ℚ) : n → ℚ)))
      ((hρ _ _).trans (hs i j p)) ((hρ _ _).trans (hs j i q))
  change PowerSeries.coeff 0 (act₃ (columnModule n) (columnModule n) (columnModule n)
    (UniversalEnvelopingAlgebra.legPair ℚ (Matrix n n ℚ) 3 0 1 _))
    ((Pi.single p (1 : ℚ) : n → ℚ) ⊗ₜ[ℚ]
        ((Pi.single q (1 : ℚ) : n → ℚ) ⊗ₜ[ℚ] (Pi.single r (1 : ℚ) : n → ℚ))) = _
  simp only [map_sum, LinearMap.sum_apply, hlin]
  refine (Finset.sum_eq_single q ?_ (fun hq => absurd (Finset.mem_univ q) hq)).trans ?_
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [if_neg hi, TensorProduct.zero_tmul, TensorProduct.tmul_zero]
    rfl
  refine (Finset.sum_eq_single p ?_ (fun hp => absurd (Finset.mem_univ p) hp)).trans ?_
  · intro j _ hj
    rw [if_neg hj, TensorProduct.zero_tmul]
    rfl
  rw [if_pos rfl, if_pos rfl]

end Casimir

/-- The source's notion: for an invertible invariant series with the pentagon relation, the
associator of a quasi-bialgebra `U(g)[[ℏ]]`, the constraints satisfy the pentagon identity of a
monoidal category. -/
theorem associator_pentagon (hu : IsUnit Φ)
    (hi : ∀ n, PowerSeries.coeff n Φ ∈ UniversalEnvelopingAlgebra.invariants k g 3)
    (hp : PowerSeries.map (UniversalEnvelopingAlgebra.legs k g (Fin.succEmb 3)).toRingHom Φ *
        PowerSeries.map (UniversalEnvelopingAlgebra.comulAt k g 1).toRingHom Φ *
        PowerSeries.map (UniversalEnvelopingAlgebra.legs k g Fin.castSuccEmb).toRingHom Φ =
      PowerSeries.map (UniversalEnvelopingAlgebra.comulAt k g 2).toRingHom Φ *
        PowerSeries.map (UniversalEnvelopingAlgebra.comulAt k g 0).toRingHom Φ)
    (W X Y Z : TopologicallyFreeLieModule k g) :
    rTensorHom (associator Φ W X Y).hom Z ≫ (associator Φ W (tensorObj X Y) Z).hom ≫
        lTensorHom W (associator Φ X Y Z).hom =
      (associator Φ (tensorObj W X) Y Z).hom ≫ (associator Φ W X (tensorObj Y Z)).hom :=
  Subtype.ext <| by
    change FormalHom.comp
        (FormalHom.comp (FormalHom.lTensor W.V (assocSeries Φ X Y Z))
          (assocSeries Φ W (tensorObj X Y) Z))
        (FormalHom.rTensor Z.V (assocSeries Φ W X Y)) =
      FormalHom.comp (assocSeries Φ W X (tensorObj Y Z)) (assocSeries Φ (tensorObj W X) Y Z)
    exact pentagon_assocSeries hu hi hp W X Y Z

/-- The source's notion: when the counit in the middle factor sends the series to `1`, as it
does an associator of a quasi-bialgebra, the constraints satisfy the triangle identity with the
unit constraints. -/
theorem associator_triangle (hu : IsUnit Φ)
    (hi : ∀ n, PowerSeries.coeff n Φ ∈ UniversalEnvelopingAlgebra.invariants k g 3)
    (hc : PowerSeries.map (UniversalEnvelopingAlgebra.counitAt k g 1).toRingHom Φ = 1)
    (X Y : TopologicallyFreeLieModule k g) :
    (associator Φ X (unit k g) Y).hom ≫ lTensorHom X (lid Y).hom = rTensorHom (rid X).hom Y :=
  Subtype.ext <| by
    change FormalHom.comp (FormalHom.lTensor X.V
        (FormalHom.const (TensorProduct.lid k Y.V).toLinearMap))
        (assocSeries Φ X (unit k g) Y) =
      FormalHom.rTensor Y.V (FormalHom.const (TensorProduct.rid k X.V).toLinearMap)
    exact (triangle_assocSeries_iff hu hi X Y).2 (by rw [hc, map_one])

/-- An instance in the source's domain which is not the reassociation: for `𝔤𝔩₂` over `ℚ` with
its Casimir tensor there is a series with a nonzero coefficient of `ℏ²` whose constraints
satisfy the pentagon identity on all modules. -/
theorem exists_associator_pentagon_gl_two :
    ∃ Φ : PowerSeries
        (⨂[ℚ] (_ : Fin 3), UniversalEnvelopingAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ)),
      PowerSeries.coeff 2 Φ ≠ 0 ∧
        ∀ W X Y Z : TopologicallyFreeLieModule ℚ (Matrix (Fin 2) (Fin 2) ℚ),
          rTensorHom (associator Φ W X Y).hom Z ≫ (associator Φ W (tensorObj X Y) Z).hom ≫
              lTensorHom W (associator Φ X Y Z).hom =
            (associator Φ (tensorObj W X) Y Z).hom ≫
              (associator Φ W X (tensorObj Y Z)).hom := by
  obtain ⟨Φ, h, h2⟩ := LieAlgebra.exists_isDrinfeldAssociator_gl_two
  exact ⟨Φ, h2, associator_pentagon Φ h.isUnit h.invariant h.pentagon⟩

end TopologicallyFreeLieModule
