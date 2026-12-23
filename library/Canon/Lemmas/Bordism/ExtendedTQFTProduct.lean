/-
The product of a theory on extended surfaces with one whose spaces are lines.
-/
import Canon.Bordism.ExtendedTQFT
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# The product with a theory of lines

The tensor product of a theory on extended surfaces with a theory all whose spaces have dimension
one lives on the spaces of the first: its maps are those of the first times scalars, and its
numbers of closed extended bordisms are the products of the numbers of the two theories.

## Main results

* `BordismB.ExtendedTQFTB.exists_product_line`: the product.
-/

open scoped Manifold ContDiff TensorProduct

noncomputable section

namespace BordismB.ExtendedTQFTB

variable {V U : ExtendedSurface → Type*} [∀ S, AddCommGroup (V S)] [∀ S, Module ℂ (V S)]
  [∀ S, AddCommGroup (U S)] [∀ S, Module ℂ (U S)]

/-- **The product with a theory of lines.**  If all spaces of the theory `W` have dimension one,
the spaces of the theory `Z` carry a theory whose number of every closed extended bordism is the
product of the numbers of `W` and of `Z`. -/
theorem exists_product_line (Z : ExtendedTQFTB V) (W : ExtendedTQFTB U)
    (hU : ∀ S, Module.finrank ℂ (U S) = 1) :
    ∃ Z' : ExtendedTQFTB V,
      ∀ X : ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty,
        Z'.unit (Z'.map X (Z'.unit.symm 1)) =
          W.unit (W.map X (W.unit.symm 1)) * Z.unit (Z.map X (Z.unit.symm 1)) := by
  classical
  have hfin : ∀ S, Module.Finite ℂ (U S) := fun S =>
    Module.finite_of_finrank_eq_succ (hU S)
  -- coordinates on the lines, the unit on the space of the empty surface
  obtain ⟨e, he⟩ : ∃ e : ∀ S, U S ≃ₗ[ℂ] ℂ, e ExtendedSurface.empty = W.unit :=
    ⟨Function.update (fun S => LinearEquiv.ofFinrankEq (U S) ℂ (by simp [hU S]))
      ExtendedSurface.empty W.unit, Function.update_self ..⟩
  let c : ∀ {S T : ExtendedSurface}, ExtendedBordismB S T → ℂ :=
    fun {S T} X => e T (W.map X ((e S).symm 1))
  have hc : ∀ {S T : ExtendedSurface} (X : ExtendedBordismB S T) (x : U S),
      e T (W.map X x) = e S x * c X := fun {S T} X x => by
    conv_lhs => rw [← (e S).symm_apply_apply x, ← mul_one (e S x), ← smul_eq_mul, map_smul,
      map_smul, map_smul]
    rfl
  let t : ∀ S T : ExtendedSurface, ℂ :=
    fun S T => e (S.sum T) (W.tensor S T ((e S).symm 1 ⊗ₜ[ℂ] (e T).symm 1))
  have ht : ∀ {S T : ExtendedSurface} (x : U S) (y : U T),
      e (S.sum T) (W.tensor S T (x ⊗ₜ[ℂ] y)) = e S x * e T y * t S T := fun {S T} x y => by
    conv_lhs => rw [← (e S).symm_apply_apply x, ← (e T).symm_apply_apply y, ← mul_one (e S x),
      ← mul_one (e T y), ← smul_eq_mul, ← smul_eq_mul, map_smul, map_smul,
      TensorProduct.smul_tmul_smul, map_smul, map_smul]
    rfl
  have ht0 : ∀ S T, t S T ≠ 0 := fun S T h => by
    have hall : ∀ v, e (S.sum T) (W.tensor S T v) = 0 := fun v => by
      induction v using TensorProduct.induction_on with
      | zero => simp
      | tmul x y => rw [ht, h, mul_zero]
      | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
    simpa using hall ((W.tensor S T).symm ((e (S.sum T)).symm 1))
  let ts : ∀ S T, V S ⊗[ℂ] V T ≃ₗ[ℂ] V (S.sum T) := fun S T =>
    (Z.tensor S T).trans (LinearEquiv.smulOfUnit (Units.mk0 (t S T) (ht0 S T)))
  have hts : ∀ S T v, ts S T v = t S T • Z.tensor S T v := fun S T v => rfl
  refine ⟨{
    map := fun X => c X • Z.map X
    tensor := ts
    unit := Z.unit
    map_congr := ?_
    map_gluing := ?_
    map_cylinder := ?_
    map_sum := ?_
    map_associator := ?_
    map_leftUnitor := ?_
    map_rightUnitor := ?_
    map_braiding := ?_ }, fun X => ?_⟩
  · intro S S' X X' ψ h₁ h₂ h₃ h₄
    simp only [c, Z.map_congr X X' ψ h₁ h₂ h₃ h₄, W.map_congr X X' ψ h₁ h₂ h₃ h₄]
  · intro S S' S'' W₁ W₂ X j₁ j₂ h
    have hX : c X = c W₁ * c W₂ := by
      change e S'' (W.map X _) = _
      rw [W.map_gluing W₁ W₂ X j₁ j₂ h, LinearMap.comp_apply, hc W₂]
    rw [hX, Z.map_gluing W₁ W₂ X j₁ j₂ h, LinearMap.comp_smul, LinearMap.smul_comp, smul_smul,
      mul_comm]
  · intro S
    have h1 : c (ExtendedBordismB.cylinder S.surface S.isLagrangian S.isLagrangian) = 1 := by
      simp [c, W.map_cylinder S]
    rw [h1, one_smul, Z.map_cylinder S]
  · intro S S' T T' X X' x y
    have h : t S S' * c (X.sum X') = c X * c X' * t T T' := by
      have := congrArg (e (T.sum T')) (W.map_sum X X' ((e S).symm 1) ((e S').symm 1))
      rw [hc, ht] at this
      rw [← ht (S := T) (T := T') (W.map X ((e S).symm 1)) (W.map X' ((e S').symm 1))]
      simpa [mul_comm] using this
    rw [hts, hts, LinearMap.smul_apply, map_smul, smul_smul, mul_comm, h, Z.map_sum,
      LinearMap.smul_apply, LinearMap.smul_apply, TensorProduct.smul_tmul_smul, map_smul,
      smul_smul, mul_comm (t T T')]
  · intro S S' S'' x y z
    have h := congrArg (e (S.sum (S'.sum S'')))
      (W.map_associator S S' S'' ((e S).symm 1) ((e S').symm 1) ((e S'').symm 1))
    simp only [hc, ht, LinearEquiv.apply_symm_apply, one_mul, mul_one] at h
    calc _ = (c (ExtendedBordismB.mappingCylinder (S := (S.sum S').sum S'')
          (S' := S.sum (S'.sum S''))
          (ClosedOrientedManifold.sumAssoc S.surface S'.surface S''.surface)
          (ClosedOrientedManifold.preserves_sumAssoc S.surface S'.surface S''.surface)) *
          t (S.sum S') S'' * t S S') •
            Z.tensor S (S'.sum S'') (x ⊗ₜ[ℂ] Z.tensor S' S'' (y ⊗ₜ[ℂ] z)) := by
          rw [← Z.map_associator, hts, hts, LinearMap.smul_apply, ← TensorProduct.smul_tmul',
            map_smul, map_smul, map_smul, smul_smul, smul_smul, mul_assoc]
      _ = (t S (S'.sum S'') * t S' S'') •
            Z.tensor S (S'.sum S'') (x ⊗ₜ[ℂ] Z.tensor S' S'' (y ⊗ₜ[ℂ] z)) :=
          congrArg (· • _) (by linear_combination h)
      _ = _ := by rw [hts, hts, TensorProduct.tmul_smul, map_smul, smul_smul]
  · intro S v x
    have h := congrArg (e S) (W.map_leftUnitor S (W.unit.symm 1) ((e S).symm 1))
    simp only [hc, ht, he, LinearEquiv.apply_symm_apply, one_mul, mul_one, one_smul] at h
    rw [hts, LinearMap.smul_apply, map_smul, smul_smul, mul_comm, h, one_smul, Z.map_leftUnitor]
  · intro S x v
    have h := congrArg (e S) (W.map_rightUnitor S ((e S).symm 1) (W.unit.symm 1))
    simp only [hc, ht, he, LinearEquiv.apply_symm_apply, one_mul, mul_one, one_smul] at h
    rw [hts, LinearMap.smul_apply, map_smul, smul_smul, mul_comm, h, one_smul, Z.map_rightUnitor]
  · intro S S' x y
    have h := congrArg (e (S'.sum S)) (W.map_braiding S S' ((e S).symm 1) ((e S').symm 1))
    simp only [hc, ht, LinearEquiv.apply_symm_apply, one_mul, mul_one] at h
    rw [hts, hts, LinearMap.smul_apply, map_smul, smul_smul, mul_comm, h, Z.map_braiding]
  · change Z.unit (c X • Z.map X (Z.unit.symm 1)) = _
    rw [map_smul, smul_eq_mul, ← he]

end BordismB.ExtendedTQFTB

end
