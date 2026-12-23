import Mathlib.GroupTheory.Coxeter.Basic
import Mathlib.LinearAlgebra.Prod
import Mathlib.RepresentationTheory.Basic

/-!
# The Coxeter group of type `A₁` acting on the plane by the coordinate swap

The representation of the Coxeter group of type `A₁` on `ℚ × ℚ` in which the simple reflection
exchanges the two coordinates, with the two lines that it preserves: the diagonal, fixed
pointwise and cut out by `x - y`, and the antidiagonal, negated and cut out by `x + y`. For
contrast, the representation on `ℚ × ℚ` in which the simple reflection acts by `-1`.
-/

namespace SwapRepresentation

/-- The coordinate swap of `ℚ × ℚ` satisfies the relation of the Coxeter matrix of type `A₁`. -/
theorem isLiftable_swap :
    (CoxeterMatrix.A 1).IsLiftable
      (fun _ : Fin 1 => ((LinearEquiv.prodComm ℚ ℚ ℚ).toLinearMap : Module.End ℚ (ℚ × ℚ))) := by
  intro i j
  have h : (CoxeterMatrix.A 1) i j = 1 := by
    rw [Subsingleton.elim j i]
    exact (CoxeterMatrix.A 1).diagonal i
  rw [h, pow_one]
  ext <;> rfl

/-- The representation of the Coxeter group of type `A₁` on `ℚ × ℚ` in which the simple
reflection exchanges the two coordinates. -/
noncomputable def swapRep : Representation ℚ (CoxeterMatrix.A 1).Group (ℚ × ℚ) :=
  (CoxeterMatrix.A 1).toCoxeterSystem.lift ⟨_, isLiftable_swap⟩

/-- The simple reflection acts by the coordinate swap. -/
theorem swapRep_simple (i : Fin 1) :
    swapRep ((CoxeterMatrix.A 1).toCoxeterSystem.simple i) =
      (LinearEquiv.prodComm ℚ ℚ ℚ).toLinearMap :=
  (CoxeterMatrix.A 1).toCoxeterSystem.lift_apply_simple isLiftable_swap i

/-- The zero set of `x - y` is the set of fixed points of the coordinate swap. -/
theorem ker_fst_sub_snd (i : Fin 1) :
    LinearMap.ker (LinearMap.fst ℚ ℚ ℚ - LinearMap.snd ℚ ℚ ℚ) =
      LinearMap.eqLocus (swapRep ((CoxeterMatrix.A 1).toCoxeterSystem.simple i))
        LinearMap.id := by
  rw [swapRep_simple]
  ext ⟨x, y⟩
  simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.fst_apply, LinearMap.snd_apply,
    LinearMap.mem_eqLocus, LinearEquiv.coe_coe, LinearEquiv.prodComm_apply, Prod.swap_prod_mk,
    LinearMap.id_coe, id_eq, Prod.mk.injEq, sub_eq_zero]
  exact ⟨fun h => ⟨h.symm, h⟩, fun h => h.2⟩

/-- The linear form `x - y` is not zero. -/
theorem fst_sub_snd_ne_zero : LinearMap.fst ℚ ℚ ℚ - LinearMap.snd ℚ ℚ ℚ ≠ 0 := by
  intro h
  have h1 := LinearMap.congr_fun h ((1 : ℚ), (0 : ℚ))
  simp at h1

/-- The linear form `x + y` is not zero. -/
theorem fst_add_snd_ne_zero : LinearMap.fst ℚ ℚ ℚ + LinearMap.snd ℚ ℚ ℚ ≠ 0 := by
  intro h
  have h1 := LinearMap.congr_fun h ((1 : ℚ), (0 : ℚ))
  simp at h1

/-- The point `(1, 1)` is fixed by the coordinate swap and is not a zero of `x + y`. -/
theorem one_one_mem_eqLocus_and_not_mem_ker (i : Fin 1) :
    ((1 : ℚ), (1 : ℚ)) ∈ LinearMap.eqLocus
        (swapRep ((CoxeterMatrix.A 1).toCoxeterSystem.simple i)) LinearMap.id ∧
      ((1 : ℚ), (1 : ℚ)) ∉ LinearMap.ker (LinearMap.fst ℚ ℚ ℚ + LinearMap.snd ℚ ℚ ℚ) := by
  rw [swapRep_simple]
  refine ⟨rfl, fun h => ?_⟩
  have h1 : ((1 : ℚ) + 1 = 0) := h
  norm_num at h1

/-- The negation of `ℚ × ℚ` satisfies the relation of the Coxeter matrix of type `A₁`. -/
theorem isLiftable_neg :
    (CoxeterMatrix.A 1).IsLiftable
      (fun _ : Fin 1 => (-LinearMap.id : Module.End ℚ (ℚ × ℚ))) := by
  intro i j
  have h : (CoxeterMatrix.A 1) i j = 1 := by
    rw [Subsingleton.elim j i]
    exact (CoxeterMatrix.A 1).diagonal i
  rw [h, pow_one]
  ext <;> simp

/-- The representation of the Coxeter group of type `A₁` on `ℚ × ℚ` in which the simple
reflection acts by `-1`, so that it fixes the origin only. -/
noncomputable def negRep : Representation ℚ (CoxeterMatrix.A 1).Group (ℚ × ℚ) :=
  (CoxeterMatrix.A 1).toCoxeterSystem.lift ⟨_, isLiftable_neg⟩

/-- The simple reflection acts by `-1`. -/
theorem negRep_simple (i : Fin 1) :
    negRep ((CoxeterMatrix.A 1).toCoxeterSystem.simple i) = -LinearMap.id :=
  (CoxeterMatrix.A 1).toCoxeterSystem.lift_apply_simple isLiftable_neg i

/-- The only point fixed by `-1` is the origin. -/
theorem eqLocus_negRep_simple (i : Fin 1) :
    LinearMap.eqLocus (negRep ((CoxeterMatrix.A 1).toCoxeterSystem.simple i)) LinearMap.id =
      ⊥ := by
  rw [negRep_simple, eq_bot_iff]
  intro v hv
  have h : -v = v := hv
  exact (Submodule.mem_bot ℚ).2 (self_eq_neg.1 h.symm)

/-- The linear form `x` is not zero. -/
theorem fst_ne_zero : LinearMap.fst ℚ ℚ ℚ ≠ 0 := by
  intro h
  have h1 := LinearMap.congr_fun h ((1 : ℚ), (0 : ℚ))
  simp at h1

end SwapRepresentation
