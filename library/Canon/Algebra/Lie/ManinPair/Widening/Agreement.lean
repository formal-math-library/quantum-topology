import Canon.Algebra.Lie.ManinPair
import Mathlib.Tactic.LinearCombination
import Mathlib.LinearAlgebra.Contraction


universe u v

variable {K : Type u} [Field K] {g : Type v} [LieRing g] [LieAlgebra K g]

namespace PreMetricLieCoalgebra

theorem polar_lie_add_polar_lie_of_polar_lie_self (q : QuadraticForm K (Module.Dual K g)) (x : g)
    (h : ∀ ξ : Module.Dual K g, QuadraticMap.polar q ⁅x, ξ⁆ ξ = 0)
    (ξ η : Module.Dual K g) :
    QuadraticMap.polar q ⁅x, ξ⁆ η + QuadraticMap.polar q ξ ⁅x, η⁆ = 0 := by
  have hξη := h (ξ + η)
  rw [lie_add, QuadraticMap.polar_add_left, QuadraticMap.polar_add_right,
    QuadraticMap.polar_add_right, h ξ, h η, QuadraticMap.polar_comm q ⁅x, η⁆ ξ] at hξη
  linear_combination hξη

theorem polar_lie_self_iff (h2 : (2 : K) ≠ 0) (q : QuadraticForm K (Module.Dual K g)) (x : g) :
    (∀ ξ : Module.Dual K g, QuadraticMap.polar q ⁅x, ξ⁆ ξ = 0) ↔
      ∀ ξ η : Module.Dual K g,
        QuadraticMap.polar q ⁅x, ξ⁆ η + QuadraticMap.polar q ξ ⁅x, η⁆ = 0 := by
  refine ⟨polar_lie_add_polar_lie_of_polar_lie_self q x, fun h ξ => ?_⟩
  have hξ := h ξ ξ
  rw [QuadraticMap.polar_comm q ξ ⁅x, ξ⁆, ← two_mul] at hξ
  exact (mul_eq_zero.mp hξ).resolve_left h2

theorem forall_polar_lie_self_iff (h2 : (2 : K) ≠ 0) (q : QuadraticForm K (Module.Dual K g)) :
    (∀ (x : g) (ξ : Module.Dual K g), QuadraticMap.polar q ⁅x, ξ⁆ ξ = 0) ↔
      ∀ (x : g) (ξ η : Module.Dual K g),
        QuadraticMap.polar q ⁅x, ξ⁆ η + QuadraticMap.polar q ξ ⁅x, η⁆ = 0 :=
  forall_congr' fun x => polar_lie_self_iff h2 q x

theorem polar_lie_add_polar_lie [FiniteDimensional K g] (P : PreMetricLieCoalgebra K g) (x : g)
    (ξ η : Module.Dual K g) :
    QuadraticMap.polar P.form ⁅x, ξ⁆ η + QuadraticMap.polar P.form ξ ⁅x, η⁆ = 0 :=
  polar_lie_add_polar_lie_of_polar_lie_self P.form x (P.polar_lie_self x) ξ η

theorem exists_form_eq_iff [FiniteDimensional K g] (h2 : (2 : K) ≠ 0)
    (q : QuadraticForm K (Module.Dual K g)) :
    (∃ P : PreMetricLieCoalgebra K g, P.form = q) ↔
      ∀ (x : g) (ξ η : Module.Dual K g),
        QuadraticMap.polar q ⁅x, ξ⁆ η + QuadraticMap.polar q ξ ⁅x, η⁆ = 0 := by
  constructor
  · rintro ⟨P, rfl⟩
    exact P.polar_lie_add_polar_lie
  · intro h
    exact ⟨⟨q, (forall_polar_lie_self_iff h2 q).mpr h⟩, rfl⟩

end PreMetricLieCoalgebra

namespace MetricLieCoalgebra

theorem polar_lie_add_polar_lie [FiniteDimensional K g] (M : MetricLieCoalgebra K g) (x : g)
    (ξ η : Module.Dual K g) :
    QuadraticMap.polar M.form ⁅x, ξ⁆ η + QuadraticMap.polar M.form ξ ⁅x, η⁆ = 0 :=
  M.toPreMetricLieCoalgebra.polar_lie_add_polar_lie x ξ η

theorem exists_form_eq_iff [FiniteDimensional K g] (h2 : (2 : K) ≠ 0)
    (q : QuadraticForm K (Module.Dual K g)) :
    (∃ M : MetricLieCoalgebra K g, M.form = q) ↔
      LinearMap.BilinForm.Nondegenerate (QuadraticMap.polarBilin q) ∧
        ∀ (x : g) (ξ η : Module.Dual K g),
          QuadraticMap.polar q ⁅x, ξ⁆ η + QuadraticMap.polar q ξ ⁅x, η⁆ = 0 := by
  constructor
  · rintro ⟨M, rfl⟩
    exact ⟨M.nondegenerate, M.polar_lie_add_polar_lie⟩
  · rintro ⟨hnd, h⟩
    exact ⟨⟨⟨q, (PreMetricLieCoalgebra.forall_polar_lie_self_iff h2 q).mpr h⟩, hnd⟩, rfl⟩

end MetricLieCoalgebra

namespace CasimirLieAlgebra

open scoped TensorProduct

theorem exists_equiv_preMetricLieCoalgebra_of_two_ne_zero [FiniteDimensional K g]
    (h2 : (2 : K) ≠ 0) :
    ∃ e : CasimirLieAlgebra K g ≃ PreMetricLieCoalgebra K g,
      ∀ (C : CasimirLieAlgebra K g) (ξ : Module.Dual K g),
        (e C).form ξ = TensorProduct.lid K K (TensorProduct.map ξ ξ C.tensor) := by
  let _ : Invertible (2 : K) := invertibleOfNonzero h2
  let E : (g ⊗[K] g) ≃ₗ[K] LinearMap.BilinForm K (Module.Dual K g) :=
    (Module.evalEquiv K (g ⊗[K] g)).trans
      ((TensorProduct.dualDistribEquiv K g g).dualMap.trans
        (TensorProduct.lift.equiv (RingHom.id K) (Module.Dual K g) (Module.Dual K g) K).symm)
  have hE : ∀ (t : g ⊗[K] g) (ξ η : Module.Dual K g),
      E t ξ η = TensorProduct.lid K K (TensorProduct.map ξ η t) := by
    intro t ξ η
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [E]
    | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]
  have hcomm : ∀ (t : g ⊗[K] g) (ξ η : Module.Dual K g),
      E (TensorProduct.comm K g g t) ξ η = E t η ξ := by
    intro t ξ η
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [hE, mul_comm]
    | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]
  have hlie : ∀ (x : g) (t : g ⊗[K] g) (ξ η : Module.Dual K g),
      E ⁅x, t⁆ ξ η = -(E t ⁅x, ξ⁆ η + E t ξ ⁅x, η⁆) := by
    intro x t ξ η
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      simp only [TensorProduct.LieModule.lie_tmul_right, map_add, LinearMap.add_apply, hE,
        TensorProduct.map_tmul, TensorProduct.lid_tmul, smul_eq_mul, Module.Dual.lie_apply]
      ring
    | add s t hs ht =>
      simp only [lie_add, map_add, LinearMap.add_apply, hs, ht]
      ring
  have hsymm : ∀ t : g ⊗[K] g, TensorProduct.comm K g g t = t ↔ ∀ ξ η, E t ξ η = E t η ξ := by
    intro t
    constructor
    · intro h ξ η
      rw [← hcomm, h]
    · intro h
      apply E.injective
      ext ξ η
      rw [hcomm, h]
  have hinv : ∀ (t : g ⊗[K] g) (x : g),
      ⁅x, t⁆ = 0 ↔ ∀ ξ η, E t ⁅x, ξ⁆ η + E t ξ ⁅x, η⁆ = 0 := by
    intro t x
    constructor
    · intro h ξ η
      have := hlie x t ξ η
      rw [h, map_zero, LinearMap.zero_apply, LinearMap.zero_apply] at this
      exact neg_eq_zero.mp this.symm
    · intro h
      apply E.injective
      ext ξ η
      rw [hlie, h, map_zero, LinearMap.zero_apply, LinearMap.zero_apply, neg_zero]
  refine ⟨
    { toFun := fun C =>
        ⟨(E C.tensor).toQuadraticMap, fun x ξ => by
          rw [LinearMap.BilinMap.polar_toQuadraticMap]
          exact (hinv C.tensor x).mp (C.lie_tensor x) ξ ξ⟩
      invFun := fun P =>
        ⟨E.symm (⅟(2 : K) • QuadraticMap.polarBilin P.form), by
          rw [hsymm]
          intro ξ η
          simp only [LinearEquiv.apply_symm_apply, LinearMap.smul_apply,
            QuadraticMap.polarBilin_apply_apply, smul_eq_mul]
          rw [QuadraticMap.polar_comm], fun x => by
          rw [hinv]
          intro ξ η
          simp only [LinearEquiv.apply_symm_apply, LinearMap.smul_apply,
            QuadraticMap.polarBilin_apply_apply, smul_eq_mul]
          rw [← mul_add, P.polar_lie_add_polar_lie x ξ η, mul_zero]⟩
      left_inv := fun C => by
        obtain ⟨t, hs, hl⟩ := C
        simp only [mk.injEq]
        apply E.injective
        simp only [LinearEquiv.apply_symm_apply]
        ext ξ η
        simp only [LinearMap.smul_apply, QuadraticMap.polarBilin_apply_apply, smul_eq_mul]
        rw [LinearMap.BilinMap.polar_toQuadraticMap, (hsymm t).mp hs η ξ, ← two_mul,
          ← mul_assoc, invOf_mul_self, one_mul]
      right_inv := fun P => by
        obtain ⟨q, hq⟩ := P
        simp only [PreMetricLieCoalgebra.mk.injEq, LinearEquiv.apply_symm_apply]
        ext ξ
        simp only [LinearMap.BilinMap.toQuadraticMap_apply, LinearMap.smul_apply,
          QuadraticMap.polarBilin_apply_apply, smul_eq_mul, QuadraticMap.polar_self, two_nsmul]
        rw [← two_mul, ← mul_assoc, invOf_mul_self, one_mul] }, ?_⟩
  intro C ξ
  simp [hE]

end CasimirLieAlgebra
