/-
Complex alternating maps with given values on the real vectors.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Alternating.Basic

/-!
# Complex alternating maps with given values on the real vectors

A real alternating map on `ℂ^d` with complex values agrees on the vectors with real coordinates with
a complex alternating map, which is unique.

## Main results

* `FurtherNotions.DeligneWeight.exists_complex_extension`
* `FurtherNotions.DeligneWeight.eq_of_forall_real`
-/

noncomputable section

namespace FurtherNotions.DeligneWeight

variable {d n : ℕ}

/-- A complex alternating map is determined by its values on the vectors with real coordinates. -/
theorem eq_of_forall_real {f f' : (Fin d → ℂ) [⋀^Fin n]→L[ℂ] ℂ}
    (h : ∀ u : Fin n → Fin d → ℝ, f (fun k i => (u k i : ℂ)) = f' fun k i => (u k i : ℂ)) :
    f = f' := by
  refine ContinuousAlternatingMap.toAlternatingMap_injective
    (Module.Basis.ext_alternating (Pi.basisFun ℂ (Fin d)) fun J _ => ?_)
  have h1 := h fun k => Pi.single (J k) 1
  have h2 : (fun k i => (((Pi.single (J k) 1 : Fin d → ℝ) i : ℝ) : ℂ)) =
      fun k => Pi.basisFun ℂ (Fin d) (J k) := by
    funext k i
    by_cases hi : i = J k <;> simp [hi]
  rwa [h2] at h1

/-- **The complex extension** of a real alternating map from the vectors with real coordinates. -/
theorem exists_complex_extension (g : (Fin d → ℂ) [⋀^Fin n]→L[ℝ] ℂ) :
    ∃ f : (Fin d → ℂ) [⋀^Fin n]→L[ℂ] ℂ, ∀ u : Fin n → Fin d → ℝ,
      f (fun k i => (u k i : ℂ)) = g fun k i => (u k i : ℂ) := by
  set a : (Fin n → Fin d) → ℂ := fun J => g fun k => Pi.single (J k) 1
  set m : ContinuousMultilinearMap ℂ (fun _ : Fin n => Fin d → ℂ) ℂ :=
    ∑ J : Fin n → Fin d, a J • (ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin n)
      ℂ).compContinuousLinearMap fun k => ContinuousLinearMap.proj (J k)
  have hm : ∀ v, m v = ∑ J : Fin n → Fin d, a J * ∏ k, v k (J k) := fun v => by
    simp [m]
  refine ⟨{ m with map_eq_zero_of_eq' := fun v i j hij hne => ?_ }, fun u => ?_⟩
  · show m v = 0
    rw [hm]
    refine Finset.sum_involution (fun J _ => J ∘ Equiv.swap i j) (fun J _ => ?_)
      (fun J _ h h' => ?_) (fun _ _ => Finset.mem_univ _) fun J _ => ?_
    · have h1 : a (J ∘ Equiv.swap i j) = -a J :=
        g.toAlternatingMap.map_swap (fun k => Pi.single (J k) 1) hne
      have h2 : ∏ k, v k ((J ∘ Equiv.swap i j) k) = ∏ k, v k (J k) := by
        rw [← Equiv.prod_comp (Equiv.swap i j) fun k => v k (J k)]
        refine Finset.prod_congr rfl fun k _ => congrFun ?_ _
        by_cases hk : k = i
        · rw [hk, Equiv.swap_apply_left, hij]
        · by_cases hk' : k = j
          · rw [hk', Equiv.swap_apply_right, hij]
          · rw [Equiv.swap_apply_of_ne_of_ne hk hk']
      rw [h1, h2]
      ring
    · refine h ?_
      have h3 : J i = J j := by
        have := congrFun h' i
        simpa using this.symm
      have h4 : a J = 0 := g.map_eq_zero_of_eq _ (by simp [h3]) hne
      rw [h4, zero_mul]
    · funext k
      simp
  · show m _ = _
    have h1 : (fun k i => (u k i : ℂ)) = fun k => ∑ i, u k i • (Pi.single i 1 : Fin d → ℂ) := by
      funext k i
      simp [Pi.single_apply]
    rw [hm]
    refine Eq.trans ?_ (congrArg g h1).symm
    refine Eq.trans ?_ (g.toMultilinearMap.map_sum _).symm
    refine Finset.sum_congr rfl fun J _ => ?_
    refine Eq.trans ?_ (g.toMultilinearMap.map_smul_univ _ _).symm
    rw [Complex.real_smul, mul_comm]
    push_cast
    rfl

end FurtherNotions.DeligneWeight
