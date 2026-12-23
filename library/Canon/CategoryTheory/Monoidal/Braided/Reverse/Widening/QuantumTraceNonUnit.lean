import Canon.CategoryTheory.Monoidal.Braided.Reverse

namespace QuantumTraceNonUnitWidening

/-- On `ℚ²`, acted on by its endomorphisms, the twisted trace of the identity at the projection
`K = diag(1, 0)` is `1` (not `0`, and not the dimension `2`), while that `K` is not a unit of
`End_ℚ(ℚ²)`: the element is one that a grouplike generator, always invertible, cannot be. -/
theorem quantumTrace_projection :
    LinearMap.quantumTrace ℚ (Matrix.toLin' (Matrix.diagonal ![(1 : ℚ), 0]))
        (LinearMap.id : (Fin 2 → ℚ) →ₗ[Module.End ℚ (Fin 2 → ℚ)] (Fin 2 → ℚ)) = 1 ∧
      ¬ IsUnit (Matrix.toLin' (Matrix.diagonal ![(1 : ℚ), 0]) : Module.End ℚ (Fin 2 → ℚ)) := by
  set M : Module.End ℚ (Fin 2 → ℚ) := Matrix.toLin' (Matrix.diagonal ![(1 : ℚ), 0]) with hM
  refine ⟨?_, ?_⟩
  · have hK : (LinearMap.id : (Fin 2 → ℚ) →ₗ[Module.End ℚ (Fin 2 → ℚ)] (Fin 2 → ℚ)).restrictScalars
        ℚ ∘ₗ DistribSMul.toLinearMap ℚ (Fin 2 → ℚ) M = M := LinearMap.ext fun _ => rfl
    rw [LinearMap.quantumTrace, hK, hM, Matrix.trace_toLin'_eq, Matrix.trace_diagonal,
      Fin.sum_univ_two]
    simp
  · rintro ⟨u, hu⟩
    have h0 : M (Pi.single 1 1) = 0 := by
      ext i
      rw [hM, Matrix.toLin'_apply, Matrix.mulVec_diagonal]
      fin_cases i <;> simp
    have e := congrArg (fun g : Module.End ℚ (Fin 2 → ℚ) => g (Pi.single 1 1) 1) u.inv_mul
    simp only [hu, Module.End.mul_apply, h0, map_zero, Module.End.one_apply] at e
    simp at e

/-- The printed value back, at `A = End_k(k^{i+1})` and not at `u_q(sl₂)` itself: `Tr_q(id) = [i +
1]_q` on `k^{i+1}` with the
invertible `K = diag(q^i, q^{i-2}, …, q^{-i})`. -/
theorem quantumTrace_id_eq_balancedInt {k : Type} [Field k] (q : kˣ) (i : ℕ) :
    LinearMap.quantumTrace k (Matrix.toLin' (Matrix.diagonal fun j : Fin (i + 1) =>
        ((q ^ (((i + 1 : ℕ) : ℤ) - 1 - 2 * ((j : ℕ) : ℤ)) : kˣ) : k)))
      (LinearMap.id : (Fin (i + 1) → k) →ₗ[Module.End k (Fin (i + 1) → k)] (Fin (i + 1) → k)) =
      balancedInt q ((i + 1 : ℕ) : ℤ) := by
  have hs : ((i + 1 : ℕ) : ℤ).sign = 1 := Int.sign_eq_one_of_pos (by omega)
  have hn : ((i + 1 : ℕ) : ℤ).natAbs = i + 1 := Int.natAbs_natCast (i + 1)
  set M := Matrix.toLin' (Matrix.diagonal fun j : Fin (i + 1) =>
    ((q ^ (((i + 1 : ℕ) : ℤ) - 1 - 2 * ((j : ℕ) : ℤ)) : kˣ) : k)) with hM
  have hK : (LinearMap.id : (Fin (i + 1) → k) →ₗ[Module.End k (Fin (i + 1) → k)]
      (Fin (i + 1) → k)).restrictScalars k ∘ₗ DistribSMul.toLinearMap k (Fin (i + 1) → k) M =
      M := LinearMap.ext fun _ => rfl
  rw [LinearMap.quantumTrace, hK, hM, Matrix.trace_toLin'_eq, Matrix.trace_diagonal, balancedInt,
    hs, hn, Int.cast_one, one_mul]
  exact Fin.sum_univ_eq_sum_range
    (fun j : ℕ => ((q ^ (((i + 1 : ℕ) : ℤ) - 1 - 2 * (j : ℤ)) : kˣ) : k)) (i + 1)

end QuantumTraceNonUnitWidening
