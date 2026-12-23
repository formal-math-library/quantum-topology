import Canon.AlgebraicTopology.InstantonFloer.Cube.Pentagon

namespace CubeEdgeSignWidening

open InstantonFloer

/-- The pair `v = (1, 1, 1)`, `u = (1, 0, 0)` differs in two coordinates, so it is no edge of the
cube (`v` is not `u + eᵢ` for any `i`); `cubeEdgeSign` still takes a value there, the sum `v₀ = 1`
of the coordinates before the first index where `v` and `u` differ. -/
theorem cubeEdgeSign_off_edge :
    cubeEdgeSign (N := 3) ![1, 1, 1] ![1, 0, 0] = 1 ∧
      ¬ ∃ i : Fin 3, (![1, 1, 1] : Fin 3 → ℤ) = ![1, 0, 0] + Pi.single i 1 := by
  refine ⟨by decide, ?_⟩
  rintro ⟨i, h⟩
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  fin_cases i <;> simp at h1 h2

/-- The printed case: on an edge `v = u + eᵢ` of the cube, `δ(v, u)` is the sum of the
coordinates `v_k` with `k < i`. -/
theorem cubeEdgeSign_edge {N : ℕ} (u : Fin N → ℤ) (i : Fin N) :
    cubeEdgeSign (u + Pi.single i 1) u =
      ∑ k ∈ Finset.univ.filter (· < i), (u + Pi.single i 1 : Fin N → ℤ) k := by
  unfold cubeEdgeSign
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    by_contra hk
    have := h i (not_lt.1 hk)
    simp at this
  · intro hk j hj
    have hji : j ≠ i := ne_of_lt (lt_of_le_of_lt hj hk)
    simp [hji]

end CubeEdgeSignWidening
