import Canon.AlgebraicTopology.TQFT.TangleHypothesis.Braided


noncomputable section

namespace Manifold.CubeTangleAgreement

open Manifold
open scoped Manifold ContDiff

theorem oneTangle_last {k : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanQuadrant 1) M] [IsManifold (modelWithCornersEuclideanQuadrant 1) ∞ M]
    (T : CubeTangle 1 k M) (p : M) (hp : (chartAt (EuclideanQuadrant 1) p).cornerIndex p = 1) :
    T.toFun p ⟨k, by omega⟩ = 0 ∨ T.toFun p ⟨k, by omega⟩ = 1 := by
  have hc := T.corner p
  rw [hp, Finset.card_eq_one] at hc
  obtain ⟨i, hi⟩ := hc
  have hmem : i ∈ Finset.univ.filter fun j : Fin (1 + k) =>
      k ≤ j.val ∧ (T.toFun p j = 0 ∨ T.toFun p j = 1) := by
    rw [hi]
    exact Finset.mem_singleton_self i
  obtain ⟨-, hk, hv⟩ := Finset.mem_filter.1 hmem
  have hik : i = ⟨k, by omega⟩ := Fin.ext (by have := i.isLt; show i.val = k; omega)
  rwa [hik] at hv

end Manifold.CubeTangleAgreement
