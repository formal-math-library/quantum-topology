/-
Lemmas only: surfaces without compact components and of large Euler characteristic.
-/
import Canon.Lemmas.BareCurves.CloseEuler

/-!
# Surfaces of large Euler characteristic

A component of a surface that is not compact has at most the Euler characteristic one.  So a surface
without compact components has at least as many components as its Euler characteristic says, and if
it has no more, then each of them has the Euler characteristic one.

## Main result

* `BareCurves.one_le_eulerCharacteristic_component`
-/

open AlgebraicTopology Function
open scoped Manifold

noncomputable section

namespace BareCurves

/-- **Many components.**  A surface without compact components, of Euler characteristic at least
`n`, whose components are represented by `n` points, has `n` components of Euler characteristic
one. -/
theorem one_le_eulerCharacteristic_component {Y : Type} [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace ℂ Y] {N : ℕ} (hN : IsHomologyFinite Y N)
    (hc : ∀ y : Y, ¬IsCompact (connectedComponent y)) {ι : Type*} [Finite ι] (f : ι → Y)
    (hf : ∀ y, ∃ i, f i ∈ connectedComponent y) (h : Nat.card ι ≤ eulerCharacteristic Y) :
    (∀ i j, f j ∈ connectedComponent (f i) → i = j) ∧ ∀ y : Y,
      IsHomologyFinite ↥(connectedComponent y) N ∧
        1 ≤ eulerCharacteristic ↥(connectedComponent y) := by
  let e := Complex.orthonormalBasisOneI.repr.toHomeomorph.toOpenPartialHomeomorph ≫ₕ
    EuclideanHalfSpace.expChart 2
  let _ : ChartedSpace (EuclideanHalfSpace 2) ℂ := e.singletonChartedSpace (by simp [e])
  let _ : ChartedSpace (EuclideanHalfSpace 2) Y := ChartedSpace.comp _ ℂ Y
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) Y
  have hs : Surjective fun i => (f i : ConnectedComponents Y) := fun c => by
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨i, hi⟩ := hf y
    exact ⟨i, ConnectedComponents.coe_eq_coe.2 (connectedComponent_eq hi).symm⟩
  have := Finite.of_surjective _ hs
  have := Fintype.ofFinite (ConnectedComponents Y)
  have key := eulerCharacteristic_component_le_one hN hc
  have h1 := eulerCharacteristic_eq_sum_components fun c => (key c).1
  have h2 : (∑ c : ConnectedComponents Y, (1 : ℤ)) = Nat.card (ConnectedComponents Y) := by simp
  have h3 := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) => (key c).2
  have h4 : Nat.card (ConnectedComponents Y) ≤ Nat.card ι := Nat.card_le_card_of_surjective _ hs
  have h5 := (Nat.bijective_iff_surjective_and_card _).2 ⟨hs, by omega⟩
  refine ⟨fun i j hij => h5.injective (ConnectedComponents.coe_eq_coe.2
    (connectedComponent_eq hij)), fun y => ?_⟩
  have h6 := (Finset.sum_eq_sum_iff_of_le fun c (_ : c ∈ Finset.univ) => (key c).2).1 (by omega)
    (y : ConnectedComponents Y) (Finset.mem_univ _)
  rw [← connectedComponents_preimage_singleton]
  exact ⟨(key y).1, h6.ge⟩

end BareCurves
