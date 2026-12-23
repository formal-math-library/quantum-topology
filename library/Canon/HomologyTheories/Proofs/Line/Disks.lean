import Canon.FactorizationHomology.Models.ComponentsConnected
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Separation.Hausdorff

/-!
# Finite disjoint unions of disks

A space is a finite disjoint union of disks when it is homeomorphic to `Fin m × ℝ^n` for some
natural number `m`.  Such spaces are finitary manifolds, and a space that is cut into finitely many
disjoint open parts of this kind is of this kind itself.

## Main results

* `HomologyTheories.exists_homeomorph_fin_prod_of_disjoint_cover`
* `HomologyTheories.isFinitaryManifold_of_homeomorph_fin_prod`
* `HomologyTheories.exists_homeomorph_fin_prod_of_finite_prod`
-/

open Set Topology TopologicalSpace

namespace HomologyTheories

variable {X : Type*} [TopologicalSpace X]

/-- The sum of finitely many spaces `Fin m × F` is homeomorphic to such a space. -/
theorem exists_homeomorph_fin_prod_sigma {ι F : Type*} [Finite ι] [TopologicalSpace F] (m : ι → ℕ) :
    ∃ k : ℕ, Nonempty ((Σ i, Fin (m i) × F) ≃ₜ Fin k × F) := by
  have := Fintype.ofFinite ι
  let e : (Σ i, Fin (m i)) ≃ₜ Fin (Fintype.card (Σ i, Fin (m i))) :=
    ⟨Fintype.equivFin _, continuous_of_discreteTopology, continuous_of_discreteTopology⟩
  exact ⟨_, ⟨(Homeomorph.sigmaProdDistrib (X := fun i => Fin (m i)) (Y := F)).symm.trans
    (e.prodCongr (Homeomorph.refl F))⟩⟩

/-- A space with a finite cover by disjoint open subsets, each homeomorphic to some `Fin m × F`,
is homeomorphic to some `Fin m × F`. -/
theorem exists_homeomorph_fin_prod_of_disjoint_cover {F ι : Type*} [TopologicalSpace F] [Finite ι]
    (V : ι → Set X) (hVo : ∀ i, IsOpen (V i)) (hVd : Pairwise (Function.onFun Disjoint V))
    (hVc : ⋃ i, V i = univ) (hV : ∀ i, ∃ m : ℕ, Nonempty (V i ≃ₜ Fin m × F)) :
    ∃ m : ℕ, Nonempty (X ≃ₜ Fin m × F) := by
  choose m φ using hV
  let g : (Σ i, Fin (m i) × F) → X := fun p => ((φ p.1).some.symm p.2).1
  have hg : IsHomeomorph g := by
    refine ⟨continuous_sigma fun i =>
      continuous_subtype_val.comp (φ i).some.symm.continuous, isOpenMap_sigma.2 fun i =>
      (hVo i).isOpenMap_subtype_val.comp (φ i).some.symm.isOpenMap, ?_, fun x => ?_⟩
    · rintro ⟨i, p⟩ ⟨j, q⟩ hpq
      obtain rfl : i = j := by
        by_contra hij
        exact Set.disjoint_left.1 (hVd hij) ((φ i).some.symm p).2
          ((show ((φ i).some.symm p).1 = _ from hpq) ▸ ((φ j).some.symm q).2)
      exact congrArg _ ((φ i).some.symm.injective (Subtype.ext hpq))
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (hVc ▸ mem_univ x : x ∈ ⋃ i, V i)
      exact ⟨⟨i, (φ i).some ⟨x, hi⟩⟩, by simp [g]⟩
  obtain ⟨k, ⟨ψ⟩⟩ := exists_homeomorph_fin_prod_sigma (F := F) m
  exact ⟨k, ⟨hg.homeomorph.symm.trans ψ⟩⟩

/-- The product of a finite discrete space with a space homeomorphic to `F` is some `Fin m × F`. -/
theorem exists_homeomorph_fin_prod_of_finite_prod [Finite X] [DiscreteTopology X] {Y F : Type*}
    [TopologicalSpace Y] [TopologicalSpace F] (e : Y ≃ₜ F) :
    ∃ m : ℕ, Nonempty (X × Y ≃ₜ Fin m × F) := by
  have := Fintype.ofFinite X
  let a : X ≃ₜ Fin (Fintype.card X) :=
    ⟨Fintype.equivFin X, continuous_of_discreteTopology, continuous_of_discreteTopology⟩
  exact ⟨_, ⟨a.prodCongr e⟩⟩

/-- A space homeomorphic to a finite disjoint union of copies of `ℝ^n` is a finitary manifold of
dimension `n`. -/
theorem isFinitaryManifold_of_homeomorph_fin_prod {n m : ℕ}
    (e : X ≃ₜ Fin m × EuclideanSpace ℝ (Fin n)) :
    FactorizationHomology.IsFinitaryManifold n X :=
  (FactorizationHomology.isFinitaryManifold_fin_prod_euclidean m n).of_homeomorph e.symm

end HomologyTheories
