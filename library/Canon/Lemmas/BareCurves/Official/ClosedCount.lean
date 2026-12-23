/-
The sum of the terms of the closed curves is their count.
-/
import Canon.Lemmas.BareCurves.Official.Count
import Canon.Lemmas.BareCurves.Value.Classes
import Canon.Lemmas.BareCurves.Value.ClosedSeries
import Canon.Lemmas.FurtherProofs.OoguriVafa.ClosedSign
import Canon.FurtherProofs.OoguriVafa.ClosedCount

/-!
# The count of the closed curves

The value of the terms of the closed curves is their count, if there are regular perturbations as
small as wished.

## Main result

* `BareCurves.IsClosedSeries.isClosedCount`: the value is the count in the sense of
  `FurtherProofs.OoguriVafa.IsClosedCount`.
-/

open AlgebraicTopology Filter Manifold FurtherProofs.OoguriVafa Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X} {F : Set ℂ} [ConnectedSpace (thickening F)]
  {i : thickening F → X} {p₀ : OrientedFrameBundle (thickeningOrientation F)}
  {𝔰 : SpinStructureB _ p₀} {B : Brane J i 𝔰} {hJ : IsAlmostComplexStructure J}

/-- **The value of the terms of the closed curves is their count**, if there are regular
perturbations as small as wished with support in a compact set. -/
theorem IsClosedSeries.isClosedCount (hM : IsMaslovZero σ J i)
    {A : relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2} {y : Scalars}
    (hy : IsClosedSeries 𝔰 σ J A y) {K : Set X} (hK : IsCompact K)
    (hgood : ∀ n, ∀ ε > 0, ∃ Λ : StaticFamily σ J (range i), Λ.IsSmall ε ∧
      (∃ C ⊆ K, IsClosed C ∧ Disjoint C (range i) ∧ ∀ u k p, ∀ x ∉ C, Λ.branch () u k p x = J x) ∧
      ∀ u ∈ Λ.solutions {A} n (), IsGood (spinTest 𝔰) B.chain Λ () u) :
    IsClosedCount B σ hJ A y := by
  obtain ⟨-, hi, -⟩ := id hM
  refine ⟨hM, fun n => ?_⟩
  obtain ⟨ε, ⟨-, hv⟩, hε⟩ := ((hy n).and self_mem_nhdsWithin).exists
  refine ⟨frequently_isRegular hM hK (hgood n) ⟨ε, hε, fun Λ hΛ hg =>
    (hv Λ hΛ fun u hu => ⟨(hg u hu).1, (hg u hu).2.2⟩).1⟩,
    hasBasis_smallPerturbations.eventually_iff.2 ⟨ε, hε, fun Λ hΛ hreg => ?_⟩⟩
  have hg : ∀ u ∈ (StaticFamily.ofPerturbation Λ).solutions {A} n (),
      IsGood (spinTest 𝔰) B.chain (StaticFamily.ofPerturbation Λ) () u := fun u hu =>
    let ⟨_, h⟩ := hreg.2 u (solutions_ofClass.superset hu)
    isGood_of_hasTerm hi h
  obtain ⟨⟨m, u, hu⟩, hsum⟩ := hv (StaticFamily.ofPerturbation Λ) (fun _ => hΛ) fun u hu =>
    ⟨(hg u hu).1, (hg u hu).2.2⟩
  choose w hw using fun k => (hg (u k) (hu.1 k)).2.2
  have h1 := hsum m u w hu hw
  have hS (k) : u k ∈ solutions Λ (ofClass A) n := solutions_ofClass.superset (hu.1 k)
  obtain ⟨m', e, he⟩ := hu.exists_part
    (R' := solutions Λ {u ∈ ofClass A | (𝓡∂ 2).boundary u.carrier = ∅} n)
    (fun v hv => solutions_ofClass.subset ⟨hv.1.1, hv.2⟩) fun k v hv ⟨Φ, _, _⟩ =>
      ⟨⟨(hS k).1, (Φ.symm.preimage_boundary (by simp)).symm.trans (by rw [hv.1.2, preimage_empty])⟩,
        (hS k).2⟩
  refine ⟨m', fun j => u (e j), fun j => w (e j), he, fun j =>
    (hasWeight_ofPerturbation_iff hi).1 (hw _), fun N hN => ?_⟩
  refine (congrFun h1 ⟨N, hN⟩).symm.trans ?_
  rw [HahnSeries.coeff_sum, Finset.sum_apply]
  refine (Fintype.sum_of_injective (fun j => (e j).1) (Subtype.val_injective.comp e.injective) _ _
    (fun k hk => ?_) fun j => ?_).symm
  · have h2 : (𝓡∂ 2).boundary (u k).carrier ≠ ∅ := fun h =>
      hk ⟨e.symm ⟨k, ⟨(hS k).1, h⟩, (hS k).2⟩, by simp⟩
    simp [closedTerm, h2]
  · have h2 : (𝓡∂ 2).boundary (u (e j)).carrier = ∅ := (e j).2.1.2
    change _ = w (e j) • closedTerm N (u (e j))
    rw [closedTerm, if_pos h2, IsClosedCount.term, closedSign_eq_finprod, HahnSeries.coeff_smul,
      smul_comm]
    congr 1
    beta_reduce
    obtain h3 | h3 := eq_or_ne N (-eulerCharacteristic (u (e j)).carrier)
    · rw [← h3, HahnSeries.coeff_single_same, HahnSeries.coeff_single_same]
      exact Algebra.algebraMap_eq_smul_one _
    · rw [HahnSeries.coeff_single_of_ne h3, HahnSeries.coeff_single_of_ne h3, smul_zero]

end BareCurves
