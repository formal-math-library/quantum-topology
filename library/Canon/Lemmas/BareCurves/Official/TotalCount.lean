/-
The sum of the terms of all curves is the skein-valued count of all curves.
-/
import Canon.Lemmas.BareCurves.Official.Count
import Canon.Lemmas.BareCurves.Path.TotalSeries
import Canon.Lemmas.FurtherProofs.OoguriVafa.ClosedSign

/-!
# The skein-valued count of all curves

The value of the terms of all curves, closed components included, is their skein-valued count, if
there are regular perturbations as small as wished.

## Main results

* `BareCurves.IsTotalSeries.eventually_eq_sum_terms`: the value is the sum of the terms.
* `BareCurves.IsTotalSeries.isTotalCount`: it is the count in the sense of
  `FurtherProofs.OoguriVafa.IsTotalCount`.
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

/-- **The value of the terms of all curves is their sum**, for small regular perturbations. -/
theorem IsTotalSeries.eventually_eq_sum_terms (hM : IsMaslovZero σ J i)
    {A : relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2} {x : CompletedSkein F}
    (hx : IsTotalSeries B σ hJ A x) (n : ℤ) :
    ∀ᶠ Λ in smallPerturbations σ J (range i), IsRegular B Λ hJ (ofClass A) n →
      ∀ (m : ℕ) (u : Fin m → BareMap (range i)) (t : Fin m → CountSkein F),
        IsListOf (solutions Λ (ofClass A) n) u → (∀ k, HasTerm B Λ (u k) hJ (t k)) →
          x.1 (1 - n) = (∑ k, IsTotalCount.closedSign (u k) • t k : CountSkein F) := by
  obtain ⟨-, hi, -⟩ := id hM
  obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective (x.1 (1 - n))
  obtain ⟨f, hf, hval⟩ := (hx n y).2 hy.symm
  obtain ⟨V, _, _, π, -, hπ⟩ := exists_addMonoidHom_orderSubgroup F (1 - n)
  obtain ⟨ε, ⟨-, hv⟩, hε⟩ := ((hval V π fun x hx => (hπ x).2 hx).and self_mem_nhdsWithin).exists
  refine hasBasis_smallPerturbations.eventually_iff.2 ⟨ε, hε, fun Λ hΛ hreg m u t hu ht => ?_⟩
  have hg : ∀ u ∈ (StaticFamily.ofPerturbation Λ).solutions {A} n (),
      IsGood (spinTest 𝔰) B.chain (StaticFamily.ofPerturbation Λ) () u := fun u hu =>
    let ⟨_, h⟩ := hreg.2 u (solutions_ofClass.superset hu)
    isGood_of_hasTerm hi h
  choose _ _ _ w D hw hD htD using ht
  rw [solutions_ofClass] at hu
  have h1 := (hv (StaticFamily.ofPerturbation Λ) (fun _ => hΛ) fun u hu =>
    ⟨(hg u hu).1, (hg u hu).2.2⟩).2 m u w hu fun k => (hasWeight_ofPerturbation_iff hi).2 (hw k)
  let : Module ℚ (CountSkein F) :=
    .compHom _ ((HahnSeries.C : _ →+* Scalars).comp LaurentPolynomial.C)
  have h2 (k) : w k • π (f (u k)) = π (IsTotalCount.closedSign (u k) • t k) := by
    have h3 := hu.1 k
    have h4 (z : CountSkein F) :
      w k • z = (HahnSeries.C (LaurentPolynomial.C (w k)) : Scalars) • z := rfl
    rw [hf (u k) (hg _ h3).1 (isEdgeHolomorphic_of_mem_solutions (fun _ _ => rfl) h3)
      (hg _ h3).2.1 (D k) (hD k), ← closedSign_eq_finprod, ← map_rat_smul π, h4, htD,
      smul_comm _ (IsTotalCount.closedSign (u k)), smul_smul, HahnSeries.C_apply,
      HahnSeries.single_mul_single, zero_add]
  rw [← hy, QuotientAddGroup.eq_iff_sub_mem, ← hπ, map_sub, map_sum, ← h1, sub_eq_zero]
  exact Finset.sum_congr rfl fun k _ => h2 k

/-- **The value of the terms of all curves is their skein-valued count**, if there are regular
perturbations as small as wished with support in a compact set. -/
theorem IsTotalSeries.isTotalCount (hM : IsMaslovZero σ J i)
    {A : relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2} {y : CountSkein F}
    (hy : IsTotalSeries B σ hJ A (CompletedSkein.of y)) {K : Set X} (hK : IsCompact K)
    (hgood : ∀ n, ∀ ε > 0, ∃ Λ : StaticFamily σ J (range i), Λ.IsSmall ε ∧
      (∃ C ⊆ K, IsClosed C ∧ Disjoint C (range i) ∧ ∀ u k p, ∀ x ∉ C, Λ.branch () u k p x = J x) ∧
      ∀ u ∈ Λ.solutions {A} n (), IsGood (spinTest 𝔰) B.chain Λ () u) :
    IsTotalCount B σ hJ A y := by
  refine ⟨hM, fun n => ⟨?_, (hy.eventually_eq_sum_terms hM n).mono fun Λ h hreg => ?_⟩⟩
  · obtain ⟨f, -, hval⟩ := (hy n y).2 rfl
    obtain ⟨V, _, _, π, -, hπ⟩ := exists_addMonoidHom_orderSubgroup F (1 - n)
    obtain ⟨ε, ⟨-, hv⟩, hε⟩ := ((hval V π fun x hx => (hπ x).2 hx).and self_mem_nhdsWithin).exists
    exact frequently_isRegular hM hK (hgood n) ⟨ε, hε, fun Λ hΛ hg =>
      (hv Λ hΛ fun u hu => ⟨(hg u hu).1, (hg u hu).2.2⟩).1⟩
  · obtain ⟨m, u, hu⟩ := hreg.1
    choose t ht using fun k => hreg.2 (u k) (hu.1 k)
    exact ⟨m, u, t, hu, ht, QuotientAddGroup.eq_iff_sub_mem.1 (h hreg m u t hu ht)⟩

end BareCurves
