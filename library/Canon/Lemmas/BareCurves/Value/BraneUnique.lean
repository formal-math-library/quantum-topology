/-
The value of the terms of a skein-valued count is unique.
-/
import Canon.Lemmas.BareCurves.Crossings
import Canon.Lemmas.BareCurves.Value.Brane
import Canon.Lemmas.BareCurves.Value.Classes
import Canon.Lemmas.BareCurves.Value.SkeinQuotient
import Canon.Lemmas.BareCurves.Value.SplitValue
import Canon.Lemmas.FurtherProofs.SkeinCount.BoundaryLinkExists

/-!
# The value of the terms of a skein-valued count is unique

## Main results

* `BareCurves.IsValue.eq_of_le`: curves at which a function vanishes do not change its value.
* `BareCurves.IsBraneValue.sub_mem`: the value of the terms of the count is unique up to a power of
  `z`.
-/

open AlgebraicTopology Manifold Set SkeinCount
open scoped ContDiff

noncomputable section

namespace BareCurves

section Value

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X}

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {i : M → X} {o : Orientation (𝓡 3) M}
  {closes : C(Circle, OrientedFrameBundle o) → Prop}
  {𝒜 : Set (relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2)} {n n' : ℤ} {V : Type*}
  [AddCommGroup V] [Module ℚ V] {f : BareMap (range i) → V} {x y : V}

/-- Curves of a small Euler characteristic at which the function vanishes do not change its
value. -/
theorem IsValue.eq_of_le (hx : IsValue closes 𝒜 n σ J f x) (hy : IsValue closes 𝒜 n' σ J f y)
    (hn : n ≤ n')
    (hf : ∀ u : BareMap (range i), eulerCharacteristic u.carrier < n' → f u = 0) : x = y := by
  classical
  obtain ⟨ε, ⟨⟨Λ, hΛ, hΛr⟩, hx⟩, -, hy⟩ := (hx.and hy).exists
  obtain ⟨⟨m, u, hu⟩, hx⟩ := hx Λ hΛ hΛr
  choose w hw using fun k => (hΛr (u k) (hu.1 k)).2
  have hsub : Λ.solutions 𝒜 n' () ⊆ Λ.solutions 𝒜 n () := fun v hv =>
    ⟨hv.1, hn.trans hv.2.1, hv.2.2⟩
  obtain ⟨m', e, he⟩ := hu.exists_part hsub fun j v hv hvj =>
    ⟨(hu.1 j).1, (invariants_eq_of_isIsomorphic hvj).1 ▸ hv.2.1, (hu.1 j).2.2⟩
  rw [← hx m u w hu hw, ← (hy Λ hΛ fun v hv => hΛr v (hsub hv)).2 m' _ _ he fun j => hw _,
    Equiv.sum_comp e fun j => w j.1 • f (u j.1)]
  refine Eq.trans (Finset.sum_filter_of_ne fun j _ hj => ?_).symm
    (Finset.sum_subtype {j | u j ∈ Λ.solutions 𝒜 n' ()} (fun j => by simp) fun j => w j • f (u j))
  exact ⟨(hu.1 j).1, not_lt.1 fun h => hj (by rw [hf _ h, smul_zero]), (hu.1 j).2.2⟩

end Value

section Unique

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {J : EndoField E X} {F : Set ℂ} [ConnectedSpace (thickening F)] {i : thickening F → X}
  {p₀ : OrientedFrameBundle (thickeningOrientation F)} {𝔰 : SpinStructureB _ p₀}
  {B : Brane J i 𝔰} {σ : SymplecticForm 𝓘(ℝ, E) X} {hJ : IsAlmostComplexStructure J}
  {A : relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2} {n : ℤ} {y y' : CountSkein F}

/-- **The value of the terms of the count** is unique up to the power of `z`. -/
theorem IsBraneValue.sub_mem (hσ : σ.IsTamed J)
    (hi : Manifold.IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i)
    (hgood : ∀ ε > 0, ∃ Λ : StaticFamily σ J (range i), Λ.IsSmall ε ∧
      ∀ u ∈ Λ.solutions {A} n (), IsGood (spinTest 𝔰) B.chain Λ () u)
    (h : IsBraneValue B σ hJ A n y) (h' : IsBraneValue B σ hJ A n y') :
    y - y' ∈ orderSubgroup F (1 - n) := by
  obtain ⟨f, ⟨ε, hε, hf⟩, hy⟩ := h
  obtain ⟨f', ⟨ε', hε', hf'⟩, hy'⟩ := h'
  obtain ⟨V, _, _, π, -, hπ⟩ := exists_addMonoidHom_orderSubgroup F (1 - n)
  rw [← hπ, map_sub, sub_eq_zero]
  refine (hy V π fun x hx => (hπ x).2 hx).eq_of_frequently (hy' V π fun x hx => (hπ x).2 hx)
    fun δ hδ => ?_
  have h0 : 0 < min δ (min ε ε') := lt_min hδ (lt_min hε hε')
  obtain ⟨Λ, h1, h2⟩ := hgood _ h0
  refine ⟨Λ, fun t u k p x => isWithin_mono hσ h0.le (min_le_left _ _) (h1 t u k p x),
    fun u hu => ⟨(h2 u hu).1, (h2 u hu).2.2⟩, fun u hu => congrArg π ?_⟩
  obtain ⟨k, hk⟩ := hu.1
  obtain ⟨_, rfl, hA⟩ := hu.2.2
  have h3 := isEdgeHolomorphic_of_mem_solutions (fun _ _ => rfl) hu
  have h4 := hf u _ (fun p => isWithin_mono hσ h0.le ((min_le_right _ _).trans (min_le_left _ _))
    (h1 () u k p _)) hk hu.2.1 hA (h2 u hu).1 h3 (h2 u hu).2.1
  have h5 := hf' u _ (fun p => isWithin_mono hσ h0.le ((min_le_right _ _).trans (min_le_right _ _))
    (h1 () u k p _)) hk hu.2.1 hA (h2 u hu).1 h3 (h2 u hu).2.1
  by_cases hr : u ∈ BareMap.reduced (range i)
  · obtain ⟨D, hD⟩ := B.exists_isBoundaryLink hi (h2 u hu).2.1 (h2 u hu).1.2.1.injOn
    rw [h4.1 hr D hD, h5.1 hr D hD]
  · rw [h4.2 hr, h5.2 hr]

end Unique

end BareCurves
