/-
Lemmas only: locally constant functions on an embedded surface as functions of the target.
-/
import Canon.Lemmas.BareCurves.SheetStructures

/-!
# Functions on the sheets of a surface

Near compact sets over which a surface is embedded, locally constant functions on the surface are
combinations of finitely many smooth functions of the target.

## Main result

* `BareCurves.exists_sheetFunctions`
-/

open Filter Manifold Set Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- **Locally constant functions** on an embedded surface are combinations of finitely many smooth
functions of the target.  The coefficients are values of the functions, at points outside of a given
finite set. -/
theorem exists_sheetFunctions {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [TopologicalSpace X] [T2Space X] [SigmaCompactSpace X]
    [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {S : Type} [TopologicalSpace S] [CompactSpace S]
    [T1Space S] [LocallyConnectedSpace S] [∀ p : S, (𝓝[≠] p).NeBot] {u : S → X}
    (hu : Continuous u) {N : ℕ} {C W : Fin N → Set X} (hW : ∀ j, IsOpen (W j))
    (hC : ∀ j, IsCompact (C j) ∧ C j ⊆ W j) (hinj : ∀ j p q, u p ∈ C j → u q = u p → q = p)
    {P : Set S} (hP : P.Finite) : ∃ (r : ℕ) (p : Fin r → S) (χ : Fin r → X → ℝ), (∀ l, p l ∉ P) ∧
      (∀ l, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (χ l)) ∧ (∀ l x, 0 ≤ χ l x) ∧ (∀ x, ∑ l, χ l x ≤ 1) ∧
      ∃ U : Set (S × X), IsOpen U ∧ (∀ q, (q, u q) ∈ U) ∧
        ∀ j, ∀ f : S → ℝ, (∀ q, u q ∈ W j → ∀ᶠ q' in 𝓝 q, f q' = f q) →
          ∀ y ∈ U, y.2 ∈ C j → ∑ l, χ l y.2 * f (p l) = f y.1 := by
  classical
  have := ChartedSpace.locallyCompactSpace E X
  -- the sheets
  let Y (q : S) : Set X := ⋂ j, if u q ∈ C j then W j else (C j)ᶜ
  have hY (q) : IsOpen (Y q) := isOpen_iInter_of_finite fun j => by
    split_ifs
    exacts [hW j, (hC j).1.isClosed.isOpen_compl]
  have hqY (q) : u q ∈ Y q := mem_iInter.2 fun j => by
    split_ifs with hq
    exacts [(hC j).2 hq, hq]
  have hYW {q j x} (hx : x ∈ Y q) (hxC : x ∈ C j) : u q ∈ C j ∧ Y q ⊆ W j := by
    by_cases hq : u q ∈ C j
    · exact ⟨hq, fun y hy => by simpa [hq] using mem_iInter.1 hy j⟩
    · exact absurd hxC (by simpa [hq] using mem_iInter.1 hx j)
  let D (q : S) : Set S := connectedComponentIn (u ⁻¹' Y q) q
  have hD (q) : IsOpen (D q) := ((hY q).preimage hu).connectedComponentIn
  have hmem (q) : q ∈ D q := mem_connectedComponentIn (hqY q)
  let V (q : S) : Set X := Y q ∩ (u '' (D q)ᶜ)ᶜ
  have hV (q) : IsOpen (V q) :=
    (hY q).inter ((hD q).isClosed_compl.isCompact.image hu).isClosed.isOpen_compl
  -- finitely many of them
  have hK : IsCompact ((⋃ j, C j) ∩ range u) :=
    (isCompact_iUnion fun j => (hC j).1).inter (isCompact_range hu)
  obtain ⟨F, hF⟩ := hK.elim_finite_subcover V hV (by
    rintro _ ⟨hx, q, rfl⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 hx
    refine mem_iUnion.2 ⟨q, hqY q, ?_⟩
    rintro ⟨q', hq', h⟩
    obtain rfl := hinj _ _ _ hj h
    exact hq' (hmem q'))
  let e := F.equivFin
  obtain ⟨K, hK', hCK, hKV⟩ := exists_compact_between hK (isOpen_biUnion fun q _ => hV q) hF
  obtain ⟨χ, hχ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E) hK'.isClosed
    (fun l => V (e.symm l)) (fun l => hV _) fun x hx => by
      obtain ⟨q, hq, hx⟩ := mem_iUnion₂.1 (hKV hx)
      exact mem_iUnion.2 ⟨e ⟨q, hq⟩, by simpa using hx⟩
  choose q hqD hqP using fun l => (dense_univ.sdiff_finite hP).inter_open_nonempty _
    (hD (e.symm l)) ⟨_, hmem _⟩
  refine ⟨F.card, q, fun l => χ l, fun l => (hqP l).2, fun l => (χ l).contMDiff,
    fun l x => χ.nonneg l x, fun x => ?_, interior {y | y.2 ∈ ⋃ j, C j → ∑ l, χ l y.2 = 1 ∧
      ∀ l, χ l y.2 ≠ 0 → y.1 ∈ D (e.symm l)}, isOpen_interior, fun q => ?_,
    fun j f hf y hy hyC => ?_⟩
  · rw [← finsum_eq_sum_of_fintype]
    exact χ.sum_le_one x
  · refine mem_interior_iff_mem_nhds.2 ?_
    by_cases hq : u q ∈ ⋃ j, C j
    swap
    · filter_upwards [continuous_snd.continuousAt ((isCompact_iUnion fun j =>
        (hC j).1).isClosed.isOpen_compl.mem_nhds hq)] with y hy hy' using absurd hy' hy
    have h1 : ∀ᶠ x in 𝓝 (u q), ∑ l, χ l x = 1 := by
      filter_upwards [mem_interior_iff_mem_nhds.1 (hCK ⟨hq, q, rfl⟩)] with x hx
      rw [← finsum_eq_sum_of_fintype, χ.sum_eq_one hx]
    have h2 (l) : ∀ᶠ y : S × X in 𝓝 (q, u q), χ l y.2 ≠ 0 → y.1 ∈ D (e.symm l) := by
      by_cases hl : q ∈ D (e.symm l)
      · exact ((continuous_fst.tendsto (q, u q)).eventually ((hD _).mem_nhds hl)).mono
          fun y hy _ => hy
      · have h3 : u q ∉ tsupport (χ l) := fun h => (hχ l h).2 (mem_image_of_mem u hl)
        filter_upwards [continuous_snd.continuousAt
          ((isClosed_tsupport (χ l)).isOpen_compl.mem_nhds h3)] with y hy h4
        exact absurd (subset_tsupport _ h4) hy
    filter_upwards [continuous_snd.continuousAt h1, eventually_all.2 h2] with y hy hy' _
      using ⟨hy, hy'⟩
  · obtain ⟨h1, h2⟩ := interior_subset hy (mem_iUnion.2 ⟨j, hyC⟩)
    have h3 (l) : χ l y.2 * f (q l) = χ l y.2 * f y.1 := by
      by_cases hl : χ l y.2 = 0
      · rw [hl, zero_mul, zero_mul]
      · obtain ⟨h4, h5⟩ := hYW (hχ l (subset_tsupport _ hl)).1 hyC
        have h6 (a) (ha : a ∈ D (e.symm l)) : u a ∈ W j :=
          h5 (connectedComponentIn_subset (u ⁻¹' Y (e.symm l)) _ ha)
        rw [isPreconnected_connectedComponentIn.induction₂ (fun a b => f a = f b)
          (fun a ha => nhdsWithin_le_nhds ((hf a (h6 a ha)).mono fun _ => Eq.symm))
          (fun _ _ _ _ _ _ => Eq.trans) (fun _ _ _ _ => Eq.symm) (hqD l) (h2 l hl)]
    rw [Finset.sum_congr rfl fun l _ => h3 l, ← Finset.sum_mul, h1, one_mul]

end BareCurves
