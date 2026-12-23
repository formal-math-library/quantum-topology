/-
The alternating number of the cells of a subdivision inside one open cell.
-/
import Canon.Lemmas.CWComplex.EulerPoincare
import Mathlib.Topology.CWComplex.Classical.Subcomplex

/-!
# Cells of a subdivision inside one open cell

Let `cw` and `cw'` be finite CW structures on a space `X` such that every open cell of `cw'`
lies in an open cell of `cw`.  Then the open cells of `cw'` inside one open cell of dimension
`n` of `cw` have the alternating number `(-1) ^ n`.  This is what makes the canonical map of
Euler structures under cellular subdivision well defined.

The proof compares the two structures on the closed subsets of `X` that are unions of cells:
for each of them, the alternating number of cells is the Euler characteristic of the subset.

## Main results

* `Topology.CWComplex.finsum_mem_openCell_subset`: the alternating number of the open cells in a
  closed union of cells is the alternating sum of the ranks of its homology groups.
* `Topology.CWComplex.exists_isClosed_union_openCell`: every open cell is the difference of two
  closed unions of cells.
* `Topology.CWComplex.finsum_mem_subdivision_openCell`: the alternating number of the cells of
  a finer structure inside one open cell.
* `finsum_zsmul_comp_eq`: regrouping a finite sum along a map of the index sets.
-/

universe u

open CategoryTheory AlgebraicTopology Set Metric

/-- Regrouping a finite sum along a map of the index sets: if the coefficients over every fibre
of `par` add up to the coefficient of the base point, then the sum of the pulled-back family is
the sum of the family. -/
theorem finsum_zsmul_comp_eq {ι' ι M : Type*} [_root_.Finite ι'] [_root_.Finite ι]
    [AddCommGroup M]
    (par : ι' → ι) (s' : ι' → ℤ) (s : ι → ℤ) (P : ι → M)
    (h : ∀ c, ∑ᶠ c' ∈ {c' | par c' = c}, s' c' = s c) :
    ∑ᶠ c', s' c' • P (par c') = ∑ᶠ c, s c • P c := by
  classical
  have := Fintype.ofFinite ι'
  have := Fintype.ofFinite ι
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    ← Finset.sum_fiberwise_of_maps_to (g := par) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← h c, finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _), Finset.sum_smul]
  refine Finset.sum_congr ?_ fun c' hc' => ?_
  · ext c'
    simp
  · rw [show par c' = c by simpa using hc']

namespace Topology.CWComplex

section Count

variable {X : Type u} [TopologicalSpace X] [T2Space X]

/-- **The alternating number of the cells in a closed union of cells.** Let `E` be a closed
subset of a finite CW complex that contains every open cell that it meets. Then the alternating
number of the open cells contained in `E` is the alternating sum of the ranks of the singular
homology groups of `E`; in particular it depends only on the subspace `E`, not on the CW
structure. -/
theorem finsum_mem_openCell_subset [cw : CWComplex (univ : Set X)]
    [fin : Finite (univ : Set X)] (E : Set X) (hE : IsClosed E)
    (hcell : ∀ (n : ℕ) (i : cell (univ : Set X) n),
      (map n i '' ball 0 1 ∩ E).Nonempty → map n i '' ball 0 1 ⊆ E) :
    ∑ᶠ c ∈ {c : Σ n, cell (univ : Set X) n | map c.1 c.2 '' ball 0 1 ⊆ E}, (-1 : ℤ) ^ c.1 =
      ∑ᶠ k : ℕ, (-1 : ℤ) ^ k * (Module.finrank ℤ
        (((singularHomologyFunctor (ModuleCat.{u} ℤ) k).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of E)) : ℤ) := by
  let S : Subcomplex (univ : Set X) :=
    { carrier := E
      I := fun n => {i | map n i '' ball 0 1 ⊆ E}
      closed' := hE
      union' := by
        rw [empty_union]
        refine Subset.antisymm ?_ fun x hx => ?_
        · refine iUnion_subset fun n => iUnion_subset fun j => j.2
        · have hx' : x ∈ ⋃ (n : ℕ) (j : cell (univ : Set X) n), openCell n j := by
            rw [CWComplex.iUnion_openCell_eq_complex]
            exact mem_univ x
          obtain ⟨n, hn⟩ := mem_iUnion.1 hx'
          obtain ⟨j, hj⟩ := mem_iUnion.1 hn
          exact mem_iUnion.2 ⟨n, mem_iUnion.2 ⟨⟨j, hcell n j ⟨x, hj, hx⟩⟩, hj⟩⟩ }
  have h3 : ∑ᶠ k : ℕ, (-1 : ℤ) ^ k * (Module.finrank ℤ
      (((singularHomologyFunctor (ModuleCat.{u} ℤ) k).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of E)) : ℤ) =
      ∑ᶠ c : Σ n, cell (S : Set X) n, (-1 : ℤ) ^ c.1 :=
    (finsum_finrank_singularHomology (S : Set X)).trans
      (finsum_sigma_cell_neg_one_pow (S : Set X)).symm
  rw [h3]
  have hbij : Set.BijOn (fun c : Σ n, cell (S : Set X) n =>
      (⟨c.1, c.2.1⟩ : Σ n, cell (univ : Set X) n)) Set.univ
      {c | map c.1 c.2 '' ball 0 1 ⊆ E} := by
    refine ⟨fun c _ => c.2.2, ?_, ?_⟩
    · rintro ⟨n, i⟩ - ⟨m, j⟩ - h
      obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.1 h
      exact congrArg _ (Subtype.ext (eq_of_heq h2))
    · rintro ⟨n, i⟩ hi
      exact ⟨⟨n, ⟨i, hi⟩⟩, mem_univ _, rfl⟩
  have h4 := finsum_mem_eq_of_bijOn (f := fun c : Σ n, cell (S : Set X) n => (-1 : ℤ) ^ c.1)
    (g := fun c : Σ n, cell (univ : Set X) n => (-1 : ℤ) ^ c.1) _ hbij fun c _ => rfl
  rw [finsum_mem_univ] at h4
  exact h4.symm

/-- **Attaching one cell.** For every cell `(n, i)` of a CW complex there are closed sets
`E₀ ⊆ E₁`, each containing every open cell that it meets, such that `E₁` is the disjoint union
of `E₀` and the open cell: `E₀` is the union of the cells of dimension less than `n`, and `E₁`
is obtained from it by attaching the closed cell. -/
theorem exists_isClosed_union_openCell [cw : CWComplex (univ : Set X)] (n : ℕ)
    (i : cell (univ : Set X) n) :
    ∃ E₀ E₁ : Set X, IsClosed E₀ ∧ IsClosed E₁ ∧
      (∀ (m : ℕ) (j : cell (univ : Set X) m),
        (map m j '' ball 0 1 ∩ E₀).Nonempty → map m j '' ball 0 1 ⊆ E₀) ∧
      (∀ (m : ℕ) (j : cell (univ : Set X) m),
        (map m j '' ball 0 1 ∩ E₁).Nonempty → map m j '' ball 0 1 ⊆ E₁) ∧
      E₁ = E₀ ∪ map n i '' ball 0 1 ∧ Disjoint E₀ (map n i '' ball 0 1) := by
  have hdisj : Disjoint (skeletonLT (univ : Set X) n : Set X) (openCell n i) :=
    RelCWComplex.disjoint_skeletonLT_openCell le_rfl
  have h0 : ∀ (m : ℕ) (j : cell (univ : Set X) m),
      (openCell m j ∩ (skeletonLT (univ : Set X) n : Set X)).Nonempty →
        openCell m j ⊆ (skeletonLT (univ : Set X) n : Set X) := by
    rintro m j ⟨x, hxm, hxn⟩
    rcases lt_or_ge m n with hmn | hnm
    · exact (RelCWComplex.openCell_subset_skeletonLT m j).trans
        (RelCWComplex.skeletonLT_mono (by exact_mod_cast Nat.succ_le_of_lt hmn))
    · exact absurd hxm (Set.disjoint_left.1
        (RelCWComplex.disjoint_skeletonLT_openCell (by exact_mod_cast hnm)) hxn)
  have h1 : (skeletonLT (univ : Set X) n : Set X) ∪ closedCell n i =
      (skeletonLT (univ : Set X) n : Set X) ∪ openCell n i := by
    rw [← RelCWComplex.cellFrontier_union_openCell_eq_closedCell, ← union_assoc,
      union_eq_left.2 (RelCWComplex.cellFrontier_subset_skeletonLT n i)]
  refine ⟨(skeletonLT (univ : Set X) n : Set X),
    (skeletonLT (univ : Set X) n : Set X) ∪ closedCell n i,
    (skeletonLT (univ : Set X) n).closed,
    (skeletonLT (univ : Set X) n).closed.union RelCWComplex.isClosed_closedCell, h0, ?_, h1,
    hdisj⟩
  rintro m j ⟨x, hxm, hx⟩
  rw [h1] at hx ⊢
  rcases hx with hx | hx
  · exact (h0 m j ⟨x, hxm, hx⟩).trans subset_union_left
  · have hne : ¬ Disjoint (openCell m j) (openCell n i) := fun hd =>
      Set.disjoint_left.1 hd hxm hx
    have heq := RelCWComplex.eq_of_not_disjoint_openCell hne
    obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.1 heq
    obtain rfl := eq_of_heq h2
    exact subset_union_right

/-- **The alternating number of the cells of a subdivision inside one open cell.** Let `cw` and
`cw'` be finite CW structures on a space such that every open cell of `cw'` lies in an open
cell of `cw`. Then the open cells of `cw'` contained in an open cell of dimension `n` of `cw`
have the alternating number `(-1) ^ n`: attaching the cell changes the alternating number of
cells by that much for both structures, since for both it is the Euler characteristic. -/
theorem finsum_mem_subdivision_openCell {cw' cw : CWComplex (univ : Set X)}
    {fin' : @RelCWComplex.Finite X _ univ ∅ (@instRelCWComplex X _ univ cw')}
    {fin : @RelCWComplex.Finite X _ univ ∅ (@instRelCWComplex X _ univ cw)}
    (hsub : ∀ (n' : ℕ) (i' : cw'.cell n'), ∃ (n : ℕ) (i : cw.cell n),
      cw'.map n' i' '' ball 0 1 ⊆ cw.map n i '' ball 0 1)
    (n : ℕ) (i : cw.cell n) :
    ∑ᶠ c' ∈ {c' : Σ m, cw'.cell m | cw'.map c'.1 c'.2 '' ball 0 1 ⊆ cw.map n i '' ball 0 1},
      (-1 : ℤ) ^ c'.1 = (-1) ^ n := by
  obtain ⟨E₀, E₁, hE₀, hE₁, hc₀, hc₁, hE, hd⟩ := @exists_isClosed_union_openCell X _ _ cw n i
  have hne : ∀ (m : ℕ) (j : cw.cell m), (cw.map m j '' ball 0 1).Nonempty := fun m j =>
    @RelCWComplex.openCell_nonempty X _ univ ∅ (@instRelCWComplex X _ univ cw) m j
  have hne' : ∀ (m : ℕ) (j : cw'.cell m), (cw'.map m j '' ball 0 1).Nonempty := fun m j =>
    @RelCWComplex.openCell_nonempty X _ univ ∅ (@instRelCWComplex X _ univ cw') m j
  have heq : ∀ (m : ℕ) (j : cw.cell m) (x : X), x ∈ cw.map m j '' ball 0 1 →
      x ∈ cw.map n i '' ball 0 1 → (⟨m, j⟩ : Σ m, cw.cell m) = ⟨n, i⟩ := fun m j x hx hx' =>
    @RelCWComplex.eq_of_not_disjoint_openCell X _ univ ∅ (@instRelCWComplex X _ univ cw) m j n i
      fun hdis => Set.disjoint_left.1 hdis hx hx'
  have hc₀' : ∀ (m : ℕ) (j : cw'.cell m), (cw'.map m j '' ball 0 1 ∩ E₀).Nonempty →
      cw'.map m j '' ball 0 1 ⊆ E₀ := by
    rintro m j ⟨x, hxm, hx⟩
    obtain ⟨k, l, hkl⟩ := hsub m j
    exact hkl.trans (hc₀ k l ⟨x, hkl hxm, hx⟩)
  have hc₁' : ∀ (m : ℕ) (j : cw'.cell m), (cw'.map m j '' ball 0 1 ∩ E₁).Nonempty →
      cw'.map m j '' ball 0 1 ⊆ E₁ := by
    rintro m j ⟨x, hxm, hx⟩
    obtain ⟨k, l, hkl⟩ := hsub m j
    exact hkl.trans (hc₁ k l ⟨x, hkl hxm, hx⟩)
  have hfin : _root_.Finite (Σ m, cw.cell m) :=
    @RelCWComplex.finite_cells_of_finite X _ univ ∅ (@instRelCWComplex X _ univ cw) fin
  have hfin' : _root_.Finite (Σ m, cw'.cell m) :=
    @RelCWComplex.finite_cells_of_finite X _ univ ∅ (@instRelCWComplex X _ univ cw') fin'
  have a₀ : ∑ᶠ c ∈ {c : Σ m, cw.cell m | cw.map c.1 c.2 '' ball 0 1 ⊆ E₀}, (-1 : ℤ) ^ c.1 = _ :=
    @finsum_mem_openCell_subset X _ _ cw fin E₀ hE₀ hc₀
  have a₁ : ∑ᶠ c ∈ {c : Σ m, cw.cell m | cw.map c.1 c.2 '' ball 0 1 ⊆ E₁}, (-1 : ℤ) ^ c.1 = _ :=
    @finsum_mem_openCell_subset X _ _ cw fin E₁ hE₁ hc₁
  have b₀ : ∑ᶠ c ∈ {c : Σ m, cw'.cell m | cw'.map c.1 c.2 '' ball 0 1 ⊆ E₀},
      (-1 : ℤ) ^ c.1 = _ := @finsum_mem_openCell_subset X _ _ cw' fin' E₀ hE₀ hc₀'
  have b₁ : ∑ᶠ c ∈ {c : Σ m, cw'.cell m | cw'.map c.1 c.2 '' ball 0 1 ⊆ E₁},
      (-1 : ℤ) ^ c.1 = _ := @finsum_mem_openCell_subset X _ _ cw' fin' E₁ hE₁ hc₁'
  have hA : {c : Σ m, cw.cell m | cw.map c.1 c.2 '' ball 0 1 ⊆ E₁} =
      {c : Σ m, cw.cell m | cw.map c.1 c.2 '' ball 0 1 ⊆ E₀} ∪ {⟨n, i⟩} := by
    ext c
    constructor
    · intro h
      obtain ⟨x, hx⟩ := hne c.1 c.2
      have hx1 : x ∈ E₁ := h hx
      rw [hE] at hx1
      rcases hx1 with hx0 | hxn
      · exact Or.inl (hc₀ c.1 c.2 ⟨x, hx, hx0⟩)
      · exact Or.inr (heq c.1 c.2 x hx hxn)
    · rintro (h | rfl)
      · exact h.trans (hE ▸ subset_union_left)
      · exact hE ▸ subset_union_right
  have hAd : Disjoint {c : Σ m, cw.cell m | cw.map c.1 c.2 '' ball 0 1 ⊆ E₀}
      {(⟨n, i⟩ : Σ m, cw.cell m)} := by
    rw [Set.disjoint_singleton_right]
    intro h
    obtain ⟨x, hx⟩ := hne n i
    exact Set.disjoint_left.1 hd (h hx) hx
  have hB : {c' : Σ m, cw'.cell m | cw'.map c'.1 c'.2 '' ball 0 1 ⊆ E₁} =
      {c' : Σ m, cw'.cell m | cw'.map c'.1 c'.2 '' ball 0 1 ⊆ E₀} ∪
        {c' : Σ m, cw'.cell m | cw'.map c'.1 c'.2 '' ball 0 1 ⊆ cw.map n i '' ball 0 1} := by
    ext c'
    constructor
    · intro h
      obtain ⟨x, hx⟩ := hne' c'.1 c'.2
      have hx1 : x ∈ E₁ := h hx
      rw [hE] at hx1
      rcases hx1 with hx0 | hxn
      · exact Or.inl (hc₀' c'.1 c'.2 ⟨x, hx, hx0⟩)
      · obtain ⟨k, l, hkl⟩ := hsub c'.1 c'.2
        have h2 := heq k l x (hkl hx) hxn
        obtain ⟨rfl, h3⟩ := Sigma.mk.inj_iff.1 h2
        obtain rfl := eq_of_heq h3
        exact Or.inr hkl
    · rintro (h | h)
      · exact h.trans (hE ▸ subset_union_left)
      · exact h.trans (hE ▸ subset_union_right)
  have hBd : Disjoint {c' : Σ m, cw'.cell m | cw'.map c'.1 c'.2 '' ball 0 1 ⊆ E₀}
      {c' : Σ m, cw'.cell m | cw'.map c'.1 c'.2 '' ball 0 1 ⊆ cw.map n i '' ball 0 1} := by
    rw [Set.disjoint_left]
    intro c' h h'
    obtain ⟨x, hx⟩ := hne' c'.1 c'.2
    exact Set.disjoint_left.1 hd (h hx) (h' hx)
  rw [hA, finsum_mem_union hAd (Set.toFinite _) (Set.toFinite _), finsum_mem_singleton] at a₁
  rw [hB, finsum_mem_union hBd (Set.toFinite _) (Set.toFinite _)] at b₁
  linarith

end Count

end Topology.CWComplex
