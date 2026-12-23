import Canon.Lemmas.CWComplex.CellularBasis
import Canon.Lemmas.SingularHomology.Basic
import Canon.Lemmas.SingularHomology.Pair
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Topology.CWComplex.Classical.Finite
import Canon.Lemmas.SingularHomology.SphereHomology
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite

section

/-
The Euler-Poincare formula for finite CW complexes.
-/

/-!
# The Euler–Poincaré formula for finite CW complexes

For a CW complex `C` with finitely many cells, the alternating sum of the ranks of its singular
homology groups is the alternating sum of its numbers of cells:
`∑ (-1)^k rank H_k(C) = ∑ (-1)^n #(n-cells)`.  The homology groups are finitely generated, and
they vanish above the dimension of `C`.

The proof goes up the skeleta.  The relative homology of the skeleton of the cells of dimension
at most `n` modulo the previous skeleton is free on the `n`-cells and concentrated in degree `n`
(`Topology.RelCWComplex.relativeHomology_skeletonLT_succ`), and the exact sequence of the pair
compares the alternating sums of ranks of the two skeleta.  No comparison of cellular with
singular homology is used.

## Main results

* `Module.finrank_add_eq_of_exact`: ranks in an exact sequence `0 → A → F → B → Q → 0` of
  modules over a noetherian domain.
* `Topology.CWComplex.homology_skeletonLT`: the homology of the skeleta.
* `Topology.CWComplex.finite_homology`, `Topology.CWComplex.subsingleton_homology_of_isEmpty_cell`:
  finite generation, and vanishing above the dimension.
* `Topology.CWComplex.finsum_finrank_homology`: the Euler–Poincaré formula, with coefficients in
  a noetherian domain.
* `Topology.CWComplex.finsum_finrank_singularHomology`,
  `Topology.CWComplex.finsum_finrank_singularHomology_univ`: the formula for Mathlib's singular
  homology with integer coefficients, for a CW complex `C` in a space and for a space with a
  CW structure.
* `Topology.CWComplex.finsum_sigma_cell_neg_one_pow`: the alternating number of cells as a sum
  of signs over all cells.
-/

open CategoryTheory Limits Set Metric AlgebraicTopology

universe u v

namespace Module

variable {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R]

/-- **Ranks in an exact sequence of four modules.**  For an exact sequence
`0 → A → F → B → Q → 0` of modules over a noetherian domain with `F` and `B` finitely
generated, the modules `A` and `Q` are finitely generated and
`rank A + rank B = rank F + rank Q`. -/
theorem finrank_add_eq_of_exact {A F B Q : Type u} [AddCommGroup A] [Module R A]
    [AddCommGroup F] [Module R F] [AddCommGroup B] [Module R B] [AddCommGroup Q] [Module R Q]
    [Module.Finite R F] [Module.Finite R B] (j : A →ₗ[R] F) (d : F →ₗ[R] B) (i : B →ₗ[R] Q)
    (hj : Function.Injective j) (hjd : LinearMap.range j = LinearMap.ker d)
    (hdi : LinearMap.range d = LinearMap.ker i) (hi : Function.Surjective i) :
    Module.Finite R A ∧ Module.Finite R Q ∧
      Module.finrank R A + Module.finrank R B = Module.finrank R F + Module.finrank R Q := by
  have hA : Module.Finite R A := Module.Finite.of_injective j hj
  have hQ : Module.Finite R Q := Module.Finite.of_surjective i hi
  refine ⟨hA, hQ, ?_⟩
  have h1 : Module.finrank R A = Module.finrank R (LinearMap.ker d) := by
    rw [← hjd]
    exact (LinearEquiv.ofInjective j hj).finrank_eq
  have h2 : Module.finrank R (LinearMap.range d) + Module.finrank R (LinearMap.ker d) =
      Module.finrank R F := by
    rw [← d.quotKerEquivRange.finrank_eq]
    exact Submodule.finrank_quotient_add_finrank (LinearMap.ker d)
  have h3 : Module.finrank R Q + Module.finrank R (LinearMap.range d) = Module.finrank R B := by
    rw [← (i.quotKerEquivOfSurjective hi).finrank_eq, hdi]
    exact Submodule.finrank_quotient_add_finrank (LinearMap.ker i)
  omega

end Module

namespace Topology.CWComplex

variable (R : Type v) [CommRing R] [IsDomain R] [IsNoetherianRing R]
variable {X : Type u} [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C]
  [RelCWComplex.FiniteType C]

/-- The step from the skeleton of the cells of dimension less than `n` to the next one, for the
homology of the skeleta of a CW complex with finitely many cells in each dimension: if the
homology of the smaller skeleton is finitely generated and vanishes from degree `n` on, then the
homology of the next skeleton is finitely generated, vanishes from degree `n + 1` on, and its
alternating sum of ranks is that of the smaller skeleton plus `(-1) ^ n` times the number of
`n`-cells. -/
theorem homology_skeletonLT_succ (n : ℕ)
    (hfin : ∀ k, Module.Finite R
      ((singularChainComplexB R (skeletonLT C (n : ℕ∞) : Set X)).homology k))
    (hzero : ∀ k, n ≤ k → Subsingleton
      ((singularChainComplexB R (skeletonLT C (n : ℕ∞) : Set X)).homology k)) :
    (∀ k, Module.Finite R
      ((singularChainComplexB R (skeletonLT C ((n : ℕ∞) + 1) : Set X)).homology k)) ∧
    (∀ k, n + 1 ≤ k → Subsingleton
      ((singularChainComplexB R (skeletonLT C ((n : ℕ∞) + 1) : Set X)).homology k)) ∧
    ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * (Module.finrank R
        ((singularChainComplexB R (skeletonLT C ((n : ℕ∞) + 1) : Set X)).homology k) : ℤ) =
      ∑ k ∈ Finset.range n, (-1 : ℤ) ^ k * (Module.finrank R
        ((singularChainComplexB R (skeletonLT C (n : ℕ∞) : Set X)).homology k) : ℤ) +
      (-1 : ℤ) ^ n * (Nat.card (cell C n) : ℤ) := by
  have hsub : (skeletonLT C (n : ℕ∞) : Set X) ⊆ skeletonLT C ((n : ℕ∞) + 1) :=
    RelCWComplex.skeletonLT_mono (by exact_mod_cast Nat.le_succ n)
  obtain ⟨hz, b, -⟩ := RelCWComplex.relativeHomology_skeletonLT_succ R C n
  have hzs : ∀ k, k ≠ n → Subsingleton (relativeHomology R
      (skeletonLT C ((n : ℕ∞) + 1) : Set X) (skeletonLT C (n : ℕ∞) : Set X) hsub k) :=
    fun k hk => ModuleCat.isZero_iff_subsingleton.1 (hz k hk)
  have hcell : _root_.Finite (cell C n) := RelCWComplex.FiniteType.finite_cell n
  have hFfin : Module.Finite R (relativeHomology R
      (skeletonLT C ((n : ℕ∞) + 1) : Set X) (skeletonLT C (n : ℕ∞) : Set X) hsub n) :=
    Module.Finite.of_basis b
  have hFrank : Module.finrank R (relativeHomology R
      (skeletonLT C ((n : ℕ∞) + 1) : Set X) (skeletonLT C (n : ℕ∞) : Set X) hsub n) =
      Nat.card (cell C n) := Module.finrank_eq_nat_card_basis b
  -- the inclusion is bijective on homology away from the degrees `n - 1` and `n`
  have hbij : ∀ k, k ≠ n → k + 1 ≠ n → Function.Bijective
      (inclusionHomologyMap R (skeletonLT C ((n : ℕ∞) + 1) : Set X)
        (skeletonLT C (n : ℕ∞) : Set X) hsub k).hom := by
    intro k hk hk1
    have := hzs k hk
    have := hzs (k + 1) hk1
    refine ⟨(injective_iff_map_eq_zero _).2 fun y hy => ?_, fun x => ?_⟩
    · obtain ⟨z, rfl⟩ := (relativeHomology.inclusionHomologyMap_eq_zero_iff R _ _ hsub k y).1 hy
      rw [Subsingleton.elim z 0, map_zero]
    · exact (relativeHomology.fromAbsolute_eq_zero_iff R _ _ hsub k x).1
        (Subsingleton.elim _ _)
  -- the map to the relative homology is injective in degree `n`
  have hinj : Function.Injective
      (relativeHomology.fromAbsolute R (skeletonLT C ((n : ℕ∞) + 1) : Set X)
        (skeletonLT C (n : ℕ∞) : Set X) hsub n).hom := by
    have := hzero n le_rfl
    refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    obtain ⟨y, rfl⟩ := (relativeHomology.fromAbsolute_eq_zero_iff R _ _ hsub n x).1 hx
    rw [Subsingleton.elim y 0, map_zero]
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · -- the skeleton of the cells of dimension less than `0` is empty
    have hB : (skeletonLT C ((0 : ℕ) : ℕ∞) : Set X) = ∅ := by
      rw [Nat.cast_zero]
      exact CWComplex.skeletonLT_zero_eq_empty
    have hBe : IsEmpty ↥(skeletonLT C ((0 : ℕ) : ℕ∞) : Set X) := Set.isEmpty_coe_sort.2 hB
    have hj : ∀ k, Function.Bijective (relativeHomology.fromAbsolute R
        (skeletonLT C (((0 : ℕ) : ℕ∞) + 1) : Set X) (skeletonLT C ((0 : ℕ) : ℕ∞) : Set X)
        hsub k).hom := fun k => relativeHomology.bijective_fromAbsolute_of_isEmpty R hsub k
    refine ⟨fun k => ?_, fun k hk => ?_, ?_⟩
    · rcases eq_or_ne k 0 with rfl | hk
      · exact Module.Finite.equiv (LinearEquiv.ofBijective _ (hj 0)).symm
      · have := hzs k hk
        exact Module.Finite.equiv (LinearEquiv.ofBijective _ (hj k)).symm
    · have := hzs k (by omega)
      exact (hj k).1.subsingleton
    · rw [Finset.sum_range_one, Finset.sum_range_zero, zero_add,
        (LinearEquiv.ofBijective _ (hj 0)).finrank_eq, hFrank]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    have hFm := hzs m (by omega)
    have hBfin := hfin m
    obtain ⟨hA1, hA0, hrank⟩ := Module.finrank_add_eq_of_exact (R := R)
      (relativeHomology.fromAbsolute R (skeletonLT C (((m + 1 : ℕ) : ℕ∞) + 1) : Set X)
        (skeletonLT C ((m + 1 : ℕ) : ℕ∞) : Set X) hsub (m + 1)).hom
      (relativeHomology.boundary R (skeletonLT C (((m + 1 : ℕ) : ℕ∞) + 1) : Set X)
        (skeletonLT C ((m + 1 : ℕ) : ℕ∞) : Set X) hsub m).hom
      (inclusionHomologyMap R (skeletonLT C (((m + 1 : ℕ) : ℕ∞) + 1) : Set X)
        (skeletonLT C ((m + 1 : ℕ) : ℕ∞) : Set X) hsub m).hom
      hinj
      (Submodule.ext fun z => LinearMap.mem_range.trans
        ((relativeHomology.boundary_eq_zero_iff R _ _ hsub m z).symm.trans
          LinearMap.mem_ker.symm))
      (Submodule.ext fun y => LinearMap.mem_range.trans
        ((relativeHomology.inclusionHomologyMap_eq_zero_iff R _ _ hsub m y).symm.trans
          LinearMap.mem_ker.symm))
      (fun x => (relativeHomology.fromAbsolute_eq_zero_iff R _ _ hsub m x).1
        (Subsingleton.elim _ _))
    refine ⟨fun k => ?_, fun k hk => ?_, ?_⟩
    · rcases eq_or_ne k (m + 1) with rfl | hk
      · exact hA1
      · rcases eq_or_ne k m with rfl | hk'
        · exact hA0
        · have := hfin k
          exact Module.Finite.equiv (LinearEquiv.ofBijective _ (hbij k hk (by omega)))
    · have := hzero k (by omega)
      exact (hbij k (by omega) (by omega)).2.subsingleton
    · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ _ m, hFrank] at *
      have hS : ∑ k ∈ Finset.range m, (-1 : ℤ) ^ k * (Module.finrank R
          ((singularChainComplexB R (skeletonLT C (((m + 1 : ℕ) : ℕ∞) + 1) : Set X)).homology k) :
            ℤ) = ∑ k ∈ Finset.range m, (-1 : ℤ) ^ k * (Module.finrank R
          ((singularChainComplexB R (skeletonLT C ((m + 1 : ℕ) : ℕ∞) : Set X)).homology k) :
            ℤ) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkm := Finset.mem_range.1 hk
        rw [(LinearEquiv.ofBijective _ (hbij k (by omega) (by omega))).finrank_eq]
      have hrank' : (Module.finrank R ((singularChainComplexB R
          (skeletonLT C (((m + 1 : ℕ) : ℕ∞) + 1) : Set X)).homology (m + 1)) : ℤ) +
          (Module.finrank R ((singularChainComplexB R
            (skeletonLT C ((m + 1 : ℕ) : ℕ∞) : Set X)).homology m) : ℤ) =
          (Nat.card (cell C (m + 1)) : ℤ) + (Module.finrank R ((singularChainComplexB R
            (skeletonLT C (((m + 1 : ℕ) : ℕ∞) + 1) : Set X)).homology m) : ℤ) := by
        exact_mod_cast hrank
      rw [pow_succ]
      linear_combination hS - (-1 : ℤ) ^ m * hrank'

/-- **The homology of the skeleta of a CW complex with finitely many cells in each dimension.**
The singular homology of the skeleton of the cells of dimension less than `n` is finitely
generated in every degree, vanishes from degree `n` on, and the alternating sum of its ranks is
the alternating sum of the numbers of cells of dimension less than `n`. -/
theorem homology_skeletonLT (n : ℕ) :
    (∀ k, Module.Finite R
      ((singularChainComplexB R (skeletonLT C (n : ℕ∞) : Set X)).homology k)) ∧
    (∀ k, n ≤ k → Subsingleton
      ((singularChainComplexB R (skeletonLT C (n : ℕ∞) : Set X)).homology k)) ∧
    ∑ k ∈ Finset.range n, (-1 : ℤ) ^ k * (Module.finrank R
        ((singularChainComplexB R (skeletonLT C (n : ℕ∞) : Set X)).homology k) : ℤ) =
      ∑ j ∈ Finset.range n, (-1 : ℤ) ^ j * (Nat.card (cell C j) : ℤ) := by
  induction n with
  | zero =>
    have hB : (skeletonLT C ((0 : ℕ) : ℕ∞) : Set X) = ∅ := by
      rw [Nat.cast_zero]
      exact CWComplex.skeletonLT_zero_eq_empty
    have hBe : IsEmpty ↥(skeletonLT C ((0 : ℕ) : ℕ∞) : Set X) := Set.isEmpty_coe_sort.2 hB
    have hsub : ∀ k, Subsingleton
        ((singularChainComplexB R (skeletonLT C ((0 : ℕ) : ℕ∞) : Set X)).homology k) := fun k =>
      ModuleCat.isZero_iff_subsingleton.1 (ShortComplex.isZero_homology_of_isZero_X₂ _
        (isZero_singularChainComplexFunctor_X_of_isEmpty _
          (TopCat.of ↥(skeletonLT C ((0 : ℕ) : ℕ∞) : Set X)) k))
    refine ⟨fun k => ?_, fun k _ => hsub k, ?_⟩
    · have := hsub k
      infer_instance
    · rw [Finset.sum_range_zero, Finset.sum_range_zero]
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    obtain ⟨h1', h2', h3'⟩ := homology_skeletonLT_succ R C n h1 h2
    rw [Nat.cast_succ]
    exact ⟨h1', h2', by rw [h3', h3, Finset.sum_range_succ]⟩

omit [RelCWComplex.FiniteType C] in
/-- A CW complex without cells of dimension `n` or more is its skeleton of the cells of dimension
less than `n`. -/
theorem skeletonLT_eq_of_isEmpty_cell (n : ℕ) (hn : ∀ j, n ≤ j → IsEmpty (cell C j)) :
    (skeletonLT C (n : ℕ∞) : Set X) = C := by
  refine Set.Subset.antisymm (skeletonLT C (n : ℕ∞)).subset_complex fun x hx => ?_
  rw [← CWComplex.iUnion_openCell_eq_complex (C := C)] at hx
  obtain ⟨m, j, hxj⟩ := Set.mem_iUnion₂.1 hx
  have hm : m < n := by
    by_contra hmn
    exact (hn m (not_lt.1 hmn)).elim j
  exact CWComplex.mem_skeletonLT_iff.2 ⟨m, by exact_mod_cast hm, j, hxj⟩

/-- The singular homology of a CW complex with finitely many cells, with coefficients in a
noetherian domain, is finitely generated in every degree. -/
theorem finite_homology [RelCWComplex.FiniteDimensional C] (k : ℕ) :
    Module.Finite R ((singularChainComplexB R C).homology k) := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    (RelCWComplex.FiniteDimensional.eventually_isEmpty_cell (C := C) (D := ∅))
  have h := (homology_skeletonLT R C N).1
  rw [skeletonLT_eq_of_isEmpty_cell C N hN] at h
  exact h k

/-- The singular homology of a CW complex vanishes in the degrees in and above which it has no
cells. -/
theorem subsingleton_homology_of_isEmpty_cell (k : ℕ) (hk : ∀ j, k ≤ j → IsEmpty (cell C j)) :
    Subsingleton ((singularChainComplexB R C).homology k) := by
  have h := (homology_skeletonLT R C k).2.1
  rw [skeletonLT_eq_of_isEmpty_cell C k hk] at h
  exact h k le_rfl

/-- **The Euler–Poincaré formula for a finite CW complex.**  The alternating sum of the ranks
of the singular homology modules of a CW complex with finitely many cells, with coefficients in
a noetherian domain, is the alternating sum of its numbers of cells. -/
theorem finsum_finrank_homology [RelCWComplex.FiniteDimensional C] :
    ∑ᶠ k : ℕ, (-1 : ℤ) ^ k * (Module.finrank R ((singularChainComplexB R C).homology k) : ℤ) =
      ∑ᶠ n : ℕ, (-1 : ℤ) ^ n * (Nat.card (cell C n) : ℤ) := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    (RelCWComplex.FiniteDimensional.eventually_isEmpty_cell (C := C) (D := ∅))
  have h := (homology_skeletonLT R C N).2.2
  rw [skeletonLT_eq_of_isEmpty_cell C N hN] at h
  rw [finsum_eq_sum_of_support_subset (s := Finset.range N), h,
    finsum_eq_sum_of_support_subset (s := Finset.range N)]
  · intro n hn
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra hnN
    have := hN n (not_lt.1 hnN)
    refine hn ?_
    beta_reduce
    rw [Nat.card_of_isEmpty, Nat.cast_zero, mul_zero]
  · intro k hk
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra hkN
    have := subsingleton_homology_of_isEmpty_cell R C k fun j hj =>
      hN j (le_trans (not_lt.1 hkN) hj)
    refine hk ?_
    beta_reduce
    rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero]

section Count

variable {X : Type u} [TopologicalSpace X] (C : Set X) [CWComplex C] [RelCWComplex.Finite C]

/-- The alternating number of cells of a finite CW complex, as a sum over all cells of the signs
`(-1) ^ dim`. -/
theorem finsum_sigma_cell_neg_one_pow :
    ∑ᶠ c : Σ n, cell C n, (-1 : ℤ) ^ c.1 =
      ∑ᶠ n : ℕ, (-1 : ℤ) ^ n * (Nat.card (cell C n) : ℤ) := by
  classical
  have hfin : _root_.Finite (Σ n, cell C n) := RelCWComplex.finite_cells_of_finite
  let _ : Fintype (Σ n, cell C n) := Fintype.ofFinite _
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    (RelCWComplex.FiniteDimensional.eventually_isEmpty_cell (C := C) (D := ∅))
  have hmem : ∀ c ∈ (Finset.univ : Finset (Σ n, cell C n)), c.1 ∈ Finset.range N := by
    intro c _
    rw [Finset.mem_range]
    by_contra hc
    exact (hN c.1 (not_lt.1 hc)).elim c.2
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_support_subset (s := Finset.range N),
    ← Finset.sum_fiberwise_of_maps_to hmem]
  · refine Finset.sum_congr rfl fun n _ => ?_
    have h1 : ∀ c ∈ Finset.univ.filter (fun c : Σ n, cell C n => c.1 = n),
        (-1 : ℤ) ^ c.1 = (-1 : ℤ) ^ n := fun c hc => by rw [(Finset.mem_filter.1 hc).2]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_comm,
      ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
      Nat.card_congr (Equiv.sigmaSubtype n)]
  · intro n hn
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra hnN
    have := hN n (not_lt.1 hnN)
    refine hn ?_
    beta_reduce
    rw [Nat.card_of_isEmpty, Nat.cast_zero, mul_zero]

end Count

section Integral

variable {X : Type u} [TopologicalSpace X] [T2Space X]

/-- **The Euler–Poincaré formula**, for Mathlib's singular homology with integer coefficients:
the alternating sum of the ranks of the homology groups of a CW complex `C` with finitely many
cells is the alternating sum of its numbers of cells. -/
theorem finsum_finrank_singularHomology (C : Set X) [CWComplex C] [RelCWComplex.Finite C] :
    ∑ᶠ k : ℕ, (-1 : ℤ) ^ k * (Module.finrank ℤ
        (((singularHomologyFunctor (ModuleCat.{u} ℤ) k).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of C)) : ℤ) =
      ∑ᶠ n : ℕ, (-1 : ℤ) ^ n * (Nat.card (cell C n) : ℤ) :=
  finsum_finrank_homology ℤ C

/-- The homology groups of a CW complex `C` with finitely many cells in each dimension vanish in
the degrees in and above which `C` has no cells, for Mathlib's singular homology with integer
coefficients. -/
theorem subsingleton_singularHomology_of_isEmpty_cell (C : Set X) [CWComplex C]
    [RelCWComplex.FiniteType C] (k : ℕ) (hk : ∀ j, k ≤ j → IsEmpty (cell C j)) :
    Subsingleton (((singularHomologyFunctor (ModuleCat.{u} ℤ) k).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of C)) :=
  subsingleton_homology_of_isEmpty_cell ℤ C k hk

/-- **The Euler–Poincaré formula** for a space `X` with a finite CW structure: the alternating
sum of the ranks of its singular homology groups is the alternating sum of its numbers of
cells. -/
theorem finsum_finrank_singularHomology_univ [CWComplex (univ : Set X)]
    [RelCWComplex.Finite (univ : Set X)] :
    ∑ᶠ k : ℕ, (-1 : ℤ) ^ k * (Module.finrank ℤ
        (((singularHomologyFunctor (ModuleCat.{u} ℤ) k).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) : ℤ) =
      ∑ᶠ n : ℕ, (-1 : ℤ) ^ n * (Nat.card (cell (univ : Set X) n) : ℤ) := by
  rw [← finsum_finrank_singularHomology (univ : Set X)]
  refine finsum_congr fun k => ?_
  rw [(singularHomologyLinearEquivOfHomeomorph (ModuleCat.of ℤ (ULift.{u} ℤ)) k
    (Homeomorph.Set.univ X)).finrank_eq]

/-- The singular homology groups of a space `X` with a CW structure with finitely many cells in
each dimension vanish in the degrees in and above which there are no cells. -/
theorem subsingleton_singularHomology_univ_of_isEmpty_cell [CWComplex (univ : Set X)]
    [RelCWComplex.FiniteType (univ : Set X)] (k : ℕ)
    (hk : ∀ j, k ≤ j → IsEmpty (cell (univ : Set X) j)) :
    Subsingleton (((singularHomologyFunctor (ModuleCat.{u} ℤ) k).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) :=
  have := subsingleton_singularHomology_of_isEmpty_cell (univ : Set X) k hk
  (singularHomologyLinearEquivOfHomeomorph (ModuleCat.of ℤ (ULift.{u} ℤ)) k
    (Homeomorph.Set.univ X)).symm.injective.subsingleton

end Integral

end Topology.CWComplex


end

section

/-!
# Ranks of the homology of spheres

The ranks of the singular homology modules of the spheres
`S^d = Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1` with coefficients in a module that is
free of rank one, stated for Mathlib's singular homology functor:

* `AlgebraicTopology.finrank_singularHomology_sphere_succ`: for `S^(d+1)` the rank is `1` in
  degrees `0` and `d + 1` and `0` in all other degrees;
* `AlgebraicTopology.finrank_singularHomology_sphere_zero`: for the two-point sphere `S^0` the
  rank is `2` in degree `0` and `0` in all other degrees.
-/

universe v t

namespace AlgebraicTopology

section Rank

variable {R : Type v} [Ring R] [StrongRankCondition R] {M : ModuleCat.{t} R}

/-- The ranks of the homology modules of the sphere `S^(d+1)` with coefficients in a module that
is free of rank one: `1` in degrees `0` and `d + 1`, and `0` otherwise. -/
theorem finrank_singularHomology_sphere_succ (e : M ≃ₗ[R] R) (d k : ℕ) :
    Module.finrank R (((singularHomologyFunctor (ModuleCat.{t} R) k).obj M).obj
      (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1 + 1))) 1)))
      = if k = 0 ∨ k = d + 1 then 1 else 0 := by
  by_cases hk : k = 0 ∨ k = d + 1
  · rw [if_pos hk]
    rcases hk with rfl | rfl
    · obtain ⟨f⟩ := nonempty_singularHomology_zero_sphere_linearEquiv M (Nat.succ_ne_zero d)
      rw [(f.trans e).finrank_eq, Module.finrank_self]
    · obtain ⟨f⟩ := nonempty_singularHomology_sphere_linearEquiv M (Nat.succ_ne_zero d)
      rw [(f.trans e).finrank_eq, Module.finrank_self]
  · rw [if_neg hk]
    rw [not_or] at hk
    have := subsingleton_singularHomology_sphere (M := M) hk.1 hk.2
    have := nontrivial_of_invariantBasisNumber R
    exact Module.finrank_zero_of_subsingleton

/-- The ranks of the homology modules of the two-point sphere `S^0` with coefficients in a
module that is free of rank one: `2` in degree `0`, and `0` otherwise. -/
theorem finrank_singularHomology_sphere_zero (e : M ≃ₗ[R] R) (k : ℕ) :
    Module.finrank R (((singularHomologyFunctor (ModuleCat.{t} R) k).obj M).obj
      (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1)))
      = if k = 0 then 2 else 0 := by
  by_cases hk : k = 0
  · subst hk
    rw [if_pos rfl]
    obtain ⟨f⟩ := nonempty_singularHomology_zero_sphere_zero_linearEquiv M
    rw [(f.trans (e.prodCongr e)).finrank_eq, Module.finrank_prod, Module.finrank_self]
  · rw [if_neg hk]
    have := subsingleton_singularHomology_sphere (M := M) (d := 0) hk hk
    have := nontrivial_of_invariantBasisNumber R
    exact Module.finrank_zero_of_subsingleton

end Rank

end AlgebraicTopology


end
