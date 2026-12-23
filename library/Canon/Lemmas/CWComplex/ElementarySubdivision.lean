/-
Cellular subdivisions as sequences of subdivisions of the cells of one dimension.
-/
import Canon.Lemmas.CWComplex.HybridSubdivision

/-!
# Elementary subdivisions

A CW structure `cw'` on a space `X` is an elementary subdivision at `k` of a CW structure `cw`
when the cells of `cw` of dimension other than `k` are cells of `cw'`, with the same
characteristic maps, and every other cell of `cw'` has dimension at most `k` and lies in an open
cell of dimension `k` of `cw`.  A cellular subdivision of finite CW structures in which no cell
lies in a cell of smaller dimension is reached by finitely many elementary subdivisions, so a
property of finite CW structures that passes to elementary subdivisions passes to it.

## Main definitions

* `Topology.CWComplex.IsElementarySubdivision`: elementary subdivisions.

## Main results

* `Topology.CWComplex.IsElementarySubdivision.skeletonLT_subset`: the skeleta of a CW structure
  lie in the skeleta of an elementary subdivision.
* `Topology.CWComplex.induction_elementary`: induction along elementary subdivisions.
-/

open Set Metric

namespace Topology.CWComplex

universe u

variable {X : Type u} [TopologicalSpace X]

/-- The CW structure `cw'` is an elementary subdivision at `k` of the CW structure `cw`: the
cells of `cw` of dimension other than `k` are cells of `cw'`, with the same characteristic maps,
and every other cell of `cw'` has dimension at most `k` and its open cell lies in an open cell
of dimension `k` of `cw`. -/
def IsElementarySubdivision (k : ℕ) (cw' cw : CWComplex (univ : Set X)) : Prop :=
  ∃ u : ∀ n, n ≠ k → cw.cell n → cw'.cell n,
    (∀ n hn, Function.Injective (u n hn)) ∧ (∀ n hn i, cw'.map n (u n hn i) = cw.map n i) ∧
    ∀ (n' : ℕ) (j : cw'.cell n'), (∃ (hn : n' ≠ k) (i : cw.cell n'), j = u n' hn i) ∨
      (n' ≤ k ∧ ∃ i : cw.cell k, cw'.map n' j '' ball 0 1 ⊆ cw.map k i '' ball 0 1)

variable [T2Space X]

/-- The skeleta of a CW structure lie in the skeleta of an elementary subdivision: the union of
the cells of dimension less than `n` of `cw` lies in the union of the cells of dimension less
than `n` of `cw'`. -/
theorem IsElementarySubdivision.skeletonLT_subset {k : ℕ} {cw' cw : CWComplex (univ : Set X)}
    (h : IsElementarySubdivision k cw' cw) (n : ℕ) :
    (@RelCWComplex.skeletonLT X _ _ univ ∅ (@instRelCWComplex X _ univ cw) n : Set X) ⊆
      @RelCWComplex.skeletonLT X _ _ univ ∅ (@instRelCWComplex X _ univ cw') n := by
  obtain ⟨u, -, hmap, hcases⟩ := h
  rw [← @CWComplex.iUnion_openCell_eq_skeletonLT X _ univ _ cw n,
    ← @CWComplex.iUnion_openCell_eq_skeletonLT X _ univ _ cw' n]
  intro x hx
  obtain ⟨m, hx⟩ := mem_iUnion.1 hx
  obtain ⟨hm, hx⟩ := mem_iUnion.1 hx
  obtain ⟨i, hx⟩ := mem_iUnion.1 hx
  obtain ⟨n', j, hj⟩ := exists_mem_image_ball cw' x
  rcases hcases n' j with ⟨hn, i₂, rfl⟩ | ⟨hle, -⟩
  · -- the point lies in a cell that the two structures share
    rw [hmap] at hj
    have h1 := eq_of_mem_image_ball cw (c := ⟨m, i⟩) (d := ⟨n', i₂⟩) hx hj
    obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.1 h1
    exact mem_iUnion.2 ⟨m, mem_iUnion.2 ⟨hm, mem_iUnion.2 ⟨u m hn i₂, by
      change x ∈ cw'.map m (u m hn i₂) '' ball 0 1
      rw [hmap]
      exact hj⟩⟩⟩
  · by_cases hmk : m = k
    · -- the point lies in a new cell, of dimension at most `k`
      subst hmk
      exact mem_iUnion.2 ⟨n', mem_iUnion.2 ⟨lt_of_le_of_lt (by exact_mod_cast hle) hm,
        mem_iUnion.2 ⟨j, hj⟩⟩⟩
    · exact mem_iUnion.2 ⟨m, mem_iUnion.2 ⟨hm, mem_iUnion.2 ⟨u m hmk i, by
        change x ∈ cw'.map m (u m hmk i) '' ball 0 1
        rw [hmap]
        exact hx⟩⟩⟩

variable (cw' cw : CWComplex (univ : Set X))
  (hsub : ∀ (n' : ℕ) (i' : cw'.cell n'), ∃ (n : ℕ) (i : cw.cell n),
    cw'.map n' i' '' ball 0 1 ⊆ cw.map n i '' ball 0 1)
  (fin' : @Finite X _ univ ∅ (@instRelCWComplex X _ univ cw'))
  (fin : @Finite X _ univ ∅ (@instRelCWComplex X _ univ cw))
  (hdim : ∀ (n' : ℕ) (i' : cw'.cell n') (n : ℕ) (i : cw.cell n),
    cw'.map n' i' '' ball 0 1 ⊆ cw.map n i '' ball 0 1 → n' ≤ n)

/-- The intermediate structure for `k = 0` is an elementary subdivision of the first structure,
in which no cell is subdivided. -/
theorem isElementarySubdivision_hybrid_zero :
    IsElementarySubdivision 0 (hybrid cw' cw hsub fin' fin hdim 0) cw := by
  refine ⟨fun n _ i => hybridZeroEquiv cw' cw hsub n i,
    fun n _ => (hybridZeroEquiv cw' cw hsub n).injective, fun n _ i => rfl, fun n' j => ?_⟩
  by_cases hn : n' = 0
  · subst hn
    exact Or.inr ⟨le_rfl, (hybridZeroEquiv cw' cw hsub 0).symm j, by
      conv_lhs => rw [← (hybridZeroEquiv cw' cw hsub 0).apply_symm_apply j]
      exact subset_rfl⟩
  · exact Or.inl ⟨hn, (hybridZeroEquiv cw' cw hsub n').symm j,
      ((hybridZeroEquiv cw' cw hsub n').apply_symm_apply j).symm⟩

/-- Each intermediate structure is an elementary subdivision of the one before. -/
theorem isElementarySubdivision_hybrid_succ (k : ℕ) :
    IsElementarySubdivision k (hybrid cw' cw hsub fin' fin hdim (k + 1))
      (hybrid cw' cw hsub fin' fin hdim k) := by
  refine ⟨fun n hn c => hybridSucc cw' cw hsub k n hn c,
    fun n hn => hybridSucc_injective cw' cw hsub k n hn,
    fun n hn c => hybridMap_hybridSucc cw' cw hsub k n hn c, fun n' j => ?_⟩
  rcases hybridCell_succ_cases cw' cw hsub hdim k n' j with ⟨hn, d, hd⟩ | ⟨hle, -, i, hi⟩
  · exact Or.inl ⟨hn, d, hd.symm⟩
  · exact Or.inr ⟨hle, Sum.inr ⟨i, le_rfl⟩, hi⟩

/-- The subdivision is an elementary subdivision of the intermediate structure for `k` above the
dimensions of the cells of the first structure, in which no cell is subdivided. -/
theorem isElementarySubdivision_hybrid_top (k : ℕ) (hk : ∀ n, k ≤ n → IsEmpty (cw.cell n)) :
    IsElementarySubdivision k cw' (hybrid cw' cw hsub fin' fin hdim k) := by
  refine ⟨fun n _ c => (hybridTopEquiv cw' cw hsub k hk n).symm c,
    fun n _ => (hybridTopEquiv cw' cw hsub k hk n).symm.injective, fun n _ c => ?_, fun n' j => ?_⟩
  · conv_rhs => rw [← (hybridTopEquiv cw' cw hsub k hk n).apply_symm_apply c]
    rfl
  · by_cases hn : n' = k
    · subst hn
      exact ((hk _ (hdim n' j _ _ (image_ball_subset_subdivisionParent cw' cw hsub ⟨n', j⟩))).false
        (subdivisionParent cw' cw hsub ⟨n', j⟩).2).elim
    · exact Or.inl ⟨hn, hybridTopEquiv cw' cw hsub k hk n' j,
        ((hybridTopEquiv cw' cw hsub k hk n').symm_apply_apply j).symm⟩

/-- **Induction along elementary subdivisions.** Let `cw` and `cw'` be finite CW structures on
a Hausdorff space such that every open cell of `cw'` lies in an open cell of `cw`, and in none
of smaller dimension.  A property of finite CW structures on the space that holds for `cw` and
passes to elementary subdivisions holds for `cw'`. -/
theorem induction_elementary {cw' cw : CWComplex (univ : Set X)}
    (fin' : @Finite X _ univ ∅ (@instRelCWComplex X _ univ cw'))
    (fin : @Finite X _ univ ∅ (@instRelCWComplex X _ univ cw))
    (hsub : ∀ (n' : ℕ) (i' : cw'.cell n'), ∃ (n : ℕ) (i : cw.cell n),
      cw'.map n' i' '' ball 0 1 ⊆ cw.map n i '' ball 0 1)
    (hdim : ∀ (n' : ℕ) (i' : cw'.cell n') (n : ℕ) (i : cw.cell n),
      cw'.map n' i' '' ball 0 1 ⊆ cw.map n i '' ball 0 1 → n' ≤ n)
    (Q : ∀ Z : CWComplex (univ : Set X),
      @Finite X _ univ ∅ (@instRelCWComplex X _ univ Z) → Prop)
    (h0 : Q cw fin)
    (hstep : ∀ (Z Z' : CWComplex (univ : Set X))
      (finZ : @Finite X _ univ ∅ (@instRelCWComplex X _ univ Z))
      (finZ' : @Finite X _ univ ∅ (@instRelCWComplex X _ univ Z')) (k : ℕ),
      IsElementarySubdivision k Z' Z → Q Z finZ → Q Z' finZ') :
    Q cw' fin' := by
  have hall : ∀ k, Q (hybrid cw' cw hsub fin' fin hdim k)
      (finite_hybrid cw' cw hsub fin' fin hdim k) := by
    intro k
    induction k with
    | zero =>
      exact hstep cw _ fin _ 0 (isElementarySubdivision_hybrid_zero cw' cw hsub fin' fin hdim) h0
    | succ k ih =>
      exact hstep _ _ _ _ k (isElementarySubdivision_hybrid_succ cw' cw hsub fin' fin hdim k) ih
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.1 fin.eventually_isEmpty_cell
  exact hstep _ cw' _ fin' T (isElementarySubdivision_hybrid_top cw' cw hsub fin' fin hdim T hT)
    (hall T)

end Topology.CWComplex
