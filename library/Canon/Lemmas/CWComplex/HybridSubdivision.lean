/-
The intermediate CW structures between a CW structure and a cellular subdivision.
-/
import Mathlib.Topology.CWComplex.Classical.Finite
import Mathlib.Data.Finite.Sum

/-!
# Intermediate structures between a CW structure and a subdivision

Let `cw` and `cw'` be finite CW structures on a Hausdorff space `X` such that every open cell
of `cw'` lies in an open cell of `cw`, of at least the same dimension.  For every `k` there is a
finite CW structure on `X` whose cells are the cells of `cw'` inside the open cells of `cw` of
dimension less than `k`, together with the cells of `cw` of dimension at least `k`, each with
its own characteristic map.  For `k = 0` it has the cells of `cw`, for large `k` those of `cw'`,
and from `k` to `k + 1` only the cells of dimension `k` of `cw` are subdivided.  This cuts a
cellular subdivision into steps in each of which the cells of one dimension are subdivided.

## Main definitions

* `Topology.CWComplex.subdivisionParent`: the cell of `cw` whose open cell contains a given open
  cell of `cw'`.
* `Topology.CWComplex.HybridCell`, `Topology.CWComplex.hybridMap`: the cells of the `k`-th
  intermediate structure and their characteristic maps.
* `Topology.CWComplex.hybrid`: the `k`-th intermediate structure, a CW structure on `X`.
* `Topology.CWComplex.hybridSucc`: the cells of dimension other than `k` of the `k`-th
  structure, as cells of the next one.
* `Topology.CWComplex.hybridZeroEquiv`, `Topology.CWComplex.hybridTopEquiv`: the cells of the
  first and of the last intermediate structure.

## Main results

* `Topology.CWComplex.finite_hybrid`: the intermediate structures are finite.
* `Topology.CWComplex.hybridCell_succ_cases`: a cell of the `(k + 1)`-st structure is a cell of
  the `k`-th one of dimension other than `k`, or lies in an open cell of dimension `k` of `cw`
  and has dimension at most `k`.
-/

open Set Metric

namespace Topology.CWComplex

universe u

section Points

variable {X : Type u} [TopologicalSpace X]

/-- Every point of a CW complex lies in an open cell. -/
theorem exists_mem_image_ball (cw : CWComplex (univ : Set X)) (y : X) :
    ∃ (m : ℕ) (j : cw.cell m), y ∈ cw.map m j '' ball 0 1 := by
  have h := @CWComplex.iUnion_openCell_eq_complex X _ univ cw
  have hy : y ∈ ⋃ (n : ℕ) (j : cw.cell n), cw.map n j '' ball 0 1 := h.symm ▸ mem_univ y
  obtain ⟨m, hm⟩ := mem_iUnion.1 hy
  obtain ⟨j, hj⟩ := mem_iUnion.1 hm
  exact ⟨m, j, hj⟩

/-- A point lies in at most one open cell. -/
theorem eq_of_mem_image_ball (cw : CWComplex (univ : Set X)) {c d : Σ n, cw.cell n} {y : X}
    (hc : y ∈ cw.map c.1 c.2 '' ball 0 1) (hd : y ∈ cw.map d.1 d.2 '' ball 0 1) : c = d := by
  by_contra hne
  have hdj := @RelCWComplex.disjoint_openCell_of_ne X _ univ ∅
    (@instRelCWComplex X _ univ cw) c.1 d.1 c.2 d.2 hne
  exact disjoint_left.1 hdj hc hd

/-- Every point of the frontier of a cell lies in an open cell of smaller dimension. -/
theorem exists_mem_image_ball_of_mem_image_sphere (cw : CWComplex (univ : Set X)) {n : ℕ}
    (i : cw.cell n) {y : X} (hy : y ∈ cw.map n i '' sphere 0 1) :
    ∃ m < n, ∃ j : cw.cell m, y ∈ cw.map m j '' ball 0 1 := by
  obtain ⟨I, hI⟩ := @CWComplex.cellFrontier_subset_finite_openCell X _ univ cw n i
  obtain ⟨m, hm⟩ := mem_iUnion.1 (hI hy)
  obtain ⟨hmn, hm⟩ := mem_iUnion.1 hm
  obtain ⟨j, hj⟩ := mem_iUnion.1 hm
  obtain ⟨-, hj⟩ := mem_iUnion.1 hj
  exact ⟨m, hmn, j, hj⟩

/-- Every point of a closed cell lies in an open cell of at most the same dimension. -/
theorem exists_mem_image_ball_of_mem_image_closedBall (cw : CWComplex (univ : Set X)) {n : ℕ}
    (i : cw.cell n) {y : X} (hy : y ∈ cw.map n i '' closedBall 0 1) :
    ∃ m ≤ n, ∃ j : cw.cell m, y ∈ cw.map m j '' ball 0 1 := by
  obtain ⟨x, hx, rfl⟩ := hy
  rcases (mem_closedBall_zero_iff.1 hx).lt_or_eq with h | h
  · exact ⟨n, le_rfl, i, x, mem_ball_zero_iff.2 h, rfl⟩
  · obtain ⟨m, hm, j, hj⟩ := exists_mem_image_ball_of_mem_image_sphere cw i
      (mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 h))
    exact ⟨m, hm.le, j, hj⟩

end Points

section Hybrid

variable {X : Type u} [TopologicalSpace X] (cw' cw : CWComplex (univ : Set X))
  (hsub : ∀ (n' : ℕ) (i' : cw'.cell n'), ∃ (n : ℕ) (i : cw.cell n),
    cw'.map n' i' '' ball 0 1 ⊆ cw.map n i '' ball 0 1)

/-- The cell of the CW structure `cw` whose open cell contains a given open cell of the
subdivision `cw'`. -/
noncomputable def subdivisionParent (c' : Σ n, cw'.cell n) : Σ n, cw.cell n :=
  ⟨(hsub c'.1 c'.2).choose, (hsub c'.1 c'.2).choose_spec.choose⟩

/-- An open cell of the subdivision lies in the open cell of its parent. -/
theorem image_ball_subset_subdivisionParent (c' : Σ n, cw'.cell n) :
    cw'.map c'.1 c'.2 '' ball 0 1 ⊆
      cw.map (subdivisionParent cw' cw hsub c').1 (subdivisionParent cw' cw hsub c').2 ''
        ball 0 1 :=
  (hsub c'.1 c'.2).choose_spec.choose_spec

/-- The parent of a cell of the subdivision is the cell whose open cell meets its open cell. -/
theorem subdivisionParent_eq_of_mem {c' : Σ n, cw'.cell n} {c : Σ n, cw.cell n} {y : X}
    (hy' : y ∈ cw'.map c'.1 c'.2 '' ball 0 1) (hy : y ∈ cw.map c.1 c.2 '' ball 0 1) :
    subdivisionParent cw' cw hsub c' = c :=
  eq_of_mem_image_ball cw (image_ball_subset_subdivisionParent cw' cw hsub c' hy') hy

/-- A closed cell of the subdivision lies in the closed cell of its parent. -/
theorem image_closedBall_subset_subdivisionParent [T2Space X] (c' : Σ n, cw'.cell n) :
    cw'.map c'.1 c'.2 '' closedBall 0 1 ⊆
      cw.map (subdivisionParent cw' cw hsub c').1 (subdivisionParent cw' cw hsub c').2 ''
        closedBall 0 1 := by
  have h1 := @RelCWComplex.closure_openCell_eq_closedCell X _ univ ∅
    (@instRelCWComplex X _ univ cw') _ c'.1 c'.2
  have h2 := @RelCWComplex.closure_openCell_eq_closedCell X _ univ ∅
    (@instRelCWComplex X _ univ cw) _ (subdivisionParent cw' cw hsub c').1
      (subdivisionParent cw' cw hsub c').2
  exact h1.symm.subset.trans
    ((closure_mono (image_ball_subset_subdivisionParent cw' cw hsub c')).trans h2.subset)

/-- The cells of dimension `n` of the `k`-th intermediate structure between `cw` and its
subdivision `cw'`: the cells of `cw'` inside open cells of `cw` of dimension less than `k`, and
the cells of `cw` of dimension at least `k`. -/
def HybridCell (k n : ℕ) : Type u :=
  {i' : cw'.cell n // (subdivisionParent cw' cw hsub ⟨n, i'⟩).1 < k} ⊕ {_i : cw.cell n // k ≤ n}

/-- The characteristic maps of the `k`-th intermediate structure: those of `cw'` and of `cw`. -/
def hybridMap (k n : ℕ) (c : HybridCell cw' cw hsub k n) : PartialEquiv (Fin n → ℝ) X :=
  Sum.elim (fun i' => cw'.map n i'.1) (fun i => cw.map n i.1) c

/-- A point lies in the open cell of at most one cell of an intermediate structure. -/
theorem hybridCell_eq_of_mem (k : ℕ) {c d : Σ n, HybridCell cw' cw hsub k n} {y : X}
    (hc : y ∈ hybridMap cw' cw hsub k c.1 c.2 '' ball 0 1)
    (hd : y ∈ hybridMap cw' cw hsub k d.1 d.2 '' ball 0 1) : c = d := by
  obtain ⟨n, i' | i⟩ := c <;> obtain ⟨m, j' | j⟩ := d
  · have h := eq_of_mem_image_ball cw' (c := ⟨n, i'.1⟩) (d := ⟨m, j'.1⟩) hc hd
    obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.1 h
    rw [Subtype.ext (eq_of_heq h2)]
  · have h := subdivisionParent_eq_of_mem cw' cw hsub (c' := ⟨n, i'.1⟩) (c := ⟨m, j.1⟩) hc hd
    have h1 := i'.2
    rw [h] at h1
    exact absurd j.2 (not_le.2 h1)
  · have h := subdivisionParent_eq_of_mem cw' cw hsub (c' := ⟨m, j'.1⟩) (c := ⟨n, i.1⟩) hd hc
    have h1 := j'.2
    rw [h] at h1
    exact absurd i.2 (not_le.2 h1)
  · have h := eq_of_mem_image_ball cw (c := ⟨n, i.1⟩) (d := ⟨m, j.1⟩) hc hd
    obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.1 h
    rw [Subtype.ext (eq_of_heq h2)]

/-- A point of an open cell of `cw` of dimension `m` lies in the open cell of a cell of the
`k`-th intermediate structure, of dimension at most `m`. -/
theorem exists_hybridCell_of_mem
    (hdim : ∀ (n' : ℕ) (i' : cw'.cell n') (n : ℕ) (i : cw.cell n),
      cw'.map n' i' '' ball 0 1 ⊆ cw.map n i '' ball 0 1 → n' ≤ n)
    (k : ℕ) {m : ℕ} (j : cw.cell m) {y : X} (hy : y ∈ cw.map m j '' ball 0 1) :
    ∃ m' ≤ m, ∃ c : HybridCell cw' cw hsub k m', y ∈ hybridMap cw' cw hsub k m' c '' ball 0 1 := by
  by_cases hk : k ≤ m
  · exact ⟨m, le_rfl, Sum.inr ⟨j, hk⟩, hy⟩
  · obtain ⟨m', j', hj'⟩ := exists_mem_image_ball cw' y
    have hpar := subdivisionParent_eq_of_mem cw' cw hsub (c' := ⟨m', j'⟩) (c := ⟨m, j⟩) hj' hy
    have hsubset := image_ball_subset_subdivisionParent cw' cw hsub ⟨m', j'⟩
    rw [hpar] at hsubset
    exact ⟨m', hdim m' j' m j hsubset, Sum.inl ⟨j', by rw [hpar]; exact not_le.1 hk⟩, hj'⟩

/-- The frontier of a cell of an intermediate structure lies in the closed cells of smaller
dimension. -/
theorem mapsTo_hybridMap [T2Space X]
    (hdim : ∀ (n' : ℕ) (i' : cw'.cell n') (n : ℕ) (i : cw.cell n),
      cw'.map n' i' '' ball 0 1 ⊆ cw.map n i '' ball 0 1 → n' ≤ n)
    (k n : ℕ) (c : HybridCell cw' cw hsub k n) :
    MapsTo (hybridMap cw' cw hsub k n c) (sphere 0 1)
      (⋃ (m < n) (j : HybridCell cw' cw hsub k m),
        hybridMap cw' cw hsub k m j '' closedBall 0 1) := by
  intro x hx
  obtain i' | i := c
  · -- a cell of the subdivision: its frontier lies in cells of the subdivision with lower parents
    have hy : cw'.map n i'.1 x ∈ cw'.map n i'.1 '' sphere 0 1 := mem_image_of_mem _ hx
    obtain ⟨m, hmn, j, hj⟩ := exists_mem_image_ball_of_mem_image_sphere cw' i'.1 hy
    have hcl : cw'.map n i'.1 x ∈ cw.map (subdivisionParent cw' cw hsub ⟨n, i'.1⟩).1
        (subdivisionParent cw' cw hsub ⟨n, i'.1⟩).2 '' closedBall 0 1 :=
      image_closedBall_subset_subdivisionParent cw' cw hsub ⟨n, i'.1⟩
        (mem_image_of_mem _ (sphere_subset_closedBall hx))
    obtain ⟨d, hd, j₂, hj₂⟩ := exists_mem_image_ball_of_mem_image_closedBall cw _ hcl
    have hpar := subdivisionParent_eq_of_mem cw' cw hsub (c' := ⟨m, j⟩) (c := ⟨d, j₂⟩) hj hj₂
    refine mem_iUnion₂.2 ⟨m, hmn, mem_iUnion.2 ⟨Sum.inl ⟨j, ?_⟩, ?_⟩⟩
    · rw [hpar]
      exact lt_of_le_of_lt hd i'.2
    · exact image_mono ball_subset_closedBall hj
  · -- a cell of `cw`: its frontier lies in cells of `cw` of smaller dimension
    have hy : cw.map n i.1 x ∈ cw.map n i.1 '' sphere 0 1 := mem_image_of_mem _ hx
    obtain ⟨m, hmn, j, hj⟩ := exists_mem_image_ball_of_mem_image_sphere cw i.1 hy
    obtain ⟨m', hm', c, hc⟩ := exists_hybridCell_of_mem cw' cw hsub hdim k j hj
    exact mem_iUnion₂.2 ⟨m', lt_of_le_of_lt hm' hmn, mem_iUnion.2
      ⟨c, image_mono ball_subset_closedBall hc⟩⟩

/-- The closed cells of an intermediate structure cover the space. -/
theorem iUnion_hybridMap_image_closedBall
    (hdim : ∀ (n' : ℕ) (i' : cw'.cell n') (n : ℕ) (i : cw.cell n),
      cw'.map n' i' '' ball 0 1 ⊆ cw.map n i '' ball 0 1 → n' ≤ n) (k : ℕ) :
    ⋃ (n : ℕ) (j : HybridCell cw' cw hsub k n), hybridMap cw' cw hsub k n j '' closedBall 0 1 =
      univ := by
  refine eq_univ_of_forall fun y => ?_
  obtain ⟨m, j, hj⟩ := exists_mem_image_ball cw y
  obtain ⟨m', -, c, hc⟩ := exists_hybridCell_of_mem cw' cw hsub hdim k j hj
  exact mem_iUnion.2 ⟨m', mem_iUnion.2 ⟨c, image_mono ball_subset_closedBall hc⟩⟩

/-- **The intermediate CW structures between a CW structure and a cellular subdivision.** Let
`cw'` be a finite CW structure on `X` each of whose open cells lies in an open cell of the
finite CW structure `cw`, of at least the same dimension. The `k`-th intermediate structure has
the cells of `cw'` inside the open cells of `cw` of dimension less than `k`, and the cells of
`cw` of dimension at least `k`, with their characteristic maps. -/
@[reducible] noncomputable def hybrid [T2Space X]
    (fin' : @Finite X _ univ ∅ (@instRelCWComplex X _ univ cw'))
    (fin : @Finite X _ univ ∅ (@instRelCWComplex X _ univ cw))
    (hdim : ∀ (n' : ℕ) (i' : cw'.cell n') (n : ℕ) (i : cw.cell n),
      cw'.map n' i' '' ball 0 1 ⊆ cw.map n i '' ball 0 1 → n' ≤ n)
    (k : ℕ) : CWComplex (univ : Set X) :=
  CWComplex.mkFinite (univ : Set X) (HybridCell cw' cw hsub k) (hybridMap cw' cw hsub k)
    ((fin'.eventually_isEmpty_cell.and fin.eventually_isEmpty_cell).mono fun n h =>
      ⟨fun c => c.elim (fun i' => h.1.false i'.1) (fun i => h.2.false i.1)⟩)
    (fun n => by
      have h1 : _root_.Finite (cw'.cell n) := fin'.finite_cell n
      have h2 : _root_.Finite (cw.cell n) := fin.finite_cell n
      exact (inferInstance : _root_.Finite
        ({i' : cw'.cell n // (subdivisionParent cw' cw hsub ⟨n, i'⟩).1 < k} ⊕
          {_i : cw.cell n // k ≤ n})))
    (fun n c => c.rec (fun i' => cw'.source_eq n i'.1) (fun i => cw.source_eq n i.1))
    (fun n c => c.rec (fun i' => cw'.continuousOn n i'.1) (fun i => cw.continuousOn n i.1))
    (fun n c => c.rec (fun i' => cw'.continuousOn_symm n i'.1)
      (fun i => cw.continuousOn_symm n i.1))
    (fun _ _ _ _ hne => disjoint_left.2 fun _ hc hd =>
      hne (hybridCell_eq_of_mem cw' cw hsub k hc hd))
    (mapsTo_hybridMap cw' cw hsub hdim k)
    (iUnion_hybridMap_image_closedBall cw' cw hsub hdim k)

/-- The intermediate structures are finite. -/
theorem finite_hybrid [T2Space X]
    (fin' : @Finite X _ univ ∅ (@instRelCWComplex X _ univ cw'))
    (fin : @Finite X _ univ ∅ (@instRelCWComplex X _ univ cw))
    (hdim : ∀ (n' : ℕ) (i' : cw'.cell n') (n : ℕ) (i : cw.cell n),
      cw'.map n' i' '' ball 0 1 ⊆ cw.map n i '' ball 0 1 → n' ≤ n)
    (k : ℕ) :
    @Finite X _ univ ∅ (@instRelCWComplex X _ univ (hybrid cw' cw hsub fin' fin hdim k)) :=
  CWComplex.finite_mkFinite (univ : Set X) (HybridCell cw' cw hsub k) (hybridMap cw' cw hsub k)
    _ _ _ _ _ _ _ _

/-- The cells of dimension other than `k` of the `k`-th intermediate structure are cells of the
next one. -/
def hybridSucc (k n : ℕ) (hn : n ≠ k) :
    HybridCell cw' cw hsub k n → HybridCell cw' cw hsub (k + 1) n
  | Sum.inl i' => Sum.inl ⟨i'.1, Nat.lt_succ_of_lt i'.2⟩
  | Sum.inr i => Sum.inr ⟨i.1, Nat.succ_le_of_lt (lt_of_le_of_ne i.2 (Ne.symm hn))⟩

/-- Distinct cells of the `k`-th intermediate structure are distinct cells of the next one. -/
theorem hybridSucc_injective (k n : ℕ) (hn : n ≠ k) :
    Function.Injective (hybridSucc cw' cw hsub k n hn) := by
  rintro (i' | i) (j' | j) h
  · simp only [hybridSucc] at h
    have h1 : i'.1 = j'.1 := Subtype.mk.inj (Sum.inl.inj h)
    exact congrArg Sum.inl (Subtype.ext h1)
  · exact absurd h (by simp [hybridSucc])
  · exact absurd h (by simp [hybridSucc])
  · simp only [hybridSucc] at h
    have h1 : i.1 = j.1 := Subtype.mk.inj (Sum.inr.inj h)
    exact congrArg Sum.inr (Subtype.ext h1)

/-- A cell of the `k`-th intermediate structure has the same characteristic map in the next
one. -/
theorem hybridMap_hybridSucc (k n : ℕ) (hn : n ≠ k) (c : HybridCell cw' cw hsub k n) :
    hybridMap cw' cw hsub (k + 1) n (hybridSucc cw' cw hsub k n hn c) =
      hybridMap cw' cw hsub k n c := by
  obtain i' | i := c <;> rfl

/-- **The elementary step.** A cell of the `(k + 1)`-st intermediate structure either is a cell
of the `k`-th one, of dimension other than `k`, or has dimension at most `k` and lies in an open
cell of dimension `k` of the `k`-th one, a cell of the first structure. -/
theorem hybridCell_succ_cases
    (hdim : ∀ (n' : ℕ) (i' : cw'.cell n') (n : ℕ) (i : cw.cell n),
      cw'.map n' i' '' ball 0 1 ⊆ cw.map n i '' ball 0 1 → n' ≤ n)
    (k n : ℕ) (c : HybridCell cw' cw hsub (k + 1) n) :
    (∃ (hn : n ≠ k) (d : HybridCell cw' cw hsub k n), hybridSucc cw' cw hsub k n hn d = c) ∨
    (n ≤ k ∧ (∀ (hn : n ≠ k) (d : HybridCell cw' cw hsub k n),
        hybridSucc cw' cw hsub k n hn d ≠ c) ∧
      ∃ i : cw.cell k, hybridMap cw' cw hsub (k + 1) n c '' ball 0 1 ⊆
        hybridMap cw' cw hsub k k (Sum.inr ⟨i, le_rfl⟩) '' ball 0 1) := by
  obtain i' | i := c
  · have hle : n ≤ (subdivisionParent cw' cw hsub ⟨n, i'.1⟩).1 :=
      hdim n i'.1 _ _ (image_ball_subset_subdivisionParent cw' cw hsub ⟨n, i'.1⟩)
    rcases (Nat.lt_succ_iff.1 i'.2).lt_or_eq with h | h
    · exact Or.inl ⟨(lt_of_le_of_lt hle h).ne, Sum.inl ⟨i'.1, h⟩, rfl⟩
    · refine Or.inr ⟨h ▸ hle, ?_, ?_⟩
      · rintro hn (j' | j) hj
        · have h1 : j'.1 = i'.1 := congrArg Subtype.val (Sum.inl.inj hj)
          have h2 := j'.2
          rw [h1, h] at h2
          exact lt_irrefl _ h2
        · exact absurd hj (by simp [hybridSucc])
      · have hs := image_ball_subset_subdivisionParent cw' cw hsub ⟨n, i'.1⟩
        revert hs
        generalize subdivisionParent cw' cw hsub ⟨n, i'.1⟩ = q at h
        obtain ⟨d, j⟩ := q
        obtain rfl : d = k := h
        exact fun hs => ⟨j, hs⟩
  · exact Or.inl ⟨(Nat.lt_of_succ_le i.2).ne', Sum.inr ⟨i.1, (Nat.le_succ k).trans i.2⟩, rfl⟩

/-- The intermediate structure for `k = 0` has the cells of the first structure. -/
def hybridZeroEquiv (n : ℕ) : cw.cell n ≃ HybridCell cw' cw hsub 0 n where
  toFun i := Sum.inr ⟨i, Nat.zero_le n⟩
  invFun c := c.elim (fun i' => absurd i'.2 (Nat.not_lt_zero _)) fun i => i.1
  left_inv _ := rfl
  right_inv c := by
    obtain i' | i := c
    · exact absurd i'.2 (Nat.not_lt_zero _)
    · rfl

/-- The intermediate structure for `k` above the dimensions of the cells of the first structure
has the cells of the subdivision. -/
def hybridTopEquiv (k : ℕ) (hk : ∀ n, k ≤ n → IsEmpty (cw.cell n)) (n : ℕ) :
    cw'.cell n ≃ HybridCell cw' cw hsub k n where
  toFun i' := Sum.inl ⟨i', not_le.1 fun h =>
    (hk _ h).false (subdivisionParent cw' cw hsub ⟨n, i'⟩).2⟩
  invFun c := c.elim (fun i' => i'.1) fun i => ((hk n i.2).false i.1).elim
  left_inv _ := rfl
  right_inv c := by
    obtain i' | i := c
    · rfl
    · exact ((hk n i.2).false i.1).elim

end Hybrid

end Topology.CWComplex
