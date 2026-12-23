import Canon.EulerStructure.Combinatorial
import Canon.Lemmas.SingularHomology.LocalHomology

/-!
# The dimension of the cells of a subdivision

Let `cw'` be a cellular subdivision of a CW structure `cw` on a Hausdorff space, with `cw'`
finite.  An open cell of `cw'` that lies in an open cell of `cw` has at most the dimension of
that cell.

The cells of `cw'` in one open cell of `cw` are finitely many, and one of maximal dimension is
relatively open in that cell.  The two charts then give an open embedding of a ball into a
Euclidean space, and the dimensions agree by invariance of dimension
(`AlgebraicTopology.eq_of_image_ball_subset_image_ball`).

## Main results

* `Topology.CWComplex.exists_isOpen_inter_eq_openCell`: in a finite CW complex, a cell of
  maximal dimension among the cells in a union `A` of open cells is relatively open in `A`.
* `Topology.CWComplex.IsSubdivision.dim_le`: the dimension of a cell of a subdivision is at most
  the dimension of the cell that contains it.
-/

universe u

open Set Metric

namespace Topology.CWComplex

variable {X : Type u} [TopologicalSpace X] [T2Space X]

/-- In a finite CW complex let `A` be a set that contains every open cell that it meets.  An
open cell in `A` whose dimension is maximal among the open cells in `A` is relatively open in
`A`: the other closed cells in `A` are finitely many closed sets that miss it. -/
theorem exists_isOpen_inter_eq_openCell [cw : CWComplex (univ : Set X)]
    [fin : Finite (univ : Set X)] (A : Set X)
    (hcell : ∀ (n : ℕ) (i : cell (univ : Set X) n),
      (map n i '' ball 0 1 ∩ A).Nonempty → map n i '' ball 0 1 ⊆ A)
    (m : ℕ) (j : cell (univ : Set X) m) (hj : map m j '' ball 0 1 ⊆ A)
    (hmax : ∀ (n : ℕ) (i : cell (univ : Set X) n), map n i '' ball 0 1 ⊆ A → n ≤ m) :
    ∃ O : Set X, IsOpen O ∧ O ∩ A = map m j '' ball 0 1 := by
  have hfin : _root_.Finite (Σ n, cell (univ : Set X) n) := RelCWComplex.finite_cells_of_finite
  refine ⟨(⋃ c ∈ {c : Σ n, cell (univ : Set X) n | map c.1 c.2 '' ball 0 1 ⊆ A ∧ c ≠ ⟨m, j⟩},
    closedCell c.1 c.2)ᶜ, ?_, ?_⟩
  · exact ((Set.toFinite _).isClosed_biUnion fun c _ =>
      RelCWComplex.isClosed_closedCell).isOpen_compl
  · ext x
    constructor
    · rintro ⟨hxO, hxA⟩
      have hx' : x ∈ ⋃ (n : ℕ) (i : cell (univ : Set X) n), openCell n i := by
        rw [CWComplex.iUnion_openCell_eq_complex]
        exact mem_univ x
      obtain ⟨n, hn⟩ := mem_iUnion.1 hx'
      obtain ⟨i, hi⟩ := mem_iUnion.1 hn
      by_cases hc : (⟨n, i⟩ : Σ n, cell (univ : Set X) n) = ⟨m, j⟩
      · obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.1 hc
        obtain rfl := eq_of_heq h2
        exact hi
      · exact absurd (mem_iUnion₂.2 ⟨⟨n, i⟩, ⟨hcell n i ⟨x, hi, hxA⟩, hc⟩,
          RelCWComplex.openCell_subset_closedCell n i hi⟩) hxO
    · intro hx
      refine ⟨?_, hj hx⟩
      rw [mem_compl_iff, mem_iUnion₂]
      rintro ⟨⟨n, i⟩, ⟨hiA, hne⟩, hxc⟩
      have hnm : n ≤ m := hmax n i hiA
      rw [← RelCWComplex.cellFrontier_union_openCell_eq_closedCell] at hxc
      rcases hxc with hxf | hxo
      · exact Set.disjoint_left.1 (RelCWComplex.disjoint_skeletonLT_openCell (n := (n : ℕ∞))
          (m := m) (j := j) (by exact_mod_cast hnm))
          (RelCWComplex.cellFrontier_subset_skeletonLT n i hxf) hx
      · exact Set.disjoint_left.1 (RelCWComplex.disjoint_openCell_of_ne hne) hxo hx

/-- **The cells of a subdivision have at most the dimension of the cell that contains them.**
Let `cw'` be a finite CW structure on a Hausdorff space which is a cellular subdivision of the
CW structure `cw`.  If an open cell of `cw'` of dimension `n'` lies in an open cell of `cw` of
dimension `n`, then `n' ≤ n`. -/
theorem IsSubdivision.dim_le {cw' cw : CWComplex (univ : Set X)}
    (fin' : @RelCWComplex.Finite X _ univ ∅ (@instRelCWComplex X _ univ cw'))
    (hsub : IsSubdivision cw' cw) {n' : ℕ} {i' : cw'.cell n'} {n : ℕ} {i : cw.cell n}
    (h : cw'.map n' i' '' ball 0 1 ⊆ cw.map n i '' ball 0 1) : n' ≤ n := by
  -- the open cell of `cw` contains every open cell of `cw'` that it meets
  have hcell' : ∀ (k : ℕ) (l : cw'.cell k),
      (cw'.map k l '' ball 0 1 ∩ cw.map n i '' ball 0 1).Nonempty →
        cw'.map k l '' ball 0 1 ⊆ cw.map n i '' ball 0 1 := by
    rintro k l ⟨x, hx, hxA⟩
    obtain ⟨p, q, hpq⟩ := hsub k l
    have h2 := @RelCWComplex.eq_of_not_disjoint_openCell X _ univ ∅
      (@instRelCWComplex X _ univ cw) p q n i fun hdis => Set.disjoint_left.1 hdis (hpq hx) hxA
    obtain ⟨rfl, h3⟩ := Sigma.mk.inj_iff.1 h2
    obtain rfl := eq_of_heq h3
    exact hpq
  -- a cell of `cw'` of maximal dimension in it is relatively open
  have hfin : _root_.Finite (Σ m, cw'.cell m) :=
    @RelCWComplex.finite_cells_of_finite X _ univ ∅ (@instRelCWComplex X _ univ cw') fin'
  obtain ⟨c, hcA, hcmax⟩ := Set.exists_max_image
    {c : Σ m, cw'.cell m | cw'.map c.1 c.2 '' ball 0 1 ⊆ cw.map n i '' ball 0 1}
    (fun c => c.1) (Set.toFinite _) ⟨⟨n', i'⟩, h⟩
  obtain ⟨O, hO, hOA⟩ := @exists_isOpen_inter_eq_openCell X _ _ cw' fin'
    (cw.map n i '' ball 0 1) hcell' c.1 c.2 hcA fun k l hkl => hcmax ⟨k, l⟩ hkl
  -- so its dimension is that of the cell of `cw`
  have hcn : c.1 = n := AlgebraicTopology.eq_of_image_ball_subset_image_ball
    (cw'.map c.1 c.2) (cw.map n i) (cw'.source_eq c.1 c.2) (cw.source_eq n i)
    (cw'.continuousOn c.1 c.2) ((cw.continuousOn n i).mono ball_subset_closedBall)
    (cw'.continuousOn_symm c.1 c.2) (cw.continuousOn_symm n i) _ O hO hOA hcA subset_rfl
  exact (hcmax ⟨n', i'⟩ h).trans hcn.le

end Topology.CWComplex
