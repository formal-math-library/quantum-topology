/-
The cell decomposition of the square torus.
-/
import Canon.BordismPresentation.StringNet.Decomposition
import Canon.Lemmas.BordismPresentation.StringNet.Cells.SquareTorus

/-!
# The square torus as one square

The decomposition of `BordismPresentation.StringNet.Torus.T` into one vertex, the images of the two
axes and one square.
-/

namespace BordismPresentation.StringNet.Torus

open Set Filter Topology
open scoped Manifold

/-- The decomposition of the torus into one vertex, two edges and one square. -/
noncomputable def decomposition : CellDecomposition orientation map base where
  point _ := proj 0
  arc := arc
  cell _ := proj
  point_injective _ _ _ := Subsingleton.elim _ _
  isPLPath := isPLPath_arc
  arc_flip d t _ := by
    refine proj_eq_iff.2 ?_
    have hneg : ∀ a : Fin 4, dir (map.flip a) = -dir a := fun a => by
      fin_cases a <;> simp [map, CombinatorialMapB.ofTables, dir]
    rw [hneg]
    fin_cases d
    · exact ⟨⟨-1, by simp [dir]; ring⟩, 0, by simp [dir]⟩
    · exact ⟨⟨0, by simp [dir]⟩, -1, by simp [dir]; ring⟩
    · exact ⟨⟨1, by simp [dir]⟩, 0, by simp [dir]⟩
    · exact ⟨⟨0, by simp [dir]⟩, 1, by simp [dir]⟩
  arc_zero d := by simp [arc]
  arc_injOn d a ha b hb h := by
    obtain ⟨⟨m, hm⟩, n, hn⟩ := proj_eq_iff.1 h
    obtain ⟨a0, a1⟩ := ha
    obtain ⟨b0, b1⟩ := hb
    fin_cases d <;> simp [dir] at hm hn <;>
      first
      | linarith [int_eq_zero (r := a - b) (m := m) (by linarith) (by linarith) (by linarith)]
      | linarith [int_eq_zero (r := a - b) (m := n) (by linarith) (by linarith) (by linarith)]
      | linarith [int_eq_zero (r := b - a) (m := m) (by linarith) (by linarith) (by linarith)]
      | linarith [int_eq_zero (r := b - a) (m := n) (by linarith) (by linarith) (by linarith)]
  arc_notMem d t ht := by
    rintro ⟨v, hv⟩
    obtain ⟨⟨m, hm⟩, n, hn⟩ := (proj_eq_iff (z := t • dir d) (w := 0)).1 (Eq.symm hv)
    fin_cases d <;> simp [dir] at hm hn <;>
      first
      | exact ne_int ht.1 ht.2 m (by linarith)
      | exact ne_int ht.1 ht.2 n (by linarith)
      | exact ne_int ht.1 ht.2 (-m) (by push_cast; linarith)
      | exact ne_int ht.1 ht.2 (-n) (by push_cast; linarith)
  arc_disjoint d d' hne t ht t' ht' h := by
    obtain ⟨⟨m, hm⟩, n, hn⟩ := proj_eq_iff.1 h
    fin_cases d <;> fin_cases d' <;> first | exact (hne (by decide)).elim | skip
    all_goals
      simp [dir] at hm hn
      first
      | exact ne_int ht.1 ht.2 m (by linarith)
      | exact ne_int ht.1 ht.2 n (by linarith)
      | exact ne_int ht.1 ht.2 (-m) (by push_cast; linarith)
      | exact ne_int ht.1 ht.2 (-n) (by push_cast; linarith)
  isPLMap_cell _ := by
    refine isPLMap_proj (g := id) continuous_subtype_val fun p => ?_
    exact PL.isAffineSelectionAt_of_eventually_eq_affine (AffineMap.id ℝ ℂ)
      (Eventually.of_forall fun _ => rfl)
  cell_injOn _ := injOn_proj
  cell_positive _ z _ := isPositiveAt_proj (g := id) (a := AffineMap.id ℝ ℂ) (by simp)
    continuousAt_id ∅ (by simp) (Eventually.of_forall fun _ => ⟨_, Or.inl rfl, rfl⟩)
  cell_rim f j t ht := by
    obtain rfl : f = 0 := Subsingleton.elim _ _
    obtain ⟨j, hj⟩ := j
    simp only [walk_base, List.length_cons, List.length_nil] at hj ⊢
    obtain ⟨t0, t1⟩ := ht
    refine proj_eq_iff.2 ?_
    rw [List.get_eq_getElem]
    simp only [walk_base]
    interval_cases j
    · have : rim (((0 : ℕ) + t) / ((4 : ℕ) : ℝ)) = ⟨t, 0⟩ := by
        rw [rim, if_pos (by norm_num; linarith)]
        apply Complex.ext <;> norm_num
        ring
      norm_num at this
      norm_num [this, dir]
      exact ⟨0, by norm_num⟩
    · have : rim (((1 : ℕ) + t) / ((4 : ℕ) : ℝ)) = ⟨1, t⟩ := by
        rw [rim]
        split_ifs <;> apply Complex.ext <;> norm_num at * <;> linarith
      norm_num at this
      norm_num [this, dir, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead,
        Matrix.vecTail]
      exact ⟨⟨1, by norm_num⟩, 0, by norm_num⟩
    · have : rim (((2 : ℕ) + t) / ((4 : ℕ) : ℝ)) = ⟨1 - t, 1⟩ := by
        rw [rim]
        split_ifs <;> apply Complex.ext <;> norm_num at * <;> linarith
      norm_num at this
      norm_num [this, dir, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead,
        Matrix.vecTail]
      exact ⟨1, by norm_num⟩
    · have : rim (((3 : ℕ) + t) / ((4 : ℕ) : ℝ)) = ⟨0, 1 - t⟩ := by
        rw [rim]
        split_ifs <;> apply Complex.ext <;> norm_num at * <;> linarith
      norm_num at this
      norm_num [this, dir, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead,
        Matrix.vecTail]
      exact ⟨⟨0, by norm_num⟩, 1, by norm_num⟩
  cell_notMem f z hz := by
    rintro (⟨v, hv⟩ | h)
    · exact proj_ne hz (Or.inl Complex.zero_re) (Eq.symm hv)
    · obtain ⟨d, t, -, h⟩ := mem_iUnion.1 h
      exact proj_ne hz (smul_dir_axis d t) (Eq.symm h)
  cell_disjoint f f' h := absurd (Subsingleton.elim f f') h
  cover x := by
    obtain ⟨z, rfl⟩ := surjective_proj x
    have hz : proj z = proj ⟨Int.fract z.re, Int.fract z.im⟩ := proj_eq_iff.2
      ⟨⟨⌊z.re⌋, Int.self_sub_fract _⟩, ⌊z.im⌋, Int.self_sub_fract _⟩
    rw [hz]
    rcases (Int.fract_nonneg z.re).eq_or_lt with hx | hx
    · refine Or.inl (Or.inr (mem_iUnion.2 ⟨1, Int.fract z.im,
        ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, congrArg proj ?_⟩))
      apply Complex.ext <;> simp [dir, ← hx]
    rcases (Int.fract_nonneg z.im).eq_or_lt with hy | hy
    · refine Or.inl (Or.inr (mem_iUnion.2 ⟨0, Int.fract z.re,
        ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, congrArg proj ?_⟩))
      apply Complex.ext <;> simp [dir, ← hy]
    exact Or.inr (mem_iUnion.2 ⟨0, _, ⟨⟨hx, Int.fract_lt_one _⟩, hy, Int.fract_lt_one _⟩, rfl⟩)

end BordismPresentation.StringNet.Torus
