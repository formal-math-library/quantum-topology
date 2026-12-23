/-
The boundary of a triangle as a plain one-manifold complex.
-/
import Canon.DefectTQFT.Bord.DefectData
import Canon.Lemmas.DefectTQFT.Bord.Examples.Line

/-!
# The circle of three edges

* `DefectTQFT.Witness.circleComplex`: the boundary of a triangle in the bulk of dimension two,
  with its edges oriented coherently.
* `DefectTQFT.Witness.isModelledAt_circle`: it is modelled on the data of plain manifolds.
-/

noncomputable section

open Finset

namespace DefectTQFT.Witness

open StratifiedComplex

/-- The signs of the edges of the circle, coherently round it. -/
def circleSign (u : Finset ℕ) : ℤˣ := if u = {0, 2} then -1 else 1

/-- The six simplices of the boundary of a triangle. -/
def circleFaces : Finset (Finset ℕ) := {{0}, {1}, {2}, {0, 1}, {1, 2}, {0, 2}}

/-- The boundary of a triangle in the bulk. -/
def circleComplex : StratifiedComplex (bulkLabels.{0} 2) 1 where
  label u := if u ∈ circleFaces then some ⟨Fin.last 2, ⟨⟨⟩, rfl⟩⟩ else none
  label_empty := if_neg (by decide)
  finite_faces := circleFaces.finite_toSet.subset fun u hu => by
    by_contra h
    simp only [Set.mem_ofPred_eq] at hu
    rw [if_neg (mt mem_coe.2 h)] at hu
    simp at hu
  isSome_of_subset s t hs hts ht := by
    have key : ∀ s ∈ circleFaces, ∀ t ∈ s.powerset, t.Nonempty → t ∈ circleFaces := by decide
    have h : s ∈ circleFaces := by
      by_contra h
      rw [if_neg h] at hs
      simp at hs
    rw [if_pos (key s h t (mem_powerset.2 hts) ht)]
    rfl
  card_le s x hx := by
    have key : ∀ s ∈ circleFaces, s.card ≤ 2 := by decide
    split_ifs at hx with h
    obtain rfl := Option.some_inj.1 hx
    simp only [Fin.val_last]
    exact Nat.succ_le_succ (key s h)
  orient := topOrient (fun u => if u ∈ circleFaces
    then some (⟨Fin.last 2, ⟨⟨⟩, rfl⟩⟩ : Σ i, bulkLabels.{0} 2 i) else none) 1 circleSign
  orient_eq_one := topOrient_eq_one _ _ _

theorem mem_circleFaces_of_mem {u : Finset ℕ} (h : u ∈ circleComplex.faces) : u ∈ circleFaces := by
  by_contra hn
  exact absurd (if_neg hn) (Option.isSome_iff_ne_none.1 h)

/-- Each vertex of the circle is modelled. -/
theorem isModelledAt_circle {v : ℕ} (hv : v ∈ circleComplex.vertices) :
    IsModelledAt (DefectData.closed.{0} 2).adjacency circleComplex v := by
  obtain ⟨h0, h2, o0, o2⟩ := joinSphere_pair (L := bulkLabels.{0} 2) ⟨⟨⟩, rfl⟩ 1
    (StratifiedComplex.empty _ _)
  have hv' : v < 3 := by
    have key : ∀ u ∈ circleFaces, ∀ w ∈ u, w < 3 := by decide
    exact key _ (mem_circleFaces_of_mem hv) v (mem_singleton_self v)
  refine ⟨⟨Fin.last 2, ⟨⟨⟩, rfl⟩⟩, 1, if_pos (mem_circleFaces_of_mem hv), by simp,
    Or.inl ⟨rfl, fun h => absurd h (by simp), ?_⟩⟩
  -- the neighbour before `v` goes to `0`, the one after to `2`
  have hvert : ∀ w ∈ (circleComplex.link v).vertices, w < 3 ∧ w ≠ v := fun w hw => by
    obtain ⟨h1, -, h⟩ := mem_faces_link.1 hw
    have key : ∀ u ∈ circleFaces, ∀ w ∈ u, w < 3 := by decide
    exact ⟨key _ (mem_circleFaces_of_mem h) w (mem_insert_of_mem (mem_singleton_self w)),
      fun e => h1 (mem_singleton.2 e.symm)⟩
  have hedge : ∀ a < 3, ∀ b < 3, a ≠ b → insert a ({b} : Finset ℕ) ∈ circleFaces ∧
      circleSign (insert a {b}) * shuffleSign {b} {a} = if b = (a + 1) % 3 then -1 else 1 := by
    decide
  refine equivalent_of_renaming (fun w => if w = (v + 1) % 3 then 0 else 2) (fun a ha b hb h => ?_)
    (fun w hw => ?_) (fun w hw => ?_) fun w hw => ?_
  · have := hvert a ha
    have := hvert b hb
    simp only at h
    split_ifs at h <;> omega
  · obtain ⟨hw3, hwv⟩ := hvert w hw
    rw [label_link_of_mem hw]
    refine Eq.trans ?_ (if_pos (hedge v hv' w hw3 (Ne.symm hwv)).1).symm
    split_ifs
    · exact h0
    · exact h2
  · obtain ⟨hw3, hwv⟩ := hvert w hw
    have htop : circleComplex.IsTop (insert v {w}) :=
      ⟨_, if_pos (hedge v hv' w hw3 (Ne.symm hwv)).1, by
        rw [card_insert_of_notMem (by simpa using Ne.symm hwv), card_singleton]; rfl⟩
    rw [orient_link ((isTop_link hw).2 htop),
      show circleComplex.orient (insert v {w}) = circleSign (insert v {w}) from if_pos htop,
      (hedge v hv' w hw3 (Ne.symm hwv)).2]
    split_ifs
    · exact o0
    · exact o2
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (show ((joinSphere (L := bulkLabels.{0} 2) 2
      ⟨Fin.last 2, ⟨⟨⟩, rfl⟩⟩ 1 (StratifiedComplex.empty _ _)).label {w}).isSome from hw)
    have hw' : w = 0 ∨ w = 2 := eq_zero_or_two_of_label_joinSphere hx
    have hn : ∀ b < 3, b ≠ v → b ∈ (circleComplex.link v).vertices := fun b hb hbv =>
      mem_faces_link.2 ⟨by simpa using Ne.symm hbv, singleton_nonempty b, by
        rw [mem_faces,
          show circleComplex.label _ = _ from if_pos (hedge v hv' b hb (Ne.symm hbv)).1]
        rfl⟩
    rcases hw' with rfl | rfl
    · exact ⟨(v + 1) % 3, hn _ (by omega) (by omega), if_pos rfl⟩
    · exact ⟨(v + 2) % 3, hn _ (by omega) (by omega), if_neg (by omega)⟩

end DefectTQFT.Witness

end
