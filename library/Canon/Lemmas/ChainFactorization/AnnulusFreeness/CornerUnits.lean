/-
The units at the corners of a generator.
-/
import Canon.Lemmas.ChainFactorization.AnnulusFreeness.GenGlue
import Canon.Lemmas.ChainFactorization.AnnulusFreeness.UnitLaws

/-!
# Units at the corners of a word

The chains of open parts with a unit at a corner other than the first are the composites with the
units of the generator, and an earlier unit is neither a later one nor the interval into which
that one is merged.

* `ChainFactorization.CellList.unitSlot_src_eq_tgt`: a unit sits between equal branes.
* `ChainFactorization.CellList.unitSlot_ne_mergeSlot`: an earlier unit is no successor of a later.
* `ChainFactorization.CellList.unitCells_le_span`: the chains with units.
-/

universe w u

namespace ChainFactorization.CellList

variable {K : Type w} [CommRing K] {L : Type u} {d : ℤ} {α β : OpenClosedBoundary L}
  {w : Fin β.numClosed → List L}

/-- A unit sits between equal branes. -/
theorem unitSlot_src_eq_tgt (j : Fin (unitCorners w).length) :
    (cutBoundary β w).src (unitSlot w j) = (cutBoundary β w).tgt (unitSlot w j) := by
  have h := ((mem_unitCorners w).1 (List.get_mem (unitCorners w) j)).2
  simpa using h

/-- The corner after one has the corner before it. -/
theorem prevCorner_nextCorner {n : ℕ} (k : Fin n) : prevCorner (nextCorner k) = k :=
  (finRotate n).symm_apply_apply k

/-- The interval into which a unit is merged starts at its brane. -/
theorem mergeSlot_src (j : Fin (unitCorners w).length) :
    (cutBoundary β w).src (mergeSlot w j) = (cutBoundary β w).tgt (unitSlot w j) := by
  simp [prevCorner_nextCorner]

/-- The units are listed without repetition. -/
theorem nodup_unitCorners : (unitCorners w).Nodup := by
  refine List.nodup_flatMap.2 ⟨fun c _ => ?_, (List.nodup_finRange _).imp
    fun {a b} hab x hx hx' => ?_⟩
  · exact ((List.nodup_finRange _).filter _).map fun x y h => eq_of_heq (Sigma.mk.inj h).2
  · obtain ⟨k, -, rfl⟩ := List.mem_map.1 hx
    obtain ⟨k', -, e⟩ := List.mem_map.1 hx'
    exact hab (congrArg Sigma.fst e).symm

/-- Different units sit at different intervals. -/
theorem unitSlot_injective : Function.Injective (unitSlot w) := fun _ _ h =>
  nodup_unitCorners.get_inj_iff.1 (Sum.inr.inj ((cutSlot β w).injective h))

/-- The order of the units. -/
theorem unitCorners_pairwise :
    (unitCorners w).Pairwise fun z z' => z.1 < z'.1 ∨ z.1 = z'.1 ∧ z.2.val < z'.2.val := by
  refine List.pairwise_flatMap.2 ⟨fun c _ => ?_, (List.pairwise_lt_finRange _).imp ?_⟩
  · rw [List.pairwise_map]
    exact ((List.pairwise_lt_finRange _).filter _).imp fun h => Or.inr ⟨rfl, h⟩
  · intro a b hab x hx y hy
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hx
    obtain ⟨k', -, rfl⟩ := List.mem_map.1 hy
    exact Or.inl hab

/-- Only the first corner comes after a later one. -/
theorem nextCorner_eq_zero {n : ℕ} {k : Fin n} (h : (nextCorner k).val < k.val) :
    (nextCorner k).val = 0 := by
  cases n with
  | zero => exact k.elim0
  | succ n =>
    simp only [nextCorner, finRotate_apply, Fin.val_add_one] at h ⊢
    split_ifs at h ⊢
    all_goals omega

/-- An earlier unit is not the interval into which a later one is merged. -/
theorem unitSlot_ne_mergeSlot {i j : Fin (unitCorners w).length} (h : i < j) :
    unitSlot w i ≠ mergeSlot w j := by
  intro e
  have hz := Sum.inr.inj ((cutSlot β w).injective e)
  have hp := List.pairwise_iff_get.1 unitCorners_pairwise i j h
  have hi := ((mem_unitCorners w).1 (List.get_mem (unitCorners w) i)).1
  generalize (unitCorners w).get i = z at hz hp hi
  subst hz
  obtain hlt | ⟨-, hlt⟩ := hp
  · exact lt_irrefl _ hlt
  · exact hi (nextCorner_eq_zero hlt)

variable (K d)

/-- The chains with units are spanned by composites with the units. -/
theorem unitCells_le_span (hα : α.numClosed = 0) :
    unitCells K d (α := α) w ≤ Submodule.span K {x | ∃ (j : Fin (unitCorners w).length)
      (ψ : CellList α (dropBoundary (cutBoundary β w) (unitSlot w j))), ψ.IsNodal ∧
        x = chainClass K d (openGlue ψ (unitCell (cutBoundary β w) (unitSlot w j)))} := by
  refine Submodule.span_le.2 ?_
  rintro x ⟨pre, post, b, lb, c, k, hk, rfl⟩
  by_cases hl : CellList.IsNodal
      (pre ++ .disc [(b, lb)] :: .openOut (cutSlot β w (.inr ⟨c, k⟩)) b :: post)
  swap
  · rw [chainClass_eq_zero hl]
    exact zero_mem _
  obtain ⟨hj, -⟩ := src_eq_tgt_of_unit hl (List.mem_append_right _ List.mem_cons_self)
    (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hmem : (⟨c, k⟩ : Σ c, Fin (w c).length) ∈ unitCorners w :=
    (mem_unitCorners w).2 ⟨hk, by simpa using hj⟩
  obtain ⟨j, hj'⟩ := List.mem_iff_get.1 hmem
  have e : cutSlot β w (.inr ⟨c, k⟩) = unitSlot w j := by rw [unitSlot, hj']
  rw [e] at hl ⊢
  obtain ⟨ψ, hψ, h⟩ := exists_openGlue_unitCell (K := K) (d := d) hα rfl hl
  exact Submodule.subset_span ⟨j, ψ, hψ, h⟩

end ChainFactorization.CellList
