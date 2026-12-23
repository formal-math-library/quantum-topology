/-
The cells of thin strips and thin annuli are surfaces of degree zero.
-/
import Canon.ChainFactorization.CellularGluing
import Canon.Lemmas.ChainFactorization.Cellular.GlueSurface
import Canon.Lemmas.ChainFactorization.Cellular.SurfaceSlots

/-!
# Relabellings are surfaces

A strip for each open boundary and a thin annulus for each closed one form a surface whenever the
matched open boundaries have the same branes, and it has degree `0`.

## Main results

* `ChainFactorization.CellList.isNodal_relabelling`
* `ChainFactorization.CellList.degree_relabelling`
-/

universe u

namespace ChainFactorization.CellList

variable {L : Type u} (α β : OpenClosedBoundary L) (eC : Fin α.numClosed ≃ Fin β.numClosed)
  (eO : Fin α.numOpen ≃ Fin β.numOpen)

/-- A `flatMap` of empty lists is empty. -/
theorem flatMap_nil_right {A B : Type*} (l : List A) : l.flatMap (fun _ => ([] : List B)) = [] :=
  List.flatMap_eq_nil_iff.2 fun _ _ => rfl

/-- An equivalence of finite index sets permutes their enumerations. -/
theorem map_finRange_perm_equiv {m n : ℕ} (e : Fin m ≃ Fin n) :
    ((List.finRange m).map e).Perm (List.finRange n) :=
  (List.perm_ext_iff_of_nodup ((List.nodup_finRange m).map e.injective) (List.nodup_finRange n)).2
    fun x => by simpa using ⟨e.symm x, by simp⟩

/-- A relabelling has degree `0`. -/
theorem degree_relabelling (d : ℤ) : (relabelling α β eC eO).degree d = 0 := by
  rw [degree, relabelling, List.map_append, List.sum_append, List.map_flatMap, List.map_flatMap,
    List.flatMap_def, List.flatMap_def, List.sum_flatten, List.sum_flatten, List.map_map,
    List.map_map]
  simp [Function.comp_def, CellItem.degree, CellItem.cellDim, CellItem.detCount]

/-- The slots of a relabelling with the branes following them. -/
theorem flatMap_word_relabelling :
    (relabelling α β eC eO).flatMap CellItem.word =
      (List.finRange α.numOpen).flatMap (fun o =>
        [(2 * (2 * o.val), some (α.tgt o)), (2 * (2 * o.val + 1), some (α.src o))]) ++
      (List.finRange α.numClosed).flatMap (fun c => [(2 * c.val + 1, none)]) := by
  simp [relabelling, List.flatMap_assoc, CellItem.word]

/-- A relabelling of boundaries with the same branes is a surface. -/
theorem isNodal_relabelling (hs : ∀ o, β.src (eO o) = α.src o)
    (ht : ∀ o, β.tgt (eO o) = α.tgt o) : (relabelling α β eC eO).IsNodal := by
  set l := relabelling α β eC eO with hldef
  have hword := flatMap_word_relabelling α β eC eO
  have hn : l.slots.Nodup := by
    rw [slots, hldef, hword, List.map_append, List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.map_flatMap, List.nodup_flatMap]
      refine ⟨fun o _ => by simp, (List.nodup_finRange _).imp fun {o o'} h x hx hx' => ?_⟩
      have := Fin.val_ne_of_ne h
      simp at hx hx'
      omega
    · rw [List.map_flatMap, List.nodup_flatMap]
      refine ⟨fun c _ => by simp, (List.nodup_finRange _).imp fun {c c'} h x hx hx' => ?_⟩
      have := Fin.val_ne_of_ne h
      simp at hx hx'
      omega
    · intro x hx y hy
      simp at hx hy
      obtain ⟨c, hc⟩ := hy
      rintro rfl
      rcases hx with ⟨o, h | h⟩ <;> omega
  have hnw : (l.map fun x => x.word.map Prod.fst).flatten.Nodup := slots_eq_flatten l ▸ hn
  -- the branes after the slots
  have hafter : ∀ p ∈ l.flatMap CellItem.word, l.labelAfter p.1 = p.2 := fun p hp => by
    rw [labelAfter, lookup_eq_some_of_mem hn hp]
    rfl
  have hopen : ∀ o : Fin α.numOpen, l.labelAfter (2 * (2 * o.val)) = some (α.tgt o) ∧
      l.labelBefore (2 * (2 * o.val)) = some (α.src o) ∧
      l.labelAfter (2 * (2 * o.val + 1)) = some (α.src o) ∧
      l.labelBefore (2 * (2 * o.val + 1)) = some (α.tgt o) := fun o => by
    have h₁ := hafter (2 * (2 * o.val), some (α.tgt o)) (by
      rw [hldef, hword]
      exact List.mem_append_left _ (List.mem_flatMap.2 ⟨o, List.mem_finRange o, by simp⟩))
    have h₂ := hafter (2 * (2 * o.val + 1), some (α.src o)) (by
      rw [hldef, hword]
      exact List.mem_append_left _ (List.mem_flatMap.2 ⟨o, List.mem_finRange o, by simp⟩))
    have hw : [2 * (2 * o.val), 2 * (2 * o.val + 1)] ∈ l.map fun x => x.word.map Prod.fst :=
      List.mem_map.2 ⟨.disc [(2 * (2 * o.val), some (α.tgt o)),
        (2 * (2 * o.val + 1), some (α.src o))],
        List.mem_append_left _ (List.mem_flatMap.2 ⟨o, List.mem_finRange o, by simp⟩), rfl⟩
    have n₁ : l.next (2 * (2 * o.val)) = 2 * (2 * o.val + 1) := by
      rw [next_eq, prod_formPerm_apply_of_mem hnw hw (by simp)]
      simp
    have n₂ : l.next (2 * (2 * o.val + 1)) = 2 * (2 * o.val) := by
      rw [next_eq, prod_formPerm_apply_of_mem hnw hw (by simp)]
      simp
    exact ⟨h₁, n₂ ▸ (labelBefore_next _).trans h₂, h₂, n₁ ▸ (labelBefore_next _).trans h₁⟩
  have hclosed : ∀ c : Fin α.numClosed, l.labelAfter (2 * c.val + 1) = none ∧
      l.labelBefore (2 * c.val + 1) = none ∧ l.faceStep (2 * c.val + 1) = 2 * c.val + 1 :=
    fun c => by
    have h₁ := hafter (2 * c.val + 1, none) (by
      rw [hldef, hword]
      exact List.mem_append_right _ (List.mem_flatMap.2 ⟨c, List.mem_finRange c, by simp⟩))
    have hw : [2 * c.val + 1] ∈ l.map fun x => x.word.map Prod.fst :=
      List.mem_map.2 ⟨.annulus (eC c) [(2 * c.val + 1, none)],
        List.mem_append_right _ (List.mem_flatMap.2 ⟨c, List.mem_finRange c, by simp⟩), rfl⟩
    have n₁ : l.next (2 * c.val + 1) = 2 * c.val + 1 := by
      rw [next_eq, prod_formPerm_apply_of_mem hnw hw (by simp)]
      simp
    have hf : l.opposite (2 * c.val + 1) = 2 * c.val + 1 := by
      rw [opposite_eq]
      refine prod_apply_eq_self fun f hf => ?_
      simp [hldef, relabelling, List.map_flatMap, CellItem.ends] at hf
      rcases hf with ⟨o, rfl | rfl⟩ | ⟨c', rfl | rfl⟩ <;> simp
    exact ⟨h₁, n₁ ▸ (labelBefore_next _).trans h₁,
      by rw [faceStep, Equiv.Perm.mul_apply, n₁, hf]⟩
  refine ⟨hn, ?_, ?_, by simp [hldef, relabelling, List.filterMap_flatMap, List.map_flatMap,
        CellItem.closedInIndex, List.filterMap_cons, flatMap_nil_right],
    by simp [hldef, relabelling, List.filterMap_flatMap, List.map_flatMap,
        CellItem.openInIndex, List.filterMap_cons, flatMap_nil_right], ?_, by
        intro w hw
        simp [hldef, relabelling] at hw
        obtain ⟨o, rfl⟩ := hw
        simp, by
        intro c w hw
        simp [hldef, relabelling] at hw
        obtain ⟨c', -, rfl⟩ := hw
        simp, by
        intro a b hab
        simp [hldef, relabelling] at hab, by
        intro o a hoa
        simp [hldef, relabelling] at hoa
        subst hoa
        exact ⟨(hopen o).2.1, (hopen o).1⟩, by
        intro o a hoa
        simp [hldef, relabelling] at hoa
        obtain ⟨o', rfl, rfl⟩ := hoa
        rw [ht, hs]
        exact ⟨(hopen o').2.2.2, (hopen o').2.2.1⟩, by
        intro c a hca
        simp [hldef, relabelling] at hca
        subst hca
        exact ⟨(hclosed c).2.1, (hclosed c).1⟩, ?_, ?_⟩
  · rw [slots, hldef, hword]
    simp only [relabelling, List.flatMap_append, List.flatMap_assoc, List.map_append,
      List.map_flatMap]
    refine (List.Perm.flatMap_left _ fun o _ => ?_).append (List.Perm.flatMap_left _ fun c _ => ?_)
    · simpa [CellItem.ends] using List.Perm.swap _ _ _
    · simp [CellItem.ends]
  · simpa [hldef, relabelling, List.filterMap_flatMap, CellItem.annulusIndex,
      List.filterMap_cons, flatMap_nil_right, Function.comp_def, ← List.map_eq_flatMap]
      using map_finRange_perm_equiv eC
  · simpa [hldef, relabelling, List.filterMap_flatMap, List.map_flatMap, CellItem.openOutIndex,
      List.filterMap_cons, flatMap_nil_right, Function.comp_def, ← List.map_eq_flatMap]
      using map_finRange_perm_equiv eO
  · intro a ha hna
    rw [slots, hldef, hword, List.map_append, List.mem_append] at ha
    simp only [List.map_flatMap, List.mem_flatMap, List.mem_finRange, true_and, List.map_cons,
      List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with ⟨o, rfl | rfl⟩ | ⟨c, rfl⟩
    · simp [(hopen o).1] at hna
    · simp [(hopen o).2.2.1] at hna
    · exact ⟨_, mem_closedInSlots.2 ⟨c, by simp [hldef, relabelling]⟩,
        Equiv.Perm.SameCycle.refl _ _⟩
  · intro a ha b _ hab
    obtain ⟨c, hc⟩ := mem_closedInSlots.1 ha
    simp [hldef, relabelling] at hc
    subst hc
    exact hab.eq_of_left (hclosed c).2.2

end ChainFactorization.CellList
