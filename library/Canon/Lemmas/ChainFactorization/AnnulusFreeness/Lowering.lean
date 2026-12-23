/-
The boundary of a generator has fewer slots on its annuli.
-/
import Canon.Lemmas.ChainFactorization.AnnulusFreeness.CellSurface

/-!
# The boundary lowers the weight

A degeneration of an annulus moves at least two of its slots to a disc, while strips do not
degenerate, so in every term of the boundary of a generator the circles carry words of smaller
total length.

* `ChainFactorization.CellList.exists_hasWords`: every surface with open source has words.
* `ChainFactorization.CellList.sum_length_lt_of_mem_boundaryTerms`: the boundary lowers them.
-/

universe u

namespace ChainFactorization.CellList

open CellItem

variable {L : Type u} {α β : OpenClosedBoundary L}

/-- The circles of a surface with open incoming boundary carry non-empty words of branes. -/
theorem exists_hasWords {l : CellList α β} (hl : l.IsNodal) (hα : α.numClosed = 0) :
    ∃ w : Fin β.numClosed → List L, HasWords w l ∧ ∀ c, w c ≠ [] := by
  have key : ∀ c : Fin β.numClosed, ∃ u : List L, u ≠ [] ∧
      ∀ v, CellItem.annulus c v ∈ l → v.map Prod.snd = u.map some := by
    intro c
    obtain ⟨x, hx, hxc⟩ := List.mem_filterMap.1 (hl.annulus_perm.mem_iff.2 (List.mem_finRange c))
    cases x <;> simp [CellItem.annulusIndex] at hxc
    case annulus c' v =>
      subst hxc
      have hsome : ∀ z ∈ v, ∃ b, z.2 = some b := fun z hz => by
        refine Option.ne_none_iff_exists'.1 ?_
        rw [← labelAfter_eq (v := z.2) hl.nodup_slots hx hz]
        exact hl.labelAfter_ne_none hα (mem_slots.2 ⟨_, hx, List.mem_map_of_mem hz⟩)
      refine ⟨v.filterMap Prod.snd, ?_, fun v' hv' => ?_⟩
      · obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil v (hl.annulus_ne_nil _ _ hx)
        obtain ⟨b, hb⟩ := hsome z hz
        exact List.ne_nil_of_mem (List.mem_filterMap.2 ⟨z, hz, hb⟩)
      · have e : v' = v := by
          have hn := hl.annulus_perm.nodup_iff.2 (List.nodup_finRange _)
          obtain ⟨A, B, hAB⟩ := List.append_of_mem hx
          rw [hAB, List.mem_append, List.mem_cons] at hv'
          rw [hAB, List.filterMap_append, List.filterMap_cons] at hn
          simp only [CellItem.annulusIndex, List.nodup_append, List.nodup_cons] at hn
          rcases hv' with h | h | h
          · exact absurd rfl (hn.2.2 c' (List.mem_filterMap.2 ⟨_, h, rfl⟩) c' List.mem_cons_self)
          · exact (CellItem.annulus.inj h).2
          · have hm : c' ∈ B.filterMap CellItem.annulusIndex := List.mem_filterMap.2 ⟨_, h, rfl⟩
            exact absurd hm hn.2.1.1
        rw [e, List.map_filterMap, ← List.filterMap_eq_map]
        refine List.filterMap_congr fun z hz => ?_
        obtain ⟨b, hb⟩ := hsome z hz
        simp [hb]
  choose u hu₁ hu₂ using key
  exact ⟨u, fun c v hv => hu₂ c v hv, hu₁⟩

/-- The number of slots on annuli. -/
theorem length_annulusSlots {l : CellList α β} (hl : l.IsNodal)
    {w : Fin β.numClosed → List L} (hw : HasWords w l) :
    (annulusSlots l).length = ∑ c, (w c).length := by
  have key : ∀ m : CellList α β, HasWords w m →
      (annulusSlots m).length =
        ((m.filterMap CellItem.annulusIndex).map fun c => (w c).length).sum := by
    intro m
    induction m with
    | nil => intro; rfl
    | cons x m ih =>
      intro h
      have e := ih fun c v hv => h c v (List.mem_cons_of_mem _ hv)
      cases x with
      | annulus c v =>
        have hv : v.length = (w c).length := by
          simpa using congrArg List.length (h c v List.mem_cons_self)
        simpa [annulusSlots, CellItem.annulusIndex, CellItem.word, hv] using e
      | _ => simpa [annulusSlots, CellItem.annulusIndex, List.filterMap_cons] using e
  rw [key l hw, (hl.annulus_perm.map _).sum_eq, ← Fin.sum_univ_def]

variable {W CI OI OO : Type}

/-- The slots on annuli of any list of items. -/
def annulusSize (g : List (CellItem L W CI OI OO)) : ℕ :=
  ((g.filter fun x => x.annulusIndex.isSome).flatMap CellItem.word).length

theorem annulusSize_append (g g' : List (CellItem L W CI OI OO)) :
    annulusSize (g ++ g') = annulusSize g + annulusSize g' := by
  simp [annulusSize]

theorem annulusSize_cons (x : CellItem L W CI OI OO) (g : List (CellItem L W CI OI OO)) :
    annulusSize (x :: g) = annulusSize [x] + annulusSize g :=
  annulusSize_append [x] g

/-- A cut is three parts of the word. -/
theorem length_cuts {E : Type*} {v : List E} {P B R : List E} (h : (P, B, R) ∈ cuts v) :
    P.length + B.length + R.length = v.length := by
  simp only [cuts, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq] at h
  obtain ⟨i, hi, j, hj, rfl, rfl, rfl⟩ := h
  simp
  omega

/-- An item with at most three slots or on an annulus loses slots on annuli by degenerating. -/
theorem annulusSize_splitTerms_lt {d : ℤ} {x : CellItem L W CI OI OO}
    (hx : x.annulusIndex.isSome ∨ x.word.length ≤ 3) {t} (ht : t ∈ x.splitTerms d) :
    annulusSize t.2 < annulusSize [x] := by
  cases x with
  | disc v =>
    simp only [CellItem.annulusIndex, Option.isSome_none, Bool.false_eq_true, false_or,
      CellItem.word] at hx
    simp only [splitTerms, List.mem_filterMap] at ht
    obtain ⟨⟨P, B, R⟩, hcut, h⟩ := ht
    have := length_cuts hcut
    simp only at h
    split_ifs at h with hc
    omega
  | annulus c v =>
    simp only [splitTerms, List.mem_append, List.mem_filterMap] at ht
    rcases ht with ⟨⟨P, B, R⟩, hcut, h⟩ | ⟨⟨P, B, R⟩, hcut, h⟩ <;>
      have hlen := length_cuts hcut <;> simp only at h <;> split_ifs at h with hc <;>
      obtain rfl := (Option.some.inj h).symm <;>
      simp [annulusSize, CellItem.annulusIndex, CellItem.word, splitWord] <;> omega
  | _ => simp [splitTerms] at ht

/-- Splitting one item of a list lowers the slots on annuli. -/
theorem annulusSize_splitList_lt {d : ℤ} : ∀ {g : List (CellItem L W CI OI OO)},
    (∀ x ∈ g, x.annulusIndex.isSome ∨ x.word.length ≤ 3) →
      ∀ t ∈ splitList d g, annulusSize t.2 < annulusSize g
  | [], _, t, ht => by simp [splitList] at ht
  | x :: g, hg, t, ht => by
    rw [splitList, List.mem_append, List.mem_map, List.mem_map] at ht
    rcases ht with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
    · have := annulusSize_splitTerms_lt (hg x List.mem_cons_self) hs
      rw [annulusSize_cons x g, annulusSize_append]
      omega
    · have := annulusSize_splitList_lt (fun y hy => hg y (List.mem_cons_of_mem x hy)) s hs
      rw [annulusSize_cons x g, annulusSize_cons x s.2]
      omega

/-- **The boundary of a generator lowers the weight.** -/
theorem sum_length_lt_of_mem_boundaryTerms {d : ℤ} {w : Fin β.numClosed → List L}
    (hw : ∀ c, w c ≠ []) {t} (ht : t ∈ (genCell w).boundaryTerms d) (hs : t.2.IsNodal)
    {w' : Fin β.numClosed → List L} (hw' : HasWords w' t.2) :
    ∑ c, (w' c).length < ∑ c, (w c).length := by
  have hsmall : ∀ x ∈ (genCell w).map (CellItem.mapSlots (· + 2)),
      x.annulusIndex.isSome ∨ x.word.length ≤ 3 := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    rcases List.mem_append.1 hy with hy | hy
    · simp [genAnnuli] at hy
      rcases hy with ⟨c, rfl⟩ | ⟨c, k, rfl⟩ <;>
        simp [CellItem.mapSlots, CellItem.annulusIndex, CellItem.word]
    · obtain ⟨⟨i, o, p, q⟩, -, hyz⟩ := List.mem_flatMap.1 hy
      simp [stripItems] at hyz
      rcases hyz with rfl | rfl | rfl <;>
        simp [CellItem.mapSlots, CellItem.annulusIndex, CellItem.word]
  have h := annulusSize_splitList_lt (d := d) hsmall t ht
  have e : annulusSize t.2 = (annulusSlots t.2).length := by simp [annulusSize, annulusSlots]
  have e' : annulusSize ((genCell w).map (CellItem.mapSlots (· + 2))) =
      (annulusSlots (genCell w)).length := by
    rw [show (annulusSlots (genCell w)).length = annulusSize (genCell w) by
      simp [annulusSize, annulusSlots]]
    induction genCell w with
    | nil => rfl
    | cons x l ih =>
      rw [List.map_cons, annulusSize_cons, annulusSize_cons x l, ih]
      cases x <;>
        simp [annulusSize, CellItem.mapSlots, CellItem.annulusIndex, CellItem.word]
  have hwg : HasWords w (genCell w) := by
    intro c v hv
    simp [genCell, genAnnuli, stripItems] at hv
    subst hv
    simp only [List.map_map]
    conv_rhs => rw [← List.map_getElem_finRange (w c), List.map_map]
    rfl
  rw [e, e', length_annulusSlots hs hw', length_annulusSlots (isNodal_genCell w hw) hwg] at h
  exact h

end ChainFactorization.CellList
