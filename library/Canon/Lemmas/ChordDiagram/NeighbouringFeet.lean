/-
A chord whose feet have no other foot between them, in either order, is an isolated chord.
-/
import Canon.Lemmas.ChordDiagram.IsolatedEndpoints

/-!
# Neighbouring feet, in either order

The feet of a chord of a configuration need not come in the order in which the chord lists them:
the chord is isolated as soon as no other foot of the circle lies between them.

## Main results

* `ChordDiagram.hasIsolatedChord_ofEndpoints_of_notMem_uIcc`: the chord diagram of a configuration
  in which no foot lies between the two feet of some chord has an isolated chord.
-/

namespace ChordDiagram

variable {k m : ℕ}

/-- Two members of a sorted list without repetitions are neighbours if the list has no other member
whose key lies between their keys. -/
theorem exists_eq_append_cons_cons {α : Type*} {f : α → ℝ} {S : List α}
    (hS : S.Pairwise fun x y => f x ≤ f y) (hnd : S.Nodup) {x y : α} (hx : x ∈ S) (hy : y ∈ S)
    (hxy : x ≠ y) (h : ∀ z ∈ S, z ≠ x → z ≠ y → f z ∉ Set.uIcc (f x) (f y)) :
    ∃ A B, S = A ++ x :: y :: B ∨ S = A ++ y :: x :: B := by
  have key : ∀ {p q : α} {A M B : List α}, S = A ++ p :: (M ++ q :: B) →
      (∀ z ∈ S, z ≠ p → z ≠ q → f z ∉ Set.uIcc (f p) (f q)) → M = [] := by
    rintro p q A M B rfl h
    rw [List.eq_nil_iff_forall_not_mem]
    intro z hz
    rw [List.pairwise_append, List.pairwise_cons, List.pairwise_append] at hS
    rw [List.nodup_append, List.nodup_cons, List.nodup_append] at hnd
    refine h z (by simp [hz]) ?_ ?_ (Set.mem_uIcc_of_le (hS.2.1.1 z (by simp [hz]))
      (hS.2.1.2.2.2 z hz q List.mem_cons_self))
    · rintro rfl
      exact hnd.2.1.1 (List.mem_append_left _ hz)
    · exact hnd.2.1.2.2.2 z hz q List.mem_cons_self
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hx
  rcases List.mem_append.1 hy with hy | hy
  · obtain ⟨A, M, rfl⟩ := List.append_of_mem hy
    rw [List.append_assoc, List.cons_append] at key h ⊢
    obtain rfl := key rfl fun z hz h1 h2 => by rw [Set.uIcc_comm]; exact h z hz h2 h1
    exact ⟨A, B, Or.inr rfl⟩
  · obtain ⟨M, B, rfl⟩ := List.append_of_mem ((List.mem_cons.1 hy).resolve_left hxy.symm)
    obtain rfl := key rfl h
    exact ⟨A, B, Or.inl rfl⟩

/-- The chord diagram of a configuration of chords has an isolated chord when the two feet of the
chord `j` lie on the circle `c` and no other foot of that circle has its coordinate between
theirs. -/
theorem hasIsolatedChord_ofEndpoints_of_notMem_uIcc (e : Fin m → Bool → Fin k × ℝ) (j : Fin m)
    (c : Fin k) (hc : ∀ b, (e j b).1 = c) (h : ∀ j' b, j' ≠ j → (e j' b).1 = c →
      (e j' b).2 ∉ Set.uIcc (e j false).2 (e j true).2) : (ofEndpoints e).HasIsolatedChord := by
  classical
  have : Std.Total fun x y : Fin m × Bool => (e x.1 x.2).2 ≤ (e y.1 y.2).2 :=
    ⟨fun a b => le_total _ _⟩
  have : IsTrans (Fin m × Bool) fun x y => (e x.1 x.2).2 ≤ (e y.1 y.2).2 :=
    ⟨fun a b c h1 h2 => le_trans h1 h2⟩
  set F := ((List.finRange m).flatMap fun j => [(j, false), (j, true)]).filter
    fun x => (e x.1 x.2).1 = c with hF
  set S := F.insertionSort fun x y => (e x.1 x.2).2 ≤ (e y.1 y.2).2 with hS
  have hmem : ∀ x : Fin m × Bool, x ∈ S ↔ (e x.1 x.2).1 = c := fun x => by
    rw [hS, List.mem_insertionSort, hF, List.mem_filter]
    simp [mem_allFeet x]
  obtain ⟨A, B, hAB⟩ := exists_eq_append_cons_cons (S := S) (f := fun x => (e x.1 x.2).2)
    (List.pairwise_insertionSort _ F)
    ((List.perm_insertionSort _ F).nodup_iff.2 (nodup_allFeet.filter _))
    ((hmem (j, false)).2 (hc _)) ((hmem (j, true)).2 (hc _)) (by simp)
    fun z hz h0 h1 => h z.1 z.2 (fun hzj => by
      obtain ⟨i, b⟩ := z
      obtain rfl : i = j := hzj
      cases b
      · exact h0 rfl
      · exact h1 rfl) ((hmem z).1 hz)
  unfold ofEndpoints
  refine OnCircles.hasIsolatedChord_mk_of_isRotated_pair (c := c) (a := (j : ℕ))
    (v := B.map (fun x => (x.1 : ℕ)) ++ A.map (fun x => (x.1 : ℕ))) _ ?_
  have hword : endpointWords e c = S.map fun x => (x.1 : ℕ) := rfl
  have hrot := List.isRotated_append (l := A.map fun x : Fin m × Bool => (x.1 : ℕ))
    (l' := (j : ℕ) :: (j : ℕ) :: B.map fun x : Fin m × Bool => (x.1 : ℕ))
  rcases hAB with hAB | hAB <;> rw [hword, hAB] <;> simpa using hrot

end ChordDiagram
