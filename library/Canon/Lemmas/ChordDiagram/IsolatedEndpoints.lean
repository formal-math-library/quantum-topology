/-
A chord of a configuration whose feet are neighbours on a circle is an isolated chord.
-/
import Canon.ChordDiagram.Space
import Canon.Lemmas.ChordDiagram.Endpoints

/-!
# Neighbouring feet give an isolated chord

The chord diagram of a configuration of chords on circles has an isolated chord as soon as the
two feet of one chord lie on the same circle with no other foot between them.

## Main results

* `ChordDiagram.OnCircles.hasIsolatedChord_mk_of_isRotated_pair`: a Gauss code one of whose words
  reads `a a v` from a suitable starting point has an isolated chord.
* `ChordDiagram.hasIsolatedChord_ofEndpoints`: the chord diagram of a configuration in which the
  feet of some chord are neighbours on a circle has an isolated chord.
* `ChordDiagram.hasIsolatedChord_ofEndpoints_of_forall_mem_Ioo`: the same when all other feet of
  the circle lie between the two feet of the chord.
-/

namespace ChordDiagram

variable {k m : ℕ}

/-- A Gauss code one of whose words reads `a a v` from a suitable starting point has an isolated
chord: the chord `a`, whose feet are neighbours. -/
theorem OnCircles.hasIsolatedChord_mk_of_isRotated_pair {W : Fin k → List ℕ} (hW : IsCode W)
    {c : Fin k} {a : ℕ} {v : List ℕ} (hc : W c ~r a :: a :: v) :
    (OnCircles.mk W hW).HasIsolatedChord := by
  have hrot : ∀ c', W c' ~r Function.update W c (a :: a :: v) c' := fun c' => by
    by_cases hc' : c' = c
    · subst hc'
      rw [Function.update_self]
      exact hc
    · rw [Function.update_of_ne hc']
  set V := Function.update W c (a :: a :: v) with hV
  have hVc : V c = a :: a :: v := Function.update_self ..
  refine ⟨standardize V, mem_codes.mpr ⟨V, hrot, rfl⟩, c, (flat V).idxOf a, ?_, [], ?_,
    v.map (fun x => (flat V).idxOf x), ?_, ?_, ?_⟩
  · rw [standardize_apply, hVc]
    simp
  · rw [List.mem_inits]
    exact List.nil_prefix
  · rw [standardize_apply, hVc, List.mem_tails]
    exact ⟨[(flat V).idxOf a, (flat V).idxOf a], by simp⟩
  · rw [standardize_apply, hVc]
    simp
  · intro x hx
    simp at hx

/-- The chord diagram of a configuration of chords has an isolated chord when the two feet of
the chord `j` lie on the circle `c`, at the coordinates `s < t`, and no other foot of that circle
has its coordinate between `s` and `t`. -/
theorem hasIsolatedChord_ofEndpoints (e : Fin m → Bool → Fin k × ℝ) (j : Fin m) (c : Fin k)
    {s t : ℝ} (hs : e j false = (c, s)) (ht : e j true = (c, t)) (hst : s < t)
    (h : ∀ j' b, j' ≠ j → (e j' b).1 = c → (e j' b).2 ∉ Set.Icc s t) :
    (ofEndpoints e).HasIsolatedChord := by
  classical
  have : Std.Total fun x y : Fin m × Bool => (e x.1 x.2).2 ≤ (e y.1 y.2).2 :=
    ⟨fun a b => le_total _ _⟩
  have : IsTrans (Fin m × Bool) fun x y => (e x.1 x.2).2 ≤ (e y.1 y.2).2 :=
    ⟨fun a b c h1 h2 => le_trans h1 h2⟩
  set F := ((List.finRange m).flatMap fun j => [(j, false), (j, true)]).filter
    fun x => (e x.1 x.2).1 = c with hF
  set S := F.insertionSort fun x y => (e x.1 x.2).2 ≤ (e y.1 y.2).2 with hS
  have hword : endpointWords e c = S.map fun x => (x.1 : ℕ) := rfl
  have hmemS : ∀ x : Fin m × Bool, x ∈ S ↔ (e x.1 x.2).1 = c := by
    intro x
    rw [hS, List.mem_insertionSort, hF, List.mem_filter]
    simp [mem_allFeet x]
  have hnodup : S.Nodup :=
    (List.perm_insertionSort _ F).nodup_iff.mpr (nodup_allFeet.filter _)
  have hsorted : S.Pairwise fun x y => (e x.1 x.2).2 ≤ (e y.1 y.2).2 :=
    List.pairwise_insertionSort _ F
  have h0 : ((j, false) : Fin m × Bool) ∈ S := (hmemS _).mpr (by rw [hs])
  have h1 : ((j, true) : Fin m × Bool) ∈ S := (hmemS _).mpr (by rw [ht])
  obtain ⟨A, B, hAB⟩ := List.append_of_mem h0
  rw [hAB] at hsorted hnodup h1
  rw [List.pairwise_append] at hsorted
  obtain ⟨-, hB, hA⟩ := hsorted
  rw [List.pairwise_cons] at hB
  have h1B : ((j, true) : Fin m × Bool) ∈ B := by
    rcases List.mem_append.mp h1 with h1 | h1
    · have := hA _ h1 _ List.mem_cons_self
      rw [hs, ht] at this
      exact absurd this (not_le.mpr hst)
    · rcases List.mem_cons.mp h1 with h1 | h1
      · simp at h1
      · exact h1
  obtain ⟨B₁, B₂, hB12⟩ := List.append_of_mem h1B
  have hB₁ : B₁ = [] := by
    rw [List.eq_nil_iff_forall_not_mem]
    intro y hy
    have hyB : y ∈ B := by rw [hB12]; exact List.mem_append_left _ hy
    have hyS : y ∈ S := by rw [hAB]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hyB)
    have hsy : s ≤ (e y.1 y.2).2 := by
      have := hB.1 y hyB
      rwa [hs] at this
    have hyt : (e y.1 y.2).2 ≤ t := by
      have := hB.2
      rw [hB12, List.pairwise_append] at this
      have := this.2.2 y hy _ List.mem_cons_self
      rwa [ht] at this
    have hyj : y.1 = j := by
      by_contra hne
      exact h y.1 y.2 hne ((hmemS y).mp hyS) ⟨hsy, hyt⟩
    have hnd := hnodup
    rw [List.nodup_append] at hnd
    have hndB := hnd.2.1
    rw [List.nodup_cons] at hndB
    obtain ⟨j', b⟩ := y
    simp only at hyj
    subst hyj
    cases b
    · exact hndB.1 hyB
    · have := hndB.2
      rw [hB12, List.nodup_append] at this
      exact this.2.2 _ hy _ List.mem_cons_self rfl
  subst hB₁
  rw [List.nil_append] at hB12
  unfold ofEndpoints
  refine OnCircles.hasIsolatedChord_mk_of_isRotated_pair (c := c) (a := (j : ℕ))
    (v := B₂.map (fun x => (x.1 : ℕ)) ++ A.map (fun x => (x.1 : ℕ))) _ ?_
  rw [hword, hAB, hB12]
  have := List.isRotated_append (l := A.map fun x : Fin m × Bool => (x.1 : ℕ))
    (l' := (j : ℕ) :: (j : ℕ) :: B₂.map fun x : Fin m × Bool => (x.1 : ℕ))
  simpa using this

/-- The chord diagram of a configuration of chords has an isolated chord when the two feet of
the chord `j` lie on the circle `c`, at the coordinates `s < t`, and every other foot of that
circle has its coordinate strictly between `s` and `t`: going around the circle, the second foot
of `j` is followed by its first foot. -/
theorem hasIsolatedChord_ofEndpoints_of_forall_mem_Ioo (e : Fin m → Bool → Fin k × ℝ) (j : Fin m)
    (c : Fin k) {s t : ℝ} (hs : e j false = (c, s)) (ht : e j true = (c, t)) (hst : s < t)
    (h : ∀ j' b, j' ≠ j → (e j' b).1 = c → (e j' b).2 ∈ Set.Ioo s t) :
    (ofEndpoints e).HasIsolatedChord := by
  classical
  have : Std.Total fun x y : Fin m × Bool => (e x.1 x.2).2 ≤ (e y.1 y.2).2 :=
    ⟨fun a b => le_total _ _⟩
  have : IsTrans (Fin m × Bool) fun x y => (e x.1 x.2).2 ≤ (e y.1 y.2).2 :=
    ⟨fun a b c h1 h2 => le_trans h1 h2⟩
  set F := ((List.finRange m).flatMap fun j => [(j, false), (j, true)]).filter
    fun x => (e x.1 x.2).1 = c with hF
  set S := F.insertionSort fun x y => (e x.1 x.2).2 ≤ (e y.1 y.2).2 with hS
  have hword : endpointWords e c = S.map fun x => (x.1 : ℕ) := rfl
  have hmemS : ∀ x : Fin m × Bool, x ∈ S ↔ (e x.1 x.2).1 = c := by
    intro x
    rw [hS, List.mem_insertionSort, hF, List.mem_filter]
    simp [mem_allFeet x]
  have hnodup : S.Nodup :=
    (List.perm_insertionSort _ F).nodup_iff.mpr (nodup_allFeet.filter _)
  have hsorted : S.Pairwise fun x y => (e x.1 x.2).2 ≤ (e y.1 y.2).2 :=
    List.pairwise_insertionSort _ F
  have h0 : ((j, false) : Fin m × Bool) ∈ S := (hmemS _).mpr (by rw [hs])
  have h1 : ((j, true) : Fin m × Bool) ∈ S := (hmemS _).mpr (by rw [ht])
  obtain ⟨A, B, hAB⟩ := List.append_of_mem h0
  rw [hAB] at hsorted hnodup h1
  rw [List.pairwise_append] at hsorted
  obtain ⟨-, hB, hA⟩ := hsorted
  rw [List.pairwise_cons] at hB
  rw [List.nodup_append] at hnodup
  obtain ⟨-, hndB, hdisj⟩ := hnodup
  rw [List.nodup_cons] at hndB
  -- no foot comes before the first foot of the chord `j`
  have hA' : A = [] := by
    rw [List.eq_nil_iff_forall_not_mem]
    intro y hy
    have hyS : y ∈ S := by rw [hAB]; exact List.mem_append_left _ hy
    have hys : (e y.1 y.2).2 ≤ s := by
      have := hA y hy _ List.mem_cons_self
      rwa [hs] at this
    have hyj : y.1 = j := by
      by_contra hne
      exact absurd (h y.1 y.2 hne ((hmemS y).mp hyS)).1 (not_lt.mpr hys)
    obtain ⟨j', b⟩ := y
    simp only at hyj
    subst hyj
    cases b
    · exact hdisj _ hy _ List.mem_cons_self rfl
    · rw [ht] at hys
      exact absurd hys (not_le.mpr hst)
  subst hA'
  have h1B : ((j, true) : Fin m × Bool) ∈ B := by
    rcases List.mem_append.mp h1 with h1 | h1
    · simp at h1
    · rcases List.mem_cons.mp h1 with h1 | h1
      · simp at h1
      · exact h1
  obtain ⟨B₁, B₂, hB12⟩ := List.append_of_mem h1B
  -- no foot comes after the second foot of the chord `j`
  have hB₂ : B₂ = [] := by
    rw [List.eq_nil_iff_forall_not_mem]
    intro y hy
    have hyB : y ∈ B := by
      rw [hB12]
      exact List.mem_append_right _ (List.mem_cons_of_mem _ hy)
    have hyS : y ∈ S := by rw [hAB]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hyB)
    have hty : t ≤ (e y.1 y.2).2 := by
      have := hB.2
      rw [hB12, List.pairwise_append, List.pairwise_cons] at this
      have := this.2.1.1 y hy
      rwa [ht] at this
    have hyj : y.1 = j := by
      by_contra hne
      exact absurd (h y.1 y.2 hne ((hmemS y).mp hyS)).2 (not_lt.mpr hty)
    obtain ⟨j', b⟩ := y
    simp only at hyj
    subst hyj
    cases b
    · exact hndB.1 hyB
    · have := hndB.2
      rw [hB12, List.nodup_append, List.nodup_cons] at this
      exact this.2.1.1 hy
  subst hB₂
  unfold ofEndpoints
  refine OnCircles.hasIsolatedChord_mk_of_isRotated_pair (c := c) (a := (j : ℕ))
    (v := B₁.map (fun x => (x.1 : ℕ))) _ ?_
  rw [hword, hAB, hB12]
  have := List.isRotated_append (l := (j : ℕ) :: B₁.map fun x : Fin m × Bool => (x.1 : ℕ))
    (l' := [(j : ℕ)])
  simpa using this

end ChordDiagram
