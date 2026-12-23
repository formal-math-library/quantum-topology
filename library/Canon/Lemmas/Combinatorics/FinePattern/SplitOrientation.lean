/-
Orientations of complexes subdivided on an edge.
-/
import Canon.Lemmas.Combinatorics.FinePattern.LiftedRegion
import Canon.Lemmas.Combinatorics.FinePattern.Orientation
import Canon.Lemmas.Triangulation.EdgeSubdivision

/-!
# Orientations through a subdivided edge

When an edge of a two-dimensional complex is subdivided each new triangle lies in an old one and
takes its order: the new vertex stands for the end of the edge that the triangle misses.  A
coherent orientation stays coherent.

## Main results

* `FinePattern.card_le_three_splitEdge`: the dimension does not rise.
* `FinePattern.exists_orientation_splitEdge`: a coherent orientation passes to the subdivision.
-/

open AbstractSimplicialComplex (spread mem_spread_of_some_mem)

namespace FinePattern

variable {ι : Type} [DecidableEq ι] (a b : ι)

/-- A vertex of a new triangle as a vertex of the old one. -/
def oldEnd (s : Finset (Option ι)) : Option ι → ι
  | none => if some a ∈ s then b else a
  | some i => i

variable {a b} (K : AbstractSimplicialComplex ι) (hab : a ≠ b)
  (he : ({a, b} : Finset ι) ∈ K.faces)

/-- A new face has no more vertices than the old one around it. -/
theorem card_le_card_spread {s : Finset (Option ι)} (hs : s ∈ (K.splitEdge hab he).faces) :
    s.card ≤ (spread a b s).card := by
  by_cases hn : none ∈ s
  · have h1 := Finset.card_eraseNone_of_mem hn
    have hlt : s.eraseNone.card < (spread a b s).card := Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.2 ⟨fun i hi => mem_spread_of_some_mem (Finset.mem_eraseNone.1 hi),
        fun h => hs.2.1 (h ▸ by rw [spread, if_pos hn]; exact Finset.subset_union_right)⟩)
    omega
  · rw [spread, if_neg hn, Finset.card_eraseNone_of_not_mem hn]

/-- **The dimension does not rise.** -/
theorem card_le_three_splitEdge (hdim : ∀ s ∈ K.faces, s.card ≤ 3) :
    ∀ s ∈ (K.splitEdge hab he).faces, s.card ≤ 3 :=
  fun _ hs => (card_le_card_spread K hab he hs).trans (hdim _ hs.2.2)

variable {K hab he}

/-- The old triangle around a new one. -/
theorem image_oldEnd (hdim : ∀ s ∈ K.faces, s.card ≤ 3) {s : Finset (Option ι)}
    (hs : s ∈ (K.splitEdge hab he).faces) (h3 : s.card = 3) :
    s.image (oldEnd a b s) = spread a b s ∧ (spread a b s).card = 3 ∧
      Set.InjOn (oldEnd a b s) (s : Set (Option ι)) := by
  have hnot : ∀ i, oldEnd a b s none = i → some i ∉ s := by
    rintro i rfl hi
    show False
    by_cases ha : some a ∈ s
    · simp only [oldEnd, if_pos ha] at hi
      exact hs.2.1 (Finset.insert_subset (Finset.mem_eraseNone.2 ha)
        (Finset.singleton_subset_iff.2 (Finset.mem_eraseNone.2 hi)))
    · simp only [oldEnd, if_neg ha] at hi
      exact ha hi
  have hinj : Set.InjOn (oldEnd a b s) (s : Set (Option ι)) := by
    rintro (_ | i) hi (_ | j) hj e
    · rfl
    · exact absurd hj (hnot j e)
    · exact absurd hi (hnot i e.symm)
    · exact congrArg some e
  have hsub : s.image (oldEnd a b s) ⊆ spread a b s := by
    intro x hx
    obtain ⟨o, ho, rfl⟩ := Finset.mem_image.1 hx
    rcases o with _ | i
    · rw [spread, if_pos ho]
      by_cases ha : some a ∈ s <;> simp [oldEnd, ha]
    · exact mem_spread_of_some_mem ho
  have hc : (spread a b s).card = 3 := by
    have := card_le_card_spread K hab he hs
    have := hdim _ hs.2.2
    omega
  exact ⟨Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injOn hinj, h3, hc]),
    hc, hinj⟩

/-- Of the old vertices of a new triangle at the new vertex, just one is an end of the edge. -/
theorem end_iff_not_end (hdim : ∀ s ∈ K.faces, s.card ≤ 3) {i j : ι} (hij : i ≠ j)
    (hs : ({none, some i, some j} : Finset (Option ι)) ∈ (K.splitEdge hab he).faces) :
    (i = a ∨ i = b) ↔ ¬ (j = a ∨ j = b) := by
  have h3 : ({none, some i, some j} : Finset (Option ι)).card = 3 :=
    Finset.card_eq_three.2 ⟨_, _, _, by simp, by simp, by simpa using hij, rfl⟩
  have hc := (image_oldEnd hdim hs h3).2.1
  have hsp : spread a b ({none, some i, some j} : Finset (Option ι)) = {i, j} ∪ {a, b} := by
    ext x
    simp [spread]
    tauto
  rw [hsp] at hc
  refine ⟨fun hi hj => ?_, fun hj => by_contra fun hi => ?_⟩
  · refine hs.2.1 fun x hx => Finset.mem_eraseNone.2 ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, Option.some.injEq] at hx ⊢
    grind
  · push Not at hi hj
    rw [Finset.card_union_of_disjoint (by simp [hi.1.symm, hi.2.symm,
        hj.1.symm, hj.2.symm]),
      Finset.card_pair hij, Finset.card_pair hab] at hc
    omega

/-- **A coherent orientation passes to the subdivision**, coherent. -/
theorem exists_orientation_splitEdge (hdim : ∀ s ∈ K.faces, s.card ≤ 3) {P : ι → ι → ι → Prop}
    (hP : IsOrientation (smallFaces K) P) (hco : ∀ a b c d, P a b c → P a b d → c = d) :
    ∃ Q : Option ι → Option ι → Option ι → Prop,
      IsOrientation (smallFaces (K.splitEdge hab he)) Q ∧
        (∀ u v w w', Q u v w → Q u v w' → w = w') ∧
        ∀ u v w, Q u v w → ({u, v, w} : Finset (Option ι)) ∈ (K.splitEdge hab he).faces ∧
          P (oldEnd a b {u, v, w} u) (oldEnd a b {u, v, w} v) (oldEnd a b {u, v, w} w) := by
  classical
  let Q := fun u v w : Option ι =>
    ({u, v, w} : Finset (Option ι)) ∈ (K.splitEdge hab he).faces ∧
      P (oldEnd a b {u, v, w} u) (oldEnd a b {u, v, w} v) (oldEnd a b {u, v, w} w)
  have hrot : ∀ u v w : Option ι, ({v, w, u} : Finset (Option ι)) = {u, v, w} := fun u v w => by
    rw [Finset.pair_comm w u, Finset.insert_comm]
  have hne : ∀ {u v w}, Q u v w → u ≠ v ∧ u ≠ w ∧ v ≠ w := fun ⟨_, h⟩ => by
    obtain ⟨h₁, h₂, h₃, -⟩ := hP.mem h
    exact ⟨ne_of_apply_ne _ h₁, ne_of_apply_ne _ h₂, ne_of_apply_ne _ h₃⟩
  have hQ : IsOrientation (smallFaces (K.splitEdge hab he)) Q := by
    refine ⟨fun h => ?_, fun {u v w} h => ⟨?_, ?_⟩, fun {u v w} h h' => ?_, fun {u v w} h₁ h₂ h₃ hs => ?_⟩
    · obtain ⟨h₁, h₂, h₃⟩ := hne h
      exact ⟨h₁, h₂, h₃, h.1, .inr (Finset.card_eq_three.2 ⟨_, _, _, h₁, h₂, h₃, rfl⟩)⟩
    · rw [hrot]; exact h.1
    · rw [hrot]; exact hP.rotate h.2
    · have h'' := h'.2
      rw [Finset.insert_comm] at h''
      exact hP.not_swap h.2 h''
    · have h3 : ({u, v, w} : Finset (Option ι)).card = 3 :=
        Finset.card_eq_three.2 ⟨_, _, _, h₁, h₂, h₃, rfl⟩
      obtain ⟨himg, hc, hinj⟩ := image_oldEnd hdim hs.1 h3
      have hmem : ({oldEnd a b {u, v, w} u, oldEnd a b {u, v, w} v, oldEnd a b {u, v, w} w} :
          Finset ι) ∈ smallFaces K := by
        have h := himg.symm
        simp only [Finset.image_insert, Finset.image_singleton] at h
        exact h ▸ ⟨hs.1.2.2, .inr hc⟩
      refine (hP.total (hinj.ne (by simp) (by simp) h₁) (hinj.ne (by simp) (by simp) h₂)
        (hinj.ne (by simp) (by simp) h₃) hmem).imp (fun hp => ⟨hs.1, hp⟩) fun hp => ?_
      show _ ∧ _
      rw [Finset.insert_comm v u]
      exact ⟨hs.1, hp⟩
  refine ⟨Q, hQ, fun u v w w' h h' => ?_, fun _ _ _ h => h⟩
  obtain ⟨huv, huw, hvw⟩ := hne h
  obtain ⟨-, huw', hvw'⟩ := hne h'
  obtain ⟨hs, hp⟩ := h
  obtain ⟨hs', hp'⟩ := h'
  have hR := fun {x y z} (h : P x y z) => hP.rotate h
  have hN := fun {x y z} (h : P x y z) => hP.not_swap h
  rcases u with _ | i <;> rcases v with _ | j
  · exact absurd rfl huv
  · rcases w with _ | k
    · exact absurd rfl huw
    rcases w' with _ | k'
    · exact absurd rfl huw'
    refine congrArg some ?_
    have e := end_iff_not_end hdim (fun e => hvw (congrArg some e)) hs
    have e' := end_iff_not_end hdim (fun e => hvw' (congrArg some e)) hs'
    simp only [oldEnd, Finset.mem_insert, Finset.mem_singleton, Option.some.injEq, reduceCtorEq,
      false_or] at hp hp'
    grind
  · rcases w with _ | k
    · exact absurd rfl hvw
    rcases w' with _ | k'
    · exact absurd rfl hvw'
    refine congrArg some ?_
    rw [Finset.insert_comm] at hs hs'
    have e := end_iff_not_end hdim (fun e => huw (congrArg some e)) hs
    have e' := end_iff_not_end hdim (fun e => huw' (congrArg some e)) hs'
    simp only [oldEnd, Finset.mem_insert, Finset.mem_singleton, Option.some.injEq, reduceCtorEq,
      false_or] at hp hp'
    grind
  · rcases w with _ | k <;> rcases w' with _ | k'
    · rfl
    · exfalso
      have e := end_iff_not_end hdim (fun e => huv (congrArg some e)) (i := i) (j := j)
        (by rw [← hrot]; exact hs)
      simp only [oldEnd, Finset.mem_insert, Finset.mem_singleton, Option.some.injEq, reduceCtorEq,
        or_false] at hp hp'
      have hk := hco _ _ _ _ hp hp'
      refine hs'.2.1 fun x hx => Finset.mem_eraseNone.2 ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, Option.some.injEq] at hx ⊢
      grind
    · exfalso
      have e := end_iff_not_end hdim (fun e => huv (congrArg some e)) (i := i) (j := j)
        (by rw [← hrot]; exact hs')
      simp only [oldEnd, Finset.mem_insert, Finset.mem_singleton, Option.some.injEq, reduceCtorEq,
        or_false] at hp hp'
      have hk := hco _ _ _ _ hp hp'
      refine hs.2.1 fun x hx => Finset.mem_eraseNone.2 ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, Option.some.injEq] at hx ⊢
      grind
    · exact congrArg some (hco _ _ _ _ hp hp')

end FinePattern
