/-
The curves without a name of a framed tangle are its arcs.
-/
import Canon.Lemmas.FoamCategories.Kirby.Invariance.RegionSegments

/-!
# The arcs of a framed tangle

In a framed tangle diagram each segment without a name lies on an arc: a sequence of such segments,
each followed by the next, from one end of the tangle to another.

## Main results

* `Checks.FramedTangleArcs.exists_follows`, `Checks.FramedTangleArcs.exists_follows'`: inside the
  diagram a segment has a successor and a predecessor.
* `Checks.FramedTangleArcs.exists_arc`: the arcs.
-/

open Diagram.Layered FoamCat

namespace Checks.FramedTangleArcs

variable {r : ℕ} {L : List (TangleLayer r)} {P Q : List (TangleStrand r)}

/-- A point inside the diagram at which a segment ends is also an end of a segment on the other side
of its level. -/
theorem exists_other_segment (hL : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim P L Q)
    {s : ℕ × ℕ} {σ : Segment r} (hσ : segmentAt L s = some σ) {X : ℕ × ℕ}
    (hX : σ.tail = X ∨ σ.head = X) (h0 : X.1 ≠ 0) (h1 : X.1 ≠ L.length) :
    ∃ t τ, segmentAt L t = some τ ∧ (τ.tail = X ∨ τ.head = X) ∧ (X.1 = s.1 ↔ X.1 ≠ t.1) := by
  obtain ⟨j, p⟩ := X
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
  obtain ⟨-, ht, hh, hs⟩ := segmentAt_ends hσ
  have hlevel : j + 1 = s.1 ∨ j + 1 = s.1 + 1 := by
    rcases hX with h | h
    · rwa [h] at ht
    · rwa [h] at hh
  have hword := regionWord_of_end hL hσ hX
  have hlt : j + 1 < L.length := by
    simp only [Nat.succ_eq_add_one] at h1
    omega
  have hl := List.getElem?_eq_getElem hlt
  have hl' := List.getElem?_eq_getElem (show j < L.length by omega)
  rcases hlevel with h | h
  · have hp : p < (L[j].cod TangleStrand.reverse PEmpty.elim).length := by
      have := (List.getElem?_eq_some_iff.1 hword).1
      simpa only [regionWord, hl', Option.elim_some] using this
    obtain ⟨t, τ, hτ, hτX⟩ := (exists_segment_of_mem hl').2 hp
    exact ⟨(j, t), τ, hτ, hτX, by simp; omega⟩
  · have hp : p < (L[j + 1].dom TangleStrand.reverse PEmpty.elim).length := by
      have := (List.getElem?_eq_some_iff.1 hword).1
      rwa [(regionWord_eq hL).1 _ _ hl] at this
    obtain ⟨t, τ, hτ, hτX⟩ := (exists_segment_of_mem hl).1 hp
    exact ⟨(j + 1, t), τ, hτ, hτX, by simp; omega⟩

/-- A segment that ends inside the diagram has a successor. -/
theorem exists_follows (hL : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim P L Q)
    {s : ℕ × ℕ} {σ : Segment r} (hσ : segmentAt L s = some σ) (h0 : σ.head.1 ≠ 0)
    (h1 : σ.head.1 ≠ L.length) : ∃ t, Follows L s t := by
  obtain ⟨t, τ, hτ, hτX, hiff⟩ := exists_other_segment hL hσ (Or.inr rfl) h0 h1
  refine ⟨t, σ, τ, hσ, hτ, ?_⟩
  have e := (regionWord_of_end hL hσ (Or.inr rfl)).symm.trans (regionWord_of_end hL hτ hτX)
  have hne := (segmentAt_ends hσ).1
  have hne' := (segmentAt_ends hτ).1
  simp only [Option.some.injEq, Prod.mk.injEq] at e
  by_cases hs : σ.head.1 = s.1
  · rw [if_pos hs, if_neg (hiff.1 hs)] at e
    simp only [hne, decide_false] at e
    exact (hτX.resolve_right (by simpa using e.2)).symm
  · rw [if_neg hs, if_pos (not_not.1 fun h => hs (hiff.2 h))] at e
    simpa [eq_comm] using e.2

/-- A segment that begins inside the diagram has a predecessor. -/
theorem exists_follows' (hL : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim P L Q)
    {t : ℕ × ℕ} {τ : Segment r} (hτ : segmentAt L t = some τ) (h0 : τ.tail.1 ≠ 0)
    (h1 : τ.tail.1 ≠ L.length) : ∃ s, Follows L s t := by
  obtain ⟨s, σ, hσ, hσX, hiff⟩ := exists_other_segment hL hτ (Or.inl rfl) h0 h1
  refine ⟨s, σ, τ, hσ, hτ, ?_⟩
  have e := (regionWord_of_end hL hτ (Or.inl rfl)).symm.trans (regionWord_of_end hL hσ hσX)
  have hne := (segmentAt_ends hτ).1
  simp only [Option.some.injEq, Prod.mk.injEq] at e
  by_cases ht : τ.tail.1 = t.1
  · rw [if_pos ht, if_neg (hiff.1 ht)] at e
    simpa [eq_comm] using e.2
  · rw [if_neg ht, if_pos (not_not.1 fun h => ht (hiff.2 h))] at e
    simp only [hne.symm, decide_false] at e
    exact hσX.resolve_left (by simpa using e.2)

/-- The segments of some layers are finitely many. -/
theorem finite_segments (L : List (TangleLayer r)) : {s | (segmentAt L s).isSome}.Finite := by
  refine ((Set.finite_Iio L.length).biUnion (t := fun j =>
    Prod.mk j '' {t | (segmentAt L (j, t)).isSome}) fun j hj => Set.Finite.image _ ?_).subset ?_
  · refine (Set.finite_Iio (layerSegments (L[j]'hj) j).length).subset fun t ht => ?_
    obtain ⟨σ, hσ⟩ := Option.isSome_iff_exists.1 ht
    obtain ⟨l, hl, hσ'⟩ := segmentAt_eq_some.1 hσ
    obtain rfl : L[j] = l := Option.some_injective _ ((List.getElem?_eq_getElem hj).symm.trans hl)
    exact (List.getElem?_eq_some_iff.1 hσ').1
  · rintro ⟨j, t⟩ ht
    obtain ⟨σ, hσ⟩ := Option.isSome_iff_exists.1 ht
    exact Set.mem_biUnion (segmentAt_ends hσ).2.2.2 ⟨t, ht, rfl⟩

/-- A sequence of segments without repetition, each followed by the next. -/
def IsRun (L : List (TangleLayer r)) (path : List (ℕ × ℕ)) : Prop :=
  path.Nodup ∧ path.IsChain (Follows L) ∧
    ∀ s ∈ path, ∃ σ, segmentAt L s = some σ ∧ σ.strand.1 = none

/-- **The curves without a name are the arcs.**  Each segment without a name lies on a run of such
segments from one end of the tangle to another. -/
theorem exists_arc {u v : List Bool} (T : FramedTangle r u v) {s : ℕ × ℕ} {σ : Segment r}
    (hs : segmentAt T.layers s = some σ) (hσ : σ.strand.1 = none) :
    ∃ path, IsRun T.layers path ∧ s ∈ path ∧
      (∀ a α, path.head? = some a → segmentAt T.layers a = some α →
        α.tail.1 = 0 ∨ α.tail.1 = T.layers.length) ∧
      ∀ b β, path.getLast? = some b → segmentAt T.layers b = some β →
        β.head.1 = 0 ∨ β.head.1 = T.layers.length := by
  have hL := T.isPath
  set L := T.layers
  -- a longest run through the segment
  let N : Set ℕ := {n | ∃ path, IsRun L path ∧ s ∈ path ∧ path.length = n}
  have hN : N.Nonempty := ⟨1, [s], ⟨List.nodup_singleton s, List.isChain_singleton s,
    fun t ht => ⟨σ, List.mem_singleton.1 ht ▸ hs, hσ⟩⟩, List.mem_singleton_self s, rfl⟩
  have hbdd : BddAbove N := by
    classical
    refine ⟨(finite_segments L).toFinset.card, ?_⟩
    rintro _ ⟨path, hp, -, rfl⟩
    rw [← List.toFinset_card_of_nodup hp.1]
    refine Finset.card_le_card fun t ht => (finite_segments L).mem_toFinset.2 ?_
    obtain ⟨τ, hτ, -⟩ := hp.2.2 t (List.mem_toFinset.1 ht)
    exact Option.isSome_iff_exists.2 ⟨τ, hτ⟩
  obtain ⟨path, hp, hsp, hlen⟩ := Nat.sSup_mem hN hbdd
  have hmax : ∀ q, IsRun L q → s ∈ q → q.length ≤ path.length := fun q hq hsq =>
    hlen ▸ le_csSup hbdd ⟨q, hq, hsq, rfl⟩
  refine ⟨path, hp, hsp, fun a α ha hα => ?_, fun b β hb hβ => ?_⟩
  · by_contra hend
    rw [not_or] at hend
    obtain ⟨t, ht⟩ := exists_follows' hL hα hend.1 hend.2
    have hta : ∃ τ, segmentAt L t = some τ ∧ τ.strand.1 = none := by
      obtain ⟨τ, α', hτ, hα', -⟩ := id ht
      obtain ⟨ω, hω, hω'⟩ := hp.2.2 a (List.mem_of_mem_head? ha)
      exact ⟨τ, hτ, (follows_name hL ht hτ hω).trans hω'⟩
    by_cases htp : t ∈ path
    · obtain ⟨p₁, p₂, rfl⟩ := List.append_of_mem htp
      have hsub : (p₁ ++ [t]).Sublist (p₁ ++ t :: p₂) := by simp
      have hhead : (p₁ ++ [t]).head? = some a := by
        rw [← ha]
        cases p₁ <;> rfl
      refine T.not_isCycle_none (p₁ ++ [t]) ⟨by simp, hp.1.sublist hsub,
        fun x hx => hp.2.2 x (hsub.subset hx), List.isChain_append.2 ⟨?_, ?_, ?_⟩⟩
      · have := hp.2.1
        rw [List.append_cons] at this
        exact (List.isChain_append.1 this).1
      · rw [List.take_one, hhead]
        exact List.isChain_singleton a
      · intro x hx y hy
        rw [List.take_one, hhead] at hy
        simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or,
          Option.mem_def, Option.some.injEq] at hx
        simp only [Option.toList_some, List.head?_cons, Option.mem_def, Option.some.injEq] at hy
        exact hx ▸ hy ▸ ht
    · refine absurd (hmax (t :: path) ⟨List.nodup_cons.2 ⟨htp, hp.1⟩, ?_, ?_⟩
        (List.mem_cons_of_mem t hsp)) (by simp)
      · exact List.isChain_cons.2 ⟨fun y hy => by
          obtain rfl : a = y := Option.some_injective _ (ha.symm.trans hy)
          exact ht, hp.2.1⟩
      · exact List.forall_mem_cons.2 ⟨hta, hp.2.2⟩
  · by_contra hend
    rw [not_or] at hend
    obtain ⟨t, ht⟩ := exists_follows hL hβ hend.1 hend.2
    have htb : ∃ τ, segmentAt L t = some τ ∧ τ.strand.1 = none := by
      obtain ⟨β', τ, hβ', hτ, -⟩ := id ht
      obtain ⟨ω, hω, hω'⟩ := hp.2.2 b (List.mem_of_mem_getLast? hb)
      exact ⟨τ, hτ, (follows_name hL ht hω hτ).symm.trans hω'⟩
    by_cases htp : t ∈ path
    · obtain ⟨p₁, p₂, rfl⟩ := List.append_of_mem htp
      have hsub : (t :: p₂).Sublist (p₁ ++ t :: p₂) := List.sublist_append_right _ _
      refine T.not_isCycle_none (t :: p₂) ⟨by simp, hp.1.sublist hsub,
        fun x hx => hp.2.2 x (hsub.subset hx), List.isChain_append.2 ⟨?_, ?_, ?_⟩⟩
      · exact (List.isChain_append.1 hp.2.1).2.1
      · exact List.isChain_singleton t
      · intro x hx y hy
        obtain rfl : t = y := by simpa using hy
        rw [List.getLast?_append_of_ne_nil _ (by simp)] at hb
        obtain rfl : x = b := Option.some_injective _ (Eq.trans hx.symm hb)
        exact ht
    · refine absurd (hmax (path ++ [t]) ⟨?_, List.isChain_append.2 ⟨hp.2.1,
        List.isChain_singleton t, fun x hx y hy => ?_⟩, ?_⟩
        (List.mem_append_left _ hsp)) (by simp)
      · exact List.nodup_append.2 ⟨hp.1, List.nodup_singleton t,
          fun x hx y hy e => htp (List.mem_singleton.1 hy ▸ e ▸ hx)⟩
      · obtain rfl : t = y := by simpa using hy
        obtain rfl : x = b := Option.some_injective _ (Eq.trans hx.symm hb)
        exact ht
      · exact List.forall_mem_append.2 ⟨hp.2.2, by simpa using htb⟩

end Checks.FramedTangleArcs
