/-
Composition of cellular chains of surfaces is associative.
-/
import Canon.ChainFactorization.CellularChains
import Canon.Lemmas.ChainFactorization.Cellular.GlueBothWays
import Canon.Lemmas.ChainFactorization.Cellular.TripleSurface
import Canon.Lemmas.ChainFactorization.CellularUnion.Boundary

/-!
# Associativity of gluing

For three composable surfaces both composites glue the circles at the two middle objects in one
list, in the two orders.  The lists are the same with multiplicity, and the exponents agree, as
each is the change of the parity of the markers plus the number of circles.

* `ChainFactorization.CellList.isStack_tripleList`: the circles of three surfaces form a stack.
* `ChainFactorization.CellList.signedSum_glueSum_assoc`: the two composites are equal chains.
-/

universe w u

namespace ChainFactorization

variable (K : Type w) [CommRing K] {L : Type u} (d : ℤ)

/-- Signed sums over related lists, the values and the parities read from the second list. -/
theorem signedSum_eq_of_forall₂ {Y Z M : Type*} [AddCommGroup M] [Module K M] {g : Y → M}
    {v : Z → M} {σ : Z → ZMod 2} {ts : List (ℤ × Y)} {Fs : List Z}
    (h : List.Forall₂ (fun t F => g t.2 = v F ∧ (t.1 : ZMod 2) = σ F) ts Fs) :
    signedSum K g ts = signedSum K v (Fs.map fun F => (((σ F).val : ℤ), F)) := by
  induction h with
  | nil => simp
  | @cons t F ts Fs hab h ih =>
    obtain ⟨e₁, e₂⟩ := hab
    rw [List.map_cons, signedSum_cons, signedSum_cons, ih, e₁]
    congr 3
    rw [(Int.negOnePow_eq_iff ((σ F).val : ℤ) t.1).2 (even_iff_two_dvd.2 ?_)]
    refine (ZMod.intCast_eq_intCast_iff_dvd_sub t.1 ((σ F).val : ℤ) 2).1 ?_
    rw [e₂]
    simp

namespace CellList

open CellItem

variable {α β γ δ : OpenClosedBoundary L} {l : CellList α β} {r : CellList β γ} {s : CellList γ δ}
  (hl : l.IsNodal) (hr : r.IsNodal) (hs : s.IsNodal)
include hl hr hs

/-- **The circles of three surfaces form a stack**: corners at `β` may lie on annuli at `γ`. -/
theorem isStack_tripleList :
    IsStack (circlesLeft α β γ δ) (circlesRight α β γ δ) (tripleList l r s) := by
  have hL : ∀ (c : Fin β.numClosed) (x : ℕ),
      x ∈ cornersOf (tripleList l r s) (slotAt (tripleList l r s)
        (circleLeft α δ (γ := γ) c).2) → ∃ k, x = 4 * k + 2 := fun c x hx => by
    obtain ⟨b, hb⟩ := PairEmbedding.exists_of_mem_corners (E := embedPairLeft α s) hl hr
      (fun y hy z hz => List.mem_append_right _ (List.mem_filterMap.2 ⟨y, hy, hz⟩))
      (hasCircle_tripleList_left hl hr hs c) hx
    exact ⟨b, by rw [hb]; simp [embedPairLeft]; omega⟩
  have hR : ∀ (c : Fin γ.numClosed) (x : ℕ),
      x ∈ cornersOf (tripleList l r s) (slotAt (tripleList l r s) (circleRight α β δ c).2) →
        ∃ k, x = 2 * k + 1 := fun c x hx => by
    obtain ⟨b, hb⟩ := PairEmbedding.exists_of_mem_corners (E := embedPairRight α s) hr hs
      (fun y hy z hz => by
        rw [tripleList_eq_pairRight, ← (embedPairRight α s).filterMap_joinOpen r s (fun _ => rfl)
          fun o => by simp [embedPairRight, (regroupTriple_apply _).2.2]]
        exact List.mem_append_left _ (List.mem_filterMap.2 ⟨y, hy, hz⟩))
      (hasCircle_tripleList_right hl hr hs c) hx
    exact ⟨b, by rw [hb]; simp [embedPairRight, (regroupTriple_apply _).2.2]⟩
  refine ⟨fun t ht => ?_, ?_, fun t ht u hu x hx hm => ?_, fun t ht u hu x hx hm => ?_⟩
  · rcases List.mem_append.1 ht with ht | ht <;> obtain ⟨c, -, rfl⟩ := List.mem_map.1 ht
    · exact hasCircle_tripleList_left hl hr hs c
    · exact hasCircle_tripleList_right hl hr hs c
  · refine List.pairwise_append.2 ⟨?_, ?_, ?_⟩
    · exact List.pairwise_map.2 ((List.nodup_finRange _).imp fun h => by simp [circleLeft, h])
    · exact List.pairwise_map.2 ((List.nodup_finRange _).imp fun h => by simp [circleRight, h])
    · intro a ha b hb
      obtain ⟨c, -, rfl⟩ := List.mem_map.1 ha
      obtain ⟨c', -, rfl⟩ := List.mem_map.1 hb
      simp [circleLeft, circleRight]
  · obtain ⟨c, -, rfl⟩ := List.mem_map.1 ht
    obtain ⟨c', -, rfl⟩ := List.mem_map.1 hu
    obtain ⟨k, rfl⟩ := hL c x hx
    obtain ⟨k', e⟩ := wordAt_tripleList_left hl hr hs hm
    omega
  · obtain ⟨c, -, rfl⟩ := List.mem_map.1 ht
    obtain ⟨k, rfl⟩ := hR c x hx
    rcases List.mem_append.1 hu with hu | hu <;> obtain ⟨c', -, rfl⟩ := List.mem_map.1 hu
    · obtain ⟨k', e⟩ := wordAt_tripleList_left hl hr hs hm
      omega
    · obtain ⟨k', e⟩ := wordAt_tripleList_right hl hr hs hm
      omega

/-- **Composition of chains of surfaces is associative.** -/
theorem signedSum_glueSum_assoc :
    signedSum K (fun t => glueSum K d t s) (glueTerms d l r) =
      signedSum K (glueSum K d l) (glueTerms d r s) := by
  have h := isStack_tripleList hl hr hs
  set T := tripleList l r s
  set σ : List (TripleItem α β γ δ) → ZMod 2 := fun F => markerParity (itemLetters d T) +
    markerParity (itemLetters d F) + ((β.numClosed + γ.numClosed : ℕ) : ZMod 2)
  have hleft : signedSum K (fun t => glueSum K d t s) (glueTerms d l r) =
      signedSum K (fun F => chainClass K d (F.filterMap lowerTriple : CellList α δ))
        ((glueCircles (circlesLeft α β γ δ ++ circlesRight α β γ δ) T).map fun F =>
          (((σ F).val : ℤ), F)) := by
    unfold glueSum
    rw [← signedSum_flatMap (chainClass K d) (fun t => glueTerms d t s)]
    exact signedSum_eq_of_forall₂ K ((forall₂_glueTerms_left hl hr hs h d).imp
      fun t F hR => ⟨congrArg (chainClass K d) hR.1, hR.2⟩)
  have hright : signedSum K (glueSum K d l) (glueTerms d r s) =
      signedSum K (fun F => chainClass K d (F.filterMap lowerTriple : CellList α δ))
        ((glueCircles (circlesRight α β γ δ ++ circlesLeft α β γ δ) T).map fun F =>
          (((σ F).val : ℤ), F)) := by
    unfold glueSum
    rw [← signedSum_flatMap (chainClass K d) (fun t => glueTerms d l t)]
    exact signedSum_eq_of_forall₂ K ((forall₂_glueTerms_right hl hr hs h d).imp
      fun t F hR => ⟨(chainClass_map_mapSlots regroupTriple t.2).symm.trans
        (congrArg (chainClass K d) hR.1), hR.2⟩)
  rw [hleft, hright]
  exact signedSum_perm _ (h.glueCircles_comm.map _)

end CellList

end ChainFactorization
