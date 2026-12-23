/-
Changes of a first cell as seen by gluing.
-/
import Canon.Lemmas.ChainFactorization.Cellular.GlueFactor

/-!
# What gluing sees of a change of the first cell

The words of the annuli and the exponent of taking them out do not see changes elsewhere of the
same degree; exchanging an annulus with its neighbour changes the exponent by the Koszul sign.

* `ChainFactorization.CellList.annulusWord_congr`, `annulusWord_swap`: the words.
* `ChainFactorization.CellList.leftExponent_replace`, `leftExponent_map`: changes elsewhere.
* `ChainFactorization.CellList.leftExponent_swap`: an exchange with an annulus.
-/

universe u

namespace ChainFactorization

namespace CellList

variable {L : Type u} {α β : OpenClosedBoundary L}

/-- The words of the annuli depend only on the annuli. -/
theorem annulusWord_congr {l l' : CellList α β}
    (h : (l.filter fun x => x.annulusIndex.isSome) = l'.filter fun x => x.annulusIndex.isSome)
    (c : Fin β.numClosed) : annulusWord l c = annulusWord l' c := by
  have key : ∀ l : CellList α β, (l.find? fun x => x.annulusIndex == some c) =
      (l.filter fun x => x.annulusIndex.isSome).find? fun x => x.annulusIndex == some c :=
    fun l => by
      rw [List.find?_filter]
      refine List.find?_congr fun x _ => ?_
      cases x.annulusIndex <;> simp [beq_eq_decide]
  rw [annulusWord, annulusWord, key l, key l', h]

/-- Exchanging two neighbours keeps the words of the annuli. -/
theorem annulusWord_swap {pre post : CellList α β}
    {x y : CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen) (Fin β.numOpen)}
    (hn : ((pre ++ x :: y :: post : CellList α β).filterMap CellItem.annulusIndex).Nodup)
    (c : Fin β.numClosed) :
    annulusWord (pre ++ x :: y :: post) c = annulusWord (pre ++ y :: x :: post) c := by
  rw [annulusWord, annulusWord, List.find?_append, List.find?_append, List.find?_cons,
    List.find?_cons, List.find?_cons, List.find?_cons]
  cases hx : x.annulusIndex == some c <;> cases hy : y.annulusIndex == some c <;> try rfl
  rw [beq_iff_eq] at hx hy
  simp [hx, hy, List.nodup_append] at hn

/-- A map of items that keeps indices, degrees and lengths of words keeps the exponent. -/
theorem leftExponent_map (d : ℤ)
    (φ : CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen) (Fin β.numOpen) →
      CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen) (Fin β.numOpen))
    (hi : ∀ x, (φ x).annulusIndex = x.annulusIndex) (hd : ∀ x, (φ x).degree d = x.degree d)
    (hw : ∀ x, (φ x).word.length = x.word.length) (cs : List (Fin β.numClosed))
    (l : CellList α β) : leftExponent d cs (l.map φ) = leftExponent d cs l := by
  induction cs generalizing l with
  | nil => rfl
  | cons c cs ih =>
    have hlen : (annulusWord (l.map φ) c).length = (annulusWord l c).length := by
      rw [annulusWord, annulusWord, List.find?_map,
        show ((fun x => x.annulusIndex == some c) ∘ φ) = fun x => x.annulusIndex == some c from
          funext fun x => by simp [hi]]
      cases l.find? fun x => x.annulusIndex == some c <;> simp [hw]
    rw [leftExponent, leftExponent, List.takeWhile_map, List.filter_map, hlen,
      show ((fun x => x.annulusIndex != some c) ∘ φ) = fun x => x.annulusIndex != some c from
        funext fun x => by simp [hi], ih]
    simp [degree, hd, Function.comp_def]

/-- Replacing items other than annuli by others of the same degree keeps the exponent. -/
theorem leftExponent_replace (d : ℤ) {X X' : CellList α β} (hX : ∀ x ∈ X, x.annulusIndex = none)
    (hX' : ∀ x ∈ X', x.annulusIndex = none) (hdeg : degree X d = degree X' d)
    (cs : List (Fin β.numClosed)) (pre post : CellList α β) :
    leftExponent d cs (pre ++ (X ++ post)) = leftExponent d cs (pre ++ (X' ++ post)) := by
  induction cs generalizing pre post with
  | nil => rfl
  | cons c cs ih =>
    have hall : ∀ Z : CellList α β, (∀ x ∈ Z, x.annulusIndex = none) →
        ∀ x ∈ Z, (x.annulusIndex != some c) = true := fun Z hZ x hx => by simp [hZ x hx]
    have hword : annulusWord (pre ++ (X ++ post)) c = annulusWord (pre ++ (X' ++ post)) c := by
      refine annulusWord_congr ?_ c
      rw [List.filter_append, List.filter_append, List.filter_append, List.filter_append,
        List.filter_eq_nil_iff (l := X) |>.2 fun x hx => by simp [hX x hx],
        List.filter_eq_nil_iff (l := X') |>.2 fun x hx => by simp [hX' x hx]]
    have htake : degree ((pre ++ (X ++ post)).takeWhile fun x => x.annulusIndex != some c :
        CellList α β) d =
        degree ((pre ++ (X' ++ post)).takeWhile fun x => x.annulusIndex != some c :
          CellList α β) d := by
      rw [List.takeWhile_append, List.takeWhile_append (xs := pre)]
      split_ifs
      · rw [List.takeWhile_append_of_pos (hall X hX), List.takeWhile_append_of_pos (hall X' hX')]
        simp [degree] at hdeg ⊢
        rw [hdeg]
      · rfl
    rw [leftExponent, leftExponent, hword, htake, List.filter_append, List.filter_append,
      List.filter_eq_self.2 (hall X hX), List.filter_append, List.filter_append,
      List.filter_eq_self.2 (hall X' hX'), ih]

/-- Taking out an annulus that was exchanged with its neighbour. -/
theorem leftExponent_swap_head (d : ℤ) {c : Fin β.numClosed} (cs : List (Fin β.numClosed))
    {pre post : CellList α β} {w : List (ℕ × Option L)} (hw : w ≠ [])
    {y : CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen) (Fin β.numOpen)}
    (hn : ((pre ++ .annulus c w :: y :: post : CellList α β).filterMap
      CellItem.annulusIndex).Nodup) :
    Even (leftExponent d (c :: cs) (pre ++ .annulus c w :: y :: post) +
      leftExponent d (c :: cs) (pre ++ y :: .annulus c w :: post) +
        (CellItem.annulus c w : CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen)
          (Fin β.numOpen)).degree d * y.degree d) := by
  have hpre : ∀ x ∈ pre, (x.annulusIndex != some c) = true := fun x hx => by
    simp only [List.filterMap_append, List.filterMap_cons, CellItem.annulusIndex,
      List.nodup_append] at hn
    simpa using fun he => hn.2.2 c (List.mem_filterMap.2 ⟨x, hx, he⟩) c List.mem_cons_self rfl
  have hy : (y.annulusIndex != some c) = true := by
    by_contra hne
    have h2 := ((List.sublist_append_right pre _).filterMap CellItem.annulusIndex).nodup hn
    rw [Bool.not_eq_true, bne_eq_false_iff_eq] at hne
    rw [List.filterMap_cons_some (f := CellItem.annulusIndex) (b := c) rfl,
      List.filterMap_cons_some hne] at h2
    simp at h2
  have hpre' : ∀ x ∈ pre ++ [y], (x.annulusIndex != some c) = true := by
    simpa [or_imp, forall_and] using And.intro hpre hy
  have e₁ : (pre ++ .annulus c w :: y :: post : CellList α β).takeWhile
      (fun x => x.annulusIndex != some c) = pre := by
    rw [List.takeWhile_append_of_pos hpre]
    simp [CellItem.annulusIndex]
  have e₂ : (pre ++ y :: .annulus c w :: post : CellList α β).takeWhile
      (fun x => x.annulusIndex != some c) = pre ++ [y] := by
    rw [show pre ++ y :: CellItem.annulus c w :: post = (pre ++ [y]) ++ .annulus c w :: post by
      simp, List.takeWhile_append_of_pos hpre']
    simp [CellItem.annulusIndex]
  have e₃ : annulusWord (pre ++ .annulus c w :: y :: post) c = w := by
    rw [annulusWord, List.find?_append, List.find?_eq_none.2 fun x hx => by simpa using hpre x hx]
    simp [CellItem.annulusIndex, CellItem.word]
  rw [leftExponent, leftExponent, ← annulusWord_swap hn c, e₁, e₂, e₃]
  have hc : ((CellItem.annulus c w : CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen)
      (Fin β.numOpen)).annulusIndex != some c) = false := by simp [CellItem.annulusIndex]
  simp only [List.filter_append, List.filter_cons, hy, hc, ↓reduceIte, Bool.false_eq_true]
  obtain ⟨n, hlen⟩ := Nat.exists_eq_succ_of_ne_zero (mt List.eq_nil_of_length_eq_zero hw)
  have hdx : (CellItem.annulus c w : CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen)
      (Fin β.numOpen)).degree d = n := by
    simp [CellItem.degree, CellItem.cellDim, CellItem.detCount, hlen]
  simp only [degree, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, hdx, hlen, Nat.succ_sub_one]
  refine ⟨(n : ℤ) * ((pre.map (CellItem.degree d)).sum + y.degree d) +
    leftExponent d cs (pre.filter (fun x => x.annulusIndex != some c) ++
      y :: post.filter fun x => x.annulusIndex != some c), ?_⟩
  ring

/-- **Exchanging an annulus that is taken out with its neighbour** changes the exponent by the
Koszul sign. -/
theorem leftExponent_swap (d : ℤ) {c₀ : Fin β.numClosed} {w : List (ℕ × Option L)} (hw : w ≠ [])
    {y : CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen) (Fin β.numOpen)}
    (hy : ∀ c v, y = .annulus c v → v ≠ []) (cs : List (Fin β.numClosed)) (hc₀ : c₀ ∈ cs)
    (pre post : CellList α β)
    (hn : ((pre ++ .annulus c₀ w :: y :: post : CellList α β).filterMap
      CellItem.annulusIndex).Nodup) :
    Even (leftExponent d cs (pre ++ .annulus c₀ w :: y :: post) +
      leftExponent d cs (pre ++ y :: .annulus c₀ w :: post) +
        (CellItem.annulus c₀ w : CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen)
          (Fin β.numOpen)).degree d * y.degree d) := by
  induction cs generalizing pre post with
  | nil => cases hc₀
  | cons c cs ih =>
    by_cases hc : c = c₀
    · subst hc
      exact leftExponent_swap_head d cs hw hn
    by_cases hyc : y.annulusIndex = some c
    · cases y <;> simp [CellItem.annulusIndex] at hyc
      rename_i c' v
      subst hyc
      have := leftExponent_swap_head d cs (pre := pre) (post := post) (hy _ _ rfl)
        (y := .annulus c₀ w)
        ((List.Perm.filterMap _ ((List.Perm.swap _ _ _).append_left _)).nodup_iff.1 hn)
      rwa [add_comm (leftExponent d (c' :: cs) (pre ++ .annulus c₀ w :: .annulus c' v :: post)),
        mul_comm]
    · have hx : ((CellItem.annulus c₀ w : CellItem L (Fin β.numClosed) (Fin α.numClosed)
          (Fin α.numOpen) (Fin β.numOpen)).annulusIndex != some c) = true := by
        simpa [CellItem.annulusIndex] using Ne.symm hc
      have hy' : (y.annulusIndex != some c) = true := by simpa using hyc
      have htake : degree ((pre ++ .annulus c₀ w :: y :: post).takeWhile
          fun x => x.annulusIndex != some c : CellList α β) d =
          degree ((pre ++ y :: .annulus c₀ w :: post).takeWhile
            fun x => x.annulusIndex != some c : CellList α β) d := by
        rw [List.takeWhile_append, List.takeWhile_append (xs := pre)]
        split_ifs
        · simp only [List.takeWhile_cons, hx, hy', ↓reduceIte]
          simp [degree]
          ring
        · rfl
      have hsub : ((pre ++ .annulus c₀ w :: y :: post : CellList α β).filter
          fun x => x.annulusIndex != some c).Sublist (pre ++ .annulus c₀ w :: y :: post) :=
        List.filter_sublist
      have hn' := (hsub.filterMap CellItem.annulusIndex).nodup hn
      rw [leftExponent, leftExponent, ← annulusWord_swap hn c, htake]
      simp only [List.filter_append, List.filter_cons, hx, hy', ↓reduceIte] at hn' ⊢
      obtain ⟨k, hk⟩ := ih ((List.mem_cons.1 hc₀).resolve_left (Ne.symm hc)) _ _ hn'
      exact ⟨k + ((annulusWord (pre ++ .annulus c₀ w :: y :: post) c).length - 1 : ℕ) *
        degree ((pre ++ y :: .annulus c₀ w :: post).takeWhile
          fun x => x.annulusIndex != some c : CellList α β) d, by linear_combination hk⟩

end CellList

end ChainFactorization
