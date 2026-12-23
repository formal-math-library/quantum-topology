/-
The places of two rows of petals inside the row of their sum.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.Stacking.CrossingWord
import Canon.Bridge.Proofs.GilmerMasbaum.Stacking.LayerPush
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PetalLinks
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.LegLoops

/-!
# Two rows of petals inside one

The row of `a + a'` holds the row of `a` as the outer strands and that of `a'` as the inner strands
of each petal; this keeps the order of each row, the petals and the nested pairs.

## Main definitions

* `Canon.PlanarMatching.outerPlace`, `Canon.PlanarMatching.innerPlace`: the places of the two rows;
* `Canon.PlanarMatching.blockShuffle`: the shuffle of the two blocks onto the row of the sum.

## Main results

* `Canon.PlanarMatching.isShuffle_blockShuffle`
* `Canon.PlanarMatching.not_between_innerPlace`: no outer place is inside an inner nested pair.
-/

noncomputable section

open Function Set

namespace Canon.PlanarMatching

variable {g : ℕ} (a a' : Fin g → ℕ)

/-- The place of a point of the outer row in the row of the sum. -/
def outerPlace (x : Fin (petalSize a)) : Fin (petalSize (a + a')) :=
  petalPlace (a + a') ((petalEquiv a).symm x).1 ((petalEquiv a).symm x).2.1
    ⟨if ((petalEquiv a).symm x).2.1 then
        a' ((petalEquiv a).symm x).1 + ((petalEquiv a).symm x).2.2
      else ((petalEquiv a).symm x).2.2, by
    have := ((petalEquiv a).symm x).2.2.isLt
    simp only [Pi.add_apply]
    split_ifs <;> omega⟩

/-- The place of a point of the inner row in the row of the sum. -/
def innerPlace (x : Fin (petalSize a')) : Fin (petalSize (a + a')) :=
  petalPlace (a + a') ((petalEquiv a').symm x).1 ((petalEquiv a').symm x).2.1
    ⟨if ((petalEquiv a').symm x).2.1 then ((petalEquiv a').symm x).2.2
      else a ((petalEquiv a').symm x).1 + ((petalEquiv a').symm x).2.2, by
    have := ((petalEquiv a').symm x).2.2.isLt
    simp only [Pi.add_apply]
    split_ifs <;> omega⟩

/-- The outer place of a point given by petal, side and number. -/
lemma outerPlace_petalPlace (j : Fin g) (s : Bool) (i : Fin (a j)) :
    outerPlace a a' (petalPlace a j s i) =
      petalPlace (a + a') j s ⟨if s then a' j + i else i, by
        simp only [Pi.add_apply]
        split_ifs <;> omega⟩ := by
  have h : (petalEquiv a).symm (petalPlace a j s i) = ⟨j, s, i⟩ :=
    (petalEquiv a).symm_apply_apply ⟨j, s, i⟩
  unfold outerPlace
  congr! 3 <;> rw [h]

/-- The inner place of a point given by petal, side and number. -/
lemma innerPlace_petalPlace (j : Fin g) (s : Bool) (i : Fin (a' j)) :
    innerPlace a a' (petalPlace a' j s i) =
      petalPlace (a + a') j s ⟨if s then i else a j + i, by
        simp only [Pi.add_apply]
        split_ifs <;> omega⟩ := by
  have h : (petalEquiv a').symm (petalPlace a' j s i) = ⟨j, s, i⟩ :=
    (petalEquiv a').symm_apply_apply ⟨j, s, i⟩
  unfold innerPlace
  congr! 3 <;> rw [h]

/-- Places in a row compare lexicographically. -/
lemma petalPlace_lt_iff {b : Fin g → ℕ} {j j' : Fin g} {s s' : Bool} {i : Fin (b j)}
    {i' : Fin (b j')} :
    petalPlace b j s i < petalPlace b j' s' i' ↔
      j < j' ∨ j = j' ∧ (s < s' ∨ s = s' ∧ (i : ℕ) < i') := by
  refine ⟨fun h => ?_, petalPlace_lt b⟩
  by_contra hn
  rcases lt_trichotomy j j' with hj | rfl | hj
  · exact hn (.inl hj)
  · rcases lt_trichotomy s s' with hs | rfl | hs
    · exact hn (.inr ⟨rfl, .inl hs⟩)
    · rcases lt_trichotomy (i : ℕ) i' with hi | hi | hi
      · exact hn (.inr ⟨rfl, .inr ⟨rfl, hi⟩⟩)
      · rw [Fin.ext hi] at h
        exact lt_irrefl _ h
      · exact h.not_gt (petalPlace_lt b (.inr ⟨rfl, .inr ⟨rfl, hi⟩⟩))
    · exact h.not_gt (petalPlace_lt b (.inr ⟨rfl, .inl hs⟩))
  · exact h.not_gt (petalPlace_lt b (.inl hj))

lemma strictMono_outerPlace : StrictMono (outerPlace a a') := fun x x' h => by
  obtain ⟨j, s, i, rfl⟩ := exists_petalPlace a x
  obtain ⟨j', s', i', rfl⟩ := exists_petalPlace a x'
  rw [outerPlace_petalPlace, outerPlace_petalPlace, petalPlace_lt_iff]
  rcases petalPlace_lt_iff.1 h with hj | ⟨rfl, hs | ⟨rfl, hi⟩⟩
  exacts [.inl hj, .inr ⟨rfl, .inl hs⟩, .inr ⟨rfl, .inr ⟨rfl, by cases s <;> simp <;> omega⟩⟩]

lemma strictMono_innerPlace : StrictMono (innerPlace a a') := fun x x' h => by
  obtain ⟨j, s, i, rfl⟩ := exists_petalPlace a' x
  obtain ⟨j', s', i', rfl⟩ := exists_petalPlace a' x'
  rw [innerPlace_petalPlace, innerPlace_petalPlace, petalPlace_lt_iff]
  rcases petalPlace_lt_iff.1 h with hj | ⟨rfl, hs | ⟨rfl, hi⟩⟩
  exacts [.inl hj, .inr ⟨rfl, .inl hs⟩, .inr ⟨rfl, .inr ⟨rfl, by cases s <;> simp <;> omega⟩⟩]

@[simp] lemma petalLabel_outerPlace (x : Fin (petalSize a)) :
    petalLabel (a + a') (outerPlace a a' x) = petalLabel a x := by
  obtain ⟨j, s, i, rfl⟩ := exists_petalPlace a x
  rw [outerPlace_petalPlace, petalLabel_petalPlace, petalLabel_petalPlace]

@[simp] lemma petalLabel_innerPlace (x : Fin (petalSize a')) :
    petalLabel (a + a') (innerPlace a a' x) = petalLabel a' x := by
  obtain ⟨j, s, i, rfl⟩ := exists_petalPlace a' x
  rw [innerPlace_petalPlace, petalLabel_petalPlace, petalLabel_petalPlace]

lemma outerPlace_ne_innerPlace (x : Fin (petalSize a)) (x' : Fin (petalSize a')) :
    outerPlace a a' x ≠ innerPlace a a' x' := by
  obtain ⟨j, s, i, rfl⟩ := exists_petalPlace a x
  obtain ⟨j', s', i', rfl⟩ := exists_petalPlace a' x'
  rw [outerPlace_petalPlace, innerPlace_petalPlace]
  intro h
  have hj : j = j' := by simpa using congrArg (petalLabel (a + a')) h
  subst hj
  obtain ⟨rfl, hi⟩ := petalPlace_inj _ h
  have := congrArg Fin.val hi
  cases s <;> simp at this <;> omega

/-- The nested matching of the sum restricts to that of the outer row. -/
lemma rowMap_petalNest_outerPlace (x : Fin (petalSize a)) :
    rowMap (petalNest (a + a')) (outerPlace a a' x) = outerPlace a a' (rowMap (petalNest a) x) := by
  obtain ⟨j, s, i, rfl⟩ := exists_petalPlace a x
  rw [rowMap_petalNest, outerPlace_petalPlace, outerPlace_petalPlace, rowMap_petalNest]
  congr 1
  refine Fin.ext ?_
  cases s <;> simp [Fin.val_rev] <;> omega

/-- The nested matching of the sum restricts to that of the inner row. -/
lemma rowMap_petalNest_innerPlace (x : Fin (petalSize a')) :
    rowMap (petalNest (a + a')) (innerPlace a a' x) =
      innerPlace a a' (rowMap (petalNest a') x) := by
  obtain ⟨j, s, i, rfl⟩ := exists_petalPlace a' x
  rw [rowMap_petalNest, innerPlace_petalPlace, innerPlace_petalPlace, rowMap_petalNest]
  congr 1
  refine Fin.ext ?_
  cases s <;> simp [Fin.val_rev] <;> omega

/-- No outer place lies between the two ends of a pair of the inner row. -/
lemma not_between_innerPlace (x : Fin (petalSize a)) (x' : Fin (petalSize a'))
    (h₁ : innerPlace a a' x' < outerPlace a a' x)
    (h₂ : outerPlace a a' x < innerPlace a a' (rowMap (petalNest a') x')) : False := by
  obtain ⟨j, s, i, rfl⟩ := exists_petalPlace a x
  obtain ⟨j', s', i', rfl⟩ := exists_petalPlace a' x'
  rw [rowMap_petalNest] at h₂
  rw [outerPlace_petalPlace, innerPlace_petalPlace, petalPlace_lt_iff] at h₁ h₂
  rcases h₁ with h₁ | ⟨rfl, h₁⟩
  · rcases h₂ with h₂ | ⟨rfl, -⟩
    exacts [lt_asymm h₁ h₂, lt_irrefl _ h₁]
  · have h₂ := h₂.resolve_left (lt_irrefl _)
    have := i.isLt
    have := i'.isLt
    cases s <;> cases s' <;> simp [Bool.lt_iff, Fin.val_rev] at h₁ h₂ <;> omega

lemma petalSize_add : petalSize a + petalSize a' = petalSize (a + a') := by
  simp [petalSize_eq_sum, Finset.sum_add_distrib, mul_add]

/-- The shuffle carrying the two rows, side by side, to their places in the row of the sum. -/
def blockShuffle : Equiv.Perm (Fin (petalSize a + petalSize a')) :=
  Equiv.ofBijective
    (fun x => Fin.cast (petalSize_add a a').symm (Fin.append (outerPlace a a') (innerPlace a a') x))
    (Finite.injective_iff_bijective.1 fun x x' h => by
      have h : Fin.append (outerPlace a a') (innerPlace a a') x =
          Fin.append (outerPlace a a') (innerPlace a a') x' :=
        Fin.ext (by simpa using congrArg Fin.val h)
      induction x using Fin.addCases with
      | left r =>
        induction x' using Fin.addCases with
        | left r' => simp at h; rw [(strictMono_outerPlace a a').injective h]
        | right r' => simp at h; exact absurd h (outerPlace_ne_innerPlace a a' r r')
      | right r =>
        induction x' using Fin.addCases with
        | left r' => simp at h; exact absurd h.symm (outerPlace_ne_innerPlace a a' r' r)
        | right r' => simp at h; rw [(strictMono_innerPlace a a').injective h])

lemma cast_blockShuffle (x : Fin (petalSize a + petalSize a')) :
    Fin.cast (petalSize_add a a') (blockShuffle a a' x) =
      Fin.append (outerPlace a a') (innerPlace a a') x := by
  simp [blockShuffle]

/-- The block shuffle is a shuffle. -/
theorem isShuffle_blockShuffle : BHMVPlanar.IsShuffle (blockShuffle a a') :=
  ⟨fun i i' h => by
    have := strictMono_outerPlace a a' h
    rw [← Fin.append_left (outerPlace a a') (innerPlace a a') i,
      ← Fin.append_left (outerPlace a a') (innerPlace a a') i', ← cast_blockShuffle,
      ← cast_blockShuffle] at this
    exact this,
  fun i i' h => by
    have := strictMono_innerPlace a a' h
    rw [← Fin.append_right (outerPlace a a') (innerPlace a a') i,
      ← Fin.append_right (outerPlace a a') (innerPlace a a') i', ← cast_blockShuffle,
      ← cast_blockShuffle] at this
    exact this⟩

end Canon.PlanarMatching

end
