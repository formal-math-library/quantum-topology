import Canon.Lemmas.Braid.ClosedBraid.PathLoop
import Canon.Lemmas.Braid.ClosedBraid.Closure
import Canon.Lemmas.Braid.ClosedBraid.Upright
import Canon.Lemmas.Braid.StrandMoves

/-!
# The elementary moves of braid words, on closed braids

The closed braids of two words that differ by an elementary move are isotopic:

* a change of the end of the word between two layered words with the same permutation, which
  covers the cancellation of a letter against its inverse, the exchange of two far generators and
  the braid relation (`Braid.IsClosedBraid.exists_isotopic_append`);
* the cyclic rotation that moves the first letter to the end
  (`Braid.IsClosedBraid.exists_isotopic_rotate`).

Both isotopies run through links that are braided about the axis, so they are isotopies of
framed links for the vertical field (`Braid.IsClosedBraid.exists_upright_isotopic_append`,
`Braid.IsClosedBraid.exists_upright_isotopic_rotate`).  Each move is first proved with the slots
in which the components start kept in sight (`Braid.IsClosedBraidFrom.exists_isotopic_append`,
`Braid.IsClosedBraidFrom.exists_isotopic_append_cancel`,
`Braid.IsClosedBraidFrom.exists_isotopic_rotate`): a change of the end of the word keeps them,
and the rotation moves them by the transposition of the rotated letter.

In the first case the loop of the closed braid is run at a speed that leaves room for both words,
and the strands are moved in three steps that keep the order pattern at every depth
(`Braid.sameOrderPattern_tail`). In the second case the closed braid of the rotated word is the
closed braid of the word turned about the axis by the angle of one letter.
-/

open scoped ContDiff Manifold

namespace Braid

open ClosedBraid

variable {n : ℕ}

/-! ### Change of a layered end of the word -/

/-- The separated strands of `u ++ x` are paths from the points `0, …, n - 1` to their images
under the permutation of `u ++ x`, with final depth the length of `u` plus the length of the
separating bump. -/
theorem isBraidPath_tailLayeredStrand (u x : List (Fin (n - 1) × Bool)) (ρ : Fin n → ℤ) {m : ℕ}
    (hxm : x.length ≤ m) :
    IsBraidPath (strandPerm (u ++ x)) (tailLayeredStrand u x ρ m) ((u.length : ℝ) + m) := by
  have hxm' : (x.length : ℝ) ≤ m := by exact_mod_cast hxm
  have hlen : ((u ++ x).length : ℝ) ≤ (u.length : ℝ) + m := by
    rw [List.length_append]
    push_cast
    linarith
  refine ⟨by positivity, contDiff_tailLayeredStrand u x ρ m, fun a t ht => ?_, fun a t ht => ?_,
    fun a t => ?_⟩
  · rw [tailLayeredStrand_of_le u x ρ m a (ht.trans (Nat.cast_nonneg _)), strand_of_nonpos u a ht]
  · apply Complex.ext
    · rw [tailLayeredStrand_re, strand_of_length_le (u ++ x) a (hlen.trans ht)]
    · rw [tailLayeredStrand_im, strand_of_length_le (u ++ x) a (hlen.trans ht),
        layerBump_of_le m (by linarith), mul_zero, add_zero]
  · rw [tailLayeredStrand_re]
    have := (strand_re_mem (u ++ x) a t).2
    linarith

/-- **Change of a layered end of the word, for loops.** Let `x` and `y` be two words that are
layered with respect to the same ranking of the strands and have the same permutation. Then for
every word `u` the loops of configurations of the closed braids of `u ++ x` and of `u ++ y` are
homotopic. -/
theorem confHomotopic_strandPos_append (u : List (Fin (n - 1) × Bool))
    {x y : List (Fin (n - 1) × Bool)} {ρ : Fin n → ℤ} (hx : StrictLayered x ρ)
    (hy : StrictLayered y ρ) (hperm : strandPerm x = strandPerm y) :
    ConfHomotopic (strandPerm (u ++ x)) (fun k θ => (strandPos (u ++ x) k θ).1)
      (fun k θ => (strandPos (u ++ x) k θ).2) (fun k θ => (strandPos (u ++ y) k θ).1)
      (fun k θ => (strandPos (u ++ y) k θ).2) := by
  have hσ : strandPerm (u ++ y) = strandPerm (u ++ x) := by
    rw [strandPerm_append, strandPerm_append, hperm]
  obtain ⟨m, hxm, hym, hm2⟩ : ∃ m : ℕ, x.length ≤ m ∧ y.length ≤ m ∧ 2 ≤ m :=
    ⟨max (max x.length y.length) 2, (le_max_left _ _).trans (le_max_left _ _),
      (le_max_right _ _).trans (le_max_left _ _), le_max_right _ _⟩
  have hxm' : (x.length : ℝ) ≤ m := by exact_mod_cast hxm
  have hym' : (y.length : ℝ) ≤ m := by exact_mod_cast hym
  have hm2' : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  have hΛ0 : (0 : ℝ) < (u.length : ℝ) + m := by
    have : (0 : ℝ) ≤ (u.length : ℝ) := Nat.cast_nonneg _
    linarith
  have hxΛ : ((u ++ x).length : ℝ) ≤ (u.length : ℝ) + m := by
    rw [List.length_append]
    push_cast
    linarith
  have hyΛ : ((u ++ y).length : ℝ) ≤ (u.length : ℝ) + m := by
    rw [List.length_append]
    push_cast
    linarith
  have hp0 := isBraidPath_strand (u ++ x) hxΛ
  have hp1 := isBraidPath_tailLayeredStrand u x ρ hxm
  have hp2 := isBraidPath_tailLayeredStrand u y ρ hym
  have hp3 := isBraidPath_strand (u ++ y) hyΛ
  have H0 := confHomotopic_strandPos_pathLoop (u ++ x) hxΛ hΛ0
  have H3 := (confHomotopic_strandPos_pathLoop (u ++ y) hyΛ hΛ0).symm
  rw [hσ] at hp2 hp3 H3
  have hpat := sameOrderPattern_tail u hx hy hperm hxm hym hm2
  exact H0.trans ((confHomotopic_pathLoop hp0 hp1 fun t => (hpat t).1).trans
    ((confHomotopic_pathLoop hp1 hp2 fun t => (hpat t).2.1).trans
      ((confHomotopic_pathLoop hp2 hp3 fun t => (hpat t).2.2).trans H3)))

/-- **Change of a layered end of the word, with the base slots kept and the vertical field.** Let
`x` and `y` be two words that are layered with respect to the same ranking of the strands and
have the same permutation. Then the closed braid of `u ++ x` whose components start in the slots
`f c` is isotopic to the closed braid of `u ++ y` whose components start in the same slots, as
framed links with the vertical field. -/
theorem IsClosedBraidFrom.exists_upright_isotopic_append {u x y : List (Fin (n - 1) × Bool)}
    {ρ : Fin n → ℤ} (hx : StrictLayered x ρ) (hy : StrictLayered y ρ)
    (hperm : strandPerm x = strandPerm y) {m : ℕ} {f : Fin m → Fin n}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (hL : IsClosedBraidFrom (u ++ x) f L) :
    ∃ (L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m)
      (hL' : IsClosedBraidFrom (u ++ y) f L'),
      (upright L (IsClosedBraid.isBraided ⟨f, hL⟩)).IsotopicB
        (upright L' (IsClosedBraid.isBraided ⟨f, hL'⟩)) := by
  have ⟨hf, hLf⟩ := hL
  have hσ : strandPerm (u ++ y) = strandPerm (u ++ x) := by
    rw [strandPerm_append, strandPerm_append, hperm]
  have hf' : ∀ k : Fin n, ∃! c : Fin m, (strandPerm (u ++ y)).SameCycle (f c) k := by
    rw [hσ]
    exact hf
  refine ⟨closedBraid (u ++ y) f hf', isClosedBraidFrom_closedBraid _ _ _, ?_⟩
  refine upright_isotopic_of_confHomotopic (confHomotopic_strandPos_append u hx hy hperm) f hf L _
    _ _ hLf fun c t => ?_
  rw [closedBraid_apply, hσ]

/-- **Change of a layered end of the word, with the vertical field.** Let `x` and `y` be two
words that are layered with respect to the same ranking of the strands and have the same
permutation. Then every closed braid of `u ++ x` is isotopic to a closed braid of `u ++ y`, as
framed links with the vertical field. -/
theorem IsClosedBraid.exists_upright_isotopic_append {u x y : List (Fin (n - 1) × Bool)}
    {ρ : Fin n → ℤ} (hx : StrictLayered x ρ) (hy : StrictLayered y ρ)
    (hperm : strandPerm x = strandPerm y) {m : ℕ}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (hL : IsClosedBraid (u ++ x) L) :
    ∃ (L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m)
      (hL' : IsClosedBraid (u ++ y) L'),
      (upright L hL.isBraided).IsotopicB (upright L' hL'.isBraided) := by
  have ⟨f, hf⟩ := hL
  obtain ⟨L', hL', h⟩ := hf.exists_upright_isotopic_append hx hy hperm
  exact ⟨L', ⟨f, hL'⟩, h⟩

/-- **Change of a layered end of the word, with the base slots kept.** Let `x` and `y` be two
words that are layered with respect to the same ranking of the strands and have the same
permutation. Then the closed braid of `u ++ x` whose components start in the slots `f c` is
isotopic to the closed braid of `u ++ y` whose components start in the same slots. -/
theorem IsClosedBraidFrom.exists_isotopic_append {u x y : List (Fin (n - 1) × Bool)}
    {ρ : Fin n → ℤ} (hx : StrictLayered x ρ) (hy : StrictLayered y ρ)
    (hperm : strandPerm x = strandPerm y) {m : ℕ} {f : Fin m → Fin n}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (hL : IsClosedBraidFrom (u ++ x) f L) :
    ∃ L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m,
      IsClosedBraidFrom (u ++ y) f L' ∧ L.IsotopicB L' := by
  obtain ⟨L', hL', h⟩ := hL.exists_upright_isotopic_append hx hy hperm
  exact ⟨L', hL', h.toLink⟩

/-- **Change of a layered end of the word.** Let `x` and `y` be two words that are layered with
respect to the same ranking of the strands and have the same permutation. Then every closed braid
of `u ++ x` is isotopic to a closed braid of `u ++ y`. -/
theorem IsClosedBraid.exists_isotopic_append {u x y : List (Fin (n - 1) × Bool)} {ρ : Fin n → ℤ}
    (hx : StrictLayered x ρ) (hy : StrictLayered y ρ) (hperm : strandPerm x = strandPerm y)
    {m : ℕ} {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (hL : IsClosedBraid (u ++ x) L) :
    ∃ L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m,
      IsClosedBraid (u ++ y) L' ∧ L.IsotopicB L' := by
  obtain ⟨L', hL', h⟩ := hL.exists_upright_isotopic_append hx hy hperm
  exact ⟨L', hL', h.toLink⟩

/-- **A letter and its inverse may be added at the end of the word of a closed braid.** The
closed braid of a word `u` whose components start in the slots `f c` is isotopic to the closed
braid of `u` followed by a letter and its inverse whose components start in the same slots. -/
theorem IsClosedBraidFrom.exists_isotopic_append_cancel {u : List (Fin (n - 1) × Bool)}
    (i : Fin (n - 1)) (b : Bool) {m : ℕ} {f : Fin m → Fin n}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (hL : IsClosedBraidFrom u f L) :
    ∃ L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m,
      IsClosedBraidFrom (u ++ [(i, b), (i, !b)]) f L' ∧ L.IsotopicB L' := by
  rw [← List.append_nil u] at hL
  exact hL.exists_isotopic_append (strictLayered_nil (cancelRank i b)) (strictLayered_cancel i b)
    (strandPerm_cancel i b).symm

/-! ### Cyclic rotation -/

/-- The permutation of the strands of a word followed by one more letter. -/
theorem strandPerm_append_singleton (w : List (Fin (n - 1) × Bool)) (x : Fin (n - 1) × Bool) :
    strandPerm (w ++ [x]) = BraidGroup.adjSwap n x.1 * strandPerm w := by
  rw [strandPerm_append, strandPerm_cons, strandPerm_nil, one_mul]

/-- The transposition of the first letter intertwines the permutations of the strands of the
rotated word and of the word. -/
theorem adjSwap_mul_strandPerm_append_singleton (w : List (Fin (n - 1) × Bool))
    (x : Fin (n - 1) × Bool) :
    BraidGroup.adjSwap n x.1 * strandPerm (w ++ [x]) =
      strandPerm (x :: w) * BraidGroup.adjSwap n x.1 := by
  ext k
  simp only [strandPerm_append_singleton, strandPerm_cons, Equiv.Perm.mul_apply, adjSwap_adjSwap]

/-- The same for all powers of the two permutations. -/
theorem adjSwap_zpow_strandPerm_append_singleton (w : List (Fin (n - 1) × Bool))
    (x : Fin (n - 1) × Bool) (j : ℤ) (k : Fin n) :
    BraidGroup.adjSwap n x.1 ((strandPerm (w ++ [x]) ^ j) k) =
      (strandPerm (x :: w) ^ j) (BraidGroup.adjSwap n x.1 k) := by
  have h : SemiconjBy (BraidGroup.adjSwap n x.1) (strandPerm (w ++ [x])) (strandPerm (x :: w)) :=
    adjSwap_mul_strandPerm_append_singleton w x
  have h2 := congrArg (fun π : Equiv.Perm (Fin n) => π k) (h.zpow_right j).eq
  simpa only [Equiv.Perm.mul_apply] using h2

/-- During the first turn the closed braid of the rotated word `w ++ [x]` is the closed braid of
`x :: w`, seen one letter later. -/
theorem strandPos_append_singleton_of_mem_Ico (x : Fin (n - 1) × Bool)
    (w : List (Fin (n - 1) × Bool)) (k : Fin n) {θ : ℝ} (hθ : θ ∈ Set.Ico 0 (2 * Real.pi)) :
    strandPos (w ++ [x]) k θ =
      strandPos (x :: w) (BraidGroup.adjSwap n x.1 k) (θ + 2 * Real.pi / (w.length + 1)) := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hw : (0 : ℝ) ≤ (w.length : ℝ) := Nat.cast_nonneg _
  have hL : (0 : ℝ) < (w.length : ℝ) + 1 := by linarith
  have hδ : (0 : ℝ) < 2 * Real.pi / (w.length + 1) := div_pos hpi hL
  have hlen1 : (((w ++ [x]).length : ℕ) : ℝ) = (w.length : ℝ) + 1 := by
    rw [List.length_append, List.length_singleton]
    push_cast
    ring
  have hlen2 : (((x :: w).length : ℕ) : ℝ) = (w.length : ℝ) + 1 := by
    rw [List.length_cons]
    push_cast
    ring
  rw [strandPos_of_mem_Ico (w ++ [x]) k hθ.1 hθ.2, hlen1]
  set s : ℝ := ((w.length : ℝ) + 1) * (θ / (2 * Real.pi)) with hs
  have hs0 : 0 ≤ s := mul_nonneg hL.le (div_nonneg hθ.1 hpi.le)
  rcases lt_or_ge (θ + 2 * Real.pi / (w.length + 1)) (2 * Real.pi) with hlt | hge
  · -- still in the first turn of `x :: w`
    rw [strandPos_of_mem_Ico (x :: w) _ (by linarith [hθ.1]) hlt, hlen2]
    have harg : ((w.length : ℝ) + 1) * ((θ + 2 * Real.pi / (w.length + 1)) / (2 * Real.pi)) =
        s + 1 := by
      rw [hs]
      field_simp
    have hsw : s ≤ w.length := by
      have h1 : s + 1 < (w.length : ℝ) + 1 := by
        rw [← harg]
        have : (θ + 2 * Real.pi / (w.length + 1)) / (2 * Real.pi) < 1 := (div_lt_one hpi).2 hlt
        nlinarith
      linarith
    rw [harg, strand_cons_of_one_le x w _ (by linarith), adjSwap_adjSwap, add_sub_cancel_right,
      strand_append_of_le w [x] k hsw]
  · -- the last letter of `w ++ [x]` is the first letter of the next turn of `x :: w`
    have hθ' : θ + 2 * Real.pi / (w.length + 1) =
        (θ + 2 * Real.pi / (w.length + 1) - 2 * Real.pi) + 2 * Real.pi := by ring
    have hle : 2 * Real.pi / ((w.length : ℝ) + 1) ≤ 2 * Real.pi :=
      div_le_self hpi.le (by linarith)
    rw [hθ', strandPos_add_two_pi,
      strandPos_of_mem_Ico (x :: w) _ (by linarith) (by linarith [hθ.2]), hlen2]
    have harg : ((w.length : ℝ) + 1) *
        ((θ + 2 * Real.pi / (w.length + 1) - 2 * Real.pi) / (2 * Real.pi)) = s - w.length := by
      rw [hs]
      field_simp
      ring
    have hsw : (w.length : ℝ) ≤ s := by
      have h1 : 0 ≤ s - w.length := by
        rw [← harg]
        exact mul_nonneg hL.le (div_nonneg (by linarith) hpi.le)
      linarith
    have hs1 : s - w.length ≤ 1 := by
      have h1 : θ / (2 * Real.pi) < 1 := (div_lt_one hpi).2 hθ.2
      have : s < (w.length : ℝ) + 1 := by
        rw [hs]
        nlinarith
      linarith
    have hend : strandPerm (x :: w) (BraidGroup.adjSwap n x.1 k) = strandPerm w k := by
      rw [strandPerm_cons, Equiv.Perm.mul_apply, adjSwap_adjSwap]
    rw [harg, hend, strand_cons_of_le x w _ hs1, strand_append_of_ge w [x] k hsw,
      strand_cons_of_le x [] _ hs1]

/-- **Rotation of the word is rotation about the axis.** The closed braid of the rotated word
`w ++ [x]` is the closed braid of `x :: w`, seen one letter later: the strand of the slot `k` of
the first is the strand of the second that the first letter `x` brings to the slot `k`, with the
angle advanced by the share `2π / (w.length + 1)` of one letter. -/
theorem strandPos_append_singleton (x : Fin (n - 1) × Bool) (w : List (Fin (n - 1) × Bool))
    (k : Fin n) (θ : ℝ) :
    strandPos (w ++ [x]) k θ =
      strandPos (x :: w) (BraidGroup.adjSwap n x.1 k) (θ + 2 * Real.pi / (w.length + 1)) := by
  obtain ⟨j, θ₀, hθ₀, rfl⟩ := exists_int_mul_add_mem_Ico θ
  have h1 := apply_add_int_mul_two_pi (strandPerm (w ++ [x])) (strandPos (w ++ [x]))
    (strandPos_add_two_pi (w ++ [x])) j k θ₀
  have h2 := apply_add_int_mul_two_pi (strandPerm (x :: w)) (strandPos (x :: w))
    (strandPos_add_two_pi (x :: w)) j (BraidGroup.adjSwap n x.1 k)
    (θ₀ + 2 * Real.pi / (w.length + 1))
  have h3 : θ₀ + j * (2 * Real.pi) + 2 * Real.pi / (w.length + 1) =
      θ₀ + 2 * Real.pi / (w.length + 1) + j * (2 * Real.pi) := by ring
  rw [h1, h3, h2, strandPos_append_singleton_of_mem_Ico x w _ hθ₀,
    adjSwap_zpow_strandPerm_append_singleton]

/-- **Rotation of the word keeps the strands of the closed braid.** The closed braid of the
rotated word `w ++ [x]` whose components start in the slots `f c` runs along the strands of
`x :: w`, seen one letter later, through the slots that the transposition of the letter `x` makes
of the slots `f c`; these meet every cycle once. -/
theorem IsClosedBraidFrom.apply_rotate (x : Fin (n - 1) × Bool)
    (w : List (Fin (n - 1) × Bool)) {m : ℕ} {f : Fin m → Fin n}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (hL₀ : IsClosedBraidFrom (w ++ [x]) f L) :
    (∀ k : Fin n, ∃! c : Fin m,
      (strandPerm (x :: w)).SameCycle (BraidGroup.adjSwap n x.1 (f c)) k) ∧
    ∀ c t, L c t =
      cyl (strandPos (x :: w) (BraidGroup.adjSwap n x.1 (f c))
          (Function.minimalPeriod (strandPerm (x :: w)) (BraidGroup.adjSwap n x.1 (f c)) * t +
            2 * Real.pi / (w.length + 1)))
        (Function.minimalPeriod (strandPerm (x :: w)) (BraidGroup.adjSwap n x.1 (f c)) * t) := by
  have ⟨hf, hL⟩ := hL₀
  have hpow : ∀ (j : ℤ) (k : Fin n), BraidGroup.adjSwap n x.1 ((strandPerm (w ++ [x]) ^ j) k) =
      (strandPerm (x :: w) ^ j) (BraidGroup.adjSwap n x.1 k) :=
    adjSwap_zpow_strandPerm_append_singleton w x
  -- cycles correspond
  have hsc : ∀ a b : Fin n, (strandPerm (w ++ [x])).SameCycle a b ↔
      (strandPerm (x :: w)).SameCycle (BraidGroup.adjSwap n x.1 a)
        (BraidGroup.adjSwap n x.1 b) := by
    intro a b
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨j, by rw [← hpow, hj]⟩
    · rintro ⟨j, hj⟩
      exact ⟨j, (BraidGroup.adjSwap n x.1).injective (by rw [hpow, hj])⟩
  have hf' : ∀ k : Fin n, ∃! c : Fin m,
      (strandPerm (x :: w)).SameCycle (BraidGroup.adjSwap n x.1 (f c)) k := by
    intro k
    obtain ⟨c, hc, huniq⟩ := hf (BraidGroup.adjSwap n x.1 k)
    refine ⟨c, ?_, fun c' hc' => huniq c' ?_⟩
    · have := (hsc _ _).1 hc
      rwa [adjSwap_adjSwap] at this
    · show (strandPerm (w ++ [x])).SameCycle (f c') (BraidGroup.adjSwap n x.1 k)
      rw [hsc, adjSwap_adjSwap]
      exact hc'
  -- periods correspond
  have hper : ∀ a : Fin n, Function.minimalPeriod (strandPerm (w ++ [x])) a =
      Function.minimalPeriod (strandPerm (x :: w)) (BraidGroup.adjSwap n x.1 a) := by
    intro a
    rw [Function.minimalPeriod_eq_minimalPeriod_iff]
    intro j
    rw [Function.IsPeriodicPt, Function.IsFixedPt, Function.IsPeriodicPt, Function.IsFixedPt,
      Equiv.Perm.iterate_eq_pow, Equiv.Perm.iterate_eq_pow]
    have h := hpow j a
    simp only [zpow_natCast] at h
    rw [← h]
    exact ⟨fun h' => by rw [h'], fun h' => (BraidGroup.adjSwap n x.1).injective h'⟩
  exact ⟨hf', fun c t => by rw [hL c t, hper, strandPos_append_singleton]⟩

/-- **Cyclic rotation, with the base slots and the vertical field.** The closed braid of the
rotated word `w ++ [x]` whose components start in the slots `f c` is isotopic to the closed braid
of the word `x :: w` whose components start in the slots that the transposition of the letter
`x` makes of the slots `f c`, as framed links with the vertical field. -/
theorem IsClosedBraidFrom.exists_upright_isotopic_rotate (x : Fin (n - 1) × Bool)
    (w : List (Fin (n - 1) × Bool)) {m : ℕ} {f : Fin m → Fin n}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (hL₀ : IsClosedBraidFrom (w ++ [x]) f L) :
    ∃ (L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m)
      (hL' : IsClosedBraidFrom (x :: w) (fun c => BraidGroup.adjSwap n x.1 (f c)) L'),
      (upright L' (IsClosedBraid.isBraided ⟨_, hL'⟩)).IsotopicB
        (upright L (IsClosedBraid.isBraided ⟨f, hL₀⟩)) := by
  obtain ⟨hf', hL⟩ := hL₀.apply_rotate x w
  have hφ : ContDiff ℝ ∞ fun θ : ℝ => θ + 2 * Real.pi / (w.length + 1) :=
    contDiff_id.add contDiff_const
  have H := ConfHomotopic.comp_reparam (isConfLoop_strandPos (x :: w)) hφ
    (fun θ => by ring)
  refine ⟨closedBraid (x :: w) (fun c => BraidGroup.adjSwap n x.1 (f c)) hf',
    isClosedBraidFrom_closedBraid _ _ _, ?_⟩
  exact upright_isotopic_of_confHomotopic H _ hf' _ L _ _ (fun c t => closedBraid_apply _ _ _ c t)
    hL

/-- **Cyclic rotation, with the vertical field.** Every closed braid of the rotated word
`w ++ [x]` is isotopic to a closed braid of the word `x :: w`, as framed links with the vertical
field. -/
theorem IsClosedBraid.exists_upright_isotopic_rotate (x : Fin (n - 1) × Bool)
    (w : List (Fin (n - 1) × Bool)) {m : ℕ}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (hL₀ : IsClosedBraid (w ++ [x]) L) :
    ∃ (L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m)
      (hL' : IsClosedBraid (x :: w) L'),
      (upright L' hL'.isBraided).IsotopicB (upright L hL₀.isBraided) := by
  have ⟨f, hf⟩ := hL₀
  obtain ⟨L', hL', h⟩ := hf.exists_upright_isotopic_rotate x w
  exact ⟨L', ⟨_, hL'⟩, h⟩

/-- **Cyclic rotation, with the base slots.** The closed braid of the rotated word `w ++ [x]`
whose components start in the slots `f c` is isotopic to the closed braid of the word `x :: w`
whose components start in the slots that the transposition of the letter `x` makes of the slots
`f c`. -/
theorem IsClosedBraidFrom.exists_isotopic_rotate (x : Fin (n - 1) × Bool)
    (w : List (Fin (n - 1) × Bool)) {m : ℕ} {f : Fin m → Fin n}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (hL : IsClosedBraidFrom (w ++ [x]) f L) :
    ∃ L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m,
      IsClosedBraidFrom (x :: w) (fun c => BraidGroup.adjSwap n x.1 (f c)) L' ∧ L'.IsotopicB L := by
  obtain ⟨L', hL', h⟩ := hL.exists_upright_isotopic_rotate x w
  exact ⟨L', hL', h.toLink⟩

/-- **Cyclic rotation.** Every closed braid of the rotated word `w ++ [x]` is isotopic to a
closed braid of the word `x :: w`. -/
theorem IsClosedBraid.exists_isotopic_rotate (x : Fin (n - 1) × Bool)
    (w : List (Fin (n - 1) × Bool)) {m : ℕ}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (hL : IsClosedBraid (w ++ [x]) L) :
    ∃ L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m,
      IsClosedBraid (x :: w) L' ∧ L'.IsotopicB L := by
  obtain ⟨L', hL', h⟩ := hL.exists_upright_isotopic_rotate x w
  exact ⟨L', hL', h.toLink⟩

end Braid
