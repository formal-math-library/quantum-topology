import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Reversal.PetalLeaves

/-!
# The petal move keeps the function of the curves

Closed leaves keep their paths under the petal move. A leaf that joins two holes keeps its path
between the pieces at which its windings begin, and the two windings around the petal give the
same contribution to the length of the leaf.

## Main statement

* `ConjectureProofs.FGDuality.Reversal.curveValue_petalMove`.
-/

namespace ConjectureProofs.FGDuality.Reversal

open FockGoncharov FockGoncharov.TrivalentRibbonGraph FockGoncharov.XTropicalPoint Function
open IXFlip (SameLeaf Quiet HasSwitch sameLeaf_iterate isSwitch_rev rev_rev turnFrame crossIf
  aCross_mul_self flipMatrix transport_zero transport_succ transport_succ' pathMatrix_leaf
  mem_closed_iff mem_initial_iff next_iterate_rev transport_rev transport_add aLeftStep aRightStep)

variable {E : Type*} [DecidableEq E] {Γ : TrivalentRibbonGraph E} {K : Type*} [Field K]

section Windows

variable (l : XTropicalPoint Γ) (a : E → K)

/-- The two changes of frames at a piece read in both directions. -/
theorem crossIf_mul_turnFrame_rev (ha : ∀ e, a e ≠ 0) (v : (E × Bool) × ℤ) :
    crossIf l a v * turnFrame l a (l.rev v) = aCross a v.1.1 * turnFrame l a v := by
  have hc := aCross_mul_self a (ha v.1.1)
  have hs := isSwitch_rev l v
  have he : (l.rev v).1.1 = v.1.1 := rfl
  unfold crossIf turnFrame
  simp only [hs, he]
  by_cases h : l.IsSwitch v
  · have : (l.rev v).2 < 0 ↔ v.2 < 0 := by
      simp only [XTropicalPoint.IsSwitch] at h
      simp only [XTropicalPoint.rev]
      omega
    simp [h, this]
  · have : (l.rev v).2 < 0 ↔ ¬ v.2 < 0 := by
      simp only [XTropicalPoint.IsSwitch] at h
      simp only [XTropicalPoint.rev]
      omega
    by_cases hj : v.2 < 0 <;> simp [h, this, hj, hc]

/-- The column that a winding adds to the length of a leaf: the transport from the piece `w`
through `m` steps in the frame at `w`, applied to the second vector of the frame. -/
def endColumn (w : (E × Bool) × ℤ) (m : ℕ) : Fin 2 → K :=
  fun i => (turnFrame l a w * l.transport a w m) i 1

/-- The upper right entry of a product of three matrices, the first one turned round, depends
only on the second columns of the outer ones. -/
theorem flipMatrix_mul_mul_congr (X P M N M' N' : Matrix (Fin 2) (Fin 2) K)
    (hM : ∀ i, M i 1 = M' i 1) (hN : ∀ i, N i 1 = N' i 1) :
    (flipMatrix (X * M) * P * N) 0 1 = (flipMatrix (X * M') * P * N') 0 1 := by
  simp [flipMatrix, Matrix.mul_apply, Fin.sum_univ_two, hM, hN]

variable {l} [Fintype E]

/-- A leaf that does not return meets only finitely many diagonal pieces ahead. -/
theorem exists_quiet {v : (E × Bool) × ℤ} (hv : v ∉ periodicPts l.next) :
    ∃ N, Quiet l (l.next^[N] v) := by
  have hfin : {n : ℕ | l.IsSwitch (l.next^[n] v)}.Finite := by
    refine Set.Finite.of_injOn (f := fun n => l.next^[n] v)
      (fun n hn => Finset.mem_coe.2 ((IXFlip.mem_switches l _).2 hn)) (fun m _ n _ he => ?_)
      l.switches.finite_toSet
    have key : ∀ m n : ℕ, m < n → l.next^[m] v ≠ l.next^[n] v := by
      intro m n hmn e
      rw [show n = m + (n - m) by omega, iterate_add_apply] at e
      exact hv (mk_mem_periodicPts (n := n - m) (by omega)
        ((IXFlip.next_injective l).iterate _ e).symm)
    rcases lt_trichotomy m n with hlt | rfl | hlt
    · exact absurd he (key m n hlt)
    · rfl
    · exact absurd he.symm (key n m hlt)
  obtain ⟨N, hN⟩ := hfin.bddAbove
  refine ⟨N, fun n hn => ?_⟩
  rw [← iterate_add_apply] at hn
  have := hN hn
  omega

/-- **The length of a leaf from the data of its two windings.** -/
theorem arc_eq_ends (ha : ∀ e, a e ≠ 0) {b w₀ w : (E × Bool) × ℤ} {m₀ m M : ℕ}
    (hb : b ∈ l.initial) (hbw : SameLeaf l b w) (hM : l.next^[M] (l.rev w₀) = w)
    (h0 : ¬ l.IsSwitch (l.next^[m₀] w₀)) (q0 : Quiet l (l.next^[m₀] w₀))
    (h1 : ¬ l.IsSwitch (l.next^[m] w)) (q1 : Quiet l (l.next^[m] w)) :
    (l.transport a b (l.lastTime b) * aCross a (l.lastSwitch b).1.1) 0 1 =
      (flipMatrix (aCross a w₀.1.1 * (turnFrame l a w₀ * l.transport a w₀ m₀)) *
        pathMatrix Γ (aLeftStep Γ a) (aRightStep Γ a)
          ((List.range (M + 1)).map fun i => (l.next^[i] (l.rev w₀)).1) *
        (turnFrame l a w * l.transport a w m)) 0 1 := by
  set U := l.rev (l.next^[m₀] w₀) with hU
  have hUr : l.next^[m₀] U = l.rev w₀ := next_iterate_rev l m₀ w₀
  have hN : l.next^[m₀ + (M + m)] U = l.next^[m] w := by
    rw [Nat.add_comm m₀, iterate_add_apply, hUr, Nat.add_comm M, iterate_add_apply, hM]
  have hUw : SameLeaf l b U := by
    refine hbw.trans (SameLeaf.trans ?_ (sameLeaf_iterate m₀ U).symm)
    rw [hUr]
    exact (hM ▸ sameLeaf_iterate M (l.rev w₀)).symm
  have hN0 : l.next^[m₀ + (M + m)] U = l.next^[m] w := hN
  rw [IXFlip.arc_eq_window a hb hUw (fun h => h0 ((isSwitch_rev l _).1 h))
      (by rw [hU, rev_rev]; exact q0) (N := m₀ + (M + m)) (hN0 ▸ h1) (hN0 ▸ q1),
    transport_add a m₀, hUr, transport_add a M, hM]
  have e0 : l.transport a U m₀ * crossIf l a (l.rev w₀) = flipMatrix (l.transport a w₀ m₀) := by
    have := transport_rev l a m₀ w₀
    rw [show crossIf l a (l.next^[m₀] w₀) = 1 from if_neg h0, mul_one] at this
    exact this
  have hc : crossIf l a (l.rev w₀) * crossIf l a (l.rev w₀) = 1 := by
    unfold crossIf
    split_ifs
    exacts [aCross_mul_self a (ha _), mul_one _]
  have e1 : l.transport a U m₀ = flipMatrix (l.transport a w₀ m₀) * crossIf l a w₀ := by
    have hx : crossIf l a (l.rev w₀) = crossIf l a w₀ := if_congr (isSwitch_rev l w₀) rfl rfl
    rw [← e0, hx, mul_assoc, ← hx, hc, mul_one]
  have e2 : l.transport a (l.rev w₀) M = turnFrame l a (l.rev w₀) *
      pathMatrix Γ (aLeftStep Γ a) (aRightStep Γ a)
        ((List.range (M + 1)).map fun i => (l.next^[i] (l.rev w₀)).1) * turnFrame l a w := by
    rw [pathMatrix_leaf l a M (l.rev w₀) (fun i _ => ha _), hM]
    simp only [← mul_assoc, IXFlip.turnFrame_mul_self l a (ha (l.rev w₀).1.1), one_mul]
    simp only [mul_assoc, IXFlip.turnFrame_mul_self l a (ha w.1.1), mul_one]
  have e3 : flipMatrix (aCross a w₀.1.1 * (turnFrame l a w₀ * l.transport a w₀ m₀)) =
      flipMatrix (l.transport a w₀ m₀) * (crossIf l a w₀ * turnFrame l a (l.rev w₀)) := by
    rw [crossIf_mul_turnFrame_rev l a ha, ← mul_assoc, IXFlip.flipMatrix_mul]
    congr 1
    unfold turnFrame
    split_ifs
    · rw [IXFlip.flipMatrix_mul, IXFlip.flipMatrix_aCross]
    · rw [mul_one, IXFlip.flipMatrix_aCross]
  rw [e1, e2, e3]
  simp only [mul_assoc]

end Windows

section Petal

variable [Fintype E] {d : E × Bool} (hd : Γ.left d = d) {l l' : XTropicalPoint Γ}
  (h : l'.coord = petalMove Γ d l.coord)
include hd h

omit [Fintype E] hd h in
/-- The signs of corresponding pieces are the same when the pieces after them correspond. -/
theorem sign_eq_of_next {u : (E × Bool) × ℤ} {i : ℕ}
    (h0 : l'.next^[i] (slide Γ d (l.coord d.1) u) = slide Γ d (l.coord d.1) (l.next^[i] u))
    (h1 : l'.next^[i + 1] (slide Γ d (l.coord d.1) u) =
      slide Γ d (l.coord d.1) (l.next^[i + 1] u)) :
    (slide Γ d (l.coord d.1) (l.next^[i] u)).2 < 0 ↔ (l.next^[i] u).2 < 0 := by
  rw [← h0, IXFlip.lt_zero_iff_left l', IXFlip.lt_zero_iff_left l, ← iterate_succ_apply' l'.next,
    ← iterate_succ_apply' l.next, h1, h0, fst_slide, fst_slide]

omit [Fintype E] in
/-- **A winding around the petal gives the same column before and after the move.** -/
theorem endColumn_unstable (a : E → K) (ha : ∀ e, a e ≠ 0) {w : (E × Bool) × ℤ}
    (hw : Unstable Γ d (l.coord d.1) w) :
    endColumn l' a (slide Γ d (l.coord d.1) w) 2 = endColumn l a w 2 := by
  obtain ⟨h', hL⟩ := petalMove_symm hd h
  obtain ⟨hne, -, -, -, h4, h5⟩ := petal_turns hd
  have hw' : Unstable Γ d (l'.coord d.1) (slide Γ d (l.coord d.1) w) :=
    hL ▸ unstable_slide (l.coord d.1) hw
  have hl := ha d.1
  have hs := ha (stem Γ d).1
  have ho : ∀ c : E × Bool, (otherEnd c).1 = c.1 := fun _ => rfl
  have key : ∀ (m : XTropicalPoint Γ) (v : (E × Bool) × ℤ), Unstable Γ d (m.coord d.1) v →
      endColumn m a v 2 = ![a d.1, a d.1 * (a (stem Γ d).1)⁻¹] := by
    intro m v hv
    obtain ⟨hsw, -, hfst⟩ := unstable_spec (l := m) hd hv
    have h1 : (m.next v).1.1 = d.1 := hfst 0
    have hc : cornerTerm Γ a v = (a (stem Γ d).1)⁻¹ := by
      unfold cornerTerm
      rw [hv.1, h4, h5]
      simp only [ho]
      split_ifs <;> field_simp
    have hT : m.transport a v 2 = m.stepMatrix a v * (aCross a d.1 *
        aCorner (cornerTerm Γ a (m.next v))) := by
      rw [transport_succ', transport_succ', transport_zero, mul_one]
      congr 1
      rw [stepMatrix, if_pos hsw, h1]
    have hF : turnFrame m a v * (if m.IsSwitch v then aCross a v.1.1 else 1) =
        if v.2 < 0 then 1 else aCross a v.1.1 := by
      unfold turnFrame
      by_cases hsw' : m.IsSwitch v <;> by_cases hj : v.2 < 0 <;>
        simp [hsw', hj, aCross_mul_self a (ha v.1.1)]
    funext i
    rw [endColumn, hT, stepMatrix, ← mul_assoc, ← mul_assoc (turnFrame m a v), hF, hc, hv.1]
    simp only [ho]
    by_cases hj : v.2 < 0
    · rw [if_pos hj]
      fin_cases i <;>
        simp [aCross, aCorner, Matrix.mul_apply, Fin.sum_univ_two]
      field_simp
    · rw [if_neg hj]
      fin_cases i <;> simp [aCross, aCorner, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp
  rw [key l' _ hw', key l w hw]

/-- **The data of the winding at the end of a leaf**: a piece off the loop after which the leaf
winds, with the same column before and after the petal move. -/
theorem exists_endColumn (a : E → K) (ha : ∀ e, a e ≠ 0) {v : (E × Bool) × ℤ}
    (hv : v.1.1 ≠ d.1) (hp : v ∉ periodicPts l.next) :
    ∃ n m, (l.next^[n] v).1.1 ≠ d.1 ∧
      (¬ l.IsSwitch (l.next^[m] (l.next^[n] v)) ∧ Quiet l (l.next^[m] (l.next^[n] v))) ∧
      (¬ l'.IsSwitch (l'.next^[m] (slide Γ d (l.coord d.1) (l.next^[n] v))) ∧
        Quiet l' (l'.next^[m] (slide Γ d (l.coord d.1) (l.next^[n] v)))) ∧
      endColumn l' a (slide Γ d (l.coord d.1) (l.next^[n] v)) m =
        endColumn l a (l.next^[n] v) m := by
  obtain ⟨h', hL⟩ := petalMove_symm hd h
  by_cases hex : ∃ n, Unstable Γ d (l.coord d.1) (l.next^[n] v)
  · obtain ⟨n, hn⟩ := hex
    have key : ∀ (m : XTropicalPoint Γ) (w : (E × Bool) × ℤ), Unstable Γ d (m.coord d.1) w →
        ¬ m.IsSwitch (m.next^[2] w) ∧ Quiet m (m.next^[2] w) := fun m w hw => by
      obtain ⟨-, hq, -⟩ := unstable_spec (l := m) hd hw
      exact ⟨hq 0, hq.iterate 1⟩
    exact ⟨n, 2, fst_ne_of_unstable hd hn, key l _ hn,
      key l' _ (hL ▸ unstable_slide (l.coord d.1) hn), endColumn_unstable hd h a ha hn⟩
  push Not at hex
  have hall : ∀ i, l'.next^[i] (slide Γ d (l.coord d.1) v) =
      slide Γ d (l.coord d.1) (l.next^[i] v) := fun i => iterate_slide hd h i hv fun j _ => hex j
  obtain ⟨N, hN⟩ := exists_quiet hp
  -- a later piece off the loop
  obtain ⟨n, hnN, hn⟩ : ∃ n, N < n ∧ (l.next^[n] v).1.1 ≠ d.1 := by
    by_contra hcon
    push Not at hcon
    have late : ∀ j, ∃ i, j ≤ i ∧ (l.next^[i] v).1.1 ≠ d.1 := by
      intro j
      induction j with
      | zero => exact ⟨0, le_rfl, hv⟩
      | succ j ih =>
        obtain ⟨i, hi, hoff⟩ := ih
        by_cases hk : (l.next (l.next^[i] v)).1.1 = d.1
        · obtain ⟨-, -, h2⟩ := (next_slide hd h hoff (hex i)).2 hk
          exact ⟨i + 2, by omega, by rwa [iterate_succ_apply', iterate_succ_apply']⟩
        · exact ⟨i + 1, by omega, by rwa [iterate_succ_apply']⟩
    obtain ⟨i, hi, hoff⟩ := late (N + 1)
    exact hoff (hcon i (by omega))
  have hsign : ∀ i, (slide Γ d (l.coord d.1) (l.next^[i] v)).2 < 0 ↔ (l.next^[i] v).2 < 0 :=
    fun i => sign_eq_of_next (hall i) (hall (i + 1))
  have hsw : ∀ i, l'.IsSwitch (slide Γ d (l.coord d.1) (l.next^[i + 1] v)) ↔
      l.IsSwitch (l.next^[i + 1] v) := fun i => by
    rw [← hall, iterate_succ_apply', iterate_succ_apply' l.next]
    refine isSwitch_next_congr (by rw [hall]; rfl) ?_ ?_
    · rw [← iterate_succ_apply' l'.next, ← iterate_succ_apply' l.next, hall]; rfl
    · rw [← iterate_succ_apply' l'.next, ← iterate_succ_apply' l'.next,
        ← iterate_succ_apply' l.next, ← iterate_succ_apply' l.next, hall]; rfl
  obtain ⟨n, rfl⟩ : ∃ i, n = i + 1 := ⟨n - 1, by omega⟩
  have hq : ∀ i, N < i → ¬ l.IsSwitch (l.next^[i] v) := fun i hi hs => hN (i - N - 1) (by
    rw [← iterate_add_apply, show i - N - 1 + 1 + N = i by omega]; exact hs)
  have hns : ¬ l'.IsSwitch (slide Γ d (l.coord d.1) (l.next^[n + 1] v)) :=
    (hsw n).not.2 (hq _ hnN)
  refine ⟨n + 1, 0, hn, ⟨hq _ hnN, fun i => ?_⟩, ⟨hns, fun i => ?_⟩, ?_⟩
  · rw [iterate_zero_apply, ← iterate_add_apply]
    exact hq _ (by omega)
  · rw [iterate_zero_apply, ← hall, ← iterate_add_apply,
      show i + 1 + (n + 1) = i + (n + 1) + 1 by omega, hall]
    exact (hsw _).not.2 (hq _ (by omega))
  · funext i
    simp only [endColumn, transport_zero, mul_one]
    unfold turnFrame
    simp only [hsign, iff_false_right hns, iff_false_right (hq _ hnN)]
    rfl

omit [Fintype E] in
/-- Leaves with a diagonal piece correspond to leaves with a diagonal piece. -/
theorem hasSwitch_slide {v : (E × Bool) × ℤ} (hv : v.1.1 ≠ d.1) (hs : HasSwitch l v) :
    HasSwitch l' (slide Γ d (l.coord d.1) v) := by
  obtain ⟨h', hL⟩ := petalMove_symm hd h
  set L := l.coord d.1 with hLdef
  have hΦ : ∀ u, l'.rev (slide Γ d L u) = slide Γ d L (l.rev u) := rev_slide hd h
  -- a winding around the petal has a diagonal piece
  have wind : ∀ u : (E × Bool) × ℤ, u.1.1 ≠ d.1 → (∃ n, Unstable Γ d L (l.next^[n] u)) →
      HasSwitch l' (slide Γ d L u) := by
    rintro u hu ⟨n, hn⟩
    have e := iterate_slide_of_off hd h hu (N := n) (fst_ne_of_unstable hd hn) le_rfl
    have hn' : Unstable Γ d (l'.coord d.1) (l'.next^[n] (slide Γ d L u)) :=
      e ▸ hL ▸ unstable_slide L hn
    refine ⟨_, (unstable_spec hd hn').1, ?_⟩
    rw [← iterate_succ_apply' l'.next]
    exact (sameLeaf_iterate _ _).symm
  have back : HasSwitch l' (slide Γ d L (l.rev v)) → HasSwitch l' (slide Γ d L v) := by
    rintro ⟨t, ht, hleaf⟩
    refine ⟨l'.rev t, (isSwitch_rev l' t).2 ht, ?_⟩
    have h1 := hleaf.rev
    rwa [hΦ, rev_rev] at h1
  have hv' : (l.rev v).1.1 ≠ d.1 := hv
  by_cases h1 : ∃ n, Unstable Γ d L (l.next^[n] v)
  · exact wind v hv h1
  by_cases h2 : ∃ n, Unstable Γ d L (l.next^[n] (l.rev v))
  · exact back (wind _ hv' h2)
  push Not at h1 h2
  -- otherwise both halves of the leaf correspond piece by piece
  have fwd : ∀ u : (E × Bool) × ℤ, u.1.1 ≠ d.1 → (∀ i, ¬ Unstable Γ d L (l.next^[i] u)) →
      ¬ Unstable Γ d L (l.rev u) → ∀ k, l.IsSwitch (l.next^[k] u) →
        HasSwitch l' (slide Γ d L u) := by
    intro u hu hall hrev k hk
    have e : ∀ i, l'.next^[i] (slide Γ d L u) = slide Γ d L (l.next^[i] u) := fun i =>
      iterate_slide hd h i hu fun j _ => hall j
    refine ⟨l'.next^[k] (slide Γ d L u), ?_, (sameLeaf_iterate k _).symm⟩
    cases k with
    | zero => exact (isSwitch_slide hd h hu (hall 0) hrev).2 hk
    | succ k =>
      rw [iterate_succ_apply'] at hk ⊢
      refine (isSwitch_next_congr (by rw [e]; rfl) ?_ ?_).2 hk
      · rw [← iterate_succ_apply' l'.next, ← iterate_succ_apply' l.next, e]; rfl
      · rw [← iterate_succ_apply' l'.next, ← iterate_succ_apply' l'.next,
          ← iterate_succ_apply' l.next, ← iterate_succ_apply' l.next, e]; rfl
  obtain ⟨t, ht, hleaf⟩ := hs
  rcases hleaf.exists_iterate with ⟨k, hk⟩ | ⟨k, hk⟩
  · refine back (fwd _ hv' h2 (by rw [rev_rev]; exact h1 0) k ?_)
    rw [← hk, next_iterate_rev]
    exact (isSwitch_rev l t).2 ht
  · exact fwd v hv h1 (h2 0) k (hk ▸ ht)

/-- Every leaf that joins two holes corresponds to one. -/
theorem exists_arc_match {b : (E × Bool) × ℤ} (hb : b ∈ l.initial) :
    ∃ v : (E × Bool) × ℤ, v.1.1 ≠ d.1 ∧ SameLeaf l b v ∧
      ∃ b' ∈ l'.initial, SameLeaf l' b' (slide Γ d (l.coord d.1) v) := by
  obtain ⟨hsw, -⟩ := (mem_initial_iff l b).1 hb
  obtain ⟨v, hv, hbv⟩ := exists_off hd hsw
  obtain ⟨t, ht, htv⟩ := hasSwitch_slide hd h hv ⟨b, hsw, hbv⟩
  have hp : t ∉ periodicPts l'.next := fun hp => IXFlip.notMem_periodicPts_of_mem_initial hb
    (hbv.symm.mem_periodicPts ((mem_periodicPts_slide hd h hv).1 (htv.mem_periodicPts hp)))
  obtain ⟨b', hb', hb't⟩ := IXFlip.exists_mem_initial ht hp
  exact ⟨v, hv, hbv, b', hb', hb't.trans htv⟩

/-- A closed leaf corresponds to a closed leaf along the same path. -/
theorem closed_slide {s : (E × Bool) × ℤ} (hs : s ∈ l.closed) :
    slide Γ d (l.coord d.1) s ∈ l'.closed ∧ l'.route (slide Γ d (l.coord d.1) s) = l.route s := by
  obtain ⟨hsw, hper⟩ := (mem_closed_iff l s).1 hs
  obtain ⟨v, hv, hsv⟩ := exists_off hd hsw
  have hvp := hsv.mem_periodicPts hper
  obtain ⟨m, rfl⟩ := hsv.symm.exists_iterate_of_periodic hvp
  set L := l.coord d.1
  have e : ∀ n, l'.next^[n] (slide Γ d L (l.next^[m] v)) =
      slide Γ d L (l.next^[n] (l.next^[m] v)) := fun n => by
    rw [← iterate_slide_of_periodic hd h hv hvp m, ← iterate_add_apply, ← iterate_add_apply]
    exact iterate_slide_of_periodic hd h hv hvp _
  have hmin : minimalPeriod l'.next (slide Γ d L (l.next^[m] v)) =
      minimalPeriod l.next (l.next^[m] v) := minimalPeriod_eq_minimalPeriod_iff.2 fun n => by
    simp only [IsPeriodicPt, IsFixedPt, e, (slide Γ d L).injective.eq_iff]
  refine ⟨(mem_closed_iff l' _).2 ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨P, hP, hp⟩ := hper
    obtain ⟨Q, rfl⟩ : ∃ Q, P = Q + 1 := ⟨P - 1, by omega⟩
    rw [← hp.eq] at hsw ⊢
    rw [← e, iterate_succ_apply']
    rw [iterate_succ_apply'] at hsw
    refine (isSwitch_next_congr (by rw [e]; rfl) ?_ ?_).2 hsw
    · rw [← iterate_succ_apply' l'.next, ← iterate_succ_apply' l.next, e]; rfl
    · rw [← iterate_succ_apply' l'.next, ← iterate_succ_apply' l'.next,
        ← iterate_succ_apply' l.next, ← iterate_succ_apply' l.next, e]; rfl
  · rw [← minimalPeriod_pos_iff_mem_periodicPts, hmin, minimalPeriod_pos_iff_mem_periodicPts]
    exact hper
  · simp only [XTropicalPoint.route, hmin, e, fst_slide]

/-- Corresponding leaves that join two holes have the same length. -/
theorem arc_petalMove (a : E → K) (ha : ∀ e, a e ≠ 0) {b b' v : (E × Bool) × ℤ}
    (hb : b ∈ l.initial) (hb' : b' ∈ l'.initial) (hv : v.1.1 ≠ d.1) (hbv : SameLeaf l b v)
    (hb'v : SameLeaf l' b' (slide Γ d (l.coord d.1) v)) :
    (l.transport a b (l.lastTime b) * aCross a (l.lastSwitch b).1.1) 0 1 =
      (l'.transport a b' (l'.lastTime b') * aCross a (l'.lastSwitch b').1.1) 0 1 := by
  have hp : v ∉ periodicPts l.next := fun hp =>
    IXFlip.notMem_periodicPts_of_mem_initial hb (hbv.symm.mem_periodicPts hp)
  have hp' : l.rev v ∉ periodicPts l.next := by
    rintro ⟨P, hP, hr⟩
    refine hp (mk_mem_periodicPts hP ?_)
    have h1 := IXFlip.next_iterate_rev_of_eq l hr.eq
    rwa [rev_rev] at h1
  obtain ⟨n, m, hw, ⟨h1, q1⟩, ⟨h1', q1'⟩, hc1⟩ := exists_endColumn hd h a ha hv hp
  obtain ⟨n₀, m₀, hw₀, ⟨h0, q0⟩, ⟨h0', q0'⟩, hc0⟩ :=
    exists_endColumn hd h a ha (v := l.rev v) hv hp'
  set w := l.next^[n] v with hwdef
  set w₀ := l.next^[n₀] (l.rev v) with hw₀def
  have hM : l.next^[n + n₀] (l.rev w₀) = w := by
    rw [iterate_add_apply, hw₀def, next_iterate_rev, rev_rev]
  have hP : ∀ i ≤ n + n₀, l'.next^[i] (l'.rev (slide Γ d (l.coord d.1) w₀)) =
      slide Γ d (l.coord d.1) (l.next^[i] (l.rev w₀)) := fun i hi => by
    rw [rev_slide hd h]
    exact iterate_slide_of_off hd h (show (l.rev w₀).1.1 ≠ d.1 from hw₀) (hM ▸ hw) hi
  have hbw : SameLeaf l b w := hbv.trans (sameLeaf_iterate n v)
  have hbw' : SameLeaf l' b' (slide Γ d (l.coord d.1) w) :=
    hb'v.trans ((sameLeaf_slide hd h hv hw).2 (sameLeaf_iterate n v))
  rw [arc_eq_ends a ha hb hbw hM h0 q0 h1 q1,
    arc_eq_ends a ha hb' hbw' (M := n + n₀) ((hP _ le_rfl).trans (by rw [hM]))
      h0' q0' h1' q1', fst_slide]
  have hmap : ((List.range (n + n₀ + 1)).map fun i =>
      (l'.next^[i] (l'.rev (slide Γ d (l.coord d.1) w₀))).1) =
      (List.range (n + n₀ + 1)).map fun i => (l.next^[i] (l.rev w₀)).1 :=
    List.map_congr_left fun i hi => by
      rw [hP i (Nat.lt_succ_iff.1 (List.mem_range.1 hi))]; rfl
  rw [hmap]
  exact flipMatrix_mul_mul_congr _ _ _ _ _ _ (fun i => (congrFun hc0 i).symm)
    (fun i => (congrFun hc1 i).symm)

/-- **The petal move keeps the function of the curves.** -/
theorem curveValue_petalMove (a : E → K) (ha : ∀ e, a e ≠ 0) :
    l'.curveValue a = l.curveValue a := by
  classical
  obtain ⟨h', hL⟩ := petalMove_symm hd h
  have hclosed : l'.closed = l.closed.image (slide Γ d (l.coord d.1)) := by
    refine Finset.Subset.antisymm (fun t ht => ?_) ?_
    · have h1 := (closed_slide hd h' ht).1
      rw [hL] at h1
      refine Finset.mem_image.2 ⟨_, h1, ?_⟩
      have h2 := slide_neg_slide (Γ := Γ) (d := d) (-l.coord d.1) t
      rwa [neg_neg] at h2
    · intro t ht
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 ht
      exact (closed_slide hd h hs).1
  have hmult : ∀ s ∈ l.closed, l'.mult (slide Γ d (l.coord d.1) s) = l.mult s := fun s hs => by
    unfold XTropicalPoint.mult
    rw [hclosed, Finset.filter_image, Finset.card_image_of_injective _ (Equiv.injective _)]
    congr 1
    refine Finset.filter_congr fun t ht => ?_
    rw [(closed_slide hd h ht).2, (closed_slide hd h hs).2]
  let R : (E × Bool) × ℤ → (E × Bool) × ℤ → Prop := fun b b' =>
    ∃ v : (E × Bool) × ℤ, v.1.1 ≠ d.1 ∧ SameLeaf l b v ∧
      SameLeaf l' b' (slide Γ d (l.coord d.1) v)
  unfold XTropicalPoint.curveValue
  congr 1
  · refine IXFlip.prod_image_pair_congr (fun s s' => slide Γ d (l.coord d.1) s = s') ?_ ?_ ?_ ?_
    · exact fun s hs => ⟨_, (closed_slide hd h hs).1, rfl⟩
    · intro s' hs'
      rw [hclosed] at hs'
      exact Finset.mem_image.1 hs'
    · rintro s hs t ht - - - - rfl rfl
      rw [(closed_slide hd h hs).2, (closed_slide hd h ht).2]
    · rintro s hs - hs' rfl
      rw [hmult s hs, IXFlip.trace_transport_eq l a (fun b _ => ha b.1) hs,
        IXFlip.trace_transport_eq l' a (fun b _ => ha b.1) hs', (closed_slide hd h hs).2]
  · refine IXFlip.prod_image_pair_congr R ?_ ?_ ?_ ?_
    · intro b hb
      obtain ⟨v, hv, hbv, b', hb', hb'v⟩ := exists_arc_match hd h hb
      exact ⟨b', hb', v, hv, hbv, hb'v⟩
    · intro b' hb'
      obtain ⟨v, hv, hbv, b, hb, hb'v⟩ := exists_arc_match hd h' hb'
      rw [hL] at hb'v
      refine ⟨b, hb, slide Γ d (-l.coord d.1) v, hv, hb'v, ?_⟩
      have h2 := slide_neg_slide (Γ := Γ) (d := d) (-l.coord d.1) v
      rw [neg_neg] at h2
      rwa [h2]
    · intro b hb c hc b' hb' c' hc' ⟨u, hu, hbu, hbu'⟩ ⟨v, hv, hcv, hcv'⟩
      have e1 : ∀ {l₀ : XTropicalPoint Γ} {x y z w}, SameLeaf l₀ x z → SameLeaf l₀ y w →
          (SameLeaf l₀ x y ↔ SameLeaf l₀ z w) := fun hx hy =>
        ⟨fun e => (hx.symm.trans e).trans hy, fun e => (hx.trans e).trans hy.symm⟩
      rw [IXFlip.arcName_eq_iff hb hc, IXFlip.arcName_eq_iff hb' hc', e1 hbu hcv,
        e1 hbu hcv.rev, e1 hbu' hcv', e1 hbu' hcv'.rev, rev_slide hd h,
        sameLeaf_slide hd h hu hv, sameLeaf_slide hd h hu (show (l.rev v).1.1 ≠ d.1 from hv)]
    · intro b hb b' hb' ⟨v, hv, hbv, hb'v⟩
      exact arc_petalMove hd h a ha hb hb' hv hbv hb'v

end Petal

end ConjectureProofs.FGDuality.Reversal
