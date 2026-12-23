/-
The two orders of two minima at the first two points.
-/
import Canon.Lemmas.BorderedKnot.Invariance.MinimaFirst.FirstLegs
import Canon.Lemmas.BorderedKnot.Invariance.MinimaFirst.Lower
import Canon.Lemmas.BorderedKnot.Invariance.MinimaFirst.LowMoves
import Canon.Lemmas.BorderedKnot.Invariance.MinimaFirst.Passing

/-!
# The two orders at the first two points

A move further right passes two minima as a move four places to the left.  On the two moves that
exchange the intervals `0` and `2` two leftmost minima use the swap of the inner one and the loop
of the outer one; the minimum at `3` passes each move and the leftmost minimum below it makes the
swap.  So both products are minima pairs.

This file contains lemmas and auxiliary definitions for them only.

## Main results

* `BorderedKnot.MinimaFirst.isMinimaPair_lower`: two leftmost minima.
* `BorderedKnot.MinimaFirst.isMinimaPair_upper`: the minimum at `3` above a leftmost one, given
  its values on the exchanges at its legs.
-/

namespace BorderedKnot.MinimaFirst

open SliceState SliceAlgebra DAOperations Duality PureElement

attribute [local instance] Classical.propDecidable

variable {m k c : ℕ} {S T : Finset ℕ}

/-- The degree of a move. -/
theorem maslov_move {t : ℕ} (ht : t ∈ Finset.Icc 1 m) {a : PureElement m k S} (ha : IsMove t a) :
    a.maslov = -(if t ∈ S then 1 else 0) := by
  have hsum := a.neg_maslov_eq
  by_cases hS : t ∈ S
  · rw [Finset.sum_eq_single t (fun s _ hne => by simp [ha.totalWeight, ha.2, hne])
      fun h => absurd (Finset.mem_inter.2 ⟨hS, ht⟩) h] at hsum
    simp [ha.totalWeight, ha.2] at hsum
    rw [if_pos hS]
    omega
  · rw [Finset.sum_eq_zero fun s hs => ?_] at hsum
    · rw [if_neg hS]
      omega
    · have : s ≠ t := fun e => hS (e ▸ (Finset.mem_inter.1 hs).1)
      simp [ha.totalWeight, ha.2, this]

/-- A flat minimum with gradings zero has no operation without inputs. -/
theorem op_nil_eq_zero {S₂ : Finset ℕ} {M : DAOperations (m - 2) (k - 1) S₂ m k S}
    (hM : M.IsDABimodule) (hflat : IsFlatMinimum c M) (hgr : ∀ v, M.maslov v = 0) (x y : M.Gen) :
    M.op x [] y = 0 := by
  by_contra hne
  obtain ⟨v, hv⟩ := Duality.exists_coeff_ne_zero hne
  have h1 := hM.maslov_op x [] y v hv
  have := eq_idem_of_flat hM hflat (fun t _ _ => by simp [inputWeight]) hv
  subst this
  simp [hgr, (idem_gradings (M.left x)).1] at h1

/-- Steps that read two inputs take them together or one by one. -/
theorem steps_pair {m₂ k₂ : ℕ} {S₂ : Finset ℕ} {M : DAOperations m₂ k₂ S₂ m k S}
    (hnil : ∀ x y, M.op x [] y = 0) {a b : PureElement m k S} {x y : M.Gen}
    {steps : List M.Step} (hfl : (steps.map fun s => s.1).flatten = [a, b])
    (hc : M.pathCoeff x steps y ≠ 0) :
    steps.length = 1 ∨ ∃ b₁ b₂ z, steps = [([a], b₁, z), ([b], b₂, y)] ∧
      coeff (M.op x [a] z) b₁ ≠ 0 ∧ coeff (M.op z [b] y) b₂ ≠ 0 := by
  have hne : ∀ {x z : M.Gen} {u : List (PureElement m k S)} {e : PureElement m₂ k₂ S₂},
      coeff (M.op x u z) e ≠ 0 → u ≠ [] := fun h e => h (by rw [e, hnil]; rfl)
  rcases steps with _ | ⟨⟨u, e, z⟩, r⟩
  · simp at hfl
  simp only [pathCoeff] at hc
  obtain ⟨he, hr⟩ := mul_ne_zero_iff.1 hc
  rcases r with _ | ⟨⟨u', e', z'⟩, r⟩
  · exact Or.inl rfl
  simp only [pathCoeff] at hr
  obtain ⟨he', hr'⟩ := mul_ne_zero_iff.1 hr
  obtain ⟨a₁, v, rfl⟩ := List.exists_cons_of_ne_nil (hne he)
  obtain ⟨b₁, v', rfl⟩ := List.exists_cons_of_ne_nil (hne he')
  simp only [List.map_cons, List.flatten_cons, List.cons_append, List.cons.injEq] at hfl
  obtain ⟨rfl, hfl⟩ := hfl
  rcases v with _ | ⟨a₂, v⟩
  swap
  · simp at hfl
  simp only [List.nil_append, List.cons.injEq, List.append_eq_nil_iff] at hfl
  obtain ⟨rfl, rfl, hfr⟩ := hfl
  rcases r with _ | ⟨⟨u'', e'', z''⟩, r⟩
  · simp only [pathCoeff] at hr'
    split_ifs at hr' with hz
    · subst hz
      exact Or.inr ⟨e, e', z, rfl, he, he'⟩
    · exact absurd rfl hr'
  · simp only [pathCoeff] at hr'
    obtain ⟨he'', -⟩ := mul_ne_zero_iff.1 hr'
    simp only [List.map_cons, List.flatten_cons, List.append_eq_nil_iff] at hfr
    exact absurd hfr.1 (hne he'')

/-- The states along the two moves of an exchange of the intervals `0` and `2`. -/
theorem exchange_states {x y : IdemState m k} {t t' : ℕ} {e₁ e₂ : PureElement m k S}
    (hx : IsTwiceCupped x.1) (htt : t = 1 ∧ t' = 2 ∨ t = 2 ∧ t' = 1) (h₁ : IsMove t e₁)
    (h₂ : IsMove t' e₂) (hl : e₁.left = x) (hmid : e₁.right = e₂.left) (hr : e₂.right = y) :
    4 ∈ x.1 ∧ ∃ a b, (t = 1 ∧ t' = 2 ∧ a = 2 ∧ b = 0 ∨ t = 2 ∧ t' = 1 ∧ a = 0 ∧ b = 2) ∧
      b ∈ x.1 ∧ a ∉ x.1 ∧ e₁.right.1 = insert 1 (x.1.erase b) ∧
        y.1 = insert a (x.1.erase b) := by
  obtain ⟨h1, -, hcup⟩ := hx
  have hm2 := move_cases h₂ (by omega)
  rw [← hmid, hr] at hm2
  have hm1 := move_cases h₁ (by omega)
  rw [hl] at hm1
  rcases htt with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases hm1 with ⟨p, -, e⟩ | ⟨p, -, -⟩
    swap
    · exact absurd p h1
    simp only [Nat.sub_self, Nat.reduceSub] at p e hm2
    rcases hm2 with ⟨-, q, f⟩ | ⟨-, q, -⟩
    swap
    · exact absurd (by rw [e]; simp) q
    have h2 : 2 ∉ x.1 := fun h2 => q (by rw [e]; simp [h2])
    refine ⟨?_, 2, 0, Or.inl ⟨rfl, rfl, rfl, rfl⟩, p, h2, e, ?_⟩
    · rcases hcup with ⟨-, h⟩ | ⟨-, h⟩ | ⟨h, -⟩ <;> first | exact h | exact absurd h h2
    · rw [f, e, Finset.erase_insert (by simp [h1])]
  · rcases hm1 with ⟨p, -, -⟩ | ⟨p, -, e⟩
    · exact absurd p h1
    simp only [Nat.sub_self, Nat.reduceSub] at e hm2
    rcases hm2 with ⟨-, q, -⟩ | ⟨-, q, f⟩
    · exact absurd (by rw [e]; simp) q
    have h0 : 0 ∉ x.1 := fun h0 => q (by rw [e]; simp [h0])
    refine ⟨?_, 0, 2, Or.inr ⟨rfl, rfl, rfl, rfl⟩, p, h0, e, ?_⟩
    · rcases hcup with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩ <;> first | exact h | exact absurd h h0
    · rw [f, e, Finset.erase_insert (by simp [h1])]

/-- An exchange among the first three intervals passes below a minimum at `3` next to an occupied
interval `4`. -/
theorem belowMinimum_exchange {x y : IdemState m k} (hx : IsPreferred m 3 x.1)
    (hy : IsPreferred m 3 y.1) {a b : ℕ} (ha : a ≤ 2) (hb : b ≤ 2) (h4 : 4 ∈ x.1)
    (hval : y.1 = insert a (x.1.erase b)) :
    (belowMinimum y hy).1 = insert a ((belowMinimum x hx).1.erase b) := by
  ext v
  simp only [Finset.mem_insert, Finset.mem_erase, mem_belowMinimum_three, hval]
  rcases (show v < 2 ∨ v = 2 ∨ 2 < v by omega) with hv | rfl | hv
  · simp [hv]
  · simp [h4, show ¬ 4 = a by omega, show ¬ 4 = b by omega]
  · simp [show ¬ v < 2 by omega, show v ≠ 2 by omega, show v ≠ a by omega, show v ≠ b by omega,
      show v + 2 ≠ a by omega, show v + 2 ≠ b by omega]

/-- From the second point on the counts below two minima are those above moved four places. -/
theorem countFrom_left_twoMinima (hc : c = 1 ∨ c = 3)
    (p : ((reducedMinimumOver (m - 2) (k - 1) T 1 (minimumPoints c S)).box
      (reducedMinimumOver m k (minimumPoints c S) c S)).Gen) {s : ℕ} (hs : 1 ≤ s) :
    countFrom (((reducedMinimumOver (m - 2) (k - 1) T 1 (minimumPoints c S)).box
        (reducedMinimumOver m k (minimumPoints c S) c S)).left p).1 s =
      countFrom (((reducedMinimumOver (m - 2) (k - 1) T 1 (minimumPoints c S)).box
        (reducedMinimumOver m k (minimumPoints c S) c S)).right p).1 (s + 4) := by
  obtain ⟨f, hf⟩ := MinimumStack.exists_eq_minimumOf m k (minimumPoints c S) c S
  revert p
  rw [hf]
  intro p
  show countFrom (belowMinimum p.1.1.1 p.1.1.2).1 s = countFrom p.1.2.1.1 (s + 4)
  rw [countFrom_belowMinimum_of_le p.1.1.2 hs,
    show p.1.1.1 = belowMinimum p.1.2.1 p.1.2.2 from p.2,
    countFrom_belowMinimum_of_le p.1.2.2 (by omega)]

/-- A move further right passes two minima as a move. -/
theorem twoMinima_farMove (hc : c = 1 ∨ c = 3) (hm : 4 ≤ m) (hS : S ⊆ Finset.Icc 1 m)
    (h12 : 1 ∈ S ↔ 2 ∉ S) (h34 : 3 ∈ S ↔ 4 ∉ S)
    {p q : ((reducedMinimumOver (m - 2) (k - 1) T 1 (minimumPoints c S)).box
      (reducedMinimumOver m k (minimumPoints c S) c S)).Gen}
    {t : ℕ} {f : PureElement m k S} (hf : IsMove t f) (ht : 5 ≤ t)
    (hl : f.left = ((reducedMinimumOver (m - 2) (k - 1) T 1 (minimumPoints c S)).box
      (reducedMinimumOver m k (minimumPoints c S) c S)).right p)
    (hr : f.right = ((reducedMinimumOver (m - 2) (k - 1) T 1 (minimumPoints c S)).box
      (reducedMinimumOver m k (minimumPoints c S) c S)).right q) :
    ((reducedMinimumOver (m - 2) (k - 1) T 1 (minimumPoints c S)).box
      (reducedMinimumOver m k (minimumPoints c S) c S)).op p [f] q ≠ 0 := by
  rw [box_op_clear hc hm h12 h34 hS
    (minimum_readsLow c (by omega) (by omega) S hS (legs_twoMinima hc h12 h34).1)
    (fun v hv => by simp [inputWeight, hf.totalWeight]; omega),
    if_pos ⟨f, rfl, hl, hr⟩]
  have hk := fun {s : ℕ} (hs : 1 ≤ s) => countFrom_left_twoMinima hc p hs
  have hk' := fun {s : ℕ} (hs : 1 ≤ s) => countFrom_left_twoMinima hc q hs
  have h0 : ∀ z w : IdemState (m - 2 - 2) (k - 1 - 1), countFrom z.1 0 = countFrom w.1 0 :=
    fun z w => by rw [countFrom_zero, countFrom_zero, z.card, w.card]
  have hle : ∀ (z : Finset ℕ), countFrom z 1 ≤ countFrom z 0 := fun z => by
    have := countFrom_eq_succ_add_ind z 0
    rw [zero_add] at this
    have hb : 0 ≤ ind z 0 := by unfold ind; split_ifs <;> omega
    omega
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, List.foldr_cons,
    List.foldr_nil, hf.2, Finset.union_empty, Finset.filter_empty, Finset.image_empty]
  unfold PureElement.ofData
  split_ifs with hcond
  · exact Finsupp.single_ne_zero.2 one_ne_zero
  refine absurd ⟨fun v => ?_, fun v => ?_, fun v hv => ?_, Finset.empty_subset _, ?_⟩ hcond
  · rcases Nat.eq_zero_or_pos v with rfl | hv
    · simp [h0 _ (((reducedMinimumOver (m - 2) (k - 1) T 1 (minimumPoints c S)).box
        (reducedMinimumOver m k (minimumPoints c S) c S)).left q)]
    · beta_reduce
      rw [if_neg (by omega), hk hv, hk' hv, ← hl, ← hr]
      exact f.min_le _
  · rcases Nat.eq_zero_or_pos v with rfl | hv
    · simp [h0 _ (((reducedMinimumOver (m - 2) (k - 1) T 1 (minimumPoints c S)).box
        (reducedMinimumOver m k (minimumPoints c S) c S)).left q)]
    · beta_reduce
      rw [if_neg (by omega), hk hv, hk' hv, ← hl, ← hr]
      exact f.parity _
  · beta_reduce
    rcases hv with rfl | hv
    · rfl
    · rw [if_neg (by omega), f.support _ (Or.inr (by omega))]
  · rintro (hclose | ⟨i, j, hij, -, -, -, hrun⟩)
    · refine hclose fun a => ?_
      have hcl : Close f.left.1 f.right.1 := by
        by_contra hh
        exact f.not_vanishes (Or.inl hh)
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · exact ⟨(hle _).trans (h0 _ _).le, (hle _).trans (h0 _ _).le⟩
      · rw [hk (s := a + 1) (by omega), hk' (s := a + 1) (by omega), hk ha, hk' ha, ← hl, ← hr,
          show a + 1 + 4 = a + 4 + 1 by omega]
        exact hcl (a + 4)
    · have := (hrun j hij le_rfl).2
      simp only [show j ≠ 0 by omega, if_false, hf.1] at this
      split_ifs at this <;> omega

/-- Two leftmost minima read the exchange. -/
theorem lowerMinima_exchange (hm : 4 ≤ m) (hS : S ⊆ Finset.Icc 1 m) (h12 : 1 ∈ S ↔ 2 ∉ S)
    (h34 : 3 ∈ S ↔ 4 ∉ S)
    {p q : (lowerMinima m k S).Gen} {t t' : ℕ} {e₁ e₂ : PureElement m k S}
    (htt : t = 1 ∧ t' = 2 ∨ t = 2 ∧ t' = 1) (h₁ : IsMove t e₁) (h₂ : IsMove t' e₂)
    (hl : e₁.left = (lowerMinima m k S).right p) (hmid : e₁.right = e₂.left)
    (hr : e₂.right = (lowerMinima m k S).right q) :
    (lowerMinima m k S).op p [e₁, e₂] q ≠ 0 := by
  obtain ⟨-, a, b, hab, hb, ha, hmidv, hy⟩ :=
    exchange_states (lowerMinima_right p).2 htt h₁ h₂ hl hmid hr
  have hcross : ∀ (T : Finset ℕ) (i : ℕ), 1 ≤ i → i + 1 ≤ m →
      (positiveCrossing m k T i).IsDABimodule := fun _ _ _ _ => positiveCrossing_isDABimodule
  have hM := minimum_isDABimodule (k := k) hcross (c := 1) le_rfl (by omega) hS h12
  have hflat := minimum_flat (k := k) hcross (c := 1) le_rfl (by omega) hS h12
  have hval : coeff ((reducedMinimumOver m k (minimumPoints 1 S) 1 S).op p.1.2 [e₁, e₂] q.1.2)
      (idem ((reducedMinimumOver m k (minimumPoints 1 S) 1 S).left p.1.2)) = 1 := by
    rcases hab with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · exact minimum_one_reverseSwap p.1.2 q.1.2 hb (lowerMinima_right p).2.1 ha
        (fun v hv => by omega) hy e₁ e₂ h₁ h₂ hl hmidv hmid hr
    · exact minimum_one_swap p.1.2 q.1.2 hb ha hy e₁ e₂ h₁ h₂ hl hmidv hmid hr
  have hop := op_eq_idem_of_flat hM hflat (fun v v1 v2 => by
    rcases htt with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [inputWeight, h₁.totalWeight, h₂.totalWeight, v1, v2]) hval
  have hleft : (reducedMinimumOver m k (minimumPoints 1 S) 1 S).left p.1.2 =
      (reducedMinimumOver m k (minimumPoints 1 S) 1 S).left q.1.2 :=
    (hM.outgoing p.1.2 [e₁, e₂] q.1.2 _ (hval.trans_ne one_ne_zero)).2
  have hout : p.1.1 = q.1.1 := Subtype.ext (p.2.trans (hleft.trans q.2.symm))
  rw [box_op_of_single_step fun steps hfl hc _ => ?_]
  · change extend (fun b => (reducedMinimumOver (m - 2) (k - 1) (minimumPoints 1 (minimumPoints 1 S)) 1
      (minimumPoints 1 S)).op p.1.1 [b] q.1.1)
        ((reducedMinimumOver m k (minimumPoints 1 S) 1 S).op p.1.2 [e₁, e₂] q.1.2) ≠ 0
    rw [hop, extend_basisElem, ← hout,
      show (reducedMinimumOver m k (minimumPoints 1 S) 1 S).left p.1.2 =
        (reducedMinimumOver (m - 2) (k - 1) (minimumPoints 1 (minimumPoints 1 S)) 1
          (minimumPoints 1 S)).right p.1.1 from p.2.symm]
    have hN := minimum_isDABimodule (m := m - 2) (k := k - 1) (S := minimumPoints 1 S)
      (fun _ _ _ _ => positiveCrossing_isDABimodule) (c := 1) le_rfl (by omega)
      (minimumPoints_subset_line le_rfl (by omega) hS) (legs_twoMinima (Or.inl rfl) h12 h34).2
    rw [hN.unit_self p.1.1]
    exact Finsupp.single_ne_zero.2 one_ne_zero
  · refine (steps_pair (fun x y => op_nil_eq_zero hM hflat (fun _ => rfl) x y) hfl hc).resolve_right ?_
    rintro ⟨b₁, b₂, z, -, hb₁, -⟩
    have := (hflat _ _ _ b₁ hb₁).1
    rcases htt with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [inputWeight, h₁.totalWeight] at this

/-- The minimum at `3` above a leftmost one reads the exchange. -/
theorem upperMinima_exchange (hm : 4 ≤ m) (hS : S ⊆ Finset.Icc 1 m) (h12 : 1 ∈ S ↔ 2 ∉ S)
    (h34 : 3 ∈ S ↔ 4 ∉ S) {p q : (upperMinima m k S).Gen} {t t' : ℕ}
    {e₁ e₂ : PureElement m k S} (htt : t = 1 ∧ t' = 2 ∨ t = 2 ∧ t' = 1) (h₁ : IsMove t e₁)
    (h₂ : IsMove t' e₂) (hl : e₁.left = (upperMinima m k S).right p)
    (hmid : e₁.right = e₂.left) (hr : e₂.right = (upperMinima m k S).right q) :
    (upperMinima m k S).op p [e₁, e₂] q ≠ 0 := by
  obtain ⟨h4, a, b, hab, hb, ha, hmidv, hy⟩ :=
    exchange_states (upperMinima_right p).2 htt h₁ h₂ hl hmid hr
  obtain ⟨-, h3, -⟩ := (upperMinima_right p).2
  have ha2 : a ≤ 2 ∧ b ≤ 2 := by omega
  have hcross : ∀ (T : Finset ℕ) (i : ℕ), 1 ≤ i → i + 1 ≤ m →
      (positiveCrossing m k T i).IsDABimodule := fun _ _ _ _ => positiveCrossing_isDABimodule
  have hM := minimum_isDABimodule (k := k) hcross (c := 3) (by omega) (by omega) hS h34
  have hflat := minimum_flat (k := k) hcross (c := 3) (by omega) (by omega) hS h34
  have hlow := minimum_three_lowMove (k := k) hS h34
  unfold upperMinima at p q hl hr hb ha hmidv hy h3 h4 ⊢
  obtain ⟨f, hf⟩ := MinimumStack.exists_eq_minimumOf m k (minimumPoints 3 S) 3 S
  revert p q
  rw [hf] at hM hflat hlow ⊢
  set M := minimumOf m k S (minimumPoints 3 S) 3 f
  intro p q hl hr h4 hb ha hmidv hy h3
  -- the state in the middle and the two letters below
  have hz : IsPreferred m 3 e₁.right.1 :=
    ⟨⟨by omega, hm⟩, by rw [hmidv]; simp [h3],
      Or.inr (by rw [hmidv]; simp [h4]; omega)⟩
  let z : M.Gen := ⟨e₁.right, hz⟩
  have hop : ∀ (x y : M.Gen) (s : ℕ) (e : PureElement m k S), (s = 1 ∨ s = 2) → IsMove s e →
      e.left = M.right x → e.right = M.right y → 4 ∈ e.left.1 → (s = 1 → 2 ∉ e.left.1) →
        ∃ g, IsMove s g ∧ g.left = M.left x ∧ g.right = M.left y ∧
          M.op x [e] y = basisElem g := by
    intro x y s e hs he el er e4 e2
    have key : ∀ g, coeff (M.op x [e] y) g ≠ 0 →
        IsMove s g ∧ g.left = M.left x ∧ g.right = M.left y := fun g hg => by
      have hw : ∀ v, g.totalWeight v = if v = s then 1 else 0 := fun v => by
        by_cases hv : v ∈ Finset.Icc 1 (m - 2)
        · rw [(hflat x [e] y g hg).2 v hv]
          simp only [inputWeight, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
            add_zero, he.totalWeight, shiftUp]
          split_ifs <;> omega
        · have hg0 : v ∉ g.gens := fun hh => hv (Finset.mem_inter.1 (g.gens_subset hh)).2
          rw [Finset.mem_Icc] at hv
          rw [if_neg (by omega)]
          simp [totalWeight, g.support v (by omega), hg0]
      have hg0 := gens_eq_empty_of_le_one fun v => by rw [hw]; split_ifs <;> omega
      exact ⟨⟨fun v => by simpa [totalWeight, hg0] using hw v, hg0⟩, hM.outgoing x [e] y g hg⟩
    obtain ⟨g, hg⟩ := Duality.exists_coeff_ne_zero (hlow x y hs he el er e4 e2)
    obtain ⟨k1, k2, k3⟩ := key g hg
    refine ⟨g, k1, k2, k3, Finsupp.ext fun v => ?_⟩
    by_cases hv : v = g
    · subst hv
      exact ((by decide : ∀ r : ZMod 2, r ≠ 0 → r = 1) _ hg).trans Finsupp.single_eq_same.symm
    · refine (by_contra fun hne => hv ?_ : coeff (M.op x [e] y) v = 0).trans
        (Finsupp.single_eq_of_ne hv).symm
      obtain ⟨n1, n2, n3⟩ := key v hne
      exact PureElement.ext (n2.trans k2.symm) (n3.trans k3.symm)
        (funext fun w => (n1.1 w).trans (k1.1 w).symm) (n1.2.trans k1.2.symm)
  have ht : t = 1 ∨ t = 2 := by omega
  have ht' : t' = 1 ∨ t' = 2 := by omega
  obtain ⟨g₁, hg₁, g₁l, g₁r, hop₁⟩ := hop p.1.2 z t e₁ ht h₁ hl rfl
    (by rw [hl]; exact h4) fun e => by
      rw [hl]
      rcases hab with ⟨-, -, rfl, -⟩ | ⟨rfl, -, -, -⟩
      · exact ha
      · omega
  obtain ⟨g₂, hg₂, g₂l, g₂r, hop₂⟩ := hop z q.1.2 t' e₂ ht' h₂ hmid.symm hr
    (by rw [← hmid, hmidv]; simp [h4]; omega) fun e => by
      rcases hab with ⟨-, rfl, -, -⟩ | ⟨-, -, -, rfl⟩
      · omega
      · rw [← hmid, hmidv]; simp
  rw [box_op_eq_of_unique (as := [e₁, e₂]) [([e₁], g₁, z), ([e₂], g₂, q.1.2)] rfl ?_
    fun steps hfl hc => ?_]
  · -- the swap below
    have hx := mem_belowMinimum_three p.1.2.2
    have hpu : p.1.1.1 = belowMinimum p.1.2.1 p.1.2.2 := p.2
    have hqu : q.1.1.1 = belowMinimum q.1.2.1 q.1.2.2 := q.2
    have hval : coeff ((reducedMinimumOver (m - 2) (k - 1) (minimumPoints 1 (minimumPoints 1 S)) 1
        (minimumPoints 3 S)).op p.1.1 [g₁, g₂] q.1.1)
        (idem ((reducedMinimumOver (m - 2) (k - 1) (minimumPoints 1 (minimumPoints 1 S)) 1
          (minimumPoints 3 S)).left p.1.1)) = 1 := by
      rw [← minimumPoints_minimumPoints_three]
      have hy' : q.1.1.1.1 = insert a (p.1.1.1.1.erase b) := by
        rw [hpu, hqu]
        exact belowMinimum_exchange p.1.2.2 q.1.2.2 ha2.1 ha2.2 h4 hy
      have hm' : g₁.right.1 = insert 1 (p.1.1.1.1.erase b) := by
        rw [g₁r, hpu]
        exact belowMinimum_exchange p.1.2.2 z.2 (by omega) ha2.2 h4 hmidv
      have hl' : g₁.left = p.1.1.1 := g₁l.trans hpu.symm
      have hr' : g₂.right = q.1.1.1 := g₂r.trans hqu.symm
      have hp0 : ∀ v, v < 2 → (v ∈ p.1.1.1.1 ↔ v ∈ p.1.2.1.1) := fun v hv => by
        rw [hpu, hx, if_pos hv]
      have hp2 : 2 ∈ p.1.1.1.1 ↔ 2 ∈ p.1.2.1.1 := by
        rw [hpu, hx, if_neg (by omega), if_pos rfl]
        exact ⟨And.left, fun e => ⟨e, h4⟩⟩
      rcases hab with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · exact minimum_one_reverseSwap p.1.1 q.1.1 ((hp0 0 (by omega)).2 hb)
          p.1.1.2.2.1 (fun e => ha (hp2.1 e)) (fun v hv => by omega) hy' g₁ g₂ hg₁ hg₂ hl' hm'
          (g₁r.trans g₂l.symm) hr'
      · exact minimum_one_swap p.1.1 q.1.1 (hp2.2 hb) (fun e => ha ((hp0 0 (by omega)).1 e)) hy'
          g₁ g₂ hg₁ hg₂ hl' hm' (g₁r.trans g₂l.symm) hr'
    exact fun e => one_ne_zero (hval.symm.trans (congrArg (coeff · _) e))
  · simp [pathCoeff, hop₁, hop₂, coeff_eq, toFinsupp_basisElem]
  · have hnil : ∀ x y, M.op x [] y = 0 := op_nil_eq_zero hM hflat fun _ => rfl
    rcases steps_pair hnil hfl hc with hlen | ⟨b₁, b₂, z', rfl, hb₁, hb₂⟩
    · -- together the two moves have no value
      exfalso
      obtain ⟨⟨u, g, w⟩, rfl⟩ := List.length_eq_one_iff.1 hlen
      obtain rfl : u = [e₁, e₂] := by simpa using hfl
      simp only [pathCoeff] at hc
      obtain ⟨hg, -⟩ := mul_ne_zero_iff.1 hc
      have hdeg := hM.maslov_op _ _ _ g hg
      obtain ⟨-, hout⟩ := hflat _ _ _ g hg
      have hI : ∀ v, v = 1 ∨ v = 2 → v ∈ Finset.Icc 1 (m - 2) := fun v hv =>
        Finset.mem_Icc.2 ⟨by omega, by omega⟩
      have hwt : ∀ v, v = 1 ∨ v = 2 → g.totalWeight v = 1 := fun v hv => by
        rw [hout v (hI v hv)]
        simp only [inputWeight, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          h₁.totalWeight, h₂.totalWeight, shiftUp, show v < 3 by omega, if_true]
        split_ifs <;> omega
      have hm1 := maslov_move (Finset.mem_Icc.2 ⟨by omega, by omega⟩) h₁
      have hm2 := maslov_move (Finset.mem_Icc.2 ⟨by omega, by omega⟩) h₂
      obtain ⟨v, hv, hvS⟩ : ∃ v, (v = 1 ∨ v = 2) ∧ v ∈ S := by
        by_cases h : 1 ∈ S
        · exact ⟨1, Or.inl rfl, h⟩
        · exact ⟨2, Or.inr rfl, by by_contra h'; exact h (h12.2 h')⟩
      have hcost := g.upward_cost.2.1 v (Finset.mem_inter.2 ⟨mem_minimumPoints.2 (by
        rw [show shiftUp 3 v = v by unfold shiftUp; rw [if_pos (by omega)]]; exact hvS), hI v hv⟩)
      rw [hwt v hv] at hcost
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
        List.length_nil, hm1, hm2] at hdeg
      rw [show M.maslov w = 0 from rfl, show M.maslov p.1.2 = 0 from rfl] at hdeg
      rcases htt with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> by_cases h : 1 ∈ S <;>
        simp [h, h12.1] at hdeg <;> omega
    · obtain rfl : z' = z := Subtype.ext
        (hM.incoming _ _ _ (ne_zero_of_coeff hb₁)).2.symm
      rw [eq_of_coeff_basisElem hop₁ hb₁, eq_of_coeff_basisElem hop₂ hb₂]

/-- Two leftmost minima are a minima pair. -/
theorem isMinimaPair_lower (hm : 4 ≤ m) (hS : S ⊆ Finset.Icc 1 m) (h12 : 1 ∈ S ↔ 2 ∉ S)
    (h34 : 3 ∈ S ↔ 4 ∉ S) : IsMinimaPair (lowerMinima m k S) where
  bimodule := twoMinima_isDABimodule (c := 1) (Or.inl rfl) hm hS h12 h34 rfl
  flat := fun _ _ _ _ hb => weights_twoMinima (c := 1) (Or.inl rfl) hm hS h12 h34 rfl hb
  maslov := fun g => (twoMinima_gradings (c := 1) g).1
  twiceCupped := fun p => (lowerMinima_right p).2
  exists_gen := fun _ hz => exists_lowerMinima hm hz
  right_injective := lowerMinima_right_injective
  firstLegs := h12
  nextLegs := h34
  points := fun _ ht => mem_twoMinimaPoints (c := 1) (Or.inl rfl) rfl (Finset.mem_Icc.1 ht).1
  farMove := fun _ _ _ _ hf ht hl hr =>
    twoMinima_farMove (c := 1) (Or.inl rfl) hm hS h12 h34 hf ht hl hr
  exchange := fun _ _ _ _ _ _ htt h₁ h₂ hl hmid hr =>
    lowerMinima_exchange hm hS h12 h34 htt h₁ h₂ hl hmid hr
  next := fun _ _ ξ hξ hp hq => by
    rw [kappa_lowerMinima hm h34 hp hq hξ.maslov (Or.inl rfl) hξ.left_leg hξ.right_leg hξ.other]
    exact Finsupp.single_ne_zero.2 one_ne_zero

/-- The minimum at `3` above a leftmost one is a minima pair, given its values on the exchanges at
its legs. -/
theorem isMinimaPair_upper (hm : 4 ≤ m) (hS : S ⊆ Finset.Icc 1 m) (h12 : 1 ∈ S ↔ 2 ∉ S)
    (h34 : 3 ∈ S ↔ 4 ∉ S)
    (hnext : ∀ (p q : (upperMinima m k S).Gen) (ξ : DualBasis m k S), IsLegEntry 1 ξ →
      ξ.start = (upperMinima m k S).right p → ξ.stop = (upperMinima m k S).right q →
        kappa (DualBasis.retraction m k S) (upperMinima m k S).op p ξ q =
          basisElem (idem ((upperMinima m k S).left p))) :
    IsMinimaPair (upperMinima m k S) where
  bimodule := twoMinima_isDABimodule (Or.inr rfl) hm hS h12 h34
    (minimumPoints_minimumPoints_three S)
  flat := fun _ _ _ _ hb => weights_twoMinima (Or.inr rfl) hm hS h12 h34
    (minimumPoints_minimumPoints_three S) hb
  maslov := fun g => (twoMinima_gradings g).1
  twiceCupped := fun p => (upperMinima_right p).2
  exists_gen := fun _ hz => exists_upperMinima hm hz
  right_injective := upperMinima_right_injective
  firstLegs := h12
  nextLegs := h34
  points := fun _ ht => mem_twoMinimaPoints (Or.inr rfl) (minimumPoints_minimumPoints_three S)
    (Finset.mem_Icc.1 ht).1
  farMove := fun _ _ _ _ hf ht hl hr =>
    twoMinima_farMove (Or.inr rfl) hm hS h12 h34 hf ht hl hr
  exchange := fun _ _ _ _ _ _ htt h₁ h₂ hl hmid hr =>
    upperMinima_exchange hm hS h12 h34 htt h₁ h₂ hl hmid hr
  next := fun p q ξ hξ hp hq => by
    rw [hnext p q ξ hξ hp hq]
    exact Finsupp.single_ne_zero.2 one_ne_zero

end BorderedKnot.MinimaFirst
