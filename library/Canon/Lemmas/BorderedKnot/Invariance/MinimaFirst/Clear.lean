/-
A minimum on inputs without weight up to its second leg.
-/
import Canon.Lemmas.BorderedKnot.CrossingBimodule
import Canon.Lemmas.BorderedKnot.Invariance.MinimaFirst.ClearCrossing
import Canon.Lemmas.BorderedKnot.Invariance.MinimumFirstLetters
import Canon.Lemmas.BorderedKnot.MinimumBimodule

/-!
# A minimum to the left of all the weights

On inputs whose weights vanish at every point up to its second leg a minimum reads exactly one
and puts out what is left of it two places to the left, like the loop of a leftmost minimum.  By
induction on the position: no zigzag behind the minimum contributes, since it would have to enter
and leave a pair with weight at the strand that runs through, and the two crossings keep their
corners.

This file contains lemmas and auxiliary definitions for them only.

## Main definitions

* `BorderedKnot.MinimaFirst.ReadsLow`: the property.

## Main results

* `BorderedKnot.MinimaFirst.minimum_readsLow`: it holds for every minimum.
-/

namespace BorderedKnot.MinimaFirst

open SliceState SliceAlgebra DAOperations MinimumStack

attribute [local instance] Classical.propDecidable

variable {m k c p : ℕ} {S S₂ : Finset ℕ}

/-- Lists without weight up to `c + 1` are read one at a time, and the rest is put out two places
to the left. -/
def ReadsLow (c : ℕ) (M : DAOperations (m - 2) (k - 1) S₂ m k S) : Prop :=
  ∀ x y (as : List (PureElement m k S)), (∀ a ∈ as, IsLowFree (c + 1) a) →
    (as.length ≠ 1 → M.op x as y = 0) ∧
      ∀ a, as = [a] → M.op x as y =
        if a.left = M.right x ∧ a.right = M.right y then
          ofOption (PureElement.ofData (M.left x) (M.left y) (MinimumQuotient.outWeight [a])
            (MinimumQuotient.outGens [a]))
        else 0

open MinimumQuotient MinimumVertex in
/-- A leftmost minimum reads such inputs by its loop. -/
theorem firstMinimum_readsLow : ReadsLow 1 (reducedMinimumOver m k S₂ 1 S) := by
  intro x y as hlow
  have hclear : ∀ a ∈ as, ClearLegs a := fun a ha =>
    ⟨(hlow a ha).weight_eq (by omega), (hlow a ha).weight_eq (by omega),
      (hlow a ha).notMem (by omega), (hlow a ha).notMem (by omega)⟩
  have hspell : Spells (decide (2 ∈ S)) (ofState (decide (2 ∈ S)) x.1.1) as ↔
      ∃ a, as = [a] := by
    refine ⟨?_, ?_⟩
    · rintro ⟨w, ⟨⟨a, ha, -⟩, -⟩ | hpath⟩
      · exact ⟨a, ha⟩
      · rcases as with _ | ⟨a, l⟩
        · exact hpath.elim
        · exact absurd (hclear a (List.mem_cons_self ..))
            (not_clearLegs_of_isPath hpath a (List.mem_cons_self ..))
    · rintro ⟨a, rfl⟩
      obtain ⟨h1, h2, g1, g2⟩ := hclear a (List.mem_singleton_self a)
      exact ⟨_, Or.inl ⟨⟨a, rfl, rfl, h1, h2, by split_ifs <;> assumption⟩,
        (values_ofState _ _).2⟩⟩
  refine ⟨fun hlen => ?_, fun a ha => ?_⟩
  · rcases as with _ | ⟨a, l⟩
    · exact firstMinimum_op_nil x y
    · refine (firstMinimum_op_cons x y a l).trans (if_neg fun h => ?_)
      obtain ⟨b, hb⟩ := hspell.1 h.2.2
      exact hlen (by rw [hb]; rfl)
  · subst ha
    refine (firstMinimum_op_cons x y a []).trans (if_congr ⟨?_, ?_⟩ rfl rfl)
    · exact fun h => ⟨h.1.1.1, h.2.1.symm⟩
    · exact fun h => ⟨⟨⟨h.1, rfl⟩, List.pairwise_singleton _ _, by simp⟩, h.2.symm,
        hspell.2 ⟨a, rfl⟩⟩

/-- The intervals below a minimum from the cup on are those two places to the right. -/
theorem mem_belowMinimum_of_le {z : IdemState m k} (h : IsPreferred m c z.1) {t : ℕ}
    (ht : c ≤ t) : t ∈ (belowMinimum z h).1 ↔ t + 2 ∈ z.1 := by
  have hc := h.1
  simp only [belowMinimum, Finset.mem_image, Finset.mem_erase, mergeInterval]
  constructor
  · rintro ⟨a, ⟨-, ha⟩, rfl⟩
    split_ifs at ht ⊢ with h1 h2
    · omega
    · omega
    · rwa [show a - 2 + 2 = a by omega]
  · exact fun hm => ⟨t + 2, ⟨by split_ifs <;> omega, hm⟩, by
      rw [if_neg (by omega), if_neg (by omega)]; omega⟩

/-- The counts below a minimum from the cup on. -/
theorem countFrom_belowMinimum_of_le {z : IdemState m k} (h : IsPreferred m c z.1) {t : ℕ}
    (ht : c ≤ t) : countFrom (belowMinimum z h).1 t = countFrom z.1 (t + 2) := by
  unfold countFrom
  rw [Nat.cast_inj]
  refine Finset.card_bij' (fun a _ => a + 2) (fun a _ => a - 2) ?_ ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter] at ha ⊢
    exact ⟨(mem_belowMinimum_of_le h (by omega)).1 ha.1, by omega⟩
  · intro a ha
    simp only [Finset.mem_filter] at ha ⊢
    exact ⟨(mem_belowMinimum_of_le h (by omega)).2
      (by rw [show a - 2 + 2 = a by omega]; exact ha.1), by omega⟩
  · intro a _; omega
  · intro a ha
    simp only [Finset.mem_filter] at ha
    omega

/-- A weight that vanishes above a minimum and is zero up to the cup vanishes below it. -/
theorem vanishes_belowMinimum {x y : IdemState m k} (hx : IsPreferred m c x.1)
    (hy : IsPreferred m c y.1) {W W' : ℕ → ℕ} (hlow : ∀ t ≤ c + 1 + 1, W t = 0)
    (hcount : ∀ t ≤ c + 1 + 1, countFrom x.1 t = countFrom y.1 t)
    (hW : ∀ t, c ≤ t → W' t = W (t + 2)) (hv : Vanishes m x.1 y.1 W) :
    Vanishes (m - 2) (belowMinimum x hx).1 (belowMinimum y hy).1 W' := by
  rcases hv with hc | ⟨i, j, hij, hjm, hi, hj, h⟩
  · refine Or.inl fun hh => hc fun a => ?_
    rcases Nat.lt_or_ge a (c + 1 + 1) with ha | ha
    · have := hcount a ha.le
      have := hcount (a + 1) ha
      have := countFrom_eq_succ_add_ind x.1 a
      have := countFrom_eq_succ_add_ind y.1 a
      have hb : ∀ s : Finset ℕ, 0 ≤ ind s a := fun s => by unfold ind; split_ifs <;> norm_num
      have := hb x.1
      have := hb y.1
      constructor <;> omega
    · have h2 := hh (a - 2)
      rwa [countFrom_belowMinimum_of_le hx (by omega),
        countFrom_belowMinimum_of_le hy (by omega),
        countFrom_belowMinimum_of_le hy (by omega),
        countFrom_belowMinimum_of_le hx (by omega), show a - 2 + 1 + 2 = a + 1 by omega,
        show a - 2 + 2 = a by omega] at h2
  · have hi2 : c + 1 + 1 ≤ i := by
      by_contra hlt
      have h2 := (h (i + 1) (by omega) (by omega)).2
      rw [hlow (i + 1) (by omega)] at h2
      omega
    have hmem : ∀ t, c + 2 ≤ t →
        (t - 2 ∈ (belowMinimum x hx).1 ∩ (belowMinimum y hy).1 ↔ t ∈ x.1 ∩ y.1) := fun t ht => by
      rw [Finset.mem_inter, Finset.mem_inter, mem_belowMinimum_of_le hx (by omega),
        mem_belowMinimum_of_le hy (by omega), show t - 2 + 2 = t by omega]
    refine Or.inr ⟨i - 2, j - 2, by omega, by omega, fun hh => hi ((hmem i (by omega)).1 hh),
      fun hh => hj ((hmem j (by omega)).1 hh), fun t ht ht' => ?_⟩
    rw [countFrom_belowMinimum_of_le hx (by omega), countFrom_belowMinimum_of_le hy (by omega),
      hW t (by omega)]
    exact h (t + 2) (by omega) (by omega)

variable {f : {z : IdemState m k // IsPreferred m p z.1} →
  List (PureElement m k (innerPoints p S)) →
    {z : IdemState m k // IsPreferred m p z.1} → SliceAlgebra (m - 2) (k - 1) S₂}

/-- No weight is counted where none of the inputs has any. -/
theorem inputWeight_eq_zero {as : List (PureElement m k S)} {t : ℕ}
    (h : ∀ a ∈ as, a.totalWeight t = 0) : inputWeight as t = 0 :=
  List.sum_eq_zero fun w hw => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hw
    exact h a ha

/-- Without weight at the three points of the crossings no zigzag contributes, so what remains after
cancellation is the product. -/
theorem cancel_op_clear (hp : 1 ≤ p) (hm : p + 1 + 1 ≤ m) (hflat : IsFlatMinimum p (inner S f))
    (hP : (stack (inner S f)).IsCancellable Pairs)
    (g h : ((stack (inner S f)).cancel Pairs).Gen) {as : List (PureElement m k S)}
    (hclear : ∀ a ∈ as, ∀ t, p ≤ t → t ≤ p + 1 + 1 → a.totalWeight t = 0) :
    ((stack (inner S f)).cancel Pairs).op g as h = (stack (inner S f)).op g.1 as h.1 := by
  have hzero : ∀ x : ((stack (inner S f)).cancel Pairs).Gen,
      capGrade (kind x.1) = 0 ∧ throughGrade (kind x.1) = 0 := fun x => by
    rcases (isUnpaired_iff hp hm x.1).1 x.2 with e | e <;> rw [e] <;> decide
  refine (finsum_eq_single _ ([], as) ?_).trans ?_
  · rintro ⟨r, last⟩ hne
    dsimp only
    split_ifs with hfl
    swap
    · rfl
    rcases r with _ | ⟨⟨u, t, s⟩, r⟩
    · exact absurd (by simpa using hfl) hne
    by_contra hz
    obtain ⟨b, hb⟩ := exists_coeff_ne_zero hz
    simp only [zigzag] at hb
    split_ifs at hb with hst
    swap
    · exact hb rfl
    obtain ⟨b₁, b₂, hb₁, hb₂, -⟩ := exists_mul_of_coeff_ne_zero hb
    simp only [List.map_cons, List.flatten_cons, List.append_assoc] at hfl
    have hu : ∀ t, p ≤ t → t ≤ p + 1 + 1 → inputWeight u t = 0 := fun t h1 h2 =>
      inputWeight_eq_zero fun a ha => hclear a (hfl ▸ List.mem_append_left _ ha) t h1 h2
    have hv : inputWeight ((r.map fun s => s.1).flatten ++ last) p = 0 :=
      inputWeight_eq_zero fun a ha =>
        hclear a (hfl ▸ List.mem_append_right _ ha) p le_rfl (by omega)
    obtain ⟨hcap, -, -⟩ := balance hp hm hflat (hP.coeff_op_of_reduced hb₁)
    have htail := hP.zigzag_induction (fun g as h b =>
        2 * (b.totalWeight p : ℤ) =
          2 * inputWeight as p + throughGrade (kind g) - throughGrade (kind h))
      (fun g as h b hb => (balance hp hm hflat hb).2.1)
      (fun g u t s v h b₁ b₂ c h1 hst h2 hmul => by
        have hgr : throughGrade (kind s) = throughGrade (kind t) := by
          rcases grades_pair hst with ⟨-, -, -, x2, -, x4⟩ | ⟨-, -, -, x2, -, x4⟩ <;>
            exact x2.trans x4.symm
        have hw : inputWeight (u ++ v) p = inputWeight u p + inputWeight v p := by
          simp [inputWeight]
        rw [PureElement.totalWeight_mul hmul, hw]
        push_cast
        omega) r s last h.1 b₂ hb₂
    rw [hu (p + 1) (by omega) (by omega), hu _ (by omega) le_rfl, (hzero g).1] at hcap
    rw [hv, (hzero h).2] at htail
    rcases grades_pair hst with ⟨-, -, -, -, x3, -⟩ | ⟨-, -, -, x2, -, -⟩ <;> omega
  · rw [if_pos (by simp), zigzag, reduced,
      if_neg (fun hh => (g.2 h.1).1 hh.2), add_zero]

/-- The two crossings above a minimum that reads such inputs one at a time do the same. -/
theorem stack_op_lowFree (hp : 1 ≤ p) (hM : ReadsLow p (inner S f))
    (hX : (stack (inner S f)).IsDABimodule) {g h : (stack (inner S f)).Gen}
    (hg : kind g = (.west, .north) ∨ kind g = (.east, .south))
    (hh : kind h = (.west, .north) ∨ kind h = (.east, .south))
    {as : List (PureElement m k S)} (hlow : ∀ a ∈ as, IsLowFree (p + 1 + 1) a) :
    (as.length ≠ 1 → (stack (inner S f)).op g as h = 0) ∧
      ∀ a, as = [a] → (stack (inner S f)).op g as h =
        if a.left = top g ∧ a.right = top h then
          ofOption (PureElement.ofData ((stack (inner S f)).left g) ((stack (inner S f)).left h)
            (MinimumQuotient.outWeight [a]) (MinimumQuotient.outGens [a]))
        else 0 := by
  have hkind : Composable (top g) as (top h) → kind g = kind h := fun hc => by
    have hiff := mem_iff_of_lowFree hc hlow (t := p) (by omega)
    have sg := kind_spec g
    have sh := kind_spec h
    rcases hg with e | e <;> rcases hh with e' | e' <;> rw [e] at sg <;> rw [e'] at sh <;>
      first
        | exact e.trans e'.symm
        | exact absurd (hiff.1 sg.1) sh.1
        | exact absurd (hiff.2 sh.1) sg.1
  refine ⟨fun hlen => ?_, fun a ha => ?_⟩
  · by_contra hne
    have hk := hkind (hX.incoming g as h hne)
    obtain ⟨b, hb⟩ := exists_coeff_ne_zero hne
    obtain ⟨sB, hflB, hpB, hbB⟩ := exists_steps_of_box hb
    obtain ⟨sA, hflA, hpA, hbA⟩ := exists_steps_of_box hbB
    obtain ⟨hlB, hoB, -⟩ := crossing_lowFree_steps (n := p + 1 + 1) (by omega) sB g.1.2 h.1.2
      (congrArg Prod.snd hk) (by rw [hflB]; exact hlow) hpB
    obtain ⟨hlA, hoA, -⟩ := crossing_lowFree_steps (n := p + 1 + 1) le_rfl sA g.1.1.1.2
      h.1.1.1.2 (Prod.ext_iff.1 hk).1 (by rw [hflA]; exact hoB) hpA
    refine hbA ?_
    rw [(hM _ _ _ fun e he => (hoA e he).mono (by omega)).1
      (by rw [hlA, hflA, hlB, hflB]; exact hlen)]
    rfl
  subst ha
  by_cases hc : a.left = top g ∧ a.right = top h
  swap
  · rw [if_neg hc]
    by_contra hne
    exact hc (hX.incoming g [a] h hne)
  rw [if_pos hc]
  have hk := hkind hc
  have ha := hlow a (List.mem_singleton_self a)
  have hkB : CrossingState.corner h.1.2 = CrossingState.corner g.1.2 :=
    (congrArg Prod.snd hk).symm
  have hlo : ∀ x : (stack (inner S f)).Gen,
      (kind x = (.west, .north) ∨ kind x = (.east, .south)) →
        CrossingState.lower x.1.2 = top x := fun x hx => Subtype.ext <| by
    show (kind x).2.lowerState p (top x).1 = (top x).1
    rcases hx with e | e <;> rw [e] <;> rfl
  have hJ : a.gens ⊆ betweenPoints p S ∩ Finset.Icc 1 m := fun t ht => by
    obtain ⟨hS, hI⟩ := Finset.mem_inter.1 (a.gens_subset ht)
    have h1 : t ≠ p := fun e => ha.notMem (show p ≤ p + 1 + 1 by omega) (e ▸ ht)
    have h2 : t ≠ p + 1 := fun e => ha.notMem (show p + 1 ≤ p + 1 + 1 by omega) (e ▸ ht)
    exact Finset.mem_inter.2 ⟨Finset.mem_image.2
      ⟨t, hS, Equiv.swap_apply_of_ne_of_ne h1 h2⟩, hI⟩
  have hP : Vanishes m (CrossingState.lower g.1.2).1 (CrossingState.lower h.1.2).1 a.weight →
      False := by
    rw [hlo g hg, hlo h hh, ← hc.1, ← hc.2]
    exact a.not_vanishes
  obtain ⟨a', ha'⟩ : ∃ a' : PureElement m k (betweenPoints p S),
      PureElement.ofData (CrossingState.lower g.1.2) (CrossingState.lower h.1.2) a.weight a.gens =
        some a' := by
    refine ⟨_, dif_pos ⟨?_, ?_, a.support, hJ, hP⟩⟩ <;>
      rw [hlo g hg, hlo h hh, ← hc.1, ← hc.2]
    exacts [a.min_le, a.parity]
  obtain ⟨l1, l2, l3, l4⟩ := PureElement.eq_of_ofData ha'
  have hlow' : IsLowFree (p + 1 + 1) a' := fun t ht => by
    have := ha t ht
    simpa [PureElement.totalWeight, l3, l4] using this
  have hopB : (positiveCrossing m k S p).op g.1.2 [a] h.1.2 = basisElem a' := by
    rw [crossing_op_lowFree (n := p + 1 + 1) (by omega) ha hc, if_pos hkB, ha']
    rfl
  have hflB : ([(([a], a', h.1.2) : (positiveCrossing m k S p).Step)].map fun s => s.1).flatten =
      [a] := rfl
  rw [box_op_eq_of_unique [([a], a', h.1.2)] hflB (pathCoeff_single hopB) ?huniqB]
  case huniqB =>
    intro steps hfl hne
    obtain ⟨-, -, hu⟩ := crossing_lowFree_steps (n := p + 1 + 1) (by omega) steps g.1.2 h.1.2
      hkB.symm (by rw [hfl]; simpa using ha) hne
    obtain ⟨b, rfl, hb⟩ := hu a hfl
    rw [eq_of_coeff_basisElem hopB hb]
    rfl
  have hca : a'.left = CrossingState.upper g.1.1.1.2 ∧
      a'.right = CrossingState.upper h.1.1.1.2 := ⟨l1.trans g.2.symm, l2.trans h.2.symm⟩
  have hkA : CrossingState.corner h.1.1.1.2 = CrossingState.corner g.1.1.1.2 :=
    (congrArg Prod.fst hk).symm
  have hopA := crossing_op_lowFree (n := p + 1 + 1) le_rfl hlow' hca
  rw [if_pos hkA, l3, l4] at hopA
  show ((inner S f).box (positiveCrossing m k (betweenPoints p S) (p + 1))).op g.1.1 [a'] h.1.1 = _
  rcases hd : PureElement.ofData (S := innerPoints p S) (CrossingState.lower g.1.1.1.2)
    (CrossingState.lower h.1.1.1.2) a.weight a.gens with _ | a''
  · rw [hd, ofOption] at hopA
    refine (box_op_eq_zero fun steps hfl => ?_).trans ?_
    · by_contra hne
      obtain ⟨-, -, hu⟩ := crossing_lowFree_steps (n := p + 1 + 1) le_rfl steps g.1.1.1.2
        h.1.1.1.2 hkA.symm (by rw [hfl]; simpa using hlow') hne
      obtain ⟨b, -, hb⟩ := hu a' hfl
      exact hb (by rw [hopA]; rfl)
    unfold PureElement.ofData
    refine Eq.symm ((congrArg ofOption (dif_neg ?_)).trans rfl)
    refine fun hall => hall.2.2.2.2 ?_
    have hbot : ∀ x : (stack (inner S f)).Gen, x.1.1.1.1.1 = CrossingState.lower x.1.1.1.2 :=
      fun x => x.1.1.2
    have hdiff : ∀ t, countFrom (CrossingState.lower g.1.1.1.2).1 t -
        countFrom (CrossingState.lower h.1.1.1.2).1 t =
          countFrom a.left.1 t - countFrom a.right.1 t := fun t => by
      have e : ∀ X Y : CrossingState m k (p + 1), Y.corner = X.corner →
          countFrom X.lower.1 t - countFrom Y.lower.1 t =
            countFrom X.upper.1 t - countFrom Y.upper.1 t := fun X Y he => by
        obtain ⟨⟨q, u⟩, hX⟩ := X
        obtain ⟨⟨q', u'⟩, hY⟩ := Y
        obtain rfl : q' = q := he
        show countFrom (q'.lowerState (p + 1) u.1) t - countFrom (q'.lowerState (p + 1) u'.1) t =
          countFrom u.1 t - countFrom u'.1 t
        rw [CrossingLocal.countFrom_lowerState (by omega) hX.2 t,
          CrossingLocal.countFrom_lowerState (by omega) hY.2 t]
        ring
      refine (e _ _ hkA).trans ?_
      rw [← hca.1, ← hca.2, l1, l2, hlo g hg, hlo h hh, hc.1, hc.2]
    have hgens : a.gens ⊆ innerPoints p S ∩ Finset.Icc 1 m := fun t ht => by
      obtain ⟨hS, hI⟩ := Finset.mem_inter.1 (hJ ht)
      have h1 : t ≠ p + 1 := fun e => ha.notMem (show p + 1 ≤ p + 1 + 1 by omega) (e ▸ ht)
      have h2 : t ≠ p + 1 + 1 := fun e => ha.notMem (le_refl (p + 1 + 1)) (e ▸ ht)
      exact Finset.mem_inter.2 ⟨Finset.mem_image.2
        ⟨t, hS, Equiv.swap_apply_of_ne_of_ne h1 h2⟩, hI⟩
    have hv : Vanishes m (CrossingState.lower g.1.1.1.2).1 (CrossingState.lower h.1.1.1.2).1
        a.weight := by
      by_contra hv
      rw [PureElement.ofData, dif_pos ⟨fun t => by rw [hdiff]; exact a.min_le t,
        fun t => by rw [hdiff]; exact a.parity t, a.support, hgens, hv⟩] at hd
      exact Option.some_ne_none _ hd
    rw [← hbot g, ← hbot h] at hv
    refine vanishes_belowMinimum g.1.1.1.1.2 h.1.1.1.1.2 (fun t ht => ha.weight_eq ht)
      (fun t ht => ?_) (fun t ht => ?_) hv
    · have e := hdiff t
      rw [← hbot g, ← hbot h] at e
      have := count_eq_of_lowFree (as := [a]) (x := a.left) (y := a.right) ⟨rfl, rfl⟩
        (List.forall_mem_singleton.2 ha) t ht
      omega
    · simp [MinimumQuotient.outWeight, show t ≠ 0 by omega]
  · rw [hd] at hopA
    obtain ⟨n1, n2, n3, n4⟩ := PureElement.eq_of_ofData hd
    refine (box_op_eq_of_unique [([a'], a'', h.1.1.1.2)] rfl (pathCoeff_single hopA)
      fun steps hfl hne => ?_).trans ?_
    · obtain ⟨-, -, hu⟩ := crossing_lowFree_steps (n := p + 1 + 1) le_rfl steps g.1.1.1.2
        h.1.1.1.2 hkA.symm (by rw [hfl]; simpa using hlow') hne
      obtain ⟨b, rfl, hb⟩ := hu a' hfl
      rw [eq_of_coeff_basisElem hopA hb]
      rfl
    refine ((hM g.1.1.1.1 h.1.1.1.1 [a''] ?_).2 a'' rfl).trans
      ((if_pos ⟨n1.trans g.1.1.2.symm, n2.trans h.1.1.2.symm⟩).trans ?_)
    · refine List.forall_mem_singleton.2 fun t ht => ?_
      have := ha t (by omega)
      simpa [PureElement.totalWeight, n3, n4] using this
    · rw [show MinimumQuotient.outWeight [a''] = MinimumQuotient.outWeight [a] by
          funext t; simp [MinimumQuotient.outWeight, n3],
        show MinimumQuotient.outGens [a''] = MinimumQuotient.outGens [a] by
          simp [MinimumQuotient.outGens, n4]]
      rfl

/-- On inputs without weight up to its second leg a minimum reads exactly one. -/
theorem minimum_readsLow : ∀ c, 1 ≤ c → c + 1 ≤ m → ∀ S, S ⊆ Finset.Icc 1 m →
    (c ∈ S ↔ c + 1 ∉ S) → ReadsLow c (reducedMinimumOver m k (minimumPoints c S) c S) := by
  have hcross : ∀ (T : Finset ℕ) (i : ℕ), 1 ≤ i → i + 1 ≤ m →
      (positiveCrossing m k T i).IsDABimodule := fun _ _ _ _ => positiveCrossing_isDABimodule
  intro c
  induction c with
  | zero => intro h; omega
  | succ p ih =>
    intro _ hm S hS hone
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · exact firstMinimum_readsLow
    have hM := ih hp (by omega) (innerPoints p S) (innerPoints_subset hS hp hm)
      (innerPoints_legs hone)
    obtain ⟨h1, h2, h3⟩ := minimum_laws hcross p hp (by omega) (innerPoints p S)
      (innerPoints_subset hS hp hm) (innerPoints_legs hone) (k := k)
    rw [minimumPoints_innerPoints] at hM h1 h2 h3
    rw [minimum_succ p hp]
    obtain ⟨f, hf⟩ := exists_eq_minimumOf m k (minimumPoints (p + 1) S) p (innerPoints p S)
    rw [hf] at hM h1 h2 h3 ⊢
    have hX := stack_isDABimodule hp hm (hcross _ _ (by omega) hm) (hcross _ _ hp (by omega)) h1
    have hP := isCancellable hp hm h1 hX h2 h3
    intro x y as hlow
    obtain ⟨g, rfl⟩ := (nextGen_bijective (f := f) hp hm).2 x
    obtain ⟨h, rfl⟩ := (nextGen_bijective (f := f) hp hm).2 y
    have hg := (isUnpaired_iff hp hm g.1).1 g.2
    have hh := (isUnpaired_iff hp hm h.1).1 h.2
    rw [nextMinimum_op hp hm g h as, cancel_op_clear hp hm h2 hP g h
      fun a ha t _ ht => hlow a ha t ht]
    obtain ⟨s1, s2⟩ := stack_op_lowFree hp hM hX hg hh hlow
    refine ⟨s1, fun a ha => (s2 a ha).trans ?_⟩
    rw [left_unpaired hp hm hg, left_unpaired hp hm hh]
    rfl

end BorderedKnot.MinimaFirst
