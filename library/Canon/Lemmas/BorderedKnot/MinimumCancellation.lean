/-
Cancelling the pairs behind a minimum.
-/
import Canon.Lemmas.BorderedKnot.BoxSettled
import Canon.Lemmas.BorderedKnot.MinimumArrows

/-!
# Cancellation behind a minimum

When the minimum at `p` is a flat type DA bimodule with the swap operation, the pairs of the
product with the two crossings can be cancelled: no other arrow without input joins paired
generators with the same weights.  What remains is again flat and has the swap operation at
`p + 1`.

This file contains lemmas and auxiliary definitions for them only.

## Main results

* `BorderedKnot.MinimumStack.isCancellable`: the pairs can be cancelled.
* `BorderedKnot.MinimumStack.cancel_flat`, `BorderedKnot.MinimumStack.cancel_swap`: what remains.
-/

namespace BorderedKnot

open SliceState SliceAlgebra DAOperations

attribute [local instance] Classical.propDecidable

variable {m k : ℕ} {S : Finset ℕ}

/-- A pure element without weight is an idempotent. -/
theorem eq_idem_of_weight {b : PureElement m k S}
    (h : ∀ t ∈ Finset.Icc 1 m, b.totalWeight t = 0) : b = PureElement.idem b.left := by
  have hw : ∀ t, b.weight t = 0 := fun t => by
    by_cases ht : t ∈ Finset.Icc 1 m
    · have := h t ht
      simp only [PureElement.totalWeight] at this
      omega
    · exact b.support t (by rw [Finset.mem_Icc] at ht; omega)
  have hg : b.gens = ∅ := Finset.eq_empty_of_forall_notMem fun t ht => by
    have := h t (Finset.mem_inter.1 (b.gens_subset ht)).2
    simp [PureElement.totalWeight, ht] at this
  have hc : ∀ t, countFrom b.left.1 t = countFrom b.right.1 t := fun t => by
    have := b.min_le t
    rw [hw t, Nat.cast_zero, abs_nonpos_iff, sub_eq_zero] at this
    exact this
  have hr : b.right = b.left := by
    refine Subtype.ext (Finset.ext fun a => ?_)
    have h1 := countFrom_eq_succ_add_ind b.left.1 a
    have h2 := countFrom_eq_succ_add_ind b.right.1 a
    rw [hc a, hc (a + 1)] at h1
    have : ind b.left.1 a = ind b.right.1 a := by omega
    unfold ind at this
    split_ifs at this <;> simp_all
  exact PureElement.ext rfl hr (funext hw) hg

namespace MinimumStack

variable {p : ℕ} {S₂ : Finset ℕ}
variable {f : {z : IdemState m k // IsPreferred m p z.1} →
  List (PureElement m k (innerPoints p S)) →
    {z : IdemState m k // IsPreferred m p z.1} → SliceAlgebra (m - 2) (k - 1) S₂}

/-- The pairs behind the minimum. -/
abbrev Pairs (g h : (stack (inner S f)).Gen) : Prop :=
  minimumPair (i := p) (S := S) (inner S f) g h

/-- The product of a minimum with the two crossings is a type DA bimodule. -/
theorem stack_isDABimodule (hp : 1 ≤ p) (hm : p + 1 + 1 ≤ m)
    (hA : (positiveCrossing m k (betweenPoints p S) (p + 1)).IsDABimodule)
    (hB : (positiveCrossing m k S p).IsDABimodule) (hM : (inner S f).IsDABimodule) :
    (stack (inner S f)).IsDABimodule := by
  have hr : ∀ i, RunsThrough m m (crossingArcs i) := fun i =>
    ⟨fun t _ => ⟨_, rfl⟩, fun t _ => ⟨_, rfl⟩⟩
  refine (settled_of_through hB (positiveCrossing_isGradedBy hp (by omega)) (hr p)).isDABimodule_box
    ?_ hB
  exact (settled_of_through hA (positiveCrossing_isGradedBy (by omega) hm)
    (hr (p + 1))).isDABimodule_box hM hA

/-- The gradings of a paired generator. -/
theorem grades_pair {s t : (stack (inner S f)).Gen} (hst : Pairs s t) :
    (kind s = (.west, .east) ∧ kind t = (.north, .south) ∧ capGrade (kind s) = -2 ∧
        throughGrade (kind s) = 0 ∧ capGrade (kind t) = -2 ∧ throughGrade (kind t) = 0) ∨
      (kind s = (.west, .west) ∧ kind t = (.south, .south) ∧ capGrade (kind s) = 0 ∧
        throughGrade (kind s) = -2 ∧ capGrade (kind t) = 0 ∧ throughGrade (kind t) = -2) := by
  obtain ⟨⟨e1, e2⟩ | ⟨e1, e2⟩, -⟩ := (minimumPair_iff s t).1 hst
  · left; rw [e1, e2]; decide
  · right; rw [e1, e2]; decide

/-- Without input, only the arrows of the pairs join paired generators. -/
theorem reduced_eq_zero (hp : 1 ≤ p) (hm : p + 1 + 1 ≤ m) (hflat : IsFlatMinimum p (inner S f))
    (hX : (stack (inner S f)).IsDABimodule)
    (harr : ∀ {s t : (stack (inner S f)).Gen}, Pairs s t →
      coeff ((stack (inner S f)).op s [] t) (PureElement.idem ((stack (inner S f)).left s)) = 1)
    {s t s' t' : (stack (inner S f)).Gen} (hst : Pairs s t) (hst' : Pairs s' t') :
    (stack (inner S f)).reduced Pairs s [] t' = 0 := by
  have hsame : (stack (inner S f)).op s [] t' ≠ 0 → t' = t := fun hne => by
    obtain ⟨b, hb⟩ := exists_coeff_ne_zero hne
    obtain ⟨hcap, -, -⟩ := balance hp hm hflat hb
    have htop : top s = top t' := hX.incoming s [] t' hne
    refine gen_ext ?_ (htop.symm.trans ((minimumPair_iff s t).1 hst).2)
    simp only [inputWeight, List.map_nil, List.sum_nil, Nat.cast_zero, mul_zero, zero_add] at hcap
    rcases grades_pair hst with ⟨-, e, c, -⟩ | ⟨-, e, c, -⟩ <;>
      rcases grades_pair hst' with ⟨-, e', -, -, c', -⟩ | ⟨-, e', -, -, c', -⟩ <;>
      first | exact e'.trans e.symm | omega
  by_cases ht : t' = t
  · subst ht
    have hone : (stack (inner S f)).op s [] t' =
        basisElem (PureElement.idem ((stack (inner S f)).left s)) := by
      refine Finsupp.ext fun b => ?_
      by_cases hb : b = PureElement.idem ((stack (inner S f)).left s)
      · subst hb
        exact (harr hst).trans Finsupp.single_eq_same.symm
      · refine Eq.trans ?_ (Finsupp.single_eq_of_ne hb).symm
        by_contra hne
        apply hb
        obtain ⟨-, hT, hothers⟩ := balance hp hm hflat hne
        have hid := eq_idem_of_weight (b := b) fun v hv => by
          by_cases hvp : v = p
          · subst hvp
            simp only [inputWeight, List.map_nil, List.sum_nil, Nat.cast_zero, mul_zero,
              zero_add] at hT
            rcases grades_pair hst with ⟨-, -, -, c, -, c'⟩ | ⟨-, -, -, c, -, c'⟩ <;> omega
          · rw [hothers v hv hvp]; rfl
        rwa [(hX.outgoing s [] t' b hne).1] at hid
    rw [reduced, if_pos ⟨rfl, hst⟩, hone]
    exact ZModModule.add_self _
  · rw [reduced, if_neg fun hh => ht ?_, add_zero]
    · exact by_contra fun hne => ht (hsame hne)
    · obtain ⟨-, e⟩ := hh
      refine gen_ext ?_ (((minimumPair_iff s t').1 e).2.symm.trans ((minimumPair_iff s t).1 hst).2)
      rcases grades_pair hst with ⟨a, b, -⟩ | ⟨a, b, -⟩ <;>
        rcases grades_pair e with ⟨a', b', -⟩ | ⟨a', b', -⟩ <;>
        first | exact b'.trans b.symm | simp [a] at a'

/-- The arrows of the pairs have coefficient one. -/
theorem coeff_arrow (hp : 1 ≤ p) (hm : p + 1 + 1 ≤ m) (hM : (inner S f).IsDABimodule)
    (hswap : HasSwap p (inner S f)) {s t : (stack (inner S f)).Gen} (hst : Pairs s t) :
    coeff ((stack (inner S f)).op s [] t) (PureElement.idem ((stack (inner S f)).left s)) = 1 := by
  obtain ⟨⟨e1, e2⟩ | ⟨e1, e2⟩, htop⟩ := (minimumPair_iff s t).1 hst
  · rw [op_westEast hp hm hM e1 e2 htop]
    exact Finsupp.single_eq_same
  · exact coeff_westWest hp hm hswap e1 e2 htop

/-- The pairs behind a minimum can be cancelled. -/
theorem isCancellable (hp : 1 ≤ p) (hm : p + 1 + 1 ≤ m) (hM : (inner S f).IsDABimodule)
    (hX : (stack (inner S f)).IsDABimodule) (hflat : IsFlatMinimum p (inner S f))
    (hswap : HasSwap p (inner S f)) : (stack (inner S f)).IsCancellable Pairs where
  target_unique {s t t'} h h' := by
    refine gen_ext ?_ (((minimumPair_iff s t).1 h).2.symm.trans ((minimumPair_iff s t').1 h').2)
    rcases grades_pair h with ⟨a, b, -⟩ | ⟨a, b, -⟩ <;>
      rcases grades_pair h' with ⟨a', b', -⟩ | ⟨a', b', -⟩ <;>
      first | exact b.trans b'.symm | simp [a] at a'
  source_unique {s s' t} h h' := by
    refine gen_ext ?_ (((minimumPair_iff s t).1 h).2.trans ((minimumPair_iff s' t).1 h').2.symm)
    rcases grades_pair h with ⟨a, b, -⟩ | ⟨a, b, -⟩ <;>
      rcases grades_pair h' with ⟨a', b', -⟩ | ⟨a', b', -⟩ <;>
      first | exact a.trans a'.symm | simp [b] at b'
  disjoint {s t u} h h' := by
    rcases grades_pair h with ⟨-, b, -⟩ | ⟨-, b, -⟩ <;>
      rcases grades_pair h' with ⟨a', -⟩ | ⟨a', -⟩ <;> simp [b] at a'
  arrow h := by rw [coeff_arrow hp hm hM hswap h]; exact one_ne_zero
  ranked := ⟨fun _ => 0, fun h h' hne =>
    absurd (reduced_eq_zero hp hm hflat hX (coeff_arrow hp hm hM hswap) h h') hne⟩

/-- What remains after cancellation is flat at `p + 1`. -/
theorem cancel_flat (hp : 1 ≤ p) (hm : p + 1 + 1 ≤ m) (hflat : IsFlatMinimum p (inner S f))
    (hP : (stack (inner S f)).IsCancellable Pairs) :
    IsFlatMinimum (p + 1) ((stack (inner S f)).cancel Pairs) := fun g as h b hb => by
  have key := hP.cancel_induction (fun g as h b =>
      2 * (inputWeight as (p + 1) : ℤ) + capGrade (kind g) =
          2 * inputWeight as (p + 1 + 1) + capGrade (kind h) ∧
        2 * (b.totalWeight p : ℤ) =
          2 * inputWeight as p + throughGrade (kind g) - throughGrade (kind h) ∧
        ∀ t ∈ Finset.Icc 1 (m - 2), t ≠ p →
          b.totalWeight t = inputWeight as (shiftUp (p + 1) t))
    (fun g as h b hb => balance hp hm hflat hb)
    (fun g u t s v h b₁ b₂ c h1 hst h2 hmul => by
      obtain ⟨a1, a2, a3⟩ := h1
      obtain ⟨c1, c2, c3⟩ := h2
      have hw : ∀ i, inputWeight (u ++ v) i = inputWeight u i + inputWeight v i := fun i => by
        simp [inputWeight]
      have hgr : capGrade (kind s) = capGrade (kind t) ∧
          throughGrade (kind s) = throughGrade (kind t) := by
        rcases grades_pair hst with ⟨-, -, x1, x2, x3, x4⟩ | ⟨-, -, x1, x2, x3, x4⟩ <;>
          exact ⟨x1.trans x3.symm, x2.trans x4.symm⟩
      refine ⟨?_, ?_, fun i hi hne => ?_⟩
      · simp only [hw, Nat.cast_add]; omega
      · rw [PureElement.totalWeight_mul hmul]; simp only [hw, Nat.cast_add]; omega
      · rw [PureElement.totalWeight_mul hmul, hw, a3 i hi hne, c3 i hi hne])
    g as h b hb
  obtain ⟨hcap, hT, hothers⟩ := key
  have hzero : ∀ x : ((stack (inner S f)).cancel Pairs).Gen,
      capGrade (kind x.1) = 0 ∧ throughGrade (kind x.1) = 0 := fun x => by
    rcases (isUnpaired_iff hp hm x.1).1 x.2 with e | e <;> rw [e] <;> decide
  rw [(hzero g).1, (hzero h).1] at hcap
  rw [(hzero g).2, (hzero h).2] at hT
  refine ⟨by omega, fun t ht => ?_⟩
  by_cases htp : t = p
  · subst htp
    rw [show shiftUp (t + 1) t = t by simp [shiftUp]]
    omega
  · exact hothers t ht htp

/-- A beginning of a list of two. -/
theorem prefix_pair {α : Type*} {u v : List α} {a a' : α} (h : u ++ v = [a, a']) :
    u = [] ∨ u = [a] ∨ u = [a, a'] := by
  rcases u with _ | ⟨x, _ | ⟨y, u⟩⟩
  · exact Or.inl rfl
  · simp at h; simp [h.1]
  · simp at h; simp [h.1, h.2.1, h.2.2.1]

/-- A term without weight of a step from east over south into a pair reads the first move. -/
theorem swap_first_step (hp : 1 ≤ p) (hm : p + 1 + 1 ≤ m) (hflat : IsFlatMinimum p (inner S f))
    {g t s : (stack (inner S f)).Gen} (hg : kind g = (.east, .south)) (hst : Pairs s t)
    {e₁ e₂ : PureElement m k S} (he₁ : IsMove (p + 1 + 1) e₁) (he₂ : IsMove (p + 1) e₂)
    {u : List (PureElement m k S)} (hu : u = [] ∨ u = [e₁] ∨ u = [e₁, e₂])
    {b : PureElement (m - 2) (k - 1) S₂} (hb : coeff ((stack (inner S f)).op g u t) b ≠ 0)
    (hz : ∀ v, b.totalWeight v = 0) : u = [e₁] ∧ kind t = (.north, .south) := by
  obtain ⟨hcap, hT, -⟩ := balance hp hm hflat hb
  rw [hg, hz p] at hT
  rw [hg] at hcap
  rcases hu with rfl | rfl | rfl <;>
    simp [inputWeight, he₁.totalWeight, he₂.totalWeight, capGrade, throughGrade, Corner.grading,
      show p ≠ p + 1 + 1 by omega] at hcap hT <;>
    rcases grades_pair hst with ⟨-, k, -⟩ | ⟨-, k, -⟩ <;> rw [k] at hcap hT <;>
    simp at hcap hT ⊢
  exact k

/-- A step without weight out of west over east to another pair has neither input nor move. -/
theorem swap_no_second_step (hp : 1 ≤ p) (hm : p + 1 + 1 ≤ m)
    (hflat : IsFlatMinimum p (inner S f)) {s t' s' : (stack (inner S f)).Gen}
    (hs : kind s = (.west, .east)) (hst' : Pairs s' t') {e₂ : PureElement m k S}
    (he₂ : IsMove (p + 1) e₂) {b : PureElement (m - 2) (k - 1) S₂}
    (hb : coeff ((stack (inner S f)).op s [e₂] t') b ≠ 0) (hz : ∀ v, b.totalWeight v = 0) :
    False := by
  obtain ⟨hcap, hT, -⟩ := balance hp hm hflat hb
  rw [hs, hz p] at hT
  rw [hs] at hcap
  simp [inputWeight, he₂.totalWeight, capGrade, throughGrade, Corner.grading] at hcap hT
  rcases grades_pair hst' with ⟨-, k, -⟩ | ⟨-, k, -⟩ <;> rw [k] at hcap hT <;> simp at hcap hT

/-- Only one zigzag puts out no weight on the two moves. -/
theorem swap_other (hp : 1 ≤ p) (hm : p + 1 + 1 ≤ m) (hM : (inner S f).IsDABimodule)
    (hX : (stack (inner S f)).IsDABimodule) (hflat : IsFlatMinimum p (inner S f))
    (hswap : HasSwap p (inner S f)) {g h tN sW : (stack (inner S f)).Gen}
    (hg : kind g = (.east, .south)) (hh : kind h = (.west, .north)) {e₁ e₂ : PureElement m k S}
    (he₁ : IsMove (p + 1 + 1) e₁) (he₂ : IsMove (p + 1) e₂) (htN : kind tN = (.north, .south))
    (htN' : top tN = e₁.right) (hsW : kind sW = (.west, .east)) (hpair : Pairs sW tN)
    (r : List (List (PureElement m k S) × (stack (inner S f)).Gen × (stack (inner S f)).Gen))
    (last : List (PureElement m k S)) (hfl : (r.map fun z => z.1).flatten ++ last = [e₁, e₂])
    (hne : (r, last) ≠ ([([e₁], tN, sW)], [e₂])) :
    coeff ((stack (inner S f)).zigzag Pairs g r last h)
      (PureElement.idem ((stack (inner S f)).left g)) = 0 := by
  have hP := isCancellable hp hm hM hX hflat hswap
  by_contra hc
  have hw0 : ∀ {b₁ b₂ c : PureElement (m - 2) (k - 1) S₂}, PureElement.mul b₁ b₂ = some c →
      (∀ v, c.totalWeight v = 0) →
        (∀ v, b₁.totalWeight v = 0) ∧ ∀ v, b₂.totalWeight v = 0 := fun hmul h0 =>
    ⟨fun v => by have := PureElement.totalWeight_mul hmul v; have := h0 v; omega,
      fun v => by have := PureElement.totalWeight_mul hmul v; have := h0 v; omega⟩
  have hid : ∀ v, (PureElement.idem ((stack (inner S f)).left g) :
      PureElement (m - 2) (k - 1) S₂).totalWeight v = 0 := fun v => by
    simp [PureElement.totalWeight, PureElement.idem]
  rcases r with _ | ⟨⟨u, t, s⟩, r⟩
  · obtain rfl : last = [e₁, e₂] := by simpa using hfl
    refine hc ?_
    rw [zigzag, reduced, if_neg (by simp), add_zero,
      op_swap_direct hg hh e₁ e₂ he₁ he₂]
    rfl
  simp only [zigzag] at hc
  split_ifs at hc with hst
  swap
  · exact hc rfl
  obtain ⟨b₁, b₂, hb₁, hb₂, hmul⟩ := exists_mul_of_coeff_ne_zero hc
  obtain ⟨hz1, hz2⟩ := hw0 hmul hid
  have hb₁' := hP.coeff_op_of_reduced hb₁
  simp only [List.map_cons, List.flatten_cons, List.append_assoc] at hfl
  obtain ⟨rfl, hkt⟩ :=
    swap_first_step hp hm hflat hg hst he₁ he₂ (prefix_pair hfl) hb₁' hz1
  have htt : t = tN := gen_ext (hkt.trans htN.symm) (by
    rw [htN']
    have := hX.incoming g [e₁] t fun h0 => hb₁' (by rw [h0]; rfl)
    exact this.2.symm)
  subst htt
  obtain rfl : s = sW := hP.source_unique hst hpair
  have hrest : (r.map fun z => z.1).flatten ++ last = [e₂] := by simpa using hfl
  rcases r with _ | ⟨⟨u', t', s'⟩, r⟩
  · obtain rfl : last = [e₂] := by simpa using hrest
    exact hne rfl
  simp only [zigzag] at hb₂
  split_ifs at hb₂ with hst'
  swap
  · exact hb₂ rfl
  obtain ⟨c₁, c₂, hc₁, -, hmul'⟩ := exists_mul_of_coeff_ne_zero hb₂
  obtain ⟨hy1, -⟩ := hw0 hmul' hz2
  simp only [List.map_cons, List.flatten_cons, List.append_assoc] at hrest
  rcases List.append_eq_singleton_iff.1 hrest with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · rw [reduced_eq_zero hp hm hflat hX (coeff_arrow hp hm hM hswap) hst hst'] at hc₁
    exact hc₁ rfl
  · exact swap_no_second_step hp hm hflat hsW hst' he₂ (hP.coeff_op_of_reduced hc₁) hy1

/-- What remains after cancellation has the swap operation at `p + 1`. -/
theorem cancel_swap (hp : 1 ≤ p) (hm : p + 1 + 1 ≤ m) (hM : (inner S f).IsDABimodule)
    (hX : (stack (inner S f)).IsDABimodule) (hflat : IsFlatMinimum p (inner S f))
    (hswap : HasSwap p (inner S f)) :
    HasSwap (p + 1) ((stack (inner S f)).cancel Pairs) := by
  intro g h hin hout hnext e₁ e₂ he₁ he₂ hl1 hr1 hmid hr2
  have hP := isCancellable hp hm hM hX hflat hswap
  rw [Nat.add_sub_cancel] at hout hnext
  have hg : kind g.1 = (.east, .south) := by
    refine ((isUnpaired_iff hp hm g.1).1 g.2).resolve_left fun e => hout ?_
    have := kind_spec g.1
    rw [e] at this
    exact this.1
  have hh : kind h.1 = (.west, .north) := by
    refine ((isUnpaired_iff hp hm h.1).1 h.2).resolve_right fun e => ?_
    have := kind_spec h.1
    rw [e] at this
    exact this.1 (show p ∈ (top h.1).1 by rw [show (top h.1).1 = _ from hnext]; simp)
  have sg := kind_spec g.1
  rw [hg] at sg
  obtain ⟨g1, g2, g3⟩ := sg
  have hl1' : e₁.left = top g.1 := hl1
  have hr1' : e₁.right.1 = insert (p + 1) ((top g.1).1.erase (p + 1 + 1)) := hr1
  have hfitm : p ∉ e₁.right.1 ∧ p + 1 ∈ e₁.right.1 := by
    rw [hr1']; simp [g1]
  obtain ⟨tN, htN, htN'⟩ := exists_of_kind (f := f) hp hm e₁.right (q := (.north, .south)) hfitm
  obtain ⟨sW, hsW, hsW'⟩ := exists_of_kind (f := f) hp hm e₁.right (q := (.west, .east)) hfitm
  have hpair : Pairs sW tN :=
    (minimumPair_iff sW tN).2 ⟨Or.inl ⟨hsW, htN⟩, hsW'.trans htN'.symm⟩
  have hin1 := op_into_pair hp hm hM hg htN e₁ he₁ hl1' htN'.symm (by rw [htN']; exact hr1')
  have hout2 := op_out_of_pair hM hsW hh e₂ he₂ (hmid.symm.trans hsW'.symm) hr2 (by
    rw [hsW', hr1']
    refine (show (top h.1).1 = insert p ((top g.1).1.erase (p + 1 + 1)) from hnext).trans ?_
    ext v
    simp
    grind)
  have hleft : (stack (inner S f)).left sW = (stack (inner S f)).left g.1 := by
    have h1 := (hX.outgoing g.1 [e₁] tN (PureElement.idem ((stack (inner S f)).left g.1))
      (by rw [hin1]; show Finsupp.single _ (1 : ZMod 2) _ ≠ 0
          rw [Finsupp.single_eq_same]; exact one_ne_zero)).2
    exact (hpair.2.2).trans h1.symm
  obtain ⟨ρ, -, hop⟩ := hP.cancel_op
  rw [hop g h [e₁, e₂] (stepBound Pairs ρ g.1 2 + 1) (Nat.le_succ _), zigzagSum, coeff_eq,
    map_sum, Finsupp.finsetSum_apply,
    Finset.sum_eq_single ([([e₁], tN, sW)], [e₂])]
  · rw [← coeff_eq, zigzag, if_pos hpair, zigzag, reduced, if_neg (by simp), add_zero, reduced,
      if_neg (by simp), add_zero, hin1, hout2, hleft, mul_def, mulHom_basisElem, idem_mul,
      if_pos (show (stack (inner S f)).left g.1 =
        (PureElement.idem ((stack (inner S f)).left g.1) :
          PureElement (m - 2) (k - 1) S₂).left from rfl)]
    exact Finsupp.single_eq_same
  · rintro ⟨r, last⟩ hr hne
    exact swap_other hp hm hM hX hflat hswap hg hh he₁ he₂ htN htN' hsW hpair r last
      ((mem_zigzagsOf _ _ _).1 hr).2 hne
  · intro hn
    refine absurd ?_ hn
    rw [mem_zigzagsOf]
    exact ⟨by simp, by simp⟩

end MinimumStack

end BorderedKnot
