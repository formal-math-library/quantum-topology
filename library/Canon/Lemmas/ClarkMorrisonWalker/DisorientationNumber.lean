/-
Disoriented circles with fringes winding equally often are isomorphic.
-/
import Canon.Lemmas.ClarkMorrisonWalker.PairCancel
import Canon.Lemmas.ClarkMorrisonWalker.SmoothingRenaming
import Canon.Lemmas.ClarkMorrisonWalker.Winding
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# The disorientation number of a circle

Colour the sides of the marks by two signs, opposite at each mark and constant along each
interval.  The number of positive sources less the number of positive sinks is, up to sign, the
disorientation number: how often the fringes point one way along a circle less how often the
other.  Neighbouring marks with opposite fringes cancel, so a circle is isomorphic to one with as
many sources as the absolute value of this number, all fringes pointing one way, and to a circle
without marks if it is zero; this is the direction "if" of Lemma 4.4 of Clark, Morrison and
Walker, for every ring and every unit `ω`.

## Main definitions and results

* `ClarkMorrisonWalker.DisorientationNumber.exists_isColouring`: circles can be coloured.
* `ClarkMorrisonWalker.DisorientationNumber.nonempty_iso_of_natAbs_eq`: circles with numbers of
  one absolute value are isomorphic.
* `ClarkMorrisonWalker.DisorientationNumber.nonempty_iso_circle`: a circle with number zero is
  isomorphic to one without marks.
-/

noncomputable section

open scoped Classical

namespace ClarkMorrisonWalker.DisorientationNumber

open CategoryTheory Sum Function Relation SeamTurn PairCancel

variable {S T : DisorientedSmoothing}

/-- One element split off a count. -/
theorem natCard_split {α : Type} [Finite α] (a : α) (p : α → Prop) :
    Nat.card {s // p s} =
      Nat.card {s : {s // s ≠ a} // p s.1} + if p a then 1 else 0 := by
  let _ : Fintype α := Fintype.ofFinite α
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun s => s ≠ a) fun s => if p s then 1 else 0]
  refine congrArg (_ + ·) ?_
  rw [Finset.sum_eq_single ⟨a, by simp⟩ (fun s _ hs => (hs (Subtype.ext (not_not.1 s.2))).elim)
    (by simp)]

section cancel

variable (x : S.Source × Bool) (hx : (S.interval x).2 = x.2)

/-- Where a mark goes when the pair is cancelled and another interval runs over it. -/
def project (h : sinkSide x ≠ sourceSide x) : S.Mark → (cancel x hx).Mark
  | inl s => if hs : s = x.1 then inl ⟨(sinkSide x).1, sinkSide_fst_ne x hx h⟩ else inl ⟨s, hs⟩
  | inr t => if ht : t = snk x then inl ⟨(sinkSide x).1, sinkSide_fst_ne x hx h⟩ else inr ⟨t, ht⟩

/-- Cancelling a pair of marks keeps one circle. -/
theorem isCircle_cancel (hS : IsCircle S) : IsCircle (cancel x hx) := by
  obtain ⟨hempty, -⟩ | ⟨hC, -, hconn⟩ := hS
  · exact (hempty.false (inl x.1)).elim
  by_cases hB : sinkSide x = sourceSide x
  · let P : S.Mark → Prop := fun m => m = inl x.1 ∨ m = inr (snk x)
    have hP : ∀ m m', EqvGen Adjacent m m' → (P m ↔ P m') := fun m m' h => by
      induction h with
      | rel a b hab =>
        obtain ⟨y, rfl, rfl⟩ := hab
        simp only [P, inl.injEq, inr.injEq, reduceCtorEq, or_false, false_or]
        constructor
        · intro hy
          rcases Bool.eq_or_eq_not y.2 x.2 with e | e
          · rw [show y = x from Prod.ext hy e]
          · rw [show y = sinkSide x from (Prod.ext hy e : y = sourceSide x).trans hB.symm,
              Equiv.apply_symm_apply]
        · intro hy
          by_contra hne
          have e : y = sourceSide x := (eq_sinkSide x hx hne hy).trans hB
          exact hne (congrArg Prod.fst e :)
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
    have hall : ∀ m, P m := fun m => (hP _ _ (hconn (inl x.1) m)).1 (.inl rfl)
    refine .inl ⟨⟨?_⟩, ?_⟩
    · rintro (⟨s, hs⟩ | ⟨t, ht⟩)
      · exact (hall (inl s)).elim (fun e => hs (inl_injective e)) inl_ne_inr
      · exact (hall (inr t)).elim inr_ne_inl fun e => ht (inr_injective e)
    · exact Nat.card_eq_one_iff_exists.2 ⟨inr ⟨(), hB⟩, fun c => by
        rcases c with c | c
        exacts [hC.elim c, rfl]⟩
  · refine .inr ⟨⟨fun c => c.elim hC.elim fun h => hB h.2⟩,
      ⟨project x hx hB (inl x.1)⟩, ?_⟩
    have hstep : ∀ m m', EqvGen Adjacent m m' →
        EqvGen Adjacent (project x hx hB m) (project x hx hB m') := fun m m' h => by
      induction h with
      | rel a b hab =>
        obtain ⟨y, rfl, rfl⟩ := hab
        by_cases hs : y.1 = x.1 <;> by_cases ht : (S.interval y).1 = snk x <;>
          simp only [project, hs, ht, dite_true, dite_false]
        · exact .refl _
        · refine .rel _ _ ⟨(⟨(sinkSide x).1, sinkSide_fst_ne x hx hB⟩, (sinkSide x).2), rfl,
            congrArg inr (Subtype.ext ?_)⟩
          show _ = (toSink x (sinkSide x)).1
          rw [toSink, if_pos (by rw [Equiv.apply_symm_apply]), ← eq_sourceSide x ht hs]
        · rw [show (⟨y.1, hs⟩ : {s // s ≠ x.1}) = ⟨(sinkSide x).1, sinkSide_fst_ne x hx hB⟩ from
            Subtype.ext (congrArg Prod.fst (eq_sinkSide x hx hs ht))]
          exact .refl _
        · refine .rel _ _ ⟨(⟨y.1, hs⟩, y.2), rfl, congrArg inr (Subtype.ext ?_)⟩
          show _ = (toSink x y).1
          rw [toSink, if_neg ht]
      | refl => exact .refl _
      | symm _ _ _ ih => exact .symm _ _ ih
      | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'
    intro m m'
    have h := hstep _ _ (hconn (markOf x hx m) (markOf x hx m'))
    have e : ∀ m, project x hx hB (markOf x hx m) = m := by
      rintro (⟨s, hs⟩ | ⟨t, ht⟩)
      exacts [dif_neg hs, dif_neg ht]
    rwa [e, e] at h

/-- Signs restrict to the smoothing without the pair, with the same difference. -/
theorem isColouring_cancel {β : S.Mark × Bool → Bool} (hβ : IsColouring β) :
    IsColouring (fun q => β (markOf x hx q.1, q.2)) ∧
      windingDifference (fun q => β (markOf x hx q.1, q.2)) = windingDifference β := by
  obtain ⟨hm, hi⟩ := hβ
  have hflip : ∀ m i, β (m, !i) = !β (m, i) := fun m i => by cases i <;> simp [hm]
  have hxβ : β (inl x.1, x.2) = β (inr (snk x), x.2) := (hi x).trans (by rw [hx])
  refine ⟨⟨fun m => hm _, fun y => ?_⟩, ?_⟩
  · show β (inl y.1.1, y.2) = β (inr (toSink x (y.1.1, y.2)).1, (toSink x (y.1.1, y.2)).2)
    unfold toSink
    split_ifs with h
    · have e := eq_sinkSide x hx (y := (y.1.1, y.2)) y.1.2 h
      rw [hi (y.1.1, y.2), e, Equiv.apply_symm_apply, ← hi (sourceSide x)]
      exact (hflip _ _).trans ((congrArg not hxβ.symm).trans (hflip _ _).symm)
    · exact hi (y.1.1, y.2)
  · have h : (β (inl x.1, true) = true) ↔ (β (inr (snk x), true) = true) := by
      cases hb : x.2 <;> rw [hb] at hxβ
      · rw [hm, hm] at hxβ
        rw [Bool.not_inj_iff.1 hxβ]
      · rw [hxβ]
    unfold windingDifference
    rw [natCard_split x.1 fun s => β (inl s, true) = true,
      natCard_split (snk x) fun t => β (inr t, true) = true]
    simp only [h]
    push_cast
    rw [add_sub_add_right_eq_sub]
    rfl

/-- Signs of the smoothing without the pair extend. -/
theorem exists_isColouring_of_cancel {β : (cancel x hx).Mark × Bool → Bool} (hβ : IsColouring β) :
    ∃ β' : S.Mark × Bool → Bool, IsColouring β' := by
  obtain ⟨hm, hi⟩ := hβ
  let c : Bool := if h : sinkSide x = sourceSide x then true
    else β (inl ⟨(sinkSide x).1, sinkSide_fst_ne x hx h⟩, (sinkSide x).2)
  let g : Bool → Bool := fun i => if i = x.2 then !c else c
  let β' : S.Mark × Bool → Bool := fun
    | (inl s, i) => if h : s = x.1 then g i else β (inl ⟨s, h⟩, i)
    | (inr t, i) => if h : t = snk x then g i else β (inr ⟨t, h⟩, i)
  have hg : g false = !g true := by cases hb : x.2 <;> simp [g, hb]
  refine ⟨β', fun m => ?_, fun y => ?_⟩
  · rcases m with s | t
    · simp only [β']
      split_ifs
      exacts [hg, hm _]
    · simp only [β']
      split_ifs
      exacts [hg, hm _]
  by_cases hs : y.1 = x.1 <;> by_cases ht : (S.interval y).1 = snk x <;>
    simp only [β', hs, ht, dite_true, dite_false]
  · rcases Bool.eq_or_eq_not y.2 x.2 with e | e
    · rw [e, show y = x from Prod.ext hs e, hx]
    · have e' : S.interval y = (snk x, !x.2) := by
        rcases Bool.eq_or_eq_not (S.interval y).2 x.2 with e' | e'
        · have := S.interval.injective (Prod.ext ht (e'.trans hx.symm) : S.interval y = S.interval x)
          exact absurd e (by rw [this]; simp)
        · exact Prod.ext ht e'
      rw [e, e']
  · have e := eq_sourceSide x ht hs
    have hB : sinkSide x ≠ sourceSide x := fun hB => ht (by
      rw [e, ← hB, Equiv.apply_symm_apply])
    have h := hi (⟨(sinkSide x).1, sinkSide_fst_ne x hx hB⟩, (sinkSide x).2)
    have hto : toSink x (sinkSide x) = S.interval y := by
      rw [toSink, if_pos (by rw [Equiv.apply_symm_apply]), ← e]
    rw [show g y.2 = c by simp [g, e], show c = _ from dif_neg hB, h]
    exact congrArg β (Prod.ext (congrArg inr (Subtype.ext (congrArg Prod.fst hto :)))
      (congrArg Prod.snd hto :))
  · have e := eq_sinkSide x hx hs ht
    have hB : sinkSide x ≠ sourceSide x := fun hB => by
      have e' : y = sourceSide x := e.trans hB
      exact hs (congrArg Prod.fst e' :)
    rw [show (S.interval y).2 = !x.2 by rw [e, Equiv.apply_symm_apply],
      show g (!x.2) = c by simp [g], show c = _ from dif_neg hB]
    exact congrArg β (Prod.ext (congrArg inl (Subtype.ext (congrArg Prod.fst e :)))
      (congrArg Prod.snd e :))
  · refine (hi (⟨y.1, hs⟩, y.2)).trans ?_
    have hto : toSink x (y.1, y.2) = S.interval y := if_neg ht
    exact congrArg β (Prod.ext (congrArg inr (Subtype.ext (congrArg Prod.fst hto :)))
      (congrArg Prod.snd hto :))

end cancel

/-- The fringes all point one way: every interval changes the kind of side. -/
def IsReduced (S : DisorientedSmoothing) : Prop :=
  ∀ x, (S.interval x).2 = !x.2

/-- On a reduced circle every difference is the number of sources up to sign. -/
theorem natAbs_windingDifference (hS : IsReduced S) (hC : IsCircle S) {β : S.Mark × Bool → Bool}
    (hβ : IsColouring β) : (windingDifference β).natAbs = Nat.card S.Source := by
  obtain ⟨hm, hi⟩ := hβ
  let f : S.Mark → Bool := fun m => Sum.elim (fun _ => β (m, true)) (fun _ => !β (m, true)) m
  have hf : ∀ m m', EqvGen Adjacent m m' → f m = f m' := fun m m' h => by
    induction h with
    | rel a b hab =>
      obtain ⟨⟨s, i⟩, rfl, rfl⟩ := hab
      have h := hi (s, i)
      rw [hS (s, i)] at h
      show β (inl s, true) = !β (inr (S.interval (s, i)).1, true)
      cases i
      · rw [hm] at h
        simpa using congrArg not h
      · rw [← hm]
        exact h
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  obtain ⟨a, ha⟩ : ∃ a, ∀ m, f m = a := by
    obtain ⟨hempty, -⟩ | ⟨-, ⟨m₀⟩, hconn⟩ := hC
    · exact ⟨true, fun m => (hempty.false m).elim⟩
    · exact ⟨f m₀, fun m => hf _ _ (hconn m m₀)⟩
  have hs : ∀ s, β (inl s, true) = a := fun s => ha (inl s)
  have ht : ∀ t, β (inr t, true) = !a := fun t => by simpa [f] using congrArg not (ha (inr t))
  unfold windingDifference
  cases a <;> simp [hs, ht, S.natCard_source]

/-- A reduced smoothing can be coloured. -/
theorem exists_isColouring_of_reduced (hS : IsReduced S) :
    ∃ β : S.Mark × Bool → Bool, IsColouring β :=
  ⟨fun q => Sum.elim (fun _ => q.2) (fun _ => !q.2) q.1,
    ⟨fun m => by cases m <;> rfl, fun x => by simp [hS x]⟩⟩

variable {R : Type} [CommRing R] {ω : Rˣ}

/-- **Every circle is isomorphic to a reduced one**, with sources in number the absolute value of
its difference. -/
theorem exists_reduced (n : ℕ) : ∀ (S : DisorientedSmoothing), Nat.card S.Source = n →
    IsCircle S → ∃ T, IsReduced T ∧ IsCircle T ∧
      (∃ β : S.Mark × Bool → Bool, IsColouring β) ∧
      (∀ β : S.Mark × Bool → Bool, IsColouring β →
        (windingDifference β).natAbs = Nat.card T.Source) ∧
      Nonempty ((DisCob.of S : DisCob R ω) ≅ DisCob.of T) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S hn hC
    by_cases h : ∃ x, (S.interval x).2 = x.2
    · obtain ⟨x, hx⟩ := h
      have hlt : Nat.card (cancel x hx).Source < n := hn ▸ by
        show Nat.card {s : S.Source // s ≠ x.1} < _
        exact Finite.card_subtype_lt (x := x.1) (fun h => h rfl)
      obtain ⟨T, hT, hTC, ⟨β, hβ⟩, hnum, ⟨e⟩⟩ :=
        ih _ hlt (cancel x hx) rfl (isCircle_cancel x hx hC)
      refine ⟨T, hT, hTC, exists_isColouring_of_cancel x hx hβ, fun β' hβ' => ?_,
        ⟨(cancelIso x hx).trans e⟩⟩
      rw [← (isColouring_cancel x hx hβ').2]
      exact hnum _ (isColouring_cancel x hx hβ').1
    · have hS : IsReduced S := fun x => Bool.eq_not.2 fun e => h ⟨x, e⟩
      exact ⟨S, hS, hC, exists_isColouring_of_reduced hS,
        fun β hβ => natAbs_windingDifference hS hC hβ, ⟨Iso.refl _⟩⟩

/-- Every disoriented circle can be coloured. -/
theorem exists_isColouring (hS : IsCircle S) : ∃ β : S.Mark × Bool → Bool, IsColouring β := by
  obtain ⟨-, -, -, h, -⟩ := exists_reduced (R := ℤ) (ω := 1) _ S rfl hS
  exact h

/-- On a reduced circle the intervals on one kind of side of the sources pair sources with
sinks. -/
def sideEquiv (hS : IsReduced S) (b : Bool) : S.Source ≃ S.Sink where
  toFun s := (S.interval (s, b)).1
  invFun t := (S.interval.symm (t, !b)).1
  left_inv s := by
    show (S.interval.symm ((S.interval (s, b)).1, !b)).1 = s
    rw [show ((S.interval (s, b)).1, !b) = S.interval (s, b) from
      Prod.ext rfl (hS (s, b)).symm, Equiv.symm_apply_apply]
  right_inv t := by
    show (S.interval ((S.interval.symm (t, !b)).1, b)).1 = t
    have h : (!b) = !(S.interval.symm (t, !b)).2 := by
      simpa using hS (S.interval.symm (t, !b))
    rw [show ((S.interval.symm (t, !b)).1, b) = S.interval.symm (t, !b) from
      Prod.ext rfl (Bool.not_inj_iff.1 h), Equiv.apply_symm_apply]

/-- From a source to the next along a reduced circle. -/
def next (hS : IsReduced S) : Equiv.Perm S.Source :=
  (sideEquiv hS true).trans (sideEquiv hS false).symm

/-- The sources of a reduced circle are one cycle. -/
theorem next_isCycleOn (hS : IsReduced S) (hC : IsCircle S) :
    (next hS).IsCycleOn (Set.univ : Set S.Source) := by
  refine ⟨Set.bijOn_univ.2 (next hS).bijective, fun s _ s' _ => ?_⟩
  let rep : S.Mark → S.Source := Sum.elim id (sideEquiv hS true).symm
  have hrep : ∀ m m', EqvGen Adjacent m m' → (next hS).SameCycle (rep m) (rep m') := fun m m' h => by
    induction h with
    | rel a b hab =>
      obtain ⟨⟨s, i⟩, rfl, rfl⟩ := hab
      show (next hS).SameCycle s ((sideEquiv hS true).symm (sideEquiv hS i s))
      cases i
      · refine Equiv.Perm.sameCycle_apply_right.1 ?_
        simp [next]
        exact .refl _ _
      · rw [Equiv.symm_apply_apply]
    | refl => exact .refl _ _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  obtain ⟨hempty, -⟩ | ⟨-, -, hconn⟩ := hC
  · exact (hempty.false (inl s)).elim
  · exact hrep _ _ (hconn (inl s) (inl s'))

/-- Reduced circles with equally many sources are renamings of each other. -/
theorem nonempty_smoothingIso (hS : IsReduced S) (hT : IsReduced T) (hSC : IsCircle S)
    (hTC : IsCircle T) (h : Nat.card S.Source = Nat.card T.Source) :
    Nonempty (SmoothingIso S T) := by
  let _ : Fintype S.Source := Fintype.ofFinite _
  let _ : Fintype T.Source := Fintype.ofFinite _
  let P := next hS
  let Q := next hT
  have hcard : Finset.univ.card (α := S.Source) = Finset.univ.card (α := T.Source) := by
    simpa [Nat.card_eq_fintype_card] using h
  have hP : P.IsCycleOn (↑(Finset.univ : Finset S.Source) : Set S.Source) := by
    rw [Finset.coe_univ]; exact next_isCycleOn hS hSC
  have hQ : Q.IsCycleOn (↑(Finset.univ : Finset T.Source) : Set T.Source) := by
    rw [Finset.coe_univ]; exact next_isCycleOn hT hTC
  have hcircle : Nat.card S.Circle = Nat.card T.Circle := by
    obtain ⟨he, hs⟩ | ⟨he, ⟨m⟩, -⟩ := hSC <;> obtain ⟨he', ht⟩ | ⟨he', ⟨m'⟩, -⟩ := hTC
    · rw [hs, ht]
    · have : IsEmpty S.Source := ⟨fun s => he.false (inl s)⟩
      rw [Nat.card_of_isEmpty] at h
      have : IsEmpty T.Source := Finite.card_eq_zero_iff.1 h.symm
      rcases m' with s | t
      · exact isEmptyElim s
      · exact isEmptyElim (T.interval.symm (t, true)).1
    · have : IsEmpty T.Source := ⟨fun s => he'.false (inl s)⟩
      rw [show Nat.card T.Source = 0 from Nat.card_of_isEmpty] at h
      have : IsEmpty S.Source := Finite.card_eq_zero_iff.1 h
      rcases m with s | t
      · exact isEmptyElim s
      · exact isEmptyElim (S.interval.symm (t, true)).1
    · rw [Nat.card_of_isEmpty, Nat.card_of_isEmpty]
  obtain ⟨σ, hσ⟩ : ∃ σ : S.Source ≃ T.Source, ∀ s, σ (P s) = Q (σ s) := by
    rcases isEmpty_or_nonempty S.Source with hE | ⟨⟨a⟩⟩
    · have : IsEmpty T.Source := Finite.card_eq_zero_iff.1 (by rw [← h, Nat.card_of_isEmpty])
      exact ⟨Equiv.equivOfIsEmpty _ _, fun s => isEmptyElim s⟩
    have : Nonempty S.Source := ⟨a⟩
    have : Nonempty T.Source := (Finite.card_pos_iff).1 (h ▸ Nat.card_pos)
    obtain ⟨b⟩ := this
    choose k hk using fun s => (hP.exists_pow_eq (Finset.mem_univ a) (Finset.mem_univ s) :
      ∃ n < Finset.univ.card, (P ^ n) a = s)
    have key : ∀ m, (Q ^ k ((P ^ m) a)) b = (Q ^ m) b := fun m =>
      (hQ.pow_apply_eq_pow_apply (Finset.mem_univ b)).2 (hcard ▸
        (hP.pow_apply_eq_pow_apply (Finset.mem_univ a)).1 (hk ((P ^ m) a)).2)
    have hbij : Bijective fun s => (Q ^ k s) b := by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨fun s s' e => ?_, by simpa using hcard⟩
      rw [← (hk s).2, ← (hk s').2]
      exact (hP.pow_apply_eq_pow_apply (Finset.mem_univ a)).2
        (hcard.symm ▸ (hQ.pow_apply_eq_pow_apply (Finset.mem_univ b)).1 e)
    refine ⟨Equiv.ofBijective _ hbij, fun s => ?_⟩
    show (Q ^ k (P s)) b = Q ((Q ^ k s) b)
    conv_lhs => rw [← (hk s).2, ← Equiv.Perm.mul_apply, ← pow_succ']
    rw [key, pow_succ', Equiv.Perm.mul_apply]
  let τ : S.Sink ≃ T.Sink := (sideEquiv hS true).symm.trans (σ.trans (sideEquiv hT true))
  have hint : ∀ s i, T.interval (σ s, i) = (τ (S.interval (s, i)).1, (S.interval (s, i)).2) := by
    intro s i
    refine Prod.ext ?_ ((hT (σ s, i)).trans (hS (s, i)).symm)
    show sideEquiv hT i (σ s) = sideEquiv hT true (σ ((sideEquiv hS true).symm (sideEquiv hS i s)))
    cases i
    · have h := hσ ((sideEquiv hS true).symm (sideEquiv hS false s))
      rw [show P ((sideEquiv hS true).symm (sideEquiv hS false s)) = s by simp [P, next]] at h
      rw [h]
      simp [Q, next]
    · rw [Equiv.symm_apply_apply]
  obtain ⟨circle⟩ := (Finite.card_eq).1 hcircle
  exact ⟨⟨circle, σ, τ, hint⟩⟩

/-- **Disoriented circles whose numbers have one absolute value are isomorphic.** -/
theorem nonempty_iso_of_natAbs_eq (hS : IsCircle S) (hT : IsCircle T) {β : S.Mark × Bool → Bool}
    {β' : T.Mark × Bool → Bool} (hβ : IsColouring β) (hβ' : IsColouring β')
    (h : (windingDifference β).natAbs = (windingDifference β').natAbs) :
    Nonempty ((DisCob.of S : DisCob R ω) ≅ DisCob.of T) := by
  obtain ⟨S₀, hS₀, hS₀C, -, hn, ⟨e⟩⟩ := exists_reduced (R := R) (ω := ω) _ S rfl hS
  obtain ⟨T₀, hT₀, hT₀C, -, hn', ⟨e'⟩⟩ := exists_reduced (R := R) (ω := ω) _ T rfl hT
  obtain ⟨σ⟩ := nonempty_smoothingIso hS₀ hT₀ hS₀C hT₀C
    ((hn β hβ).symm.trans (h.trans (hn' β' hβ')))
  exact ⟨e.trans ((DisCob.smoothingIso σ).trans e'.symm)⟩

/-- **A disoriented circle with number zero is isomorphic to a circle without marks.** -/
theorem nonempty_iso_circle (hS : IsCircle S) {β : S.Mark × Bool → Bool} (hβ : IsColouring β)
    (h : windingDifference β = 0) :
    Nonempty ((DisCob.of S : DisCob R ω) ≅
      DisCob.of (DisorientedSmoothing.ofCircles Unit)) := by
  have hm : IsEmpty (DisorientedSmoothing.ofCircles Unit).Mark :=
    ⟨fun m => m.elim PEmpty.elim PEmpty.elim⟩
  refine nonempty_iso_of_natAbs_eq hS (.inl ⟨hm, Nat.card_unique (α := Unit)⟩) (β' := fun q => hm.elim q.1)
    hβ ⟨fun m => hm.elim m, fun y => hm.elim (inl y.1)⟩ ?_
  rw [h]
  simp [windingDifference, DisorientedSmoothing.ofCircles]

/-- The straight circle with a source and a sink, their fringes facing, loses both marks. -/
theorem nonempty_iso_circle_of_straight [Unique S.Source] [Unique S.Sink] [IsEmpty S.Circle]
    (h : ∀ x, (S.interval x).2 = x.2) :
    Nonempty ((DisCob.of S : DisCob R ω) ≅
      DisCob.of (DisorientedSmoothing.ofCircles Unit)) := by
  let β : S.Mark × Bool → Bool := fun q => q.2
  refine nonempty_iso_circle (.inr ⟨inferInstance, ⟨inl default⟩, ?_⟩) (β := β)
    ⟨fun _ => rfl, fun x => (h x).symm⟩ ?_
  · have key : ∀ m : S.Mark, EqvGen Adjacent m (inl default) := by
      rintro (s | t)
      · rw [Subsingleton.elim s default]
        exact .refl _
      · exact .symm _ _ (.rel _ _ ⟨(default, true), rfl, congrArg inr (Subsingleton.elim _ _)⟩)
    exact fun m m' => .trans _ _ _ (key m) (.symm _ _ (key m'))
  · simp [windingDifference, β]

end ClarkMorrisonWalker.DisorientationNumber

end
