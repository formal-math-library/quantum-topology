/-
The range of the degrees of the in-trees of a digraph of circles cut apart by each circle.
-/
import Canon.Lemmas.Combinatorics.OutTreePolynomial
import Mathlib.Order.WellFounded
import Mathlib.Data.Fintype.Order
import Mathlib.Logic.Relation

/-!
# In-trees on a system of circles

Let every element `x` of a finite set of crossings join two different circles `endp x false` and
`endp x true`, making a connected graph, let the edge `tgt b x` lead to the next crossing along
the circle `endp x b`, and let every circle `K` cut the graph: without `K` the far ends of its
crossings of one side are not joined to those of the other side (`OutTree.IsCircleSystem`).

For a root `r` every circle `L` off `r` has one side turned to `r` (`OutTree.OnSide`).  In an
in-tree some crossing of that side of `L` leaves `L`, which bounds the number of edges of each
kind from below (`OutTree.card_sideCircles_le`); both bounds are attained
(`OutTree.exists_inTree_card_le`).  Hence the degrees of the in-trees fill an interval of length
the number of crossings minus the number of circles plus one, and the tree polynomial has
alternating coefficients exactly on such an interval
(`OutTree.exists_coeff_det_of_isCircleSystem`).

This is the count of Murasugi and Crowell for the breadth of the Alexander polynomial of an
alternating diagram.
-/

namespace OutTree

variable {X C : Type*} (endp : X → Bool → C) (tgt : Bool → X → X)

/-- Two circles are the two ends of one crossing. -/
def CircleAdj (a b : C) : Prop :=
  ∃ x c, endp x c = a ∧ endp x (!c) = b

/-- Two circles other than `K` are the two ends of one crossing. -/
def AdjAvoiding (K a b : C) : Prop :=
  a ≠ K ∧ b ≠ K ∧ CircleAdj endp a b

/-- One step from a crossing of the circle `K` to the next one along `K`. -/
def AlongStep (K : C) (x y : X) : Prop :=
  ∃ b, endp x b = K ∧ tgt b x = y

/-- A connected graph of circles joined by crossings, with the cyclic order of the crossings along
each circle, in which every circle separates its two sides. -/
structure IsCircleSystem : Prop where
  /-- A crossing joins two different circles. -/
  ne : ∀ x, endp x false ≠ endp x true
  /-- Every circle passes through a crossing. -/
  exists_endp : ∀ K, ∃ x b, endp x b = K
  /-- The graph is connected. -/
  conn : ∀ a b, Relation.ReflTransGen (CircleAdj endp) a b
  /-- The next crossing along a circle lies on that circle. -/
  tgt_mem : ∀ x b, ∃ c, endp (tgt b x) c = endp x b
  /-- All crossings of a circle lie on one cycle. -/
  cycle : ∀ K x y b c, endp x b = K → endp y c = K →
    Relation.ReflTransGen (AlongStep endp tgt K) x y
  /-- A circle separates its two sides. -/
  cut : ∀ K x y, endp x true = K → endp y false = K →
    ¬ Relation.ReflTransGen (AdjAvoiding endp K) (endp x false) (endp y true)

/-- One step of a chain of circles: from the circle of the end `!p` of a crossing to that of its
end `p`. -/
def ChainStep (p : Bool) (a b : C) : Prop :=
  ∃ v, endp v (!p) = a ∧ endp v p = b

/-- The side `b` of the circle `L` is turned to the crossing `r`: a crossing on that side has its
other end joined to an end of `r` without passing `L`. -/
def OnSide (r : X) (L : C) (b : Bool) : Prop :=
  ∃ x, endp x b = L ∧
    Relation.ReflTransGen (AdjAvoiding endp L) (endp x (!b)) (endp r false)

variable {endp tgt}

/-- Being joined away from a circle is symmetric. -/
theorem adjAvoiding_symm {K a b : C} (h : Relation.ReflTransGen (AdjAvoiding endp K) a b) :
    Relation.ReflTransGen (AdjAvoiding endp K) b a := by
  induction h with
  | refl => exact .refl
  | tail _ hab ih =>
    obtain ⟨ha, hb, x, c, h1, h2⟩ := hab
    exact Relation.ReflTransGen.head ⟨hb, ha, x, !c, h2, by rwa [Bool.not_not]⟩ ih

/-- The two ends of a crossing off a circle are joined away from that circle. -/
theorem reflTransGen_ends {L : C} {x : X} (hx : ∀ c, endp x c ≠ L) (b c : Bool) :
    Relation.ReflTransGen (AdjAvoiding endp L) (endp x b) (endp x c) := by
  by_cases hbc : b = c
  · rw [hbc]
  · have hc : c = !b := by cases b <;> cases c <;> simp_all
    subst hc
    exact .single ⟨hx b, hx _, x, b, rfl, rfl⟩

namespace IsCircleSystem

variable (h : IsCircleSystem endp tgt)
include h

/-- The two ends of a crossing differ. -/
theorem endp_not_ne (x : X) (b : Bool) : endp x (!b) ≠ endp x b := by
  cases b
  · exact (h.ne x).symm
  · exact h.ne x

/-- At most one side of a circle is turned to a crossing. -/
theorem not_onSide_and_onSide (r : X) (L : C) : ¬ (OnSide endp r L false ∧ OnSide endp r L true) :=
  fun ⟨⟨y, hy, hyr⟩, x, hx, hxr⟩ => h.cut L x y hx hy (hxr.trans (adjAvoiding_symm hyr))

/-- Some side of a circle off a crossing is turned to it. -/
theorem exists_onSide {r : X} {L : C} (hL : endp r false ≠ L) : ∃ b, OnSide endp r L b := by
  suffices key : ∀ a, Relation.ReflTransGen (CircleAdj endp) a (endp r false) →
      (∃ b, OnSide endp r L b) ∨
        (a ≠ L ∧ Relation.ReflTransGen (AdjAvoiding endp L) a (endp r false)) from
    (key L (h.conn _ _)).resolve_right fun hh => hh.1 rfl
  intro a ha
  induction ha using Relation.ReflTransGen.head_induction_on with
  | refl => exact Or.inr ⟨hL, .refl⟩
  | @head a b hab _ ih =>
    rcases ih with hs | ⟨hb, hbr⟩
    · exact Or.inl hs
    · obtain ⟨x, c, h1, h2⟩ := hab
      by_cases haL : a = L
      · exact Or.inl ⟨c, x, h1.trans haL, h2 ▸ hbr⟩
      · exact Or.inr ⟨haL, .head ⟨haL, hb, x, c, h1, h2⟩ hbr⟩

end IsCircleSystem

variable [Fintype X] [Fintype C] [DecidableEq X] {r : X}

open scoped Classical in
/-- The circles off `r` whose side `b` is turned to `r`. -/
noncomputable def sideCircles (endp : X → Bool → C) (r : X) (b : Bool) : Finset C :=
  Finset.univ.filter fun L => (∀ c, endp r c ≠ L) ∧ OnSide endp r L b

variable (h : IsCircleSystem endp tgt)
include h

omit [Fintype X] [DecidableEq X] in
/-- **The circles off the root split by their side turned to it.** -/
theorem card_sideCircles_add (r : X) :
    (sideCircles endp r false).card + (sideCircles endp r true).card + 2 = Fintype.card C := by
  classical
  have hd : Disjoint (sideCircles endp r false) (sideCircles endp r true) :=
    Finset.disjoint_filter.2 fun L _ h1 h2 => h.not_onSide_and_onSide r L ⟨h1.2, h2.2⟩
  have hu : sideCircles endp r false ∪ sideCircles endp r true =
      ({endp r false, endp r true} : Finset C)ᶜ := by
    ext L
    simp only [sideCircles, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or]
    constructor
    · rintro (h1 | h1) <;> exact ⟨(h1.1 false).symm, (h1.1 true).symm⟩
    · rintro ⟨h1, h2⟩
      have hr : ∀ c, endp r c ≠ L := Bool.forall_bool.2 ⟨Ne.symm h1, Ne.symm h2⟩
      obtain ⟨b, hb⟩ := h.exists_onSide (hr false)
      cases b
      · exact Or.inl ⟨hr, hb⟩
      · exact Or.inr ⟨hr, hb⟩
  rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_compl, Finset.card_pair (h.ne r)]
  have h2 : ({endp r false, endp r true} : Finset C).card ≤ Fintype.card C := Finset.card_le_univ _
  rw [Finset.card_pair (h.ne r)] at h2
  omega

omit [Fintype X] [Fintype C] in
/-- **A crossing leaves every circle towards the root.**  Along an in-tree, the circle `L` off the
root is left by a crossing on the side of `L` which is turned to the root. -/
theorem exists_exit {φ : {v // v ≠ r} → Bool} (hφ : IsInTree tgt r φ) {L : C} {b : Bool}
    (hL : ∀ c, endp r c ≠ L) (hb : OnSide endp r L b) :
    ∃ u : {v // v ≠ r}, endp u b = L ∧ φ u = !b := by
  classical
  suffices key : ∀ (k : ℕ) (v : X), (step tgt r φ)^[k] v = r →
      (∃ u : {v // v ≠ r}, endp u b = L ∧ φ u = !b) ∨ ((∀ c, endp v c ≠ L) ∧
        ∀ c, Relation.ReflTransGen (AdjAvoiding endp L) (endp v c) (endp r false)) by
    obtain ⟨x, hx, -⟩ := hb
    obtain ⟨k, hk⟩ := (isInTree_iff tgt r φ).1 hφ x
    exact (key k x hk).resolve_right fun hh => hh.1 b hx
  intro k
  induction k with
  | zero =>
    intro v hv
    simp only [Function.iterate_zero, id_eq] at hv
    subst hv
    exact Or.inr ⟨hL, fun c => reflTransGen_ends hL c false⟩
  | succ k ih =>
    intro v hv
    by_cases hvr : v = r
    · subst hvr
      exact Or.inr ⟨hL, fun c => reflTransGen_ends hL c false⟩
    rw [Function.iterate_succ_apply, step, dif_pos hvr] at hv
    set a := φ ⟨v, hvr⟩ with ha
    rcases ih _ hv with hs | ⟨hn, hnr⟩
    · exact Or.inl hs
    obtain ⟨c₀, hc₀⟩ := h.tgt_mem v a
    have hne : endp v a ≠ L := hc₀ ▸ hn c₀
    have har : Relation.ReflTransGen (AdjAvoiding endp L) (endp v a) (endp r false) :=
      hc₀ ▸ hnr c₀
    by_cases hoff : endp v (!a) = L
    · refine Or.inl ⟨⟨v, hvr⟩, ?_⟩
      have hab : b = !a := by
        by_contra hne'
        have hside : OnSide endp r L (!a) := ⟨v, hoff, by rwa [Bool.not_not]⟩
        refine h.not_onSide_and_onSide r L ?_
        cases b <;> cases a <;> simp_all
      exact ⟨hab ▸ hoff, by rw [hab, Bool.not_not]⟩
    · have hall : ∀ c, endp v c ≠ L := fun c => by
        rcases Bool.eq_or_eq_not c a with e | e <;> rw [e] <;> assumption
      exact Or.inr ⟨hall, fun c => (reflTransGen_ends hall c a).trans har⟩

/-- **The lower bound.**  In an in-tree the edges of the kind `!b` are at least as many as the
circles whose side `b` is turned to the root. -/
theorem card_sideCircles_le {φ : {v // v ≠ r} → Bool} (hφ : IsInTree tgt r φ) (b : Bool) :
    (sideCircles endp r b).card ≤ (Finset.univ.filter fun u => φ u = !b).card := by
  classical
  have hex : ∀ L ∈ sideCircles endp r b, ∃ u : {v // v ≠ r}, endp u b = L ∧ φ u = !b :=
    fun L hL => exists_exit h hφ (Finset.mem_filter.1 hL).2.1 (Finset.mem_filter.1 hL).2.2
  choose f hf using hex
  refine Finset.card_le_card_of_injOn (fun L => if hL : L ∈ sideCircles endp r b then
    (some (f L hL)) else none) (t := (Finset.univ.filter fun u => φ u = !b).map
      Function.Embedding.some) (fun L hL => ?_) (fun L hL L' hL' he => ?_) |>.trans ?_
  · simp only [Finset.mem_coe] at hL
    simp [hL, (hf L hL).2]
  · simp only [Finset.mem_coe] at hL hL'
    simp only [dif_pos hL, dif_pos hL', Option.some.injEq] at he
    rw [← (hf L hL).1, ← (hf L' hL').1, he]
  · rw [Finset.card_map]

omit [Fintype X] [Fintype C] [DecidableEq X] in
/-- The two circles of a step of a chain differ. -/
theorem endp_ne_of_chainStep {p : Bool} {a b : C} (hab : ChainStep endp p a b) : b ≠ a := by
  obtain ⟨v, rfl, rfl⟩ := hab
  exact (h.endp_not_ne v p).symm

omit [Fintype X] [Fintype C] [DecidableEq X] in
/-- A chain of circles does not return to where it has been. -/
theorem not_transGen_chainStep (p : Bool) (a : C) :
    ¬ Relation.TransGen (ChainStep endp p) a a := by
  intro ha
  obtain ⟨b, hab, hba⟩ := Relation.TransGen.head'_iff.1 ha
  -- the chain up to its first return to `a`
  have key : ∀ z, Relation.ReflTransGen (ChainStep endp p) z a → z ≠ a →
      ∃ c, ChainStep endp p c a ∧ Relation.ReflTransGen (AdjAvoiding endp a) z c := by
    intro z hz
    induction hz using Relation.ReflTransGen.head_induction_on with
    | refl => exact fun hne => absurd rfl hne
    | @head z z' hzz _ ih =>
      intro hne
      by_cases h' : z' = a
      · exact ⟨z, h' ▸ hzz, .refl⟩
      · obtain ⟨c, hc, hp⟩ := ih h'
        obtain ⟨v, h1, h2⟩ := hzz
        exact ⟨c, hc, hp.head ⟨hne, h', v, !p, h1, by rwa [Bool.not_not]⟩⟩
  obtain ⟨c, ⟨w, hw, hw'⟩, hbc⟩ := key b hba (endp_ne_of_chainStep h hab)
  obtain ⟨v, hv, hv'⟩ := hab
  rw [← hv', ← hw] at hbc
  cases p
  · exact h.cut a v w hv hw' hbc
  · exact h.cut a w v hw' hv (adjAvoiding_symm hbc)

omit [Fintype X] [Fintype C] [DecidableEq X] in
/-- A chain of circles avoids the circle before it. -/
theorem adjAvoiding_of_chain {p : Bool} {a b z : C} (hab : ChainStep endp p a b)
    (hbz : Relation.ReflTransGen (ChainStep endp p) b z) :
    Relation.ReflTransGen (AdjAvoiding endp a) b z := by
  induction hbz with
  | refl => exact .refl
  | @tail y z hby hyz ih =>
    have hne : ∀ y, Relation.ReflTransGen (ChainStep endp p) b y → y ≠ a := fun y hy e => by
      subst e
      exact not_transGen_chainStep h p y (Relation.TransGen.head' hab hy)
    obtain ⟨v, h1, h2⟩ := hyz
    exact ih.tail ⟨hne y hby, hne z (hby.tail ⟨v, h1, h2⟩), v, !p, h1, by rwa [Bool.not_not]⟩

omit [Fintype X] [Fintype C] [DecidableEq X] in
/-- On a circle with crossings inside and outside of `T` some crossing outside is followed by one
inside. -/
theorem exists_boundary {T : Finset X} {M : C} {u w : X} {b c : Bool} (hu : u ∉ T) (hw : w ∈ T)
    (hub : endp u b = M) (hwc : endp w c = M) :
    ∃ a ∉ T, ∃ d, endp a d = M ∧ tgt d a ∈ T := by
  suffices key : ∀ z, Relation.ReflTransGen (AlongStep endp tgt M) u z → z ∈ T →
      ∃ a ∉ T, ∃ d, endp a d = M ∧ tgt d a ∈ T from key w (h.cycle M u w b c hub hwc) hw
  intro z hz
  induction hz with
  | refl => exact fun hzT => absurd hzT hu
  | @tail y z _ hyz ih =>
    intro hzT
    by_cases hy : y ∈ T
    · exact ih hy
    · obtain ⟨d, hd, rfl⟩ := hyz
      exact ⟨y, hy, d, hd, hzT⟩

/-- **The next step of the greedy tree.**  If the set `T` of crossings is neither empty nor
everything, some crossing outside has its edge of the kind `p` into `T`, or has the other edge
into `T` and its end of the kind `p` on a circle without crossings in `T`. -/
theorem exists_attach (T : Finset X) (hT : T.Nonempty) (hT' : T ≠ Finset.univ) (p : Bool) :
    ∃ v ∉ T, tgt p v ∈ T ∨
      (tgt (!p) v ∈ T ∧ ∀ w ∈ T, ∀ c, endp w c ≠ endp v p) := by
  classical
  by_contra hcon
  push Not at hcon
  let S : C → Prop := fun M => (∃ w ∈ T, ∃ c, endp w c = M) ∧ ∃ v ∉ T, ∃ c, endp v c = M
  -- from every such circle a chain leads on to another one
  have hnext : ∀ M, S M → ∃ M', S M' ∧ ChainStep endp p M M' := by
    rintro M ⟨⟨w, hw, c, hwc⟩, u, hu, b, hub⟩
    obtain ⟨a, ha, d, had, hd⟩ := exists_boundary h hu hw hub hwc
    obtain ⟨h1, h2⟩ := hcon a ha
    have hdp : d = !p := by
      rcases Bool.eq_or_eq_not d p with e | e
      · exact absurd (e ▸ hd) h1
      · exact e
    subst hdp
    exact ⟨endp a p, ⟨h2 hd, a, ha, p, rfl⟩, a, had, rfl⟩
  have hwf : WellFounded fun a b => Relation.TransGen (ChainStep endp p) b a :=
    @Finite.wellFounded_of_trans_of_irrefl C _ _ ⟨fun _ _ _ h1 h2 => h2.trans h1⟩
      ⟨fun a => not_transGen_chainStep h p a⟩
  have hnone : ∀ M, ¬ S M := fun M => hwf.fix (C := fun M => ¬ S M) (fun M ih hM => by
    obtain ⟨M', h1, h2⟩ := hnext M hM
    exact ih M' (.single h2) h1) M
  -- but there is such a circle
  obtain ⟨u, hu⟩ : ∃ u, u ∉ T := by
    by_contra hall
    push Not at hall
    exact hT' (Finset.eq_univ_of_forall hall)
  obtain ⟨w, hw⟩ := hT
  have hspread : ∀ z, Relation.ReflTransGen (CircleAdj endp) (endp w false) z →
      ∃ w ∈ T, ∃ c, endp w c = z := by
    intro z hz
    induction hz with
    | refl => exact ⟨w, hw, false, rfl⟩
    | @tail y z _ hyz ih =>
      obtain ⟨x, c, h1, h2⟩ := hyz
      by_cases hx : x ∈ T
      · exact ⟨x, hx, !c, h2⟩
      · exact absurd ⟨ih, x, hx, c, h1⟩ (hnone y)
  exact hnone (endp u false) ⟨hspread _ (h.conn _ _), u, hu, false, rfl⟩

open scoped Classical in
/-- A tree on the set `T` of crossings, grown by preferring the edges of the kind `p`: outside
`T` the choice is `p`, and the other choices are as few as the circles met whose side `p` is
turned to the root. -/
structure IsPartialTree (r : X) (p : Bool) (T : Finset X) (φ : {v // v ≠ r} → Bool) : Prop where
  /-- The root lies in the set. -/
  root_mem : r ∈ T
  /-- The tree stays in the set. -/
  step_mem : ∀ v ∈ T, step tgt r φ v ∈ T
  /-- The tree leads to the root. -/
  reaches : ∀ v ∈ T, ∃ k, (step tgt r φ)^[k] v = r
  /-- Outside the set nothing is chosen yet. -/
  eq_of_notMem : ∀ u : {v // v ≠ r}, (u : X) ∉ T → φ u = p
  /-- Every choice against the preference has met a new circle. -/
  card_le : (Finset.univ.filter fun u => φ u = !p).card ≤
    ((sideCircles endp r p).filter fun L => ∃ w ∈ T, ∃ c, endp w c = L).card

variable {p : Bool}

omit h in
/-- The root alone is a partial tree. -/
theorem isPartialTree_singleton (r : X) (p : Bool) :
    IsPartialTree (endp := endp) (tgt := tgt) r p {r} fun _ => p where
  root_mem := Finset.mem_singleton_self r
  step_mem v hv := by
    rw [Finset.mem_singleton] at hv
    subst hv
    simp [step]
  reaches v hv := ⟨0, Finset.mem_singleton.1 hv⟩
  eq_of_notMem _ _ := rfl
  card_le := by
    rw [Finset.filter_eq_empty_iff.2 fun u _ hu => absurd hu (by cases p <;> simp)]
    simp

variable {T : Finset X} {φ : {v // v ≠ r} → Bool}

/-- The circles met by a partial tree are joined to the root away from any circle not met. -/
theorem IsPartialTree.adjAvoiding (hP : IsPartialTree (endp := endp) (tgt := tgt) r p T φ) {L : C}
    (hL : ∀ w ∈ T, ∀ c, endp w c ≠ L) {w : X} (hw : w ∈ T) (c : Bool) :
    Relation.ReflTransGen (AdjAvoiding endp L) (endp w c) (endp r false) := by
  obtain ⟨k, hk⟩ := hP.reaches w hw
  induction k generalizing w c with
  | zero =>
    simp only [Function.iterate_zero, id_eq] at hk
    subst hk
    exact reflTransGen_ends (hL w hw) c false
  | succ k ih =>
    by_cases hwr : w = r
    · subst hwr
      exact reflTransGen_ends (hL w hw) c false
    rw [Function.iterate_succ_apply] at hk
    obtain ⟨c₀, hc₀⟩ := h.tgt_mem w (φ ⟨w, hwr⟩)
    have h1 := ih (hP.step_mem w hw) c₀ hk
    rw [step, dif_pos hwr, hc₀] at h1
    exact (reflTransGen_ends (hL w hw) c _).trans h1

/-- Growing a partial tree by one edge that does not break the bound. -/
theorem IsPartialTree.attach (hP : IsPartialTree (endp := endp) (tgt := tgt) r p T φ) {v : X}
    (hv : v ∉ T) (hvr : v ≠ r) {q : Bool} (hq : tgt q v ∈ T)
    (hfresh : q = p ∨ ∀ w ∈ T, ∀ c, endp w c ≠ endp v p) :
    IsPartialTree (endp := endp) (tgt := tgt) r p (insert v T)
      (Function.update φ ⟨v, hvr⟩ q) := by
  classical
  set ψ := Function.update φ ⟨v, hvr⟩ q with hψ
  have hsame : ∀ w ∈ T, step tgt r ψ w = step tgt r φ w := by
    intro w hw
    by_cases hwr : w = r
    · simp [step, hwr]
    · rw [step, step, dif_pos hwr, dif_pos hwr, hψ,
        Function.update_of_ne fun e : (⟨w, hwr⟩ : {v // v ≠ r}) = ⟨v, hvr⟩ =>
          hv (by cases congrArg Subtype.val e; exact hw)]
  have hiter : ∀ k, ∀ w ∈ T, (step tgt r ψ)^[k] w = (step tgt r φ)^[k] w := by
    intro k
    induction k with
    | zero => exact fun _ _ => rfl
    | succ k ihk =>
      intro w hw
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hsame w hw,
        ihk _ (hP.step_mem w hw)]
  have hstv : step tgt r ψ v = tgt q v := by rw [step, dif_pos hvr, hψ, Function.update_self]
  refine ⟨Finset.mem_insert_of_mem hP.root_mem, fun w hw => ?_, fun w hw => ?_, fun u hu => ?_, ?_⟩
  · rcases Finset.mem_insert.1 hw with rfl | hw
    · exact hstv ▸ Finset.mem_insert_of_mem hq
    · exact hsame w hw ▸ Finset.mem_insert_of_mem (hP.step_mem w hw)
  · rcases Finset.mem_insert.1 hw with rfl | hw
    · obtain ⟨k, hk⟩ := hP.reaches _ hq
      exact ⟨k + 1, by rw [Function.iterate_succ_apply, hstv, hiter k _ hq, hk]⟩
    · obtain ⟨k, hk⟩ := hP.reaches w hw
      exact ⟨k, (hiter k w hw).trans hk⟩
  · rw [Finset.mem_insert, not_or] at hu
    rw [hψ, Function.update_of_ne fun e => hu.1 (congrArg Subtype.val e)]
    exact hP.eq_of_notMem u hu.2
  · have hmono : ((sideCircles endp r p).filter fun L => ∃ w ∈ T, ∃ c, endp w c = L) ⊆
        (sideCircles endp r p).filter fun L => ∃ w ∈ insert v T, ∃ c, endp w c = L :=
      Finset.monotone_filter_right _ fun L _ ⟨w, hw, hc⟩ =>
        ⟨w, Finset.mem_insert_of_mem hw, hc⟩
    by_cases hqp : q = p
    · rw [hψ, hqp, Function.update_eq_self_iff.2 (hP.eq_of_notMem ⟨v, hvr⟩ hv).symm]
      exact hP.card_le.trans (Finset.card_le_card hmono)
    · have hfresh := hfresh.resolve_left hqp
      have hLr : ∀ c, endp r c ≠ endp v p := hfresh r hP.root_mem
      obtain ⟨c₀, hc₀⟩ := h.tgt_mem v q
      have hside : endp v p ∈ sideCircles endp r p := Finset.mem_filter.2
        ⟨Finset.mem_univ _, hLr, v, rfl, by
          rw [← Bool.eq_not_iff.2 hqp, ← hc₀]; exact hP.adjAvoiding h hfresh hq c₀⟩
      refine (Finset.card_le_card (t := Insert.insert ⟨v, hvr⟩
        (Finset.univ.filter fun u => φ u = !p)) ?_).trans ((Finset.card_insert_le _ _).trans ?_)
      · intro u hu
        rw [Finset.mem_filter] at hu
        by_cases huv : u = ⟨v, hvr⟩
        · exact Finset.mem_insert.2 (Or.inl huv)
        · rw [hψ, Function.update_of_ne huv] at hu
          exact Finset.mem_insert_of_mem (Finset.mem_filter.2 hu)
      · refine (Nat.add_le_add_right hP.card_le 1).trans
          (Finset.card_lt_card ((Finset.ssubset_iff_of_subset hmono).2
            ⟨endp v p, Finset.mem_filter.2 ⟨hside, v, by simp, p, rfl⟩, ?_⟩))
        intro hmem
        obtain ⟨w, hw, c, hc⟩ := (Finset.mem_filter.1 hmem).2
        exact hfresh w hw c hc

/-- Every partial tree extends to an in-tree within the bound, which agrees with it on its set. -/
theorem IsPartialTree.exists_extend (hP : IsPartialTree (endp := endp) (tgt := tgt) r p T φ) :
    ∃ ψ, IsInTree tgt r ψ ∧ (∀ u : {v // v ≠ r}, (u : X) ∈ T → ψ u = φ u) ∧
      (Finset.univ.filter fun u => ψ u = !p).card ≤ (sideCircles endp r p).card := by
  classical
  suffices key : ∀ (n : ℕ) (T : Finset X) (φ : {v // v ≠ r} → Bool), Tᶜ.card ≤ n →
      IsPartialTree (endp := endp) (tgt := tgt) r p T φ →
      ∃ ψ, IsInTree tgt r ψ ∧ (∀ u : {v // v ≠ r}, (u : X) ∈ T → ψ u = φ u) ∧
        (Finset.univ.filter fun u => ψ u = !p).card ≤ (sideCircles endp r p).card from
    key _ T φ le_rfl hP
  intro n
  induction n with
  | zero =>
    intro T φ hn hP
    rw [Nat.le_zero, Finset.card_eq_zero, Finset.compl_eq_empty_iff] at hn
    exact ⟨φ, (isInTree_iff tgt r φ).2 fun v => hP.reaches v (by simp [hn]), fun _ _ => rfl,
      hP.card_le.trans (Finset.card_filter_le _ _)⟩
  | succ n ih =>
    intro T φ hn hP
    by_cases hT : T = Finset.univ
    · exact ⟨φ, (isInTree_iff tgt r φ).2 fun v => hP.reaches v (by simp [hT]), fun _ _ => rfl,
        hP.card_le.trans (Finset.card_filter_le _ _)⟩
    obtain ⟨v, hv, hcase⟩ := exists_attach h T ⟨r, hP.root_mem⟩ hT p
    have hvr : v ≠ r := fun e => hv (e ▸ hP.root_mem)
    obtain ⟨q, hq, hfresh⟩ : ∃ q, tgt q v ∈ T ∧
        (q = p ∨ ∀ w ∈ T, ∀ c, endp w c ≠ endp v p) := by
      rcases hcase with h1 | ⟨h1, h2⟩
      · exact ⟨p, h1, Or.inl rfl⟩
      · exact ⟨!p, h1, Or.inr h2⟩
    obtain ⟨ψ, h1, h2, h3⟩ := ih (Insert.insert v T) _
      (by rw [Finset.compl_insert, Finset.card_erase_of_mem (Finset.mem_compl.2 hv)]; omega)
      (hP.attach h hv hvr hq hfresh)
    refine ⟨ψ, h1, fun u hu => ?_, h3⟩
    rw [h2 u (Finset.mem_insert_of_mem hu),
      Function.update_of_ne fun e : u = ⟨v, hvr⟩ => hv (by cases e; exact hu)]

/-- **The bound is attained.**  Some in-tree has at most as many edges of the kind `!p` as there
are circles whose side `p` is turned to the root. -/
theorem exists_inTree_card_le (r : X) (p : Bool) :
    ∃ φ : {v // v ≠ r} → Bool, IsInTree tgt r φ ∧
      (Finset.univ.filter fun u => φ u = !p).card ≤ (sideCircles endp r p).card :=
  let ⟨φ, h1, _, h3⟩ := (isPartialTree_singleton r p).exists_extend h
  ⟨φ, h1, h3⟩

/-- **The extreme in-trees.**  The numbers of second-kind edges of the in-trees lie in an interval
of length the number of crossings minus the number of circles plus one, with both ends
attained. -/
theorem exists_extreme_inTrees (r : X) :
    ∃ φ ψ : {v // v ≠ r} → Bool, IsInTree tgt r φ ∧ IsInTree tgt r ψ ∧
      weightDegree ψ + Fintype.card C = weightDegree φ + Fintype.card X + 1 ∧
      ∀ χ, IsInTree tgt r χ → weightDegree φ ≤ weightDegree χ ∧
        weightDegree χ ≤ weightDegree ψ := by
  classical
  obtain ⟨φ, hφ, hφle⟩ := exists_inTree_card_le h r false
  obtain ⟨ψ, hψ, hψle⟩ := exists_inTree_card_le h r true
  have hsplit : ∀ χ : {v // v ≠ r} → Bool,
      weightDegree χ + (Finset.univ.filter fun u => χ u = false).card + 1 = Fintype.card X := by
    intro χ
    have hf : (Finset.univ.filter fun u => χ u = false) =
        Finset.univ.filter fun u => ¬ χ u = true :=
      Finset.filter_congr fun u _ => (Bool.not_eq_true (χ u)).symm ▸ Iff.rfl
    rw [weightDegree, hf, Finset.card_filter_add_card_filter_not, Finset.card_univ,
      Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    have := Fintype.card_pos_iff.2 ⟨r⟩
    omega
  have hsum := card_sideCircles_add h r
  have h0 : ∀ χ : {v // v ≠ r} → Bool,
      (Finset.univ.filter fun u => χ u = !false).card = weightDegree χ := fun _ => rfl
  simp only [Bool.not_true] at hψle
  rw [h0] at hφle
  refine ⟨φ, ψ, hφ, hψ, ?_, fun χ hχ => ?_⟩
  · have h1 := card_sideCircles_le h hφ false
    have h2 := card_sideCircles_le h hψ true
    rw [h0] at h1
    simp only [Bool.not_true] at h2
    have h3 := hsplit ψ
    omega
  · have h1 := card_sideCircles_le h hχ false
    have h2 := card_sideCircles_le h hχ true
    rw [h0] at h1
    simp only [Bool.not_true] at h2
    have h3 := hsplit ψ
    have h4 := hsplit χ
    omega

open scoped Classical in
/-- **The tree polynomial of a system of circles** has alternating nonzero coefficients on an
interval of length the number of crossings minus the number of circles plus one and vanishes
outside it. -/
theorem exists_coeff_det_of_isCircleSystem (r : X) :
    let P : LaurentPolynomial ℤ :=
      ((laplacian tgt (fun c => if c then -LaurentPolynomial.T 1 else 1)).submatrix
        (Subtype.val : {v // v ≠ r} → X) Subtype.val).det
    ∃ a d : ℕ, d + Fintype.card C = Fintype.card X + 1 ∧
      P.coeff (a : ℤ) ≠ 0 ∧ P.coeff ((a : ℤ) + d) ≠ 0 ∧
      (∀ k : ℤ, k < a ∨ (a : ℤ) + d < k → P.coeff k = 0) ∧
      ∀ i : ℕ, i < d → P.coeff ((a : ℤ) + i) * P.coeff ((a : ℤ) + i + 1) < 0 := by
  intro P
  obtain ⟨φ, ψ, hφ, hψ, hcard, hbd⟩ := exists_extreme_inTrees h r
  have hle : weightDegree φ ≤ weightDegree ψ := (hbd φ hφ).2
  have hcoeff : ∀ m : ℕ, P.coeff (m : ℤ) = (-1) ^ m * ((Finset.univ.filter
      fun χ : {v // v ≠ r} → Bool => IsInTree tgt r χ ∧ weightDegree χ = m).card : ℤ) :=
    coeff_det_submatrix_laplacian (tgt := tgt) (r := r)
  have hne : ∀ χ, IsInTree tgt r χ → P.coeff (weightDegree χ : ℤ) ≠ 0 := by
    intro χ hχ
    rw [hcoeff]
    refine mul_ne_zero (by positivity) (Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 ⟨χ, ?_⟩))
    simpa using hχ
  refine ⟨weightDegree φ, weightDegree ψ - weightDegree φ, by omega, hne φ hφ, ?_,
    fun k hk => ?_, fun i hi => ?_⟩
  · rw [show (weightDegree φ : ℤ) + (weightDegree ψ - weightDegree φ : ℕ) = weightDegree ψ by
      omega]
    exact hne ψ hψ
  · rcases Int.lt_or_le k 0 with hneg | hpos
    · -- the determinant has no negative exponents
      simp only [P, det_submatrix_laplacian, AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
      refine Finset.sum_eq_zero fun χ _ => ?_
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, neg_pow,
        LaurentPolynomial.T_pow, mul_one, show (-1 : LaurentPolynomial ℤ) =
          LaurentPolynomial.C (-1) by simp, ← map_pow, ← LaurentPolynomial.single_eq_C_mul_T,
        AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg]
      omega
    · lift k to ℕ using hpos
      rw [hcoeff]
      refine mul_eq_zero_of_right _ (Nat.cast_eq_zero.2 (Finset.card_eq_zero.2
        (Finset.filter_eq_empty_iff.2 fun χ _ hχ => ?_)))
      obtain ⟨h1, h2⟩ := hbd χ hχ.1
      have := hχ.2
      omega
  · have := coeff_mul_coeff_succ_neg tgt r hφ hψ (m := weightDegree φ + i)
      (by omega) (by omega)
    simpa [P, add_assoc] using this

end OutTree
