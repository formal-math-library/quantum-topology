/-
The table of the passages of a knot that runs along the strands of a braid, for a general word.
-/
import Canon.Lemmas.Braid.ShortCircuitDiagram
import Canon.Lemmas.Diagram.PassageCode
import Mathlib.Data.Finset.Sort

/-!
# The passages of the strands through the letters of a braid word

A knot that runs along the strands of the geometric braid of a word, down the strands of even
number and up the strands of odd number, passes through each letter of the word twice. This file
lists these passages in the order in which the knot makes them, for every word, and derives a
diagram code that all such knots share.

## Main results

* `Braid.Traversal.exists_table`: the table of the passages of a word, with the properties that
  `Braid.Traversal.isDiagramOf_of_table` asks for.
* `Braid.Traversal.exists_isDiagramOf_of_natWord`: a code that is a diagram of every knot that
  runs along the strands of a geometric braid whose word has given letters, on any number of
  strands.
-/

open scoped Manifold
open Set

namespace Braid

namespace Traversal

/-! ### The positions of the strands -/

/-- Exchanging two neighbouring positions twice changes nothing. -/
theorem natSwap_natSwap (i p : ℕ) : natSwap i (natSwap i p) = p := by
  unfold natSwap
  split_ifs <;> omega

/-- The exchange of two of the first `n₀` positions keeps the first `n₀` positions. -/
theorem natSwap_lt {i p n₀ : ℕ} (hi : i + 1 < n₀) (hp : p < n₀) : natSwap i p < n₀ := by
  unfold natSwap
  split_ifs <;> omega

/-- The position above the letters `u` of the strand that is at the position `p` below them. -/
def natInv : List (ℕ × Bool) → ℕ → ℕ
  | [], p => p
  | a :: u, p => natSwap a.1 (natInv u p)

/-- The strand that is at the position `p` below the letters ends at `p`. -/
theorem natPos_natInv (u : List (ℕ × Bool)) (p : ℕ) : natPos u (natInv u p) = p := by
  induction u generalizing p with
  | nil => rfl
  | cons a u ih =>
    show natPos u (natSwap a.1 (natSwap a.1 (natInv u p))) = p
    rw [natSwap_natSwap, ih]

/-- Different strands end at different positions below the letters. -/
theorem natPos_injective (u : List (ℕ × Bool)) : Function.Injective (natPos u) := by
  induction u with
  | nil => exact fun _ _ h => h
  | cons a u ih =>
    intro j j' h
    have h1 : natSwap a.1 j = natSwap a.1 j' := ih h
    rw [← natSwap_natSwap a.1 j, h1, natSwap_natSwap]

/-- The strands that end at the first `n₀` positions start at the first `n₀` positions. -/
theorem natInv_lt {u : List (ℕ × Bool)} {n₀ : ℕ} (h : ∀ a ∈ u, a.1 + 1 < n₀) {p : ℕ}
    (hp : p < n₀) : natInv u p < n₀ := by
  induction u with
  | nil => exact hp
  | cons a u ih =>
    exact natSwap_lt (h a List.mem_cons_self) (ih fun a' ha' => h a' (List.mem_cons_of_mem _ ha'))

/-- Each letter has a second strand: a strand that passes through a letter has a partner, one of
the first `n₀` strands if all letters lie among these, which passes through the same letter on
the other side. -/
theorem exists_partner {v : List (ℕ × Bool)} {n₀ : ℕ} (hletters : ∀ x ∈ v, x.1 + 1 < n₀)
    {j l : ℕ} (hl : l < v.length) (h : natTouches v j l) :
    ∃ j', j' < n₀ ∧ j' ≠ j ∧ natTouches v j' l ∧ natRight v j' l = !natRight v j l := by
  have hlet : (v.getD l (0, true)).1 + 1 < n₀ := by
    have e : v.getD l (0, true) = v[l] := by simp [List.getD, hl]
    rw [e]
    exact hletters _ (List.getElem_mem hl)
  have hpre : ∀ a ∈ v.take l, a.1 + 1 < n₀ := fun a ha => hletters a (List.mem_of_mem_take ha)
  unfold natTouches at h ⊢
  unfold natRight
  rcases h with h | h
  · refine ⟨natInv (v.take l) ((v.getD l (0, true)).1 + 1), natInv_lt hpre hlet, ?_, ?_, ?_⟩
    · rintro rfl
      rw [natPos_natInv] at h
      omega
    · right
      exact natPos_natInv _ _
    · rw [natPos_natInv, h]
      simp
  · refine ⟨natInv (v.take l) (v.getD l (0, true)).1, natInv_lt hpre (by omega), ?_, ?_, ?_⟩
    · rintro rfl
      rw [natPos_natInv] at h
      omega
    · left
      exact natPos_natInv _ _
    · rw [natPos_natInv, h]
      simp

/-- A letter has only two strands. -/
theorem eq_of_natTouches {v : List (ℕ × Bool)} {j j' j'' l : ℕ} (h : natTouches v j l)
    (h' : natTouches v j' l) (h'' : natTouches v j'' l) (hj' : j' ≠ j) (hj'' : j'' ≠ j) :
    j' = j'' := by
  apply natPos_injective (v.take l)
  have h1 : natPos (v.take l) j' ≠ natPos (v.take l) j := fun e => hj' (natPos_injective _ e)
  have h2 : natPos (v.take l) j'' ≠ natPos (v.take l) j := fun e => hj'' (natPos_injective _ e)
  unfold natTouches at h h' h''
  omega

/-- The two strands of a letter come to it from different sides. -/
theorem natRight_ne {v : List (ℕ × Bool)} {j j' l : ℕ} (h : natTouches v j l)
    (h' : natTouches v j' l) (hj' : j' ≠ j) : natRight v j' l = !natRight v j l := by
  have h1 : natPos (v.take l) j' ≠ natPos (v.take l) j := fun e => hj' (natPos_injective _ e)
  unfold natTouches at h h'
  unfold natRight
  rcases h with h | h <;> rcases h' with h' | h'
  · exact absurd (h'.trans h.symm) h1
  · rw [h, h']
    simp
  · rw [h, h']
    simp
  · exact absurd (h'.trans h.symm) h1

/-! ### The order of the passages -/

/-- The rank of the passage of the strand `p.1` through the letter `p.2` of a word with `L`
letters, in the order in which a knot that runs down the strands of even number and up the
strands of odd number makes the passages. -/
def passRank (L : ℕ) (p : ℕ × ℕ) : ℕ :=
  p.1 * L + if Even p.1 then p.2 else L - 1 - p.2

/-- The order of the ranks of two passages: first by strand, then along the strand. -/
theorem passRank_lt {L : ℕ} {p q : ℕ × ℕ} (hp : p.2 < L) (hq : q.2 < L)
    (h : passRank L p < passRank L q) :
    p.1 < q.1 ∨ (p.1 = q.1 ∧ if Even p.1 then p.2 < q.2 else q.2 < p.2) := by
  unfold passRank at h
  rcases lt_trichotomy p.1 q.1 with h1 | h1 | h1
  · exact Or.inl h1
  · right
    refine ⟨h1, ?_⟩
    rw [← h1] at h
    split_ifs at h ⊢ <;> omega
  · exfalso
    have h2 : (q.1 + 1) * L ≤ p.1 * L := Nat.mul_le_mul_right L h1
    rw [Nat.add_mul, Nat.one_mul] at h2
    generalize p.1 * L = A at h h2
    generalize q.1 * L = B at h h2
    split_ifs at h <;> omega

/-- Different passages through the letters of a word have different ranks. -/
theorem passRank_injOn {L : ℕ} {p q : ℕ × ℕ} (hp : p.2 < L) (hq : q.2 < L)
    (h : passRank L p = passRank L q) : p = q := by
  have h1 : p.1 = q.1 := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h1 | h1
    · have h2 : (p.1 + 1) * L ≤ q.1 * L := Nat.mul_le_mul_right L h1
      rw [Nat.add_mul, Nat.one_mul] at h2
      unfold passRank at h
      generalize p.1 * L = A at h h2
      generalize q.1 * L = B at h h2
      split_ifs at h <;> omega
    · have h2 : (q.1 + 1) * L ≤ p.1 * L := Nat.mul_le_mul_right L h1
      rw [Nat.add_mul, Nat.one_mul] at h2
      unfold passRank at h
      generalize p.1 * L = A at h h2
      generalize q.1 * L = B at h h2
      split_ifs at h <;> omega
  refine Prod.ext h1 ?_
  unfold passRank at h
  rw [← h1] at h
  split_ifs at h <;> omega

/-- **The table of the passages of a word.** For a non-empty word `v` whose letters lie among the
first `n₀` strands there are tables `sj` and `sl` that list the passages of these strands through
the letters, strands in increasing order and the letters of a strand in increasing order if the
number of the strand is even and in decreasing order if it is odd, an involution `τ` that
exchanges the two passages through each letter, and tables `ov` and `sgn` that tell which of the
two strands is in front and whether the crossing is positive. -/
theorem exists_table (v : List (ℕ × Bool)) {n₀ : ℕ} (hletters : ∀ x ∈ v, x.1 + 1 < n₀)
    (hv : v ≠ []) :
    ∃ (m : ℕ) (sj sl : Fin m → ℕ) (τ : Fin m → Fin m) (ov sgn : Fin m → Bool),
      0 < m ∧ (∀ i, sj i < n₀) ∧ (∀ i, sl i < v.length) ∧
      (∀ i, natTouches v (sj i) (sl i)) ∧
      (∀ i i', i < i' →
        sj i < sj i' ∨ (sj i = sj i' ∧ if Even (sj i) then sl i < sl i' else sl i' < sl i)) ∧
      (∀ i, τ (τ i) = i) ∧ (∀ i, sl (τ i) = sl i) ∧ (∀ i, sj (τ i) ≠ sj i) ∧
      (∀ j < n₀, ∀ l < v.length, natTouches v j l → ∃ i, sj i = j ∧ sl i = l) ∧
      (∀ i, ov i = ((v.getD (sl i) (0, true)).2 == natRight v (sj i) (sl i))) ∧
      (∀ i, ov i = true → sgn i =
        (natRight v (sj i) (sl i) == (decide (Even (sj i)) == decide (Even (sj (τ i)))))) ∧
      (∀ i, ov (τ i) = !ov i) ∧ (∀ i, sgn (τ i) = sgn i) := by
  classical
  set L := v.length with hL
  have hLpos : 0 < L := List.length_pos_iff.2 hv
  set S : Finset (ℕ × ℕ) :=
    ((Finset.range n₀) ×ˢ (Finset.range L)).filter fun p => natTouches v p.1 p.2 with hS
  have hSmem : ∀ p : ℕ × ℕ, p ∈ S ↔ p.1 < n₀ ∧ p.2 < L ∧ natTouches v p.1 p.2 := by
    intro p
    rw [hS, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range, and_assoc]
  set T : Finset ℕ := S.image (passRank L) with hT
  set g := T.orderEmbOfFin rfl with hg
  have hgmem : ∀ i, ∃ p ∈ S, passRank L p = g i := fun i => by
    have h : g i ∈ S.image (passRank L) := Finset.orderEmbOfFin_mem T rfl i
    exact Finset.mem_image.1 h
  choose pr hprS hprg using hgmem
  have hpr : ∀ i, (pr i).1 < n₀ ∧ (pr i).2 < L ∧ natTouches v (pr i).1 (pr i).2 := fun i =>
    (hSmem _).1 (hprS i)
  have hprinj : Function.Injective pr := fun i i' h => by
    apply g.injective
    rw [← hprg i, ← hprg i', h]
  have hcomplete : ∀ j < n₀, ∀ l < L, natTouches v j l → ∃ i, pr i = (j, l) := by
    intro j hj l hl htouch
    have h1 : passRank L (j, l) ∈ T :=
      Finset.mem_image.2 ⟨(j, l), (hSmem _).2 ⟨hj, hl, htouch⟩, rfl⟩
    have h2 : passRank L (j, l) ∈ Set.range g := by
      rw [hg, Finset.range_orderEmbOfFin]
      exact h1
    obtain ⟨i, hi⟩ := h2
    exact ⟨i, passRank_injOn (hpr i).2.1 hl ((hprg i).trans hi)⟩
  -- the partner of a passage
  have hpartner : ∀ i, ∃ i', (pr i').2 = (pr i).2 ∧ (pr i').1 ≠ (pr i).1 := by
    intro i
    obtain ⟨j', hj', hne, htouch, -⟩ := exists_partner hletters (hpr i).2.1 (hpr i).2.2
    obtain ⟨i', hi'⟩ := hcomplete j' hj' _ (hpr i).2.1 htouch
    exact ⟨i', by rw [hi'], by rw [hi']; exact hne⟩
  choose τ hτl hτj using hpartner
  have hτ : ∀ i, τ (τ i) = i := by
    intro i
    apply hprinj
    have h1 : (pr (τ (τ i))).2 = (pr (τ i)).2 := hτl (τ i)
    have h2 : (pr (τ (τ i))).1 ≠ (pr (τ i)).1 := hτj (τ i)
    have h3 := (hpr (τ (τ i))).2.2
    rw [h1] at h3
    have h4 := (hpr i).2.2
    rw [← hτl i] at h4
    have h5 := eq_of_natTouches (hpr (τ i)).2.2 h3 h4 h2 (Ne.symm (hτj i))
    exact Prod.ext h5 (h1.trans (hτl i))
  have hright : ∀ i, natRight v (pr (τ i)).1 (pr i).2 = !natRight v (pr i).1 (pr i).2 := by
    intro i
    have h3 := (hpr (τ i)).2.2
    rw [hτl i] at h3
    exact natRight_ne (hpr i).2.2 h3 (hτj i)
  obtain ⟨ov, hov⟩ : ∃ ov : Fin (T.card) → Bool, ∀ i, ov i =
      ((v.getD (pr i).2 (0, true)).2 == natRight v (pr i).1 (pr i).2) :=
    ⟨fun i => _, fun i => rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : Fin (T.card) → Bool, ∀ i, F i = (natRight v (pr i).1 (pr i).2 ==
      (decide (Even (pr i).1) == decide (Even (pr (τ i)).1))) :=
    ⟨fun i => _, fun i => rfl⟩
  obtain ⟨sgn, hsgn⟩ : ∃ sgn : Fin (T.card) → Bool, ∀ i, sgn i =
      if ov i = true then F i else F (τ i) :=
    ⟨fun i => _, fun i => rfl⟩
  have hov' : ∀ i, ov (τ i) = !ov i := by
    intro i
    rw [hov, hov, hτl i, hright i]
    cases (v.getD (pr i).2 (0, true)).2 <;> cases natRight v (pr i).1 (pr i).2 <;> rfl
  refine ⟨T.card, fun i => (pr i).1, fun i => (pr i).2, τ, ov, sgn, ?_, fun i => (hpr i).1,
    fun i => (hpr i).2.1, fun i => (hpr i).2.2, ?_, hτ, hτl, hτj, ?_, hov, ?_, hov', ?_⟩
  · -- there is a passage
    have hl0 : (0 : ℕ) < v.length := hLpos
    have hlet : (v.getD 0 (0, true)).1 + 1 < n₀ := by
      have e : v.getD 0 (0, true) = v[0] := by simp [List.getD, hl0]
      rw [e]
      exact hletters _ (List.getElem_mem hl0)
    have htouch : natTouches v (v.getD 0 (0, true)).1 0 := Or.inl rfl
    obtain ⟨i, -⟩ := hcomplete _ (by omega) 0 hLpos htouch
    exact lt_of_le_of_lt (Nat.zero_le _) i.isLt
  · intro i i' hii'
    have h1 : g i < g i' := g.strictMono hii'
    rw [← hprg i, ← hprg i'] at h1
    exact passRank_lt (hpr i).2.1 (hpr i').2.1 h1
  · intro j hj l hl htouch
    obtain ⟨i, hi⟩ := hcomplete j hj l hl htouch
    exact ⟨i, congrArg Prod.fst hi, congrArg Prod.snd hi⟩
  · intro i hi
    rw [hsgn, if_pos hi, hF]
  · intro i
    have h1 := hov' i
    rw [hsgn, hsgn i]
    rcases Bool.eq_false_or_eq_true (ov i) with hi | hi
    · rw [hi] at h1
      rw [if_neg (by rw [h1]; decide), if_pos hi, hτ]
    · rw [hi] at h1
      rw [if_pos (by rw [h1]; rfl), if_neg (by rw [hi]; decide)]

/-! ### A diagram for all knots along a word -/

/-- **A diagram shared by all knots that run along the strands of a word.** For a non-empty word
`v`, its letters given by natural numbers among the first `n₀` strands, there is a diagram code
with a direction that is a diagram, seen from the front, of every knot `K` with the following
properties: `K` meets the box of the braids on `n ≥ n₀` strands in the geometric braid of a word
with the letters `v`, lies outside the box in the plane of the picture, and runs once along all
strands, down the strands of even number and up the strands of odd number. The code does not
depend on the number `n` of strands nor on the arcs of `K` outside the box. -/
theorem exists_isDiagramOf_of_natWord (v : List (ℕ × Bool)) {n₀ : ℕ}
    (hletters : ∀ x ∈ v, x.1 + 1 < n₀) (hv : v ≠ []) :
    ∃ (P : Diagram.PD) (o : P.Orientation), ∀ (n : ℕ) (w : List (Fin (n - 1) × Bool))
      (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
      (a b : ℕ → ℝ), 0 < n → n₀ ≤ n → natWord w = v →
      K.carrier ∩ braidBox n = geometricBraid w →
      (∀ p ∈ K.carrier, p ∉ braidBox n → p 1 = 0) → IsTraversal w K a b →
      P.IsDiagramOf o (K.mapEquiv (Knot.rotX (-(Real.pi / 2)))) := by
  obtain ⟨m, sj, sl, τ, ov, sgn, hm, hsj, hsl, hpart, hord, hτ, hτl, hτj, hcomplete, hovdef,
    hsgndef, hov', hsgn'⟩ := exists_table v hletters hv
  obtain ⟨R, o, slot, hopp, hpartner, hover, hsign, hinj, hsurj, hedge, hloops, hcr⟩ :=
    Diagram.RawPD.exists_of_passages hm hτ hov' hsgn'
  by_cases hex : ∃ (n : ℕ) (w : List (Fin (n - 1) × Bool))
      (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
      (a b : ℕ → ℝ), 0 < n ∧ n₀ ≤ n ∧ natWord w = v ∧
      K.carrier ∩ braidBox n = geometricBraid w ∧
      (∀ p ∈ K.carrier, p ∉ braidBox n → p 1 = 0) ∧ IsTraversal w K a b
  · -- one knot along the word draws the raw code of the table in the plane, so it is a code
    obtain ⟨n, w, K, a, b, hn, hn₀, hw, hbox, hplane, htr⟩ := hex
    have hR : R.IsPlanar := isPlanar_of_table hn hbox hplane htr hw hn₀ hletters hsj hsl hpart
      hord hτ hτl hτj hcomplete hovdef hsgndef hov' hsgn' hopp hpartner hover hsign hinj hsurj
      hedge hloops hcr
    exact ⟨R.toPD hR, ⟨o.out, o.out_edge, o.out_opp, o.loopDir⟩,
      fun n w K a b hn hn₀ hw hbox hplane htr =>
      isDiagramOf_of_table hn hbox hplane htr hw hn₀ hletters hsj hsl hpart hord hτ hτl hτj
        hcomplete hovdef hsgndef hov' hsgn' hopp hpartner hover hsign hinj hsurj hedge hloops hcr⟩
  · -- no knot runs along the word: every code serves
    exact ⟨⟨0, fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0,
        Diagram.PD.overOfOdd fun c => c.elim0, Diagram.PD.overOfOdd_rot _, 0⟩,
      ⟨fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0, fun i => i.elim0⟩,
      fun n w K a b hn hn₀ hw hbox hplane htr =>
        absurd ⟨n, w, K, a, b, hn, hn₀, hw, hbox, hplane, htr⟩ hex⟩

end Traversal

end Braid
