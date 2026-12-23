/-
Flat functions as twisted domains.
-/
import Canon.Lemmas.FloerAnalysis.BDC.Gadget.FlatCorners
import Canon.Lemmas.FloerAnalysis.BDC.Gadget.StripIndex

/-!
# Domains of a resolution as twisted domains

A flat function for the deletion of the first arc of a strip takes two values `A` and `B` in the
first square.  Changing the half of the square at the crossing `k` to `B` makes it constant on
regions and twisted by `A - B` at the pair of the strip; the twisted index is the index sum of the
flat function and the excess is twice the twist.  Conversely a twisted domain with excess twice
its twist comes from a flat one if its generators have no point on the first arc.  The other
resolution is that of the mirror code
(`Canon.Lemmas.FloerAnalysis.BDC.Gadget.Mirror`).

## Main results

* `FloerAnalysis.Gadget.IsStrip.isTwisted_squareOff`: a flat function gives a twisted domain.
* `FloerAnalysis.Gadget.IsStrip.twistedIndex_squareOff`: with the same twisted index.
* `FloerAnalysis.Gadget.IsStrip.excess_squareOff`: and excess twice the twist.
* `FloerAnalysis.Gadget.IsStrip.exists_flat_of_excess`: every such domain comes from one.
-/

open Finset Function HeegaardFloer

namespace FloerAnalysis.Gadget

open CodeDarts (IsDartCode codeMap endColour alternation cornerSum)

variable {m g : ℕ} {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {circ : Fin m × Bool → Fin g}
  {P : Finset (Fin m × ZMod 4)} {hc : IsDartCode edge circ} {o : Fin m × ZMod 4} {L k N : ℕ}
  {ι : Type*} [Fintype ι] [DecidableEq ι] {a b : ι → Fin m} {l : ι}
  {D : Fin m × ZMod 4 → ℤ} {x y : Finset (Fin m)} {w : ι → ℤ}

/-- The difference of the two values of a function in the first square. -/
def squareGap (hc : IsDartCode edge circ) (o : Fin m × ZMod 4) (k : ℕ)
    (D : Fin m × ZMod 4 → ℤ) : ℤ :=
  D (corner hc o 0 3) - D (corner hc o (k + 1) 1)

/-- A function whose first square has the value of its corner at the crossing `k + 1`. -/
def squareOff (hc : IsDartCode edge circ) (o : Fin m × ZMod 4) (k : ℕ)
    (D : Fin m × ZMod 4 → ℤ) : Fin m × ZMod 4 → ℤ :=
  D - squareGap hc o k D • bump hc o k

omit [Fintype ι] [DecidableEq ι] in
theorem squareOff_apply (D : Fin m × ZMod 4 → ℤ) (d : Fin m × ZMod 4) :
    squareOff hc o k D d = D d - squareGap hc o k D * bump hc o k d :=
  rfl

/-- Changing one coefficient of a sum. -/
theorem sum_update_mul (w : ι → ℤ) (l : ι) (v : ℤ) (F : ι → ℤ) :
    ∑ j, update w l v j * F j = ∑ j, w j * F j + (v - w l) * F l := by
  have e : ∀ j, update w l v j * F j = w j * F j + if j = l then (v - w l) * F l else 0 := by
    intro j
    rcases eq_or_ne j l with rfl | hj
    · rw [update_self, if_pos rfl]
      ring
    · rw [update_of_ne hj, if_neg hj, add_zero]
  simp only [e, sum_add_distrib, sum_ite_eq', mem_univ, if_true]

variable (h : IsStrip hc o P L k N)
include h

omit [Fintype ι] [DecidableEq ι] in
/-- The changed function is constant on regions. -/
theorem IsStrip.squareOff_faceNext (hd : IsDeletable hc (outsideArc hc o k) P)
    (hD : IsFlat edge (outsideArc hc o k) P D) (d : Fin m × ZMod 4) :
    squareOff hc o k D (faceNext edge d) = squareOff hc o k D d := by
  have := h.lt_left
  have := h.lt_right
  have := h.one_le
  obtain ⟨⟨e0, -, e2⟩, f0, f1, f2⟩ := h.flat_corners hD
  by_cases h1 : d = corner hc o 1 2
  · subst h1
    rw [squareOff_apply, squareOff_apply, faceNext_corner_two,
      h.bump_corner (show 0 < L by omega), h.bump_corner (show 1 < L by omega),
      if_pos (Or.inl ⟨rfl, rfl⟩), if_neg (by omega), f0, squareGap]
    ring
  by_cases h2 : d = corner hc o k 0
  · subst h2
    rw [squareOff_apply, squareOff_apply, faceNext_corner_zero,
      h.bump_corner (show k + 1 < L by omega), h.bump_corner (show k < L by omega),
      if_neg (by omega), if_pos (Or.inr ⟨rfl, rfl⟩), e0, squareGap]
    ring
  rw [squareOff_apply, squareOff_apply, h.flat_faceNext hd hD h1 h2, h.bump_faceNext h1 h2]

variable (hl : a l = pt hc o k ∧ b l = pt hc o 0)
include hl

omit [Fintype ι] [DecidableEq ι] in
/-- The alternation of the half of the first square. -/
theorem IsStrip.alternation_bump_pair (p : Fin m) :
    alternation (bump hc o k) p =
      (if p = b l then 1 else 0) - (if p = a l then 1 else 0) := by
  have := h.lt_right
  by_cases hp : ∀ i < L, pt hc o i ≠ p
  · rw [alternation, bump_of_ne h hp, bump_of_ne h hp, bump_of_ne h hp, bump_of_ne h hp,
      if_neg (fun e => hp 0 h.pos_pos (hl.2.symm.trans e.symm)),
      if_neg (fun e => hp k (by omega) (hl.1.symm.trans e.symm))]
    ring
  · push Not at hp
    obtain ⟨n, hn, rfl⟩ := hp
    rw [h.alternation_bump hn, hl.1, hl.2]
    simp only [unit, h.pt_eq_iff hn (show k < L by omega), h.pt_eq_iff hn h.pos_pos]

omit [Fintype ι] [DecidableEq ι] in
/-- The corner sum of the half of the first square. -/
theorem IsStrip.cornerSum_bump_pair (p : Fin m) :
    cornerSum (bump hc o k) p = (if p = a l then 1 else 0) + (if p = b l then 1 else 0) := by
  have := h.lt_right
  by_cases hp : ∀ i < L, pt hc o i ≠ p
  · rw [cornerSum, bump_of_ne h hp, bump_of_ne h hp, bump_of_ne h hp, bump_of_ne h hp,
      if_neg (fun e => hp k (by omega) (hl.1.symm.trans e.symm)),
      if_neg (fun e => hp 0 h.pos_pos (hl.2.symm.trans e.symm))]
    ring
  · push Not at hp
    obtain ⟨n, hn, rfl⟩ := hp
    rw [h.cornerSum_bump hn, hl.1, hl.2]
    simp only [unit, h.pt_eq_iff hn (show k < L by omega), h.pt_eq_iff hn h.pos_pos]
    ring

variable (hd : IsDeletable hc (outsideArc hc o k) P) (hD : IsFlat edge (outsideArc hc o k) P D)
  (hw : w l = 0)
  (heq : ∀ p, alternation D p = (if p ∈ y then 1 else 0) - (if p ∈ x then 1 else 0) +
    ∑ j, w j * ((if p = a j then 1 else 0) - (if p = b j then 1 else 0)))
include hd hD hw heq

/-- **A flat function gives a twisted domain.** -/
theorem IsStrip.isTwisted_squareOff :
    IsTwisted edge P a b (squareOff hc o k D) x y (update w l (squareGap hc o k D)) := by
  refine ⟨h.squareOff_faceNext hd hD, fun d hdP => ?_, fun p => ?_⟩
  · rw [squareOff_apply, hD.apply_of_mem hd hdP, h.bump_of_mem hdP]
    ring
  · have e : alternation (squareOff hc o k D) p =
        alternation D p - squareGap hc o k D * alternation (bump hc o k) p := by
      simp only [alternation, squareOff_apply]
      ring
    rw [e, heq, h.alternation_bump_pair hl, sum_update_mul, hw]
    ring

omit hd hD heq in
/-- **The twisted index is that of the flat function.** -/
theorem IsStrip.twistedIndex_squareOff :
    twistedIndex hc a b (squareOff hc o k D) x y (update w l (squareGap hc o k D)) =
      twistedIndex hc a b D x y w := by
  classical
  have hb : ∀ S : Finset (Fin m × ZMod 4),
      (∀ d ∈ S, (codeMap hc).next ((codeMap hc).next d) = d) →
        ∑ d ∈ S, bump hc o k d = 0 :=
    fun S hS => sum_eq_zero fun d hd' => h.bump_bigon (by
      simpa [CodeDarts.codeMap_next] using hS d hd')
  have hsum : ∀ s : Finset (Fin m),
      ∑ p, cornerSum (bump hc o k) p * (if p ∈ s then 1 else 0) =
        endCount a b s l := fun s => by
    simp only [h.cornerSum_bump_pair hl, endCount, add_mul, sum_add_distrib, ite_mul, one_mul,
      zero_mul, sum_ite_eq', mem_univ, if_true]
  have e : ∀ s : Finset (Fin m),
      ∑ p, cornerSum (squareOff hc o k D) p * (if p ∈ s then 1 else 0) =
        ∑ p, cornerSum D p * (if p ∈ s then 1 else 0) -
          squareGap hc o k D * endCount a b s l :=
    fun s => by
      rw [← hsum, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun p _ => ?_
      simp only [cornerSum, squareOff_apply]
      ring
  simp only [twistedIndex, DartMap.indexSum, CodeDarts.sum_filter_fst_mem, e]
  simp only [squareOff_apply, sum_sub_distrib, ← mul_sum]
  rw [hb _ fun d hd' => (by simpa using hd')]
  rw [sum_update_mul, hw]
  ring

/-- **The excess at the strip is twice the twist**, for generators outside the deleted arc. -/
theorem IsStrip.excess_squareOff
    (hother : ∀ l', l' ≠ l → ∀ i < L, pt hc o i ≠ a l' ∧ pt hc o i ≠ b l') {p q : ℕ}
    (hx : IsAt hc o L x p) (hy : IsAt hc o L y q) (hp : p ≠ k) (hq : q ≠ k) :
    excess a b (squareOff hc o k D) x y l = 2 * squareGap hc o k D := by
  have := h.lt_left
  have := h.lt_right
  have := h.one_le
  have e := h.excess_eq_two_mul (h.isTwisted_squareOff hl hd hD hw heq) hl hother hx hy hp hq ?_ ?_
  · rwa [update_self] at e
  · rw [jump, squareOff_apply, squareOff_apply, h.bump_corner (show 1 < L by omega),
      h.bump_corner (show 1 < L by omega), (h.flat_corners hD).2.2.1, (h.flat_corners hD).2.1,
      if_neg (by omega), if_neg (by omega)]
    ring
  · have hk : pt hc o k ∉ outsideArc hc o k := fun hm => hm k (by omega) le_rfl rfl
    have e := hD.flat (corner hc o k 1) (by rw [endColour_corner hc o h.colour]; rfl) hk
    rw [rotate_corner, show (1 : ZMod 4) + 1 = 2 from rfl] at e
    rw [jump, squareOff_apply, squareOff_apply, h.bump_corner (show k < L by omega),
      h.bump_corner (show k < L by omega), e, if_neg, if_neg]
    · ring
    all_goals rintro (⟨-, e⟩ | ⟨-, e⟩) <;> exact absurd e (by decide)

omit hd hD hw heq hl [Fintype ι] [DecidableEq ι] in
/-- The excess at another pair does not change. -/
theorem IsStrip.excess_squareOff_of_ne {l' : ι}
    (hne : ∀ i < L, pt hc o i ≠ a l' ∧ pt hc o i ≠ b l') (D : Fin m × ZMod 4 → ℤ) :
    excess a b (squareOff hc o k D) x y l' = excess a b D x y l' := by
  have e : ∀ p, (∀ i < L, pt hc o i ≠ p) →
      cornerSum (squareOff hc o k D) p = cornerSum D p := fun p hp => by
    simp only [cornerSum, squareOff_apply, bump_of_ne h hp]
    ring
  rw [excess, excess, e _ fun i hi => (hne i hi).1, e _ fun i hi => (hne i hi).2]

omit hd hD hw heq in
/-- **A twisted domain of the second resolution comes from a flat one**, when the two generators
have no point on the first arc. -/
theorem IsStrip.exists_flat_of_excess
    (hother : ∀ l', l' ≠ l → ∀ i < L, pt hc o i ≠ a l' ∧ pt hc o i ≠ b l')
    (hout : ∀ i, 1 ≤ i → i ≤ k → pt hc o i ∉ x ∧ pt hc o i ∉ y)
    {q : Fin m × ZMod 4 → ℤ} (hq : IsTwisted edge P a b q x y w)
    (hη : excess a b q x y l = 2 * w l) :
    ∃ D, IsFlat edge (outsideArc hc o k) P D ∧ squareOff hc o k D = q ∧
      squareGap hc o k D = w l ∧
      ∀ p, alternation D p = (if p ∈ y then 1 else 0) - (if p ∈ x then 1 else 0) +
        ∑ j, update w l 0 j * ((if p = a j then 1 else 0) - (if p = b j then 1 else 0)) := by
  have := h.lt_left
  have := h.lt_right
  have := h.one_le
  have hJ : ∀ i < L, jump hc o q i - jump hc o q (i + 1) =
      (if pt hc o i ∈ y then 1 else 0) - (if pt hc o i ∈ x then 1 else 0) +
        w l * ((if i = k then 1 else 0) - (if i = 0 then 1 else 0)) := fun i hi => by
    rw [h.jump_sub_jump_eq_alternation hq.1, hq.2.2, sum_eq_single l]
    · simp only [hl.1, hl.2, h.pt_eq_iff hi (show k < L by omega), h.pt_eq_iff hi h.pos_pos]
    · intro l' _ hl'
      rw [if_neg (hother l' hl' i hi).1, if_neg (hother l' hl' i hi).2, sub_self, mul_zero]
    · simp
  have hconst : ∀ i, 1 ≤ i → i ≤ k → jump hc o q i = jump hc o q 1 := fun i h1 h2 => by
    induction i, h1 using Nat.le_induction with
    | base => rfl
    | succ i h1 ih =>
      have e := hJ i (by omega)
      rw [if_neg (hout i h1 (by omega)).1, if_neg (hout i h1 (by omega)).2, if_neg (by omega),
        if_neg (by omega)] at e
      linarith [ih (by omega)]
  have e0 := hJ 0 h.pos_pos
  have ek := hJ k (by omega)
  rw [if_neg (show ¬ (0 = k) by omega), if_pos rfl] at e0
  rw [if_pos rfl, if_neg (show ¬ (k = 0) by omega), if_neg (hout k (by omega) le_rfl).1,
    if_neg (hout k (by omega) le_rfl).2] at ek
  have hsum := h.cornerSum_sub hq.1 hq.2.1
  rw [hconst k (by omega) le_rfl] at hsum ek
  rw [excess, endCount, endCount, hl.1, hl.2, if_neg (hout k (by omega) le_rfl).1,
    if_neg (hout k (by omega) le_rfl).2, hsum] at hη
  have hJ1 : jump hc o q 1 = 0 := by linarith
  have hgap : squareGap hc o k (q + w l • bump hc o k) = w l := by
    have e3 : q (corner hc o 0 3) = q (corner hc o (k + 1) 1) := by
      rw [apply_corner_three hq.1, ← hq.1 (corner hc o (k + 1) 1),
        (h.faceNext_rung h.one_le).2]
    rw [squareGap, Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, e3,
      h.bump_corner h.pos_pos, h.bump_corner (show k + 1 < L by omega),
      if_pos (Or.inl ⟨rfl, rfl⟩), if_neg (by omega), smul_eq_mul, smul_eq_mul]
    ring
  refine ⟨q + w l • bump hc o k, ⟨fun d hd' => ?_, fun d _ hk => ?_, fun z hz hzK => ?_,
    fun z hz _ => ?_⟩, ?_, hgap, fun p => ?_⟩
  · have hcol : ∀ i, endColour (corner hc o i 2) = false ∧
        endColour (corner hc o i 0) = false :=
      fun i => by constructor <;> rw [endColour_corner hc o h.colour] <;> rfl
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hq.1]
    rw [h.bump_faceNext (fun e => by rw [e, (hcol 1).1] at hd'; exact Bool.false_ne_true hd')
      (fun e => by rw [e, (hcol k).2] at hd'; exact Bool.false_ne_true hd')]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hq.1]
    rw [h.bump_faceNext (fun e => by subst e; exact hk 1 le_rfl (by omega) rfl)
      (fun e => by subst e; exact hk k (by omega) le_rfl rfl)]
  · obtain ⟨i, h1, h2, hi⟩ := not_mem_outsideArc hzK
    obtain ⟨j, rfl⟩ : ∃ j, z = corner hc o i j :=
      ⟨z.2 - (pos hc o i).2, Prod.ext hi.symm (add_sub_cancel _ _).symm⟩
    rw [endColour_corner hc o h.colour] at hz
    have key : ∀ j : ZMod 4, decide (j = 1 ∨ j = 3) = true → j = 1 ∨ j = 3 := by decide
    simp only [rotate_corner, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      h.bump_corner (show i < L by omega)]
    rcases key j hz with rfl | rfl
    · have e := hconst i h1 h2
      rw [hJ1, jump] at e
      rw [show (1 : ZMod 4) + 1 = 2 from rfl, if_neg, if_neg]
      · linarith
      all_goals rintro (⟨-, e⟩ | ⟨-, e⟩) <;> exact absurd e (by decide)
    · rw [show (3 : ZMod 4) + 1 = 0 from rfl, apply_corner_zero hq.1, apply_corner_three hq.1]
      rcases eq_or_lt_of_le h2 with rfl | hlt
      · rw [hJ1, jump] at ek
        rw [if_pos (Or.inr ⟨rfl, rfl⟩), if_neg]
        · linarith
        rintro (⟨e, -⟩ | ⟨-, e⟩)
        exacts [absurd e (by omega), absurd e (by decide)]
      · have e := hconst (i + 1) (by omega) hlt
        rw [hJ1, jump] at e
        rw [if_neg (by omega), if_neg (by omega)]
        linarith
  · simp [hq.2.1 z hz, h.bump_of_mem hz]
  · funext d
    rw [squareOff_apply, hgap]
    simp
  · have e : alternation (q + w l • bump hc o k) p =
        alternation q p + w l * alternation (bump hc o k) p := by
      simp only [alternation, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [e, hq.2.2, h.alternation_bump_pair hl, sum_update_mul]
    ring

end FloerAnalysis.Gadget
