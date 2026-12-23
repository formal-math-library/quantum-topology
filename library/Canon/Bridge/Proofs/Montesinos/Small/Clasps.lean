/-
The bracket of a closed row when the crossings of some of its clasps are erased.
-/
import Canon.Bridge.Proofs.Montesinos.Small.Bracket
import Canon.Other.Proofs.Lemmas.Knot.BlockBigon
import Canon.Other.Proofs.Lemmas.Knot.Flyping.FlypeMirror
import Canon.Other.Proofs.Lemmas.Knot.TwistKnot.Code

/-!
# Erasing clasps from a row

Erasing a crossing forgets which strand is over, so it may be switched first.  Once every second
crossing of a clasp is switched the clasp is a chain of removable bigons, and removing them does
not change the bracket.  So when some clasps `±1/2`, `±1/4` are erased from a closed row of
rational tangles, the bracket left is that of the row with `∞` in their places.

## Main definitions

* `Canon.RowBracket.ErasedAt`: the crossings of the flagged tangles of a row.

## Main results

* `Canon.UnorientedDiagram.IsErasure.rotate_erased`: switching erased crossings.
* `Canon.UnorientedDiagram.IsErasure.kauffmanBracket_eq_of_bigons`
* `Canon.RowBracket.kauffmanBracket_erasure_flagged`
-/

noncomputable section

namespace Canon

namespace UnorientedDiagram

variable {D E : UnorientedDiagram} {S : Finset (Fin D.numCrossings)}
  {e : Fin E.numCrossings → Fin D.numCrossings}

/-- Slots turned at erased crossings do not change the erasure. -/
theorem IsErasure.rotate_erased (h : D.IsErasure S E e) {k : Fin D.numCrossings → Fin 4}
    (hk : ∀ c, c ∉ S → k c = 0) : (D.rotate k).IsErasure S E e := by
  refine ⟨h.injective, h.mem_range, fun x => ?_, h.numComponents_eq.trans
    (D.numComponents_rotate k).symm⟩
  have hfix : ∀ y : Fin E.numCrossings × Fin 4,
      (D.rotateSlots k).symm (Prod.map e id y) = Prod.map e id y := fun y => by
    refine (Equiv.symm_apply_eq _).2 (Prod.ext rfl ?_)
    show y.2 = y.2 + k (e y.1)
    rw [hk _ (h.apply_not_mem y.1), add_zero]
  refine (mem_closureUnder_passThrough_iff (D := D.rotate k) _ _).2 ?_
  have key : (D.rotate k).throughSetoid S ((D.rotateSlots k).symm (Prod.map e id x))
      ((D.rotateSlots k).symm (Prod.map e id (E.edge x))) := by
    refine generatedSetoid_map (fun z => (D.rotateSlots k).symm z) (fun z => .rel _ _ (Or.inl ?_))
      (fun z => .rel _ _ (Or.inr ?_)) (h.rel x)
    · show (D.rotateSlots k).symm (D.edge ((D.rotateSlots k) ((D.rotateSlots k).symm z))) = _
      rw [Equiv.apply_symm_apply]
    · obtain ⟨c, s⟩ := z
      by_cases hc : c ∈ S
      · have l₁ : D.passThrough S (c, s) = D.opposite (c, s) := if_pos hc
        have l₂ : (D.rotate k).passThrough S ((D.rotateSlots k).symm (c, s)) =
            (D.rotate k).opposite ((D.rotateSlots k).symm (c, s)) := if_pos hc
        have l₃ : (D.rotate k).opposite ((D.rotateSlots k).symm (c, s)) =
            (D.rotateSlots k).symm (D.opposite (c, s)) :=
          Prod.ext rfl ((by decide : ∀ s j : Fin 4, s - j + 2 = s + 2 - j) s (k c))
        exact l₂.trans (l₃.trans (congrArg (D.rotateSlots k).symm l₁.symm))
      · have l₁ : D.passThrough S (c, s) = (c, s) := if_neg hc
        have l₂ : (D.rotate k).passThrough S ((D.rotateSlots k).symm (c, s)) =
            (D.rotateSlots k).symm (c, s) := if_neg hc
        exact l₂.trans (congrArg (D.rotateSlots k).symm l₁.symm)
  exact hfix x ▸ hfix (E.edge x) ▸ key

/-- Erasing crossings that fall into disjoint removable bigons keeps the bracket. -/
theorem IsErasure.kauffmanBracket_eq_of_bigons (h : D.IsErasure S E e)
    (p : Fin D.numCrossings → Fin D.numCrossings) (hp : ∀ c ∈ S, p c ∈ S ∧ p (p c) = c ∧
      ∃ s t, D.IsBigon c (p c) s t ∨ D.IsBigon (p c) c s t) :
    D.kauffmanBracket = E.kauffmanBracket := by
  classical
  induction hn : S.card using Nat.strong_induction_on generalizing D E with
  | _ n ih => ?_
  rcases S.eq_empty_or_nonempty with rfl | ⟨c₀, hc₀⟩
  · exact ((isErasure_empty D).isIso h).kauffmanBracket_eq
  obtain ⟨c, d, s, t, hb, hcS, hdS, hcd, hdc⟩ : ∃ c d s t, D.IsBigon c d s t ∧
      c ∈ S ∧ d ∈ S ∧ p c = d ∧ p d = c := by
    obtain ⟨h₁, h₂, s, t, hb | hb⟩ := hp c₀ hc₀
    exacts [⟨_, _, s, t, hb, hc₀, h₁, rfl, h₂⟩, ⟨_, _, s, t, hb, h₁, hc₀, h₂, rfl⟩]
  obtain ⟨D₁, i, hi⟩ := exists_isErasure D {c, d}
  obtain ⟨E₁, j, hj⟩ := exists_isErasure D₁ (Finset.univ.filter fun x => i x ∈ S)
  have hall : D.IsErasure S E₁ (i ∘ j) := hi.trans hj fun x => by
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
      true_and]
    refine ⟨fun hx => ?_, ?_⟩
    · by_cases hx' : x = c ∨ x = d
      · exact .inl hx'
      · obtain ⟨y, rfl⟩ := (hi.mem_range x).2 (by simpa using hx')
        exact .inr ⟨y, hx, rfl⟩
    · rintro ((rfl | rfl) | ⟨y, hy, rfl⟩) <;> assumption
  rw [IsReidemeisterTwo.kauffmanBracket_eq ⟨c, d, s, t, i, hb, hi⟩,
    ← (hall.isIso h).kauffmanBracket_eq]
  -- the partner of a crossing that stays, stays
  have hstay : ∀ x, i x ∈ S → ∃ y, i y = p (i x) := fun x hx => by
    refine (hi.mem_range _).2 fun hm => ?_
    obtain ⟨-, hpp, -⟩ := hp _ hx
    have hx' := hi.apply_not_mem x
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm hx'
    rcases hm with hm | hm
    · exact hx' (.inr (by rw [← hpp, hm, hcd]))
    · exact hx' (.inl (by rw [← hpp, hm, hdc]))
  let q : Fin D₁.numCrossings → Fin D₁.numCrossings := fun x =>
    if hx : i x ∈ S then (hstay x hx).choose else x
  refine ih _ ?_ hj q (fun x hx => ?_) rfl
  · have hlt : ((Finset.univ.filter fun x => i x ∈ S).image i) ⊂ S := by
      refine (Finset.ssubset_iff_of_subset fun y hy => ?_).2 ⟨c, hcS, fun hc => ?_⟩
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
        exact (Finset.mem_filter.1 hx).2
      · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hc
        exact hi.apply_not_mem x (by simp)
    have := Finset.card_lt_card hlt
    rw [Finset.card_image_of_injective _ hi.injective] at this
    omega
  · have hxS : i x ∈ S := (Finset.mem_filter.1 hx).2
    have hq : i (q x) = p (i x) := by
      simp only [q, dif_pos hxS]
      exact (hstay x hxS).choose_spec
    obtain ⟨hpS, hpp, s', t', hb'⟩ := hp _ hxS
    have hqS : i (q x) ∈ S := hq ▸ hpS
    refine ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hqS⟩, hi.injective ?_, s', t', ?_⟩
    · have : i (q (q x)) = p (i (q x)) := by
        show i (dite _ _ _) = _
        rw [dif_pos hqS]
        exact (hstay _ hqS).choose_spec
      rw [this, hq, hpp]
    · rcases hb' with ⟨hne, e₁, e₂, hpar⟩ | ⟨hne, e₁, e₂, hpar⟩ <;> rw [← hq] at e₁ e₂ hne
      · exact .inl ⟨fun hh => hne (congrArg i hh), hi.edge_eq_of_edge e₁, hi.edge_eq_of_edge e₂,
          hpar⟩
      · exact .inr ⟨fun hh => hne (congrArg i hh), hi.edge_eq_of_edge e₁, hi.edge_eq_of_edge e₂,
          hpar⟩

end UnorientedDiagram

namespace UnorientedVirtualTangleDiagram

open Sum

variable {T S : UnorientedVirtualTangleDiagram 4}

/-- An edge inside the left summand stays in the sum. -/
theorem edge_sum_castAdd {x y : Fin T.numCrossings × Fin 4} (h : T.edge (inl x) = inl y) :
    (T.sum S).edge (inl (Fin.castAdd S.numCrossings x.1, x.2)) =
      inl (Fin.castAdd S.numCrossings y.1, y.2) := by
  obtain ⟨L, M, hL, -, -, -, hid⟩ := exists_isLabelling_sum T S
  have hx : ∀ z : Fin T.numCrossings × Fin 4,
      L (inl z) = inl (Fin.castAdd S.numCrossings z.1, z.2) :=
    fun z => (sumLabel_castAdd L M z.1 z.2).symm.trans (hid _)
  exact (congrArg (T.sum S).edge (hx x).symm).trans
    ((hL _).symm.trans ((congrArg L h).trans (hx y)))

/-- An edge inside the right summand stays in the sum. -/
theorem edge_sum_natAdd {x y : Fin S.numCrossings × Fin 4} (h : S.edge (inl x) = inl y) :
    (T.sum S).edge (inl (Fin.natAdd T.numCrossings x.1, x.2)) =
      inl (Fin.natAdd T.numCrossings y.1, y.2) := by
  obtain ⟨L, M, -, hM, -, -, hid⟩ := exists_isLabelling_sum T S
  have hx : ∀ z : Fin S.numCrossings × Fin 4,
      M (inl z) = inl (Fin.natAdd T.numCrossings z.1, z.2) :=
    fun z => (sumLabel_natAdd L M z.1 z.2).symm.trans (hid _)
  exact (congrArg (T.sum S).edge (hx x).symm).trans
    ((hM _).symm.trans ((congrArg M h).trans (hx y)))

/-- A bigon of the left summand stays in the sum. -/
theorem IsBigon.sum_castAdd {c d : Fin T.numCrossings} {s t : Fin 4} (h : T.IsBigon c d s t) :
    (T.sum S).IsBigon (Fin.castAdd S.numCrossings c) (Fin.castAdd S.numCrossings d) s t := by
  obtain ⟨hne, e₁, e₂, hpar⟩ := h
  exact ⟨fun e => hne (Fin.castAdd_injective _ _ e), edge_sum_castAdd (x := (c, s)) (y := (d, t)) e₁,
    edge_sum_castAdd (x := (c, s + 3)) (y := (d, t + 1)) e₂, hpar⟩

/-- A bigon of the right summand stays in the sum. -/
theorem IsBigon.sum_natAdd {c d : Fin S.numCrossings} {s t : Fin 4} (h : S.IsBigon c d s t) :
    (T.sum S).IsBigon (Fin.natAdd T.numCrossings c) (Fin.natAdd T.numCrossings d) s t := by
  obtain ⟨hne, e₁, e₂, hpar⟩ := h
  exact ⟨fun e => hne (Fin.natAdd_injective _ _ e), edge_sum_natAdd (x := (c, s)) (y := (d, t)) e₁,
    edge_sum_natAdd (x := (c, s + 3)) (y := (d, t + 1)) e₂, hpar⟩

/-- A bigon of a tangle stays in its numerator closure. -/
theorem IsBigon.numeratorClosure {c d : Fin T.numCrossings} {s t : Fin 4}
    (h : T.IsBigon c d s t) : T.numeratorClosure.IsBigon c d s t := by
  have key : ∀ x y : Fin T.numCrossings × Fin 4, T.edge (inl x) = inl y →
      T.numeratorClosure.edge x = y := fun x y h => by
    have h₂ := joinLastEnds_edge (b := 2) T (x := inl x) (y := inl y) h
    have h₀ : T.joinLastEnds.joinLastEnds.edge (inl x) = inl y :=
      joinLastEnds_edge (b := 0) _ h₂
    exact congrArg (Equiv.sumEmpty _ (Fin 0)) h₀
  exact ⟨h.1, key _ _ h.2.1, key _ _ h.2.2.1, h.2.2.2⟩

/-- Codes with one numbering and one table of edges are equal. -/
theorem eq_of_table {b : ℕ} {T S : UnorientedVirtualTangleDiagram b}
    (hn : T.numCrossings = S.numCrossings) (hf : T.numFreeCircles = S.numFreeCircles)
    (he : ∀ x, Sum.map (fun y : Fin T.numCrossings × Fin 4 => (Fin.cast hn y.1, y.2)) id
      (T.edge x) = S.edge (Sum.map (fun y => (Fin.cast hn y.1, y.2)) id x)) : T = S := by
  obtain ⟨n, f, e, _, _⟩ := T
  obtain ⟨n', f', e', _, _⟩ := S
  obtain rfl : n = n' := hn
  obtain rfl : f = f' := hf
  obtain rfl : e = e' := Equiv.ext fun x => by
    have h := he x
    rcases x with x | i <;> rcases hx : e _ <;> simpa [hx] using h
  rfl

theorem shiftSlots_zero {b : ℕ} (T : UnorientedVirtualTangleDiagram b) :
    T.shiftSlots (fun _ => 0) = T := by
  refine eq_of_table rfl rfl fun x => ?_
  have h : ∀ z : T.Place, slotShift (fun _ : Fin T.numCrossings => (0 : Fin 4)) z = z := by
    rintro (⟨c, s⟩ | i) <;> simp [slotShift]
  have h' : ∀ z : T.Place,
      Sum.map (fun y : Fin T.numCrossings × Fin 4 => (Fin.cast rfl y.1, y.2)) id z = z := by
    rintro (z | i) <;> rfl
  refine (h' ((slotShift _).symm (T.edge (slotShift _ x)))).trans
    (((slotShift _).symm_apply_eq).2 ?_)
  exact ((congrArg T.edge (h x)).trans (congrArg T.edge (h' x).symm)).trans (h _).symm

end UnorientedVirtualTangleDiagram

namespace RowBracket

open UnorientedVirtualTangleDiagram LaurentPolynomial

/-- A band of crossings with the signs of a list. -/
def mixedBand (l : List Bool) : UnorientedVirtualTangleDiagram 4 :=
  l.foldl (fun T b => T.sum (singleCrossing b)) zeroTangle

/-- A vertical band with the signs of a list. -/
def mixedClasp (l : List Bool) : UnorientedVirtualTangleDiagram 4 :=
  ((inftyTangle.quarterTurnBack.sum (mixedBand l)).quarterTurn).sum (integerTangle 0)

/-- The vertical bands of two or four crossings. -/
def IsClasp (l : List ℤ) : Prop := ∃ a, (a = 2 ∨ a = -2 ∨ a = 4 ∨ a = -4) ∧ l = [0, a]

/-- The signs of a clasp once every second crossing is switched. -/
def switchedSigns (a : ℤ) : List Bool :=
  if a = 2 then [false, true] else if a = -2 then [true, false] else
    if a = 4 then [false, true, false, true] else [true, false, true, false]

/-- The crossings of a clasp in pairs. -/
def claspPartner {n : ℕ} (c : Fin n) : Fin n :=
  if (c : ℕ) % 2 = 0 then (if h : (c : ℕ) + 1 < n then ⟨c + 1, h⟩ else c)
  else ⟨c - 1, lt_of_le_of_lt (Nat.sub_le _ _) c.isLt⟩

/-- The slots turned by the switch. -/
def switchTurn (a : ℤ) {n : ℕ} (c : Fin n) : Fin 4 :=
  if (c : ℕ) % 2 = 0 then 0 else if 0 < a then 1 else 3

variable {a : ℤ}

theorem shiftSlots_clasp (ha : a = 2 ∨ a = -2 ∨ a = 4 ∨ a = -4) :
    (rationalTangle [0, a]).shiftSlots (switchTurn a) = mixedClasp (switchedSigns a) := by
  rcases ha with rfl | rfl | rfl | rfl <;>
    exact eq_of_table (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem isBigon_clasp (ha : a = 2 ∨ a = -2 ∨ a = 4 ∨ a = -4) :
    ∀ c : Fin (mixedClasp (switchedSigns a)).numCrossings,
      claspPartner (claspPartner c) = c ∧
        ∃ s t, (mixedClasp (switchedSigns a)).IsBigon c (claspPartner c) s t ∨
          (mixedClasp (switchedSigns a)).IsBigon (claspPartner c) c s t := by
  unfold UnorientedVirtualTangleDiagram.IsBigon
  rcases ha with rfl | rfl | rfl | rfl <;> decide +kernel

/-- The pair of a switched clasp is that of `∞`. -/
theorem isPairOf_switchedClasp {R : Type*} [CommRing R] (A : Rˣ)
    (ha : a = 2 ∨ a = -2 ∨ a = 4 ∨ a = -4) :
    IsPairOf A (mixedClasp (switchedSigns a)) (0, 1) := by
  have hx : ∀ b, combMul (loop A) (crossingPair A b) (crossingPair A !b) = (1, 0) := fun b => by
    have h := A.mul_inv
    cases b <;> refine Prod.ext ?_ ?_ <;>
      simp only [combMul, crossingPair, loop, Bool.not_true, Bool.not_false, Bool.false_eq_true,
        if_false, if_true]
    · linear_combination h
    · linear_combination (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) * h
    · linear_combination h
    · linear_combination (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) * h
  have hone : ∀ v : R × R, combMul (loop A) (1, 0) v = v ∧ combMul (loop A) v (1, 0) = v :=
    fun v => ⟨by simp [combMul], by simp [combMul]⟩
  have hband : ∀ b, IsPairOf A (mixedBand [b, !b]) (1, 0) ∧
      IsPairOf A (mixedBand [b, !b, b, !b]) (1, 0) := fun b => by
    have h₂ : IsPairOf A (mixedBand [b, !b]) (1, 0) := by
      have h := ((isCombination_zeroTangle (A : R) ((A⁻¹ : Rˣ) : R) (loop A)).sum
        (isCombination_singleCrossing _ _ _ b)).sum (isCombination_singleCrossing _ _ _ !b)
      change IsPairOf A _ (combMul (loop A) (combMul (loop A) (1, 0) (crossingPair A b))
        (crossingPair A !b)) at h
      rw [(hone _).1, hx] at h
      exact h
    refine ⟨h₂, ?_⟩
    have h := (h₂.sum (isCombination_singleCrossing _ _ _ b)).sum
      (isCombination_singleCrossing _ _ _ !b)
    change IsPairOf A _ (combMul (loop A) (combMul (loop A) (1, 0) (crossingPair A b))
      (crossingPair A !b)) at h
    rw [(hone _).1, hx] at h
    exact h
  have hclasp : ∀ l, IsPairOf A (mixedBand l) (1, 0) → IsPairOf A (mixedClasp l) (0, 1) := by
    intro l hl
    have h := (((isCombination_inftyTangle (A : R) ((A⁻¹ : Rˣ) : R) (loop A)).quarterTurn.2.sum
      hl).quarterTurn.1).sum (isCombination_integerTangle A 0)
    have hv : combMul (loop A) (combMul (loop A) ((0, 1) : R × R).swap (1, 0)).swap
        (bandPair A 0) = (0, 1) := by simp [bandPair, combMul]
    rw [hv] at h
    exact h
  rcases ha with rfl | rfl | rfl | rfl
  exacts [hclasp _ (hband false).1, hclasp _ (hband true).1, hclasp _ (hband false).2,
    hclasp _ (hband true).2]

/-- The crossings of the flagged tangles of a row, by their numbers. -/
def ErasedAt : List (Bool × List ℤ) → ℕ → Prop
  | [], _ => False
  | (b, l) :: ks, c =>
      if c < (rationalTangle l).numCrossings then b = true
      else ErasedAt ks (c - (rationalTangle l).numCrossings)

theorem erasedAt_cons_of_lt {b : Bool} {l : List ℤ} {ks : List (Bool × List ℤ)} {c : ℕ}
    (h : c < (rationalTangle l).numCrossings) : ErasedAt ((b, l) :: ks) c ↔ b = true := by
  simp [ErasedAt, h]

theorem erasedAt_cons_add (b : Bool) (l : List ℤ) (ks : List (Bool × List ℤ)) (c : ℕ) :
    ErasedAt ((b, l) :: ks) ((rationalTangle l).numCrossings + c) ↔ ErasedAt ks c := by
  simp [ErasedAt]

/-- A row with its flagged tangles replaced by `∞`. -/
def withInfty (ks : List (Bool × List ℤ)) : List (List ℤ) :=
  ks.map fun p => if p.1 then [] else p.2

/-- Bigons in equal codes. -/
theorem isBigon_of_eq {X Y : UnorientedVirtualTangleDiagram 4} (hXY : X = Y)
    {c d : Fin X.numCrossings} {c' d' : Fin Y.numCrossings} {s t : Fin 4}
    (hc : c.val = c'.val) (hd : d.val = d'.val) (h : X.IsBigon c d s t) : Y.IsBigon c' d' s t := by
  subst hXY
  rwa [← Fin.ext hc, ← Fin.ext hd]

/-- Switches that turn the flagged clasps of a row into bigons. -/
theorem exists_switch {R : Type*} [CommRing R] (A : Rˣ) (ks : List (Bool × List ℤ))
    (hks : ∀ p ∈ ks, p.1 = true → IsClasp p.2) :
    ∃ (k : Fin (rowCode (ks.map Prod.snd)).numCrossings → Fin 4)
      (q : Fin (rowCode (ks.map Prod.snd)).numCrossings →
        Fin (rowCode (ks.map Prod.snd)).numCrossings),
      (∀ c : Fin _, ¬ErasedAt ks c → k c = 0) ∧
      (∀ c : Fin _, ErasedAt ks c → ErasedAt ks (q c) ∧ q (q c) = c ∧
        ∃ s t, ((rowCode (ks.map Prod.snd)).shiftSlots k).IsBigon c (q c) s t ∨
          ((rowCode (ks.map Prod.snd)).shiftSlots k).IsBigon (q c) c s t) ∧
      IsPairOf A ((rowCode (ks.map Prod.snd)).shiftSlots k) (rowPair A (withInfty ks)) := by
  induction ks with
  | nil =>
    refine ⟨fun _ => 0, id, fun _ _ => rfl, fun c hc => hc.elim, ?_⟩
    rw [shiftSlots_zero]
    exact isCombination_zeroTangle _ _ _
  | cons p ks ih =>
    obtain ⟨b, l⟩ := p
    obtain ⟨k, q, hk, hq, hpair⟩ := ih fun p hp => hks p (List.mem_cons_of_mem _ hp)
    obtain ⟨k₀, q₀, hk₀, hq₀, hpair₀⟩ : ∃ (k₀ : Fin (rationalTangle l).numCrossings → Fin 4)
        (q₀ : Fin (rationalTangle l).numCrossings → Fin (rationalTangle l).numCrossings),
        (b = false → ∀ c, k₀ c = 0) ∧
        (b = true → ∀ c, q₀ (q₀ c) = c ∧
          ∃ s t, ((rationalTangle l).shiftSlots k₀).IsBigon c (q₀ c) s t ∨
            ((rationalTangle l).shiftSlots k₀).IsBigon (q₀ c) c s t) ∧
        IsPairOf A ((rationalTangle l).shiftSlots k₀)
          (rationalPair A (if b then [] else l)) := by
      cases b
      · refine ⟨fun _ => 0, id, fun _ _ => rfl, fun h => (Bool.false_ne_true h).elim, ?_⟩
        rw [shiftSlots_zero]
        exact isCombination_rationalTangle A l
      · obtain ⟨a, ha, rfl⟩ := hks _ List.mem_cons_self rfl
        have hb := isBigon_clasp ha
        have hp := isPairOf_switchedClasp A ha
        rw [← shiftSlots_clasp ha] at hb hp
        exact ⟨switchTurn a, claspPartner, fun h => Bool.noConfusion h, fun _ => hb, hp⟩
    let k' : Fin (rowCode (List.map Prod.snd ((b, l) :: ks))).numCrossings → Fin 4 :=
      Fin.addCases k₀ k
    let q' : Fin (rowCode (List.map Prod.snd ((b, l) :: ks))).numCrossings →
        Fin (rowCode (List.map Prod.snd ((b, l) :: ks))).numCrossings :=
      Fin.addCases (fun c => Fin.castAdd _ (q₀ c)) fun c => Fin.natAdd _ (q c)
    have hD : ((rationalTangle l).shiftSlots k₀).sum
        ((rowCode (ks.map Prod.snd)).shiftSlots k) =
        (rowCode (List.map Prod.snd ((b, l) :: ks))).shiftSlots k' :=
      sum_shiftSlots _ _ k₀ k
    refine ⟨k', q', fun c hc => ?_, fun c hc => ?_, hD ▸ hpair₀.sum hpair⟩
    · revert hc
      refine Fin.addCases (fun c hc => ?_) (fun c hc => ?_) c
      · refine (Fin.addCases_left c).trans (hk₀ ?_ c)
        rw [erasedAt_cons_of_lt (by exact c.isLt)] at hc
        simpa using hc
      · exact (Fin.addCases_right c).trans (hk c fun h =>
          hc ((erasedAt_cons_add b l ks c).2 h))
    · revert hc
      refine Fin.addCases (fun c hc => ?_) (fun c hc => ?_) c
      · have hb : b = true := (erasedAt_cons_of_lt c.isLt).1 hc
        obtain ⟨hcc, s, t, hbig⟩ := hq₀ hb c
        have hqc : ∀ c, q' (Fin.castAdd _ c) = Fin.castAdd _ (q₀ c) := fun c =>
          Fin.addCases_left c
        rw [hqc]
        exact ⟨(erasedAt_cons_of_lt (q₀ c).isLt).2 hb,
          (hqc (q₀ c)).trans (congrArg (Fin.castAdd _) hcc), s, t,
          hbig.imp (fun h => isBigon_of_eq hD rfl rfl h.sum_castAdd)
            fun h => isBigon_of_eq hD rfl rfl h.sum_castAdd⟩
      · obtain ⟨hqS, hcc, s, t, hbig⟩ := hq c ((erasedAt_cons_add b l ks c).1 hc)
        have hqc : ∀ c, q' (Fin.natAdd _ c) = Fin.natAdd _ (q c) := fun c => Fin.addCases_right c
        rw [hqc]
        exact ⟨(erasedAt_cons_add b l ks (q c)).2 hqS,
          (hqc (q c)).trans (congrArg (Fin.natAdd _) hcc), s, t,
          hbig.imp (fun h => isBigon_of_eq hD rfl rfl h.sum_natAdd)
            fun h => isBigon_of_eq hD rfl rfl h.sum_natAdd⟩

/-- **The bracket after clasps are erased**: that of the row with `∞` in their places. -/
theorem kauffmanBracket_erasure_flagged (ks : List (Bool × List ℤ))
    (hks : ∀ p ∈ ks, p.1 = true → IsClasp p.2)
    {S : Finset (Fin (rowCode (ks.map Prod.snd)).numeratorClosure.numCrossings)}
    (hS : ∀ c, c ∈ S ↔ ErasedAt ks c) {E : UnorientedDiagram}
    {e : Fin E.numCrossings → Fin (rowCode (ks.map Prod.snd)).numeratorClosure.numCrossings}
    (h : (rowCode (ks.map Prod.snd)).numeratorClosure.IsErasure S E e) :
    E.kauffmanBracket = circleValue * value variableUnit (withInfty ks) := by
  obtain ⟨k, q, hk, hq, hpair⟩ := exists_switch variableUnit ks hks
  have hclose : ((rowCode (ks.map Prod.snd)).shiftSlots k).numeratorClosure =
      (rowCode (ks.map Prod.snd)).numeratorClosure.rotate k := numeratorClosure_shiftSlots _ _
  have hmove : ∀ {X Y : UnorientedDiagram} (_ : X = Y) {c d : Fin X.numCrossings}
      {c' d' : Fin Y.numCrossings} {s t : Fin 4}, c.val = c'.val → d.val = d'.val →
      X.IsBigon c d s t → Y.IsBigon c' d' s t := by
    rintro X Y rfl c d c' d' s t hc hd hb
    rwa [← Fin.ext hc, ← Fin.ext hd]
  have hbr := (h.rotate_erased fun c hc => hk c fun h' =>
    hc ((hS c).2 h')).kauffmanBracket_eq_of_bigons q fun c hc => by
      obtain ⟨hqS, hcc, s, t, hb⟩ := hq c ((hS c).1 hc)
      exact ⟨(hS _).2 hqS, hcc, s, t,
        hb.imp (fun b => hmove hclose rfl rfl b.numeratorClosure)
          fun b => hmove hclose rfl rfl b.numeratorClosure⟩
  rw [← hbr, ← hclose, UnorientedDiagram.kauffmanBracket_eq_smoothingSum, ← loop_variableUnit]
  show ((rowCode (ks.map Prod.snd)).shiftSlots k).numeratorClosure.smoothingSum
    (variableUnit : ℤ[T;T⁻¹]) ((variableUnit⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) (loop variableUnit) = _
  rw [hpair.smoothingSum_numeratorClosure, value]
  ring

end RowBracket

end Canon
