import Canon.Lemmas.Braid.Homological.PairOrder

/-!
# Points of the Lawrence–Krammer cover in coordinates

A point `(c, u, v)` of the cover `Braid.LKCover P` is determined by the sum of the two points of
the configuration `c` and the two logarithms `u`, `v`.  This file gives this description, the
construction of a point of the cover from a pair of points of the disc with logarithms of the
two functions, and the subsets of the cover that are given by a symmetric condition on the
ordered pair `(Braid.LKCover.firstPt, Braid.LKCover.secondPt)` under a point.

## Main definitions and results

* `Braid.LKCover.exists_rep_firstPt`: the ordered pair under a point of the cover represents the
  configuration under it.
* `Braid.LKCover.ext_of_pairSum`: a point of the cover is determined by the sum of the two points
  and the two logarithms.
* `Braid.LKCover.IsPairData`, `Braid.LKCover.ofPair`, `Braid.LKCover.continuous_ofPair`: the
  point of the cover with a given pair and given logarithms, continuous in the data.
* `Braid.LKCover.pairSet`: the set of the points of the cover whose ordered pair satisfies a
  condition; for a symmetric condition it is invariant under the covering transformations
  (`Braid.LKCover.mapsTo_deck_pairSet`).
-/

namespace Braid

namespace LKCover

variable (P : Finset (Metric.ball (0 : ℂ) 1))

/-- The ordered pair under a point of the cover is a representative of the configuration under
the point. -/
theorem exists_rep_firstPt (e : LKCover P) :
    ∃ w : orderedConfig P, (Quotient.mk (swapSetoid P) w : PairConfig P) = e.1.1 ∧
      firstPt P e = w.1.1 ∧ secondPt P e = w.1.2 := by
  obtain ⟨⟨c, u, v⟩, h1, h2⟩ := e
  induction c using Quotient.inductionOn with
  | _ w =>
    have h2' : Complex.exp v = ((w.1.1 : ℂ) - (w.1.2 : ℂ)) ^ 2 := h2
    have h3 : Complex.exp (v / 2) ^ 2 = ((w.1.1 : ℂ) - (w.1.2 : ℂ)) ^ 2 := by
      rw [← h2', ← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h3 with h | h
    · refine ⟨w, rfl, ?_, ?_⟩
      · show ((w.1.1 : ℂ) + (w.1.2 : ℂ) + Complex.exp (v / 2)) / 2 = w.1.1
        rw [h]
        ring
      · show ((w.1.1 : ℂ) + (w.1.2 : ℂ) - Complex.exp (v / 2)) / 2 = w.1.2
        rw [h]
        ring
    · refine ⟨⟨(w.1.2, w.1.1), w.2.2.1, w.2.1, fun h' => w.2.2.2 h'.symm⟩,
        Quotient.sound (Or.inr rfl), ?_, ?_⟩
      · show ((w.1.1 : ℂ) + (w.1.2 : ℂ) + Complex.exp (v / 2)) / 2 = w.1.2
        rw [h]
        ring
      · show ((w.1.1 : ℂ) + (w.1.2 : ℂ) - Complex.exp (v / 2)) / 2 = w.1.1
        rw [h]
        ring

/-- The difference of the two points under a point `(c, u, v)` of the cover is `exp (v / 2)`. -/
theorem firstPt_sub_secondPt (e : LKCover P) :
    firstPt P e - secondPt P e = Complex.exp (e.1.2.2 / 2) := by
  unfold firstPt secondPt
  ring

/-- The sum of the two points under a point of the cover. -/
theorem firstPt_add_secondPt (e : LKCover P) :
    firstPt P e + secondPt P e = PairConfig.pairSum P e.1.1 := by
  unfold firstPt secondPt
  ring

/-- The two points under a point of the cover are distinct. -/
theorem firstPt_ne_secondPt (e : LKCover P) : firstPt P e ≠ secondPt P e := by
  intro h
  have h1 := firstPt_sub_secondPt P e
  rw [h, sub_self] at h1
  exact Complex.exp_ne_zero _ h1.symm

/-- The first point under a point of the cover lies in the closed unit disc. -/
theorem norm_firstPt_le (e : LKCover P) : ‖firstPt P e‖ ≤ 1 := by
  obtain ⟨w, -, h, -⟩ := exists_rep_firstPt P e
  rw [h]
  exact mem_closedBall_zero_iff.1 w.1.1.2

/-- The second point under a point of the cover lies in the closed unit disc. -/
theorem norm_secondPt_le (e : LKCover P) : ‖secondPt P e‖ ≤ 1 := by
  obtain ⟨w, -, -, h⟩ := exists_rep_firstPt P e
  rw [h]
  exact mem_closedBall_zero_iff.1 w.1.2.2

/-- The first logarithm of a point of the cover is a logarithm of the product over the marked
points `p` of the differences of the two points under it with `p`. -/
theorem exp_fst (e : LKCover P) :
    Complex.exp e.1.2.1 =
      ∏ p ∈ P, ((firstPt P e - (p : ℂ)) * (secondPt P e - (p : ℂ))) := by
  obtain ⟨w, hw, h1, h2⟩ := exists_rep_firstPt P e
  rw [e.2.1, ← hw, h1, h2]
  rfl

/-- The second logarithm of a point of the cover is a logarithm of the square of the difference
of the two points under it. -/
theorem exp_snd (e : LKCover P) :
    Complex.exp e.1.2.2 = (firstPt P e - secondPt P e) ^ 2 := by
  rw [firstPt_sub_secondPt, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

variable {P}

/-- Two points of the cover with the same sum of the two points and with logarithms `v` that
have the same exponential lie over configurations with the same pair of points: the ordered
pairs under them agree, or they agree after exchanging the two points. -/
theorem pair_eq_or_swap {e e' : LKCover P}
    (h1 : PairConfig.pairSum P e.1.1 = PairConfig.pairSum P e'.1.1)
    (h2 : Complex.exp e.1.2.2 = Complex.exp e'.1.2.2) :
    (firstPt P e' = firstPt P e ∧ secondPt P e' = secondPt P e) ∨
      (firstPt P e' = secondPt P e ∧ secondPt P e' = firstPt P e) := by
  have h3 : Complex.exp (e'.1.2.2 / 2) ^ 2 = Complex.exp (e.1.2.2 / 2) ^ 2 := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    have e1 : ∀ v : ℂ, ((2 : ℕ) : ℂ) * (v / 2) = v := fun v => by
      push_cast
      ring
    rw [e1, e1, h2]
  unfold firstPt secondPt
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h3 with h | h
  · left
    rw [h, h1]
    exact ⟨rfl, rfl⟩
  · right
    rw [h, h1]
    constructor <;> ring

/-- A point of the cover is determined by the sum of the two points of its configuration and
its two logarithms. -/
theorem ext_of_pairSum {e e' : LKCover P}
    (h1 : PairConfig.pairSum P e.1.1 = PairConfig.pairSum P e'.1.1)
    (h2 : e.1.2.1 = e'.1.2.1) (h3 : e.1.2.2 = e'.1.2.2) : e = e' := by
  have hf : firstPt P e = firstPt P e' := by
    unfold firstPt
    rw [h1, h3]
  have hs : secondPt P e = secondPt P e' := by
    unfold secondPt
    rw [h1, h3]
  obtain ⟨w, hw, hw1, hw2⟩ := exists_rep_firstPt P e
  obtain ⟨w', hw', hw1', hw2'⟩ := exists_rep_firstPt P e'
  have hww : w = w' := by
    apply Subtype.ext
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · rw [← hw1, ← hw1', hf]
    · rw [← hw2, ← hw2', hs]
  have hc : e.1.1 = e'.1.1 := by rw [← hw, ← hw', hww]
  exact Subtype.ext (Prod.ext hc (Prod.ext h2 h3))

variable (P)

/-- A covering transformation fixes the ordered pair under a point of the cover or exchanges
its two points. -/
theorem pair_deck (g : Multiplicative (ℤ × ℤ)) (e : LKCover P) :
    (firstPt P (deck P g e) = firstPt P e ∧ secondPt P (deck P g e) = secondPt P e) ∨
      (firstPt P (deck P g e) = secondPt P e ∧ secondPt P (deck P g e) = firstPt P e) := by
  refine pair_eq_or_swap (e := e) (e' := deck P g e) rfl ?_
  show Complex.exp e.1.2.2 =
    Complex.exp (e.1.2.2 + ((Multiplicative.toAdd g).2 : ℂ) * ((2 : ℂ) * Real.pi * Complex.I))
  rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- The data of a point of the cover: two distinct unmarked points `a`, `b` of the closed unit
disc, a logarithm `u` of the product over the marked points `p` of `(a - p) (b - p)` and a
logarithm `v` of `(a - b) ^ 2`. -/
structure IsPairData (a b u v : ℂ) : Prop where
  /-- The first point lies in the closed unit disc. -/
  norm_left : ‖a‖ ≤ 1
  /-- The second point lies in the closed unit disc. -/
  norm_right : ‖b‖ ≤ 1
  /-- The first point is not marked. -/
  left_notMem : a ∉ punctures P
  /-- The second point is not marked. -/
  right_notMem : b ∉ punctures P
  /-- The first logarithm. -/
  exp_fst : Complex.exp u = ∏ p ∈ P, ((a - (p : ℂ)) * (b - (p : ℂ)))
  /-- The second logarithm. -/
  exp_snd : Complex.exp v = (a - b) ^ 2

variable {P}

/-- The two points of the data of a point of the cover are distinct. -/
theorem IsPairData.ne {a b u v : ℂ} (h : IsPairData P a b u v) : a ≠ b := by
  intro hab
  have h1 := h.exp_snd
  rw [hab, sub_self, zero_pow two_ne_zero] at h1
  exact Complex.exp_ne_zero _ h1

/-- The point of the cover over the configuration `{a, b}` with the logarithms `u` and `v`. -/
noncomputable def ofPair {a b u v : ℂ} (h : IsPairData P a b u v) : LKCover P :=
  ⟨(PairConfig.mk P ⟨a, mem_closedBall_zero_iff.2 h.norm_left⟩
      ⟨b, mem_closedBall_zero_iff.2 h.norm_right⟩ h.left_notMem h.right_notMem
      (fun hab => h.ne (congrArg Subtype.val hab)), u, v), h.exp_fst, h.exp_snd⟩

/-- The ordered pair under the point of the cover given by the data `(a, b, u, v)` is `(a, b)`
or `(b, a)`. -/
theorem pair_ofPair {a b u v : ℂ} (h : IsPairData P a b u v) :
    (firstPt P (ofPair h) = a ∧ secondPt P (ofPair h) = b) ∨
      (firstPt P (ofPair h) = b ∧ secondPt P (ofPair h) = a) := by
  have h3 : Complex.exp (v / 2) ^ 2 = (a - b) ^ 2 := by
    rw [← h.exp_snd, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have h1 : firstPt P (ofPair h) = (a + b + Complex.exp (v / 2)) / 2 := rfl
  have h2 : secondPt P (ofPair h) = (a + b - Complex.exp (v / 2)) / 2 := rfl
  rw [h1, h2]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h3 with h' | h'
  · left
    rw [h']
    constructor <;> ring
  · right
    rw [h']
    constructor <;> ring

/-- The point of the cover given by the data `(a, b, u, v)` depends continuously on the data. -/
theorem continuous_ofPair {Z : Type*} [TopologicalSpace Z] {a b u v : Z → ℂ}
    (ha : Continuous a) (hb : Continuous b) (hu : Continuous u) (hv : Continuous v)
    (h : ∀ z, IsPairData P (a z) (b z) (u z) (v z)) : Continuous fun z => ofPair (h z) := by
  refine Continuous.subtype_mk (Continuous.prodMk ?_ (hu.prodMk hv)) _
  have h1 : Continuous fun z => (⟨(⟨a z, mem_closedBall_zero_iff.2 (h z).norm_left⟩,
      ⟨b z, mem_closedBall_zero_iff.2 (h z).norm_right⟩),
      PairConfig.mem_orderedConfig P (h z).left_notMem (h z).right_notMem
        (fun hab => (h z).ne (congrArg Subtype.val hab))⟩ : orderedConfig P) :=
    Continuous.subtype_mk ((ha.subtype_mk _).prodMk (hb.subtype_mk _)) _
  exact continuous_quotient_mk'.comp h1

variable (P)

/-- The set of the points of the cover whose ordered pair satisfies the condition `S`. -/
def pairSet (S : ℂ → ℂ → Prop) : Set (LKCover P) :=
  {e | S (firstPt P e) (secondPt P e)}

variable {P}

/-- A point of the cover lies in `pairSet P S` exactly if its ordered pair satisfies `S`. -/
theorem mem_pairSet {S : ℂ → ℂ → Prop} {e : LKCover P} :
    e ∈ pairSet P S ↔ S (firstPt P e) (secondPt P e) :=
  Iff.rfl

/-- A set of points of the cover given by a symmetric condition on the ordered pair is invariant
under the covering transformations. -/
theorem mapsTo_deck_pairSet {S : ℂ → ℂ → Prop} (hS : ∀ a b, S a b → S b a)
    (g : Multiplicative (ℤ × ℤ)) : Set.MapsTo (deck P g) (pairSet P S) (pairSet P S) := by
  intro e he
  rcases pair_deck P g e with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [mem_pairSet, h1, h2]
    exact he
  · rw [mem_pairSet, h1, h2]
    exact hS _ _ he

/-- The point of the cover given by the data `(a, b, u, v)` lies in a set given by a symmetric
condition when `(a, b)` satisfies the condition. -/
theorem ofPair_mem_pairSet {S : ℂ → ℂ → Prop} (hS : ∀ a b, S a b → S b a) {a b u v : ℂ}
    (h : IsPairData P a b u v) (hab : S a b) : ofPair h ∈ pairSet P S := by
  rcases pair_ofPair h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [mem_pairSet, h1, h2]
    exact hab
  · rw [mem_pairSet, h1, h2]
    exact hS _ _ hab

end LKCover

end Braid
