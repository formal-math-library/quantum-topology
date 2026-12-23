/-
Double cosets of labels of crossings and the shifts that fix a label.
-/
import Canon.Lemmas.BorderedFloer.CurveFloer.LiftedPair.Crossings
import Canon.Lemmas.BorderedFloer.PuncturedTorus.WordCurve
import Mathlib.GroupTheory.DoubleCoset
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.RingTheory.Int.Basic

/-!
# Classes of crossings of a lifted pair

Two crossings of a pair of closed curves lie on the same two lifts, up to deck translations,
exactly when their labels are in one double coset of the cyclic groups of the two periods.  The
shifts by whole periods that fix a label form a subgroup of `ℤ × ℤ`; for two essential curves it
is trivial, or infinite cyclic with both coordinates of a generator non-zero.

## Main definitions

* `BorderedFloer.CurveFloer.LiftedPair.coset`: the class of a pair of parameters.
* `BorderedFloer.CurveFloer.LiftedPair.fixer`: the shifts that fix a label.
* `BorderedFloer.CurveFloer.LiftedPair.cosetCrossings`: the crossings of one period in a class.
* `BorderedFloer.CurveFloer.LiftedPair.shift`: the shift that moves a crossing of a class to its
  chosen label.

## Main results

* `BorderedFloer.CurveFloer.LiftedPair.fixer_eq_bot_or_eq_zmultiples`: the two cases.
* `BorderedFloer.CurveFloer.LiftedPair.not_isBigon_of_coset_ne`: bigons stay within a class.
* `BorderedFloer.CurveFloer.LiftedPair.bijective_lift`: without periods the crossings of a class
  are those of two lifts.
-/

open Set

noncomputable section

namespace BorderedFloer.CurveFloer.LiftedPair

open PuncturedTorus

variable {γ γ' : ℝ → ℝ × ℝ} (L : LiftedPair γ γ')

/-- The class of a pair of parameters: the double coset of its label. -/
def coset (x : ℝ × ℝ) :
    DoubleCoset.Quotient (Subgroup.zpowers L.period₁ : Set (FreeGroup (Fin 2)))
      (Subgroup.zpowers L.period₂ : Set (FreeGroup (Fin 2))) :=
  DoubleCoset.mk _ _ (L.label x)

/-- The shifts by whole periods that fix the label `g`. -/
def fixer (g : FreeGroup (Fin 2)) : AddSubgroup (ℤ × ℤ) where
  carrier := {n | L.period₁ ^ n.1 * g = g * L.period₂ ^ n.2}
  zero_mem' := by simp
  add_mem' {n m} hn hm := by
    simp only [mem_ofPred_eq, Prod.fst_add, Prod.snd_add] at hn hm ⊢
    rw [zpow_add, zpow_add, mul_assoc, hm, ← mul_assoc, hn, mul_assoc]
  neg_mem' {n} hn := by
    simp only [mem_ofPred_eq, Prod.fst_neg, Prod.snd_neg, zpow_neg] at hn ⊢
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, hn, mul_inv_cancel_right]

variable {L}

/-- Membership in the group of shifts that fix a label. -/
theorem mem_fixer_iff {g : FreeGroup (Fin 2)} {n : ℤ × ℤ} :
    n ∈ L.fixer g ↔ L.period₁ ^ n.1 * g * L.period₂ ^ (-n.2) = g := by
  rw [zpow_neg, mul_inv_eq_iff_eq_mul]
  rfl

/-- A shift fixes the label of a pair of parameters exactly when it is in its group. -/
theorem label_add_eq_iff {x : ℝ × ℝ} {n : ℤ × ℤ} :
    L.label (x + latticePoint n) = L.label x ↔ n ∈ L.fixer (L.label x) := by
  rw [mem_fixer_iff, L.label_add]

/-- Two pairs of parameters are in one class exactly when a shift of one has the label of the
other. -/
theorem coset_eq_iff {x y : ℝ × ℝ} :
    L.coset x = L.coset y ↔ ∃ n : ℤ × ℤ, L.label (x + latticePoint n) = L.label y := by
  rw [coset, coset, DoubleCoset.eq]
  constructor
  · rintro ⟨a, ⟨m, rfl⟩, b, ⟨k, rfl⟩, h⟩
    exact ⟨(m, -k), by simp [L.label_add, h]⟩
  · rintro ⟨n, h⟩
    exact ⟨_, ⟨n.1, rfl⟩, _, ⟨-n.2, rfl⟩, by rw [← h, L.label_add]⟩

/-- A shift does not change the class. -/
theorem coset_add (x : ℝ × ℝ) (n : ℤ × ℤ) : L.coset (x + latticePoint n) = L.coset x :=
  (coset_eq_iff.2 ⟨n, rfl⟩).symm

/-- Bigons stay within one class. -/
theorem not_isBigon_of_coset_ne {x y : ℝ × ℝ} {n : ℤ × ℤ} (h : L.coset x ≠ L.coset y) :
    ¬ IsBigon γ γ' x.1 (y.1 + n.1) x.2 (y.2 + n.2) := by
  intro hb
  refine h (coset_eq_iff.2 ⟨-n, ?_⟩)
  have hx : L.label x = L.label (y + latticePoint n) := L.label_eq_of_isBigon hb
  rw [L.label_add, hx, L.label_add]
  simp only [Prod.fst_neg, Prod.snd_neg, neg_neg, zpow_neg]
  group

/-- The periods of curves that are not null-homotopic are not trivial. -/
theorem period_ne_one (h : ∀ x : ℝ × ℝ, ¬ IsFreelyHomotopic γ fun _ => x) : L.period₁ ≠ 1 :=
  fun e => ((isNullHomotopic_iff L.closed₁).2 (L.period₁_eq_one_iff.1 e)).elim h

/-- The second period of a curve that is not null-homotopic is not trivial. -/
theorem period₂_ne_one (h : ∀ x : ℝ × ℝ, ¬ IsFreelyHomotopic γ' fun _ => x) : L.period₂ ≠ 1 :=
  LiftedPair.period_ne_one (L := ⟨L.closed₂, L.closed₁, _, _, L.isSheet₂, L.isSheet₁⟩) h

/-- A fixing shift of curves with non-trivial periods is zero as soon as one coordinate is. -/
theorem eq_zero_of_mem_fixer (h₁ : L.period₁ ≠ 1) (h₂ : L.period₂ ≠ 1) {g : FreeGroup (Fin 2)}
    {n : ℤ × ℤ} (hn : n ∈ L.fixer g) (h : n.1 = 0 ∨ n.2 = 0) : n = 0 := by
  have hn' : L.period₁ ^ n.1 * g = g * L.period₂ ^ n.2 := hn
  rcases h with h | h
  · rw [h, zpow_zero, one_mul, left_eq_mul] at hn'
    exact Prod.ext h ((IsMulTorsionFree.zpow_eq_one_iff_right h₂).1 hn')
  · rw [h, zpow_zero, mul_one, mul_eq_right] at hn'
    exact Prod.ext ((IsMulTorsionFree.zpow_eq_one_iff_right h₁).1 hn') h

/-- Two fixing shifts with the same first coordinate are equal. -/
theorem eq_of_mem_fixer (h₁ : L.period₁ ≠ 1) (h₂ : L.period₂ ≠ 1) {g : FreeGroup (Fin 2)}
    {n m : ℤ × ℤ} (hn : n ∈ L.fixer g) (hm : m ∈ L.fixer g) (h : n.1 = m.1) : n = m :=
  sub_eq_zero.1 (eq_zero_of_mem_fixer h₁ h₂ (sub_mem hn hm) (Or.inl (by simp [h])))

/-- For two essential curves the shifts that fix a label are trivial or the multiples of one
shift whose first coordinate is positive and whose second is not zero. -/
theorem fixer_eq_bot_or_eq_zmultiples (h₁ : L.period₁ ≠ 1) (h₂ : L.period₂ ≠ 1)
    (g : FreeGroup (Fin 2)) :
    L.fixer g = ⊥ ∨
      ∃ n : ℤ × ℤ, 0 < n.1 ∧ n.2 ≠ 0 ∧ L.fixer g = AddSubgroup.zmultiples n := by
  by_cases hbot : L.fixer g = ⊥
  · exact Or.inl hbot
  obtain ⟨a, ha⟩ := Int.subgroup_cyclic ((L.fixer g).map (AddMonoidHom.fst ℤ ℤ))
  rw [← AddSubgroup.zmultiples_eq_closure] at ha
  obtain ⟨n, hn, hna⟩ : ∃ n ∈ L.fixer g, n.1 = |a| := by
    have : |a| ∈ (L.fixer g).map (AddMonoidHom.fst ℤ ℤ) := by
      rw [ha]
      rcases abs_choice a with e | e <;> rw [e]
      · exact AddSubgroup.mem_zmultiples a
      · exact neg_mem (AddSubgroup.mem_zmultiples a)
    obtain ⟨n, hn, e⟩ := this
    exact ⟨n, hn, e⟩
  have hn0 : n ≠ 0 := fun e => by
    refine hbot ((AddSubgroup.eq_bot_iff_forall _).2 fun m hm => ?_)
    have : m.1 ∈ (L.fixer g).map (AddMonoidHom.fst ℤ ℤ) := ⟨m, hm, rfl⟩
    have ha0 : a = 0 := abs_eq_zero.1 (by rw [← hna, e]; rfl)
    rw [ha, ha0, AddSubgroup.zmultiples_zero_eq_bot, AddSubgroup.mem_bot] at this
    exact eq_zero_of_mem_fixer h₁ h₂ hm (Or.inl this)
  refine Or.inr ⟨n, ?_, fun e => hn0 (eq_zero_of_mem_fixer h₁ h₂ hn (Or.inr e)), ?_⟩
  · refine lt_of_le_of_ne (hna ▸ abs_nonneg a) fun e => hn0 (eq_zero_of_mem_fixer h₁ h₂ hn
      (Or.inl e.symm))
  · refine le_antisymm (fun m hm => ?_) (AddSubgroup.zmultiples_le_of_mem hn)
    have : m.1 ∈ (L.fixer g).map (AddMonoidHom.fst ℤ ℤ) := ⟨m, hm, rfl⟩
    rw [ha] at this
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 this
    obtain ⟨k', hk'⟩ : ∃ k' : ℤ, m.1 = k' * n.1 := by
      rcases abs_choice a with e | e <;> rw [hna, e]
      · exact ⟨k, by rw [← hk, smul_eq_mul]⟩
      · exact ⟨-k, by rw [← hk, smul_eq_mul]; ring⟩
    exact AddSubgroup.mem_zmultiples_iff.2 ⟨k', (eq_of_mem_fixer h₁ h₂ hm
      (AddSubgroup.zsmul_mem _ hn k') (by simp [hk'])).symm⟩

variable (L)

/-- The crossings of one period in the class of the label `g`. -/
def cosetCrossings (g : FreeGroup (Fin 2)) : Set (intersectionParameters γ γ') :=
  {x | L.coset x = DoubleCoset.mk _ _ g}

variable {L}

/-- A crossing in the class of `g` has a shift with label `g`. -/
theorem exists_shift {g : FreeGroup (Fin 2)} {x : intersectionParameters γ γ'}
    (hx : x ∈ L.cosetCrossings g) : ∃ n : ℤ × ℤ, L.label (x + latticePoint n) = g := by
  obtain ⟨a, ⟨m, rfl⟩, b, ⟨k, rfl⟩, h⟩ := (DoubleCoset.eq _ _ _ _).1 hx
  exact ⟨(m, -k), by simp [L.label_add, h]⟩

/-- A chosen shift that takes a crossing in the class of `g` to the label `g`. -/
def shift {g : FreeGroup (Fin 2)} (x : L.cosetCrossings g) : ℤ × ℤ :=
  (exists_shift x.2).choose

/-- The chosen shift gives the label `g`. -/
theorem label_shift {g : FreeGroup (Fin 2)} (x : L.cosetCrossings g) :
    L.label ((x : ℝ × ℝ) + latticePoint (shift x)) = g :=
  (exists_shift x.2).choose_spec

/-- A crossing in the class of `g` moved by its chosen shift, as a crossing of two lifts. -/
def lift {g : FreeGroup (Fin 2)} (x : L.cosetCrossings g) : L.liftCrossings g :=
  ⟨(x : ℝ × ℝ) + latticePoint (shift x),
    mem_crossings_add L.closed₁ L.closed₂ (intersectionParameters_subset x.1.2) _, label_shift x⟩

/-- Every crossing of two lifts is a shift of exactly one crossing of one period in its class, and
that shift differs from the chosen one by a shift that fixes the label. -/
theorem exists_lift_add {g : FreeGroup (Fin 2)} (z : L.liftCrossings g) :
    ∃ x : L.cosetCrossings g, ∃ k ∈ L.fixer g, (lift x : ℝ × ℝ) + latticePoint k = z := by
  obtain ⟨n, hn, -⟩ := existsUnique_reduce L.closed₁ L.closed₂ z.2.1
  have hx : (⟨_, hn⟩ : intersectionParameters γ γ') ∈ L.cosetCrossings g := by
    show L.coset ((z : ℝ × ℝ) - latticePoint n) = _
    rw [sub_eq_add_neg, ← PuncturedTorus.latticePoint_neg, coset_add, coset, z.2.2]
  refine ⟨⟨_, hx⟩, n - shift ⟨_, hx⟩, ?_, ?_⟩
  · have e := L.label_add ((lift ⟨_, hx⟩ : L.liftCrossings g) : ℝ × ℝ) (n - shift ⟨_, hx⟩)
    rw [show L.label ((lift ⟨⟨_, hn⟩, hx⟩ : L.liftCrossings g) : ℝ × ℝ) = g from (lift _).2.2] at e
    rw [mem_fixer_iff, ← e, show ((lift ⟨⟨_, hn⟩, hx⟩ : L.liftCrossings g) : ℝ × ℝ) +
      latticePoint (n - shift ⟨⟨_, hn⟩, hx⟩) = (z : ℝ × ℝ) by
        simp only [lift, latticePoint, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
          Prod.snd_sub]
        push_cast
        constructor <;> ring, z.2.2]
  · simp only [lift, latticePoint, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
      Prod.snd_sub]
    push_cast
    constructor <;> ring

/-- The crossing of one period under a lifted one is unique. -/
theorem eq_of_lift_add {g : FreeGroup (Fin 2)} {x y : L.cosetCrossings g} {j k : ℤ × ℤ}
    (h : (lift x : ℝ × ℝ) + latticePoint j = (lift y : ℝ × ℝ) + latticePoint k) :
    x = y ∧ j = k := by
  have hx := mem_crossings_add L.closed₁ L.closed₂ (lift x).2.1 j
  have hu := (existsUnique_reduce L.closed₁ L.closed₂ hx).unique (y₁ := shift x + j)
    (y₂ := shift y + k)
  have e₁ : (lift x : ℝ × ℝ) + latticePoint j - latticePoint (shift x + j) = x := by
    simp [lift, PuncturedTorus.latticePoint_add]
  have e₂ : (lift x : ℝ × ℝ) + latticePoint j - latticePoint (shift y + k) = y := by
    rw [h]
    simp [lift, PuncturedTorus.latticePoint_add]
  have hn := hu (by rw [e₁]; exact x.1.2) (by rw [e₂]; exact y.1.2)
  have hxy : x = y := Subtype.ext (Subtype.ext (by rw [← e₁, hn, e₂]))
  subst hxy
  exact ⟨rfl, add_left_cancel hn⟩

/-- Without fixing shifts the crossings of a class correspond to the crossings of two lifts. -/
theorem bijective_lift {g : FreeGroup (Fin 2)} (hg : L.fixer g = ⊥) :
    Function.Bijective (lift : L.cosetCrossings g → L.liftCrossings g) := by
  refine ⟨fun x y h => (eq_of_lift_add (j := 0) (k := 0) (by rw [h])).1, fun z => ?_⟩
  obtain ⟨x, k, hk, e⟩ := exists_lift_add z
  rw [hg, AddSubgroup.mem_bot] at hk
  exact ⟨x, Subtype.ext (by rw [← e, hk]; simp [latticePoint])⟩

end BorderedFloer.CurveFloer.LiftedPair
