import Canon.GaussDiagram.Formula.LongVirtualKnot
import Canon.GaussDiagram.SubdiagramMap.Sanity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# An invariant of long virtual knots of order two

The signed count of the pairs of crossed arrows met as tail, head, head, tail along the line is
unchanged by the moves on based Gauss diagrams, so it is a function of long virtual knots. It
serves to tell examples apart.

## Main results

* `BasedGaussDiagram.crossedSum_eq_of_isMove`: the invariance.
* `Virtual.VirtualLongKnot.crossedInvariant`: the invariant.
-/

namespace BasedGaussDiagram

open Tests

/-- The signed indicator of two arrows with heads `x`, `y` met as tail of `x`, head of `y`, head
of `x`, tail of `y`. -/
def crossedTerm (D : BasedGaussDiagram) (x y : Fin (2 * D.arrows)) : ℤ :=
  if D.partner x < y ∧ y < x ∧ x < D.partner y then (D.sign x : ℤ) * D.sign y else 0

/-- The signed count of the crossed pairs of arrows of the pattern tail, head, head, tail. -/
def crossedSum (D : BasedGaussDiagram) : ℤ :=
  ∑ x ∈ D.heads, ∑ y ∈ D.heads, D.crossedTerm x y

/-- In a subdiagram only the pairs of kept arrows are counted. -/
theorem crossedSum_restrict (D : BasedGaussDiagram) {S : Finset (Fin (2 * D.arrows))}
    (hS : S ⊆ D.heads) :
    crossedSum (D.restrict S) = ∑ x ∈ S, ∑ y ∈ S, D.crossedTerm x y := by
  obtain ⟨ι, hι, hrange, h⟩ := exists_strictMono_restrict D S
  have himage : (D.restrict S).heads.image ι = S := by
    ext i
    simp only [Finset.mem_image, heads, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, hj, rfl⟩
      have := (hrange (ι j)).2 ⟨j, rfl⟩
      rwa [headOf, if_pos ((h j).2.1 ▸ hj)] at this
    · intro hi
      have hb : D.isHead i = true := (Finset.mem_filter.1 (hS hi)).2
      obtain ⟨j, rfl⟩ := (hrange i).1 (by rwa [headOf, if_pos hb])
      exact ⟨j, (h j).2.1.trans hb, rfl⟩
  have hterm : ∀ j k, D.crossedTerm (ι j) (ι k) = (D.restrict S).crossedTerm j k := fun j k => by
    simp only [crossedTerm, ← (h j).1, ← (h k).1, (h j).2.2, (h k).2.2, hι.lt_iff_lt]
  calc crossedSum (D.restrict S)
      = ∑ j ∈ (D.restrict S).heads, ∑ k ∈ (D.restrict S).heads, D.crossedTerm (ι j) (ι k) :=
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => (hterm j k).symm
    _ = ∑ x ∈ (D.restrict S).heads.image ι, ∑ y ∈ (D.restrict S).heads.image ι,
          D.crossedTerm x y := by
        rw [Finset.sum_image fun _ _ _ _ e => hι.injective e]
        exact Finset.sum_congr rfl fun j _ =>
          (Finset.sum_image fun _ _ _ _ e => hι.injective e).symm
    _ = _ := by rw [himage]

/-- A kink takes part in no counted pair. -/
theorem crossedSum_eq_of_isOmega1 {D D' : BasedGaussDiagram} (h : IsOmega1 D D') :
    crossedSum D = crossedSum D' := by
  obtain ⟨a, ha, hn, rfl⟩ := h
  have hz : ∀ y, D'.crossedTerm a y = 0 ∧ D'.crossedTerm y a = 0 := fun y => by
    constructor <;> refine if_neg fun ⟨h1, h2, h3⟩ => ?_ <;>
      (simp only [Fin.lt_def] at h1 h2 h3; rcases hn with hn | hn <;> omega)
  rw [crossedSum_restrict D' Finset.sdiff_subset, crossedSum]
  refine (Finset.sum_congr rfl fun x _ => ?_).trans
    (Finset.sum_subset Finset.sdiff_subset fun x hx hx' => ?_)
  · refine Finset.sum_subset Finset.sdiff_subset fun y hy hy' => ?_
    obtain rfl : y = a := by simpa [hy] using hy'
    exact (hz x).2
  · obtain rfl : x = a := by simpa [hx] using hx'
    exact Finset.sum_eq_zero fun y _ => (hz y).1

/-- The two arrows of a second move cancel in every counted pair. -/
theorem crossedSum_eq_of_isOmega2 {D D' : BasedGaussDiagram} (h : IsOmega2 D D') :
    crossedSum D = crossedSum D' := by
  obtain ⟨a, b, ha, hb, hs, hn, hn', rfl⟩ := h
  have hab : a ≠ b := by
    rintro rfl
    rcases hn with h | h <;> omega
  have hsub : ({a, b} : Finset (Fin (2 * D'.arrows))) ⊆ D'.heads := by
    refine Finset.insert_subset (Finset.mem_filter.2 ⟨Finset.mem_univ a, ha⟩)
      (Finset.singleton_subset_iff.2 (Finset.mem_filter.2 ⟨Finset.mem_univ b, hb⟩))
  have hsb : (D'.sign b : ℤ) = -(D'.sign a : ℤ) := by
    rcases Int.units_eq_one_or (D'.sign a) with e | e <;> rw [e] at hs ⊢ <;>
      simp_all
  have hself : ∀ x ∈ ({a, b} : Finset (Fin (2 * D'.arrows))),
      D'.crossedTerm x a = 0 ∧ D'.crossedTerm x b = 0 := fun x hx => by
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    constructor <;> refine if_neg fun ⟨h1, h2, h3⟩ => ?_ <;>
      (simp only [Fin.lt_def] at h1 h2 h3
       rcases hn with hn | hn <;> rcases hn' with hn' | hn' <;> rcases hx with rfl | rfl <;> omega)
  have hne : ∀ x ∈ D'.heads, x ∉ ({a, b} : Finset (Fin (2 * D'.arrows))) →
      ((x : ℕ) ≠ a ∧ (x : ℕ) ≠ b ∧ (x : ℕ) ≠ D'.partner a ∧ (x : ℕ) ≠ D'.partner b) ∧
      ((D'.partner x : ℕ) ≠ a ∧ (D'.partner x : ℕ) ≠ b ∧ (D'.partner x : ℕ) ≠ D'.partner a ∧
        (D'.partner x : ℕ) ≠ D'.partner b) := fun x hx hx' => by
    have hx0 : D'.isHead x = true := (Finset.mem_filter.1 hx).2
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hx'
    have hp : ∀ z, D'.isHead z = true → D'.partner x ≠ z := fun z hz e => by
      have := congrArg D'.isHead e
      simp [D'.isHead_partner, hx0, hz] at this
    have hq : ∀ z, x ≠ z → D'.partner x ≠ D'.partner z := fun z hz e =>
      hz (by rw [← D'.partner_partner x, e, D'.partner_partner])
    have hr : ∀ z, D'.isHead z = true → x ≠ D'.partner z := fun z hz e => by
      have := congrArg D'.isHead e
      simp [D'.isHead_partner, hx0, hz] at this
    simp only [ne_eq, Fin.val_eq_val]
    exact ⟨⟨hx'.1, hx'.2, hr a ha, hr b hb⟩, hp a ha, hp b hb, hq a hx'.1, hq b hx'.2⟩
  have hcancel : ∀ x ∈ D'.heads, x ∉ ({a, b} : Finset (Fin (2 * D'.arrows))) →
      D'.crossedTerm x a + D'.crossedTerm x b = 0 ∧
        D'.crossedTerm a x + D'.crossedTerm b x = 0 := fun x hx hx' => by
    obtain ⟨⟨n1, n2, n3, n4⟩, n5, n6, n7, n8⟩ := hne x hx hx'
    have e1 : (D'.partner x < a ∧ a < x ∧ x < D'.partner a) ↔
        (D'.partner x < b ∧ b < x ∧ x < D'.partner b) := by
      simp only [Fin.lt_def]
      rcases hn with hn | hn <;> rcases hn' with hn' | hn' <;> omega
    have e2 : (D'.partner a < x ∧ x < a ∧ a < D'.partner x) ↔
        (D'.partner b < x ∧ x < b ∧ b < D'.partner x) := by
      simp only [Fin.lt_def]
      rcases hn with hn | hn <;> rcases hn' with hn' | hn' <;> omega
    constructor
    · simp only [crossedTerm, e1, hsb]
      split_ifs <;> ring
    · simp only [crossedTerm, e2, hsb]
      split_ifs <;> ring
  rw [crossedSum_restrict D' Finset.sdiff_subset, crossedSum,
    ← Finset.sum_sdiff (s₁ := {a, b}) (s₂ := D'.heads) hsub]
  have hinner : ∀ x ∈ D'.heads, ∑ y ∈ D'.heads, D'.crossedTerm x y =
      ∑ y ∈ D'.heads \ {a, b}, D'.crossedTerm x y := fun x hx => by
    rw [← Finset.sum_sdiff (s₁ := {a, b}) (s₂ := D'.heads) hsub, Finset.sum_pair hab,
      add_eq_left]
    by_cases hx' : x ∈ ({a, b} : Finset (Fin (2 * D'.arrows)))
    · rw [(hself x hx').1, (hself x hx').2, add_zero]
    · exact (hcancel x hx hx').1
  rw [Finset.sum_pair hab, hinner a (hsub (by simp)), hinner b (hsub (by simp)),
    ← Finset.sum_add_distrib,
    Finset.sum_congr rfl fun x hx => hinner x (Finset.sdiff_subset hx)]
  refine (add_eq_left.2 (Finset.sum_eq_zero fun y hy => ?_)).symm
  obtain ⟨hy1, hy2⟩ := Finset.mem_sdiff.1 hy
  exact (hcancel y hy1 hy2).2

/-- The indicator of `p < q < r < s`. -/
def chain (p q r s : ℕ) : ℤ := if p < q ∧ q < r ∧ r < s then 1 else 0

/-- The exchange of the two possible orders leaves the weighted count unchanged, as the weights
are tied to the orientations. -/
theorem weight_eq {ea eb ec o σ p q : ℤ} (hea : ea = 1 ∨ ea = -1) (heb : eb = 1 ∨ eb = -1)
    (ho : o = 1 ∨ o = -1) (hσ : σ = o * ea * eb) :
    ea * ec * ((if σ = -1 then p else 0) + if σ = 1 then q else 0) +
        eb * ec * ((if o = 1 then p else 0) + if o = -1 then q else 0) =
      ea * ec * ((if σ = 1 then p else 0) + if σ = -1 then q else 0) +
        eb * ec * ((if o = -1 then p else 0) + if o = 1 then q else 0) := by
  subst hσ
  rcases hea with rfl | rfl <;> rcases heb with rfl | rfl <;> rcases ho with rfl | rfl <;>
    simp +decide <;> ring

/-- The pairs inside the triangle of a third move: with `A`, `A'` the head and the tail of the
first arrow, `B`, `B'` of the second and `C`, `C'` of the third, whose ends follow each other by
`τ`, `σ` and `o` on the three strands, the count before and after the exchange is the same. -/
theorem triangle_sum {A A' B B' C C' : ℕ} {ea eb ec o σ τ : ℤ}
    (hea : ea = 1 ∨ ea = -1) (heb : eb = 1 ∨ eb = -1)
    (ho : o = 1 ∨ o = -1) (hσ : σ = o * ea * eb) (hσ1 : σ = 1 ∨ σ = -1) (hτ1 : τ = 1 ∨ τ = -1)
    (hT : (B' : ℤ) - A' = τ) (hM : (C' : ℤ) - A = σ)
    (hB : (C : ℤ) - B = o) (hd : A ≠ B ∧ A ≠ C ∧ A' ≠ B ∧ A' ≠ C ∧ B' ≠ B ∧ B' ≠ C ∧
      C' ≠ B ∧ C' ≠ C ∧ A ≠ A' ∧ A ≠ B' ∧ C' ≠ A' ∧ C' ≠ B') :
    ea * eb * (chain B' C C' A' + chain A' C' C B') +
        ea * ec * (chain B' B C' A + chain A C' B B') +
        eb * ec * (chain A' B C A + chain A C B A') =
      ea * eb * (chain A' B A B' + chain B' A B A') +
        ea * ec * (chain A' C A C' + chain C' A C A') +
        eb * ec * (chain B' C B C' + chain C' B C B') := by
  have zero : ∀ {p q r s : ℕ}, ¬ (p < q ∧ q < r ∧ r < s) → chain p q r s = 0 := fun h => if_neg h
  have cond : ∀ {p q r s : ℕ} {P Q : Prop} [Decidable P] [Decidable Q],
      ((p < q ∧ q < r ∧ r < s) ↔ P ∧ Q) →
        chain p q r s = if Q then (if P then 1 else 0) else 0 := by
    intro p q r s P Q _ _ h
    simp only [chain, h, ite_and]
    split_ifs <;> rfl
  rw [zero (p := B') (q := C) (by omega), zero (p := A') (q := C') (by omega),
    zero (p := A') (q := B) (r := A) (s := B') (by omega), zero (p := B') (q := A) (by omega),
    cond (p := B') (q := B) (P := A' < B ∧ B < A) (Q := σ = -1) (by omega),
    cond (p := A) (q := C') (P := A < B ∧ B < A') (Q := σ = 1) (by omega),
    cond (p := A') (q := B) (r := C) (P := A' < B ∧ B < A) (Q := o = 1) (by omega),
    cond (p := A) (q := C) (P := A < B ∧ B < A') (Q := o = -1) (by omega),
    cond (p := A') (q := C) (P := A' < B ∧ B < A) (Q := σ = 1) (by omega),
    cond (p := C') (q := A) (P := A < B ∧ B < A') (Q := σ = -1) (by omega),
    cond (p := B') (q := C) (P := A' < B ∧ B < A) (Q := o = -1) (by omega),
    cond (p := C') (q := B) (P := A < B ∧ B < A') (Q := o = 1) (by omega)]
  have := weight_eq (ec := ec) (p := if A' < B ∧ B < A then (1 : ℤ) else 0)
    (q := if A < B ∧ B < A' then (1 : ℤ) else 0) hea heb ho hσ
  linarith

/-- Two neighbours lie on the same side of every other point. -/
theorem lt_congr_of_neighbours {D : BasedGaussDiagram} {u v q : Fin (2 * D.arrows)}
    (h : u = v ∨ D.Neighbours u v) (hu : q ≠ u) (hv : q ≠ v) :
    (q < u ↔ q < v) ∧ (u < q ↔ v < q) := by
  have := Fin.val_ne_of_ne hu
  have := Fin.val_ne_of_ne hv
  rcases h with rfl | h
  · exact ⟨Iff.rfl, Iff.rfl⟩
  simp only [Fin.lt_def]
  rcases h with h | h <;> omega

/-- The third move keeps the count: outside the triangle no order changes. -/
theorem crossedSum_eq_of_isOmega3 {D D' : BasedGaussDiagram} (h : IsOmega3 D D') :
    crossedSum D = crossedSum D' := by
  obtain ⟨a, b, c, o, hab, hac, hbc, ha, hb, hc, h1, h2, h3, rfl⟩ := h
  obtain ⟨π, hπ⟩ : ∃ π, π = Equiv.swap (D.partner a) (D.partner b) *
      Equiv.swap a (D.partner c) * Equiv.swap b c := ⟨_, rfl⟩
  rw [← hπ]
  have hinj : ∀ {y z : Fin (2 * D.arrows)}, y ≠ z → D.partner y ≠ D.partner z :=
    fun {y z} hyz h => hyz (by rw [← D.partner_partner y, h, D.partner_partner])
  have hhead : ∀ {y z}, D.isHead y = true → D.isHead z = true → y ≠ D.partner z :=
    fun {y z} hy hz h => by
      rw [h, D.isHead_partner, hz] at hy
      exact absurd hy (by simp)
  have happ : ∀ x, π x = Equiv.swap (D.partner a) (D.partner b)
      (Equiv.swap a (D.partner c) (Equiv.swap b c x)) := fun x => by rw [hπ]; rfl
  have ea : π a = D.partner c := by
    rw [happ, Equiv.swap_apply_of_ne_of_ne hab hac, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne (hinj hac.symm) (hinj hbc.symm)]
  have epa : π (D.partner a) = D.partner b := by
    rw [happ, Equiv.swap_apply_of_ne_of_ne (hhead hb ha).symm (hhead hc ha).symm,
      Equiv.swap_apply_of_ne_of_ne (hhead ha ha).symm (hinj hac), Equiv.swap_apply_left]
  have eb : π b = c := by
    rw [happ, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hac.symm (hhead hc hc),
      Equiv.swap_apply_of_ne_of_ne (hhead hc ha) (hhead hc hb)]
  have epb : π (D.partner b) = D.partner a := by
    rw [happ, Equiv.swap_apply_of_ne_of_ne (hhead hb hb).symm (hhead hc hb).symm,
      Equiv.swap_apply_of_ne_of_ne (hhead ha hb).symm (hinj hbc), Equiv.swap_apply_right]
  have ec : π c = b := by
    rw [happ, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hab.symm (hhead hb hc),
      Equiv.swap_apply_of_ne_of_ne (hhead hb ha) (hhead hb hb)]
  have epc : π (D.partner c) = a := by
    rw [happ, Equiv.swap_apply_of_ne_of_ne (hhead hb hc).symm (hhead hc hc).symm,
      Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (hhead ha ha) (hhead ha hb)]
  have hfix : ∀ x, D.isHead x = true → x ≠ a → x ≠ b → x ≠ c →
      π x = x ∧ π (D.partner x) = D.partner x := fun x hx e1 e2 e3 => by
    refine ⟨?_, ?_⟩
    · rw [happ, Equiv.swap_apply_of_ne_of_ne e2 e3, Equiv.swap_apply_of_ne_of_ne e1 (hhead hx hc),
        Equiv.swap_apply_of_ne_of_ne (hhead hx ha) (hhead hx hb)]
    · rw [happ, Equiv.swap_apply_of_ne_of_ne (hhead hb hx).symm (hhead hc hx).symm,
        Equiv.swap_apply_of_ne_of_ne (hhead ha hx).symm (hinj e3),
        Equiv.swap_apply_of_ne_of_ne (hinj e1) (hinj e2)]
  have hsymm : ∀ x, D.isHead x = true → π.symm x = π x ∧
      π.symm (D.partner x) = π (D.partner x) := fun x hx => by
    rw [Equiv.symm_apply_eq, Equiv.symm_apply_eq]
    by_cases e1 : x = a
    · subst e1; rw [ea, epc, epa, epb]; exact ⟨rfl, rfl⟩
    by_cases e2 : x = b
    · subst e2; rw [eb, ec, epb, epa]; exact ⟨rfl, rfl⟩
    by_cases e3 : x = c
    · subst e3; rw [ec, eb, epc, ea]; exact ⟨rfl, rfl⟩
    obtain ⟨f1, f2⟩ := hfix x hx e1 e2 e3
    rw [f1, f1, f2, f2]; exact ⟨rfl, rfl⟩
  let g : Fin (2 * D.arrows) → Fin (2 * D.arrows) → ℤ := fun x y =>
    if π (D.partner x) < π y ∧ π y < π x ∧ π x < π (D.partner y) then
      (D.sign x : ℤ) * D.sign y else 0
  have hsum : crossedSum (D.permute π) = ∑ x ∈ D.heads, ∑ y ∈ D.heads, g x y := by
    have hbij : ∀ f : Fin (2 * D.arrows) → ℤ,
        ∑ i ∈ (D.permute π).heads, f i = ∑ x ∈ D.heads, f (π.symm x) := fun f => by
      refine Finset.sum_bij' (fun i _ => π i) (fun x _ => π.symm x) (fun i hi => ?_)
        (fun x hx => ?_) (fun i _ => π.symm_apply_apply i) (fun x _ => π.apply_symm_apply x)
        (fun i _ => congrArg f (π.symm_apply_apply i).symm)
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hi).2⟩
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
          (congrArg D.isHead (π.apply_symm_apply x)).trans (Finset.mem_filter.1 hx).2⟩
    refine (hbij _).trans (Finset.sum_congr rfl fun x hx => ?_)
    refine (hbij _).trans (Finset.sum_congr rfl fun y hy => ?_)
    have hx0 : D.isHead x = true := by simpa [heads] using hx
    have hy0 : D.isHead y = true := by simpa [heads] using hy
    obtain ⟨f1, f2⟩ := hsymm x hx0
    obtain ⟨f3, f4⟩ := hsymm y hy0
    change (if π.symm (D.partner (π (π.symm x))) < π.symm y ∧ π.symm y < π.symm x ∧
        π.symm x < π.symm (D.partner (π (π.symm y)))
      then (D.sign (π (π.symm x)) : ℤ) * D.sign (π (π.symm y)) else 0) = g x y
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, f1, f2, f3, f4]
  rw [hsum, crossedSum, ← sub_eq_zero, ← Finset.sum_sub_distrib]
  simp only [← Finset.sum_sub_distrib]
  have u1 : (D.sign a : ℤ) = 1 ∨ (D.sign a : ℤ) = -1 := by
    rcases Int.units_eq_one_or (D.sign a) with e | e <;> simp [e]
  have u2 : (D.sign b : ℤ) = 1 ∨ (D.sign b : ℤ) = -1 := by
    rcases Int.units_eq_one_or (D.sign b) with e | e <;> simp [e]
  have u3 : (D.sign c : ℤ) = 1 ∨ (D.sign c : ℤ) = -1 := by
    rcases Int.units_eq_one_or (D.sign c) with e | e <;> simp [e]
  have u4 : (o : ℤ) = 1 ∨ (o : ℤ) = -1 := by
    rcases Int.units_eq_one_or o with e | e <;> simp [e]
  push_cast at h1 h2
  have vT : ((D.partner b : ℕ) : ℤ) - (D.partner a : ℕ) = 1 ∨
      ((D.partner b : ℕ) : ℤ) - (D.partner a : ℕ) = -1 := by
    rw [h1]; rcases u4 with e | e <;> rcases u1 with e' | e' <;> rcases u3 with e'' | e'' <;>
      simp [e, e', e'']
  have vM : ((D.partner c : ℕ) : ℤ) - (a : ℕ) = 1 ∨ ((D.partner c : ℕ) : ℤ) - (a : ℕ) = -1 := by
    rw [h2]; rcases u4 with e | e <;> rcases u1 with e' | e' <;> rcases u2 with e'' | e'' <;>
      simp [e, e', e'']
  have vB : ((c : ℕ) : ℤ) - (b : ℕ) = 1 ∨ ((c : ℕ) : ℤ) - (b : ℕ) = -1 := by rw [h3]; exact u4
  have hstep : ∀ y, D.isHead y = true → (y = π y ∨ D.Neighbours y (π y)) ∧
      (D.partner y = π (D.partner y) ∨ D.Neighbours (D.partner y) (π (D.partner y))) := by
    intro y hy
    have hn : ∀ {u v : Fin (2 * D.arrows)}, ((v : ℕ) : ℤ) - (u : ℕ) = 1 ∨
        ((v : ℕ) : ℤ) - (u : ℕ) = -1 → D.Neighbours u v ∧ D.Neighbours v u := fun {u v} h => by
      unfold Neighbours
      omega
    by_cases e1 : y = a
    · subst e1; rw [ea, epa]; exact ⟨Or.inr (hn vM).1, Or.inr (hn vT).1⟩
    by_cases e2 : y = b
    · subst e2; rw [eb, epb]; exact ⟨Or.inr (hn vB).1, Or.inr (hn vT).2⟩
    by_cases e3 : y = c
    · subst e3; rw [ec, epc]; exact ⟨Or.inr (hn vB).2, Or.inr (hn vM).2⟩
    obtain ⟨g1, g2⟩ := hfix y hy e1 e2 e3
    exact ⟨Or.inl g1.symm, Or.inl g2.symm⟩
  have hout : ∀ x ∈ D.heads, x ∉ ({a, b, c} : Finset (Fin (2 * D.arrows))) → ∀ y ∈ D.heads,
      D.crossedTerm x y - g x y = 0 ∧ D.crossedTerm y x - g y x = 0 := by
    intro x hx hx' y hy
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx'
    have hxb : D.isHead x = true := by simpa [heads] using hx
    have hyb : D.isHead y = true := by simpa [heads] using hy
    obtain ⟨f1, f2⟩ := hfix x hxb hx'.1 hx'.2.1 hx'.2.2
    rcases eq_or_ne x y with rfl | hxy
    · simp [crossedTerm, g, f1, f2]
    obtain ⟨s1, s2⟩ := hstep y hyb
    have other : ∀ {q p}, π q = q → q ≠ p → q ≠ π p := fun {q p} hq hne e =>
      hne (π.injective (hq.trans e))
    have c1 := lt_congr_of_neighbours s1 hxy (other f1 hxy)
    have c2 := lt_congr_of_neighbours s2 (hhead hxb hyb) (other f1 (hhead hxb hyb))
    have c3 := lt_congr_of_neighbours s1 (hhead hyb hxb).symm (other f2 (hhead hyb hxb).symm)
    constructor
    · simp only [crossedTerm, g, f1, f2, c1.2, c2.1, c3.1, sub_self]
    · simp only [crossedTerm, g, f1, f2, c1.1, c2.2, c3.2, sub_self]
  have hsub : ({a, b, c} : Finset (Fin (2 * D.arrows))) ⊆ D.heads := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hb⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩
  rw [← Finset.sum_subset hsub fun x hx hx' => Finset.sum_eq_zero fun y hy =>
    (hout x hx hx' y hy).1]
  rw [Finset.sum_congr rfl fun x hx => (Finset.sum_subset hsub fun y hy hy' =>
    (hout y hy hy' x (hsub hx)).2).symm]
  have hself : ∀ x, D.crossedTerm x x - g x x = 0 := fun x => by
    simp [crossedTerm, g]
  have n : a ∉ ({b, c} : Finset (Fin (2 * D.arrows))) := by simp [hab, hac]
  simp only [Finset.sum_insert n, Finset.sum_pair hbc, hself]
  have key := triangle_sum (A := a) (A' := D.partner a) (B := b) (B' := D.partner b) (C := c)
    (C' := D.partner c) (ec := (D.sign c : ℤ)) (o := (o : ℤ))
    (σ := (o : ℤ) * D.sign a * D.sign b) (τ := (o : ℤ) * D.sign a * D.sign c) u1 u2 u4 rfl
    (h2 ▸ vM) (h1 ▸ vT) h1 h2 h3
    ⟨Fin.val_ne_of_ne hab, Fin.val_ne_of_ne hac, Fin.val_ne_of_ne (hhead hb ha).symm,
      Fin.val_ne_of_ne (hhead hc ha).symm, Fin.val_ne_of_ne (hhead hb hb).symm,
      Fin.val_ne_of_ne (hhead hc hb).symm, Fin.val_ne_of_ne (hhead hb hc).symm,
      Fin.val_ne_of_ne (hhead hc hc).symm, Fin.val_ne_of_ne (hhead ha ha),
      Fin.val_ne_of_ne (hhead ha hb), Fin.val_ne_of_ne (hinj hac.symm),
      Fin.val_ne_of_ne (hinj hbc.symm)⟩
  have hg : ∀ (p q r s : Fin (2 * D.arrows)) (e : ℤ),
      (if p < q ∧ q < r ∧ r < s then e else 0) = e * chain p q r s := fun p q r s e => by
    rw [chain, mul_ite, mul_one, mul_zero]
    rfl
  simp only [crossedTerm, g, ea, eb, ec, epa, epb, epc, hg]
  linear_combination -key

/-- The count is unchanged by every move. -/
theorem crossedSum_eq_of_isMove {D D' : BasedGaussDiagram} (h : IsReidemeisterMove D D') :
    crossedSum D = crossedSum D' := by
  rcases h with h | h | h
  · exact crossedSum_eq_of_isOmega1 h
  · exact crossedSum_eq_of_isOmega2 h
  · exact crossedSum_eq_of_isOmega3 h

end BasedGaussDiagram

namespace Virtual.VirtualLongKnot

/-- The signed count of crossed pairs, as a function of long virtual knots. -/
def crossedInvariant : VirtualLongKnot → ℤ :=
  Quot.lift BasedGaussDiagram.crossedSum fun _ _ h => BasedGaussDiagram.crossedSum_eq_of_isMove h

/-- The invariant of the knot of a diagram is the count in the diagram. -/
theorem crossedInvariant_ofDiagram (D : BasedGaussDiagram) :
    crossedInvariant (ofDiagram D) = D.crossedSum :=
  rfl

end Virtual.VirtualLongKnot
