/-
Configurations of bands with junctions: gluing and the elementary windows.
-/
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring

/-!
# Configurations of bands

A configuration has closed bands and the same number of junctions, indexed by `κ`, and one open
piece for each `a : Fin n`, of rank `3 a`, which runs from `start a` to the right end.  Every band
has a rank and a class in `ℤⁿ`; the junctions come first.  The form of the configuration is the
sum of the crossings of the bands, from higher to lower rank, times the products of the classes.

A window is a configuration in which the pieces that start at `0` are continued from the left.
Gluing a window to the right of a configuration adds the forms.

## Main results

* `Burau.BandConfig.IsGood.glue`, `Burau.BandConfig.form_glue`: gluing.
-/

open scoped Matrix

namespace Burau

/-- The crossing `χ(h') - χ(l')` for the indicator `χ` of `[l, h)`. -/
def intervalCrossing (l h l' h' : ℕ) : ℤ :=
  (if l ≤ h' ∧ h' < h then 1 else 0) - if l ≤ l' ∧ l' < h then 1 else 0

/-- A configuration of bands. -/
structure BandConfig (n : ℕ) (κ : Type) where
  /-- The right end. -/
  bound : ℕ
  /-- The ranks of the closed bands. -/
  rank : κ → ℕ
  /-- The left ends of the closed bands. -/
  lo : κ → ℕ
  /-- The right ends of the closed bands. -/
  hi : κ → ℕ
  /-- The classes of the closed bands. -/
  val : κ → Fin n → ℤ
  /-- The left ends of the junctions. -/
  flo : κ → ℕ
  /-- The right ends of the junctions. -/
  fhi : κ → ℕ
  /-- The left ends of the open pieces. -/
  start : Fin n → ℕ

namespace BandConfig

variable {n : ℕ} {κ μ : Type} (c : BandConfig n κ) (w : BandConfig n μ)

/-- The ranks of all bands. -/
def allRank : κ ⊕ Fin n → ℕ := Sum.elim c.rank fun a => 3 * a.val

/-- The left ends of all bands. -/
def allLo : κ ⊕ Fin n → ℕ := Sum.elim c.lo c.start

/-- The right ends of all bands. -/
def allHi : κ ⊕ Fin n → ℕ := Sum.elim c.hi fun a => c.bound + a.val

/-- The classes of all bands. -/
def allVal : κ ⊕ Fin n → Fin n → ℤ := Sum.elim c.val fun a => Pi.single a 1

/-- The crossing of two bands. -/
def cross (p q : κ ⊕ Fin n) : ℤ :=
  intervalCrossing (c.allLo p) (c.allHi p) (c.allLo q) (c.allHi q)

/-- The crossing of a band and a junction. -/
def fcross (p : κ ⊕ Fin n) (f : κ) : ℤ :=
  intervalCrossing (c.allLo p) (c.allHi p) (c.flo f) (c.fhi f)

/-- The form of a configuration. -/
def form [Fintype κ] : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun a b => ∑ p, ∑ q,
    if c.allRank q < c.allRank p then c.allVal p a * c.allVal q b * c.cross p q else 0

/-- The conditions on a configuration: its intervals, no crossings between bands of equal rank
and between junctions, classes without crossing with the junctions, and unimodular crossings of
the closed bands with the junctions. -/
structure IsGood [Fintype κ] [DecidableEq κ] : Prop where
  lo_lt_hi : ∀ i, c.lo i < c.hi i
  hi_lt : ∀ i, c.hi i < c.bound
  flo_lt_fhi : ∀ f, c.flo f < c.fhi f
  fhi_lt : ∀ f, c.fhi f < c.bound
  start_lt : ∀ a, c.start a < c.bound
  tie : ∀ p q, p ≠ q → c.allRank p = c.allRank q → c.cross p q = 0
  junction : ∀ f g, f ≠ g → intervalCrossing (c.flo f) (c.fhi f) (c.flo g) (c.fhi g) = 0
  kernel : ∀ f a, ∑ p, c.allVal p a * c.fcross p f = 0
  det : IsUnit (Matrix.of fun i f => c.fcross (Sum.inl i) f).det

/-- The conditions on a window: the pieces from the left are the bands `car a`. -/
structure IsWindow (car : Fin n → μ ⊕ Fin n) (own : μ ⊕ Fin n → Fin n) : Prop where
  lo_car : ∀ a, w.allLo (car a) = 0
  rank_car : ∀ a, w.allRank (car a) = 3 * a.val
  val_car : ∀ a, w.allVal (car a) = Pi.single a 1
  car_own : ∀ j, w.allLo j = 0 → car (own j) = j
  flo_pos : ∀ f, 0 < w.flo f

/-- A window glued to the right of a configuration. -/
def glue (own : μ ⊕ Fin n → Fin n) : BandConfig n (κ ⊕ μ) where
  bound := c.bound + w.bound
  rank := Sum.elim c.rank w.rank
  lo := Sum.elim c.lo fun j =>
    if w.lo j = 0 then c.start (own (Sum.inl j)) else c.bound + w.lo j
  hi := Sum.elim c.hi fun j => c.bound + w.hi j
  val := Sum.elim c.val w.val
  flo := Sum.elim c.flo fun f => c.bound + w.flo f
  fhi := Sum.elim c.fhi fun f => c.bound + w.fhi f
  start a := if w.start a = 0 then c.start (own (Sum.inr a)) else c.bound + w.start a

variable {c w} {car : Fin n → μ ⊕ Fin n} {own : μ ⊕ Fin n → Fin n}

/-- The bands of the glued configuration: those of the configuration and those of the window. -/
def glueEquiv : (κ ⊕ μ) ⊕ Fin n ≃ κ ⊕ (μ ⊕ Fin n) := Equiv.sumAssoc κ μ (Fin n)

/-- Gluing a window keeps the ranks of the bands of the configuration. -/
theorem allRank_glue_symm_inl (i : κ) :
    (c.glue w own).allRank (glueEquiv.symm (Sum.inl i)) = c.allRank (Sum.inl i) := rfl

/-- In a glued configuration the bands of the window keep their ranks. -/
theorem allRank_glue_symm_inr (j : μ ⊕ Fin n) :
    (c.glue w own).allRank (glueEquiv.symm (Sum.inr j)) = w.allRank j := by
  cases j <;> rfl

/-- Gluing a window keeps the classes of the bands of the configuration. -/
theorem allVal_glue_symm_inl (i : κ) :
    (c.glue w own).allVal (glueEquiv.symm (Sum.inl i)) = c.allVal (Sum.inl i) := rfl

/-- In a glued configuration the bands of the window keep their classes. -/
theorem allVal_glue_symm_inr (j : μ ⊕ Fin n) :
    (c.glue w own).allVal (glueEquiv.symm (Sum.inr j)) = w.allVal j := by
  cases j <;> rfl

/-- A band of the glued window starts at the start of its owner or shifted past the bound. -/
theorem allLo_glue_symm_inr (j : μ ⊕ Fin n) :
    (c.glue w own).allLo (glueEquiv.symm (Sum.inr j)) =
      if w.allLo j = 0 then c.start (own j) else c.bound + w.allLo j := by
  cases j <;> rfl

/-- A band of the glued window ends at its end shifted past the bound. -/
theorem allHi_glue_symm_inr (j : μ ⊕ Fin n) :
    (c.glue w own).allHi (glueEquiv.symm (Sum.inr j)) = c.bound + w.allHi j := by
  cases j <;> simp [glue, glueEquiv, allHi, Nat.add_assoc]

variable [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]

/-- In a good configuration every band starts before it ends. -/
theorem IsGood.allLo_lt_allHi (hc : c.IsGood) : ∀ p, c.allLo p < c.allHi p
  | Sum.inl i => hc.lo_lt_hi i
  | Sum.inr a => Nat.lt_add_right _ (hc.start_lt a)

omit [Fintype μ] [DecidableEq μ] in
/-- In a window the carrier of `a` is owned by `a`. -/
theorem IsWindow.own_car (hw : w.IsWindow car own) (a : Fin n) : own (car a) = a := by
  have h := hw.car_own (car a) (hw.lo_car a)
  have h2 := congrArg w.allRank h
  rw [hw.rank_car, hw.rank_car] at h2
  exact Fin.ext (by omega)

omit [DecidableEq μ] in
/-- The sum over the pieces from the left is the sum over their owners. -/
theorem IsWindow.sum_eq (hw : w.IsWindow car own) {M : Type*} [AddCommMonoid M]
    (F : μ ⊕ Fin n → M) : (∑ j, if w.allLo j = 0 then F j else 0) = ∑ a, F (car a) := by
  rw [← Finset.sum_filter]
  refine (Finset.sum_bij' (fun a _ => car a) (fun j _ => own j) ?_ ?_ ?_ ?_ ?_).symm
  · intro a _; simp [hw.lo_car]
  · intro j _; simp
  · intro a _; exact hw.own_car a
  · intro j hj; exact hw.car_own j (by simpa using hj)
  · intro a _; rfl

/-- The crossing of two bands of a window in the glued configuration. -/
theorem cross_glue_inr (hc : c.IsGood) (hwg : w.IsGood) (hw : w.IsWindow car own)
    (i j : μ ⊕ Fin n) (hr : w.allRank j ≤ w.allRank i) (hij : i ≠ j) :
    (c.glue w own).cross (glueEquiv.symm (Sum.inr i)) (glueEquiv.symm (Sum.inr j)) =
      w.cross i j + if w.allLo i = 0 ∧ w.allLo j = 0 then
        c.cross (Sum.inr (own i)) (Sum.inr (own j)) else 0 := by
  have h1 := hwg.allLo_lt_allHi i
  have h2 := hwg.allLo_lt_allHi j
  have h3 := hc.start_lt (own i)
  have h4 := hc.start_lt (own j)
  have hlt : w.allLo i = 0 → w.allLo j = 0 → (own j).val < (own i).val := by
    intro hi hj
    rcases hr.lt_or_eq with h | h <;>
    · rw [← hw.car_own i hi, ← hw.car_own j hj, hw.rank_car, hw.rank_car] at h
      first
        | omega
        | exact absurd (by rw [← hw.car_own i hi, ← hw.car_own j hj, Fin.ext (show
            (own j).val = (own i).val by omega)]) hij
  rw [cross, allLo_glue_symm_inr, allHi_glue_symm_inr, allLo_glue_symm_inr, allHi_glue_symm_inr]
  have eLo : ∀ a, c.allLo (Sum.inr a) = c.start a := fun _ => rfl
  have eHi : ∀ a, c.allHi (Sum.inr a) = c.bound + a.val := fun _ => rfl
  simp only [cross, intervalCrossing, eLo, eHi]
  by_cases hi : w.allLo i = 0 <;> by_cases hj : w.allLo j = 0
  · have := hlt hi hj
    simp only [hi, hj, if_true, and_self]
    split_ifs <;> omega
  all_goals
    simp only [hi, hj, if_false, if_true, and_false, false_and, add_zero]
    split_ifs <;> omega

omit [Fintype μ] [DecidableEq μ] in
/-- The crossing of a band of the configuration and one of a window. -/
theorem cross_glue_inl_inr (hc : c.IsGood) (i : κ) (j : μ ⊕ Fin n) :
    (c.glue w own).cross (glueEquiv.symm (Sum.inl i)) (glueEquiv.symm (Sum.inr j)) =
      if w.allLo j = 0 then c.cross (Sum.inl i) (Sum.inr (own j)) else 0 := by
  have h1 := hc.hi_lt i
  rw [cross, allLo_glue_symm_inr, allHi_glue_symm_inr]
  have e1 : (c.glue w own).allLo (glueEquiv.symm (Sum.inl i)) = c.lo i := rfl
  have e2 : (c.glue w own).allHi (glueEquiv.symm (Sum.inl i)) = c.hi i := rfl
  have e3 : ∀ a, c.allLo (Sum.inr a) = c.start a := fun _ => rfl
  have e4 : ∀ a, c.allHi (Sum.inr a) = c.bound + a.val := fun _ => rfl
  have e5 : c.allLo (Sum.inl i) = c.lo i := rfl
  have e6 : c.allHi (Sum.inl i) = c.hi i := rfl
  simp only [cross, intervalCrossing, e1, e2, e3, e4, e5, e6]
  by_cases hj : w.allLo j = 0 <;> simp only [hj, if_true, if_false] <;>
    split_ifs <;> omega

omit [Fintype μ] [DecidableEq μ] in
/-- The crossing of a band of a window and one of the configuration. -/
theorem crossing_glue_inr_of_lt (hc : c.IsGood) (j : μ ⊕ Fin n) {l h : ℕ} (hl : l < c.bound)
    (hh : h < c.bound) :
    intervalCrossing ((c.glue w own).allLo (glueEquiv.symm (Sum.inr j)))
        ((c.glue w own).allHi (glueEquiv.symm (Sum.inr j))) l h =
      if w.allLo j = 0 then
        intervalCrossing (c.start (own j)) (c.bound + (own j).val) l h else 0 := by
  have := hc.start_lt (own j)
  rw [allLo_glue_symm_inr, allHi_glue_symm_inr]
  by_cases hj : w.allLo j = 0 <;> simp only [hj, if_true, if_false, intervalCrossing] <;>
    split_ifs <;> omega

/-- Gluing adds the forms. -/
theorem form_glue (hc : c.IsGood) (hwg : w.IsGood) (hw : w.IsWindow car own) :
    (c.glue w own).form = c.form + w.form := by
  ext a b
  simp only [form, Matrix.of_apply, Matrix.add_apply]
  rw [← glueEquiv.symm.sum_comp]
  simp only [← glueEquiv.symm.sum_comp (fun q => if (c.glue w own).allRank q < _ then _ else _),
    Fintype.sum_sum_type (α₁ := κ) (α₂ := μ ⊕ Fin n), allRank_glue_symm_inl,
    allRank_glue_symm_inr, allVal_glue_symm_inl, allVal_glue_symm_inr, cross_glue_inl_inr hc]
  rw [Fintype.sum_sum_type (α₁ := κ) (α₂ := Fin n)]
  simp only [Fintype.sum_sum_type (α₁ := κ) (α₂ := Fin n), Finset.sum_add_distrib]
  have e1 : ∀ i k : κ, (c.glue w own).cross (glueEquiv.symm (Sum.inl i))
      (glueEquiv.symm (Sum.inl k)) = c.cross (Sum.inl i) (Sum.inl k) := fun _ _ => rfl
  have hr : ∀ d : Fin n, c.allRank (Sum.inr d) = 3 * d.val := fun _ => rfl
  have hv : ∀ d : Fin n, c.allVal (Sum.inr d) = Pi.single d 1 := fun _ => rfl
  have e2 : ∀ i : κ, (∑ j, if w.allRank j < c.allRank (Sum.inl i) then
      c.allVal (Sum.inl i) a * w.allVal j b *
        (if w.allLo j = 0 then c.cross (Sum.inl i) (Sum.inr (own j)) else 0) else 0) =
      ∑ d, if c.allRank (Sum.inr d) < c.allRank (Sum.inl i) then
        c.allVal (Sum.inl i) a * c.allVal (Sum.inr d) b * c.cross (Sum.inl i) (Sum.inr d)
        else 0 := by
    intro i
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) ((hw.sum_eq fun j =>
      if w.allRank j < c.allRank (Sum.inl i) then c.allVal (Sum.inl i) a * w.allVal j b *
        c.cross (Sum.inl i) (Sum.inr (own j)) else 0).trans ?_)
    · by_cases hj : w.allLo j = 0 <;> simp [hj]
    · exact Finset.sum_congr rfl fun d _ => by rw [hw.rank_car, hw.val_car, hw.own_car, hr, hv]
  have e3 : ∀ k : κ, (∑ i, if c.allRank (Sum.inl k) < w.allRank i then
      w.allVal i a * c.allVal (Sum.inl k) b *
        (c.glue w own).cross (glueEquiv.symm (Sum.inr i)) (glueEquiv.symm (Sum.inl k)) else 0) =
      ∑ d, if c.allRank (Sum.inl k) < c.allRank (Sum.inr d) then
        c.allVal (Sum.inr d) a * c.allVal (Sum.inl k) b * c.cross (Sum.inr d) (Sum.inl k)
        else 0 := by
    intro k
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) ((hw.sum_eq fun i =>
      if c.allRank (Sum.inl k) < w.allRank i then w.allVal i a * c.allVal (Sum.inl k) b *
        c.cross (Sum.inr (own i)) (Sum.inl k) else 0).trans ?_)
    · rw [show (c.glue w own).cross (glueEquiv.symm (Sum.inr i)) (glueEquiv.symm (Sum.inl k)) =
          if w.allLo i = 0 then c.cross (Sum.inr (own i)) (Sum.inl k) else 0 from
        crossing_glue_inr_of_lt hc i ((hc.lo_lt_hi k).trans (hc.hi_lt k)) (hc.hi_lt k)]
      by_cases hi : w.allLo i = 0 <;> simp [hi]
    · exact Finset.sum_congr rfl fun d _ => by rw [hw.rank_car, hw.val_car, hw.own_car, hr, hv]
  have e4 : (∑ i, ∑ j, if w.allRank j < w.allRank i then w.allVal i a * w.allVal j b *
      (c.glue w own).cross (glueEquiv.symm (Sum.inr i)) (glueEquiv.symm (Sum.inr j)) else 0) =
      (∑ i, ∑ j, if w.allRank j < w.allRank i then
        w.allVal i a * w.allVal j b * w.cross i j else 0) +
      ∑ d, ∑ e, if c.allRank (Sum.inr e) < c.allRank (Sum.inr d) then
        c.allVal (Sum.inr d) a * c.allVal (Sum.inr e) b * c.cross (Sum.inr d) (Sum.inr e)
        else 0 := by
    have hterm : ∀ i j, (if w.allRank j < w.allRank i then w.allVal i a * w.allVal j b *
        (c.glue w own).cross (glueEquiv.symm (Sum.inr i)) (glueEquiv.symm (Sum.inr j)) else 0) =
        (if w.allRank j < w.allRank i then w.allVal i a * w.allVal j b * w.cross i j else 0) +
          if w.allLo i = 0 then (if w.allLo j = 0 then (if w.allRank j < w.allRank i then
            w.allVal i a * w.allVal j b * c.cross (Sum.inr (own i)) (Sum.inr (own j))
            else 0) else 0) else 0 := by
      intro i j
      by_cases h : w.allRank j < w.allRank i
      · rw [if_pos h, if_pos h, if_pos h, cross_glue_inr hc hwg hw i j h.le
          (fun e => h.ne (by rw [e]))]
        by_cases hi : w.allLo i = 0 <;> by_cases hj : w.allLo j = 0 <;> simp [hi, hj] <;> ring
      · simp [h]
    simp only [hterm, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm]
    simp only [hw.sum_eq]
    rw [Finset.sum_comm]
    simp only [hw.sum_eq, hw.rank_car, hw.val_car, hw.own_car, hr, hv]
  simp only [e1, e2]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (μ ⊕ Fin n))) (t := (Finset.univ : Finset κ))]
  simp only [e3]
  rw [Finset.sum_comm (s := (Finset.univ : Finset κ)) (t := (Finset.univ : Finset (Fin n)))
    (f := fun k d => if c.allRank (Sum.inl k) < c.allRank (Sum.inr d) then _ else _), e4]
  ring

/-- Gluing a window to a good configuration gives a good configuration. -/
theorem IsGood.glue (hc : c.IsGood) (hwg : w.IsGood) (hw : w.IsWindow car own) :
    (c.glue w own).IsGood where
  lo_lt_hi := by
    rintro (i | j)
    · exact hc.lo_lt_hi i
    · have := hwg.lo_lt_hi j
      have := hc.start_lt (own (Sum.inl j))
      simp only [BandConfig.glue, Sum.elim_inr]
      split_ifs <;> omega
  hi_lt := by
    rintro (i | j)
    · exact Nat.lt_add_right _ (hc.hi_lt i)
    · exact Nat.add_lt_add_left (hwg.hi_lt j) _
  flo_lt_fhi := by
    rintro (f | f)
    · exact hc.flo_lt_fhi f
    · exact Nat.add_lt_add_left (hwg.flo_lt_fhi f) _
  fhi_lt := by
    rintro (f | f)
    · exact Nat.lt_add_right _ (hc.fhi_lt f)
    · exact Nat.add_lt_add_left (hwg.fhi_lt f) _
  start_lt a := by
    have := hwg.start_lt a
    have := hc.start_lt (own (Sum.inr a))
    simp only [BandConfig.glue]
    split_ifs <;> omega
  tie := by
    intro p q
    obtain ⟨p, rfl⟩ := glueEquiv.symm.surjective p
    obtain ⟨q, rfl⟩ := glueEquiv.symm.surjective q
    rcases p with i | i <;> rcases q with k | k <;> intro hne hr <;>
      simp only [allRank_glue_symm_inl, allRank_glue_symm_inr] at hr
    · exact hc.tie (Sum.inl i) (Sum.inl k) (fun e => hne (by rw [Sum.inl.inj e])) hr
    · rw [cross_glue_inl_inr hc]
      split_ifs with hk
      · refine hc.tie _ _ Sum.inl_ne_inr ?_
        rw [hr, ← hw.car_own k hk, hw.rank_car, hw.own_car]
        rfl
      · rfl
    · rw [show (c.glue w own).cross (glueEquiv.symm (Sum.inr i)) (glueEquiv.symm (Sum.inl k)) =
          if w.allLo i = 0 then c.cross (Sum.inr (own i)) (Sum.inl k) else 0 from
        crossing_glue_inr_of_lt hc i ((hc.lo_lt_hi k).trans (hc.hi_lt k)) (hc.hi_lt k)]
      split_ifs with hi
      · refine hc.tie _ _ Sum.inr_ne_inl ?_
        rw [← hr, ← hw.car_own i hi, hw.rank_car, hw.own_car]
        rfl
      · rfl
    · have hik : i ≠ k := fun e => hne (by rw [e])
      rw [cross_glue_inr hc hwg hw i k hr.ge hik, hwg.tie i k hik hr, if_neg, add_zero]
      rintro ⟨hi, hk⟩
      rw [← hw.car_own i hi, ← hw.car_own k hk, hw.rank_car, hw.rank_car] at hr
      exact hik (by rw [← hw.car_own i hi, ← hw.car_own k hk, Fin.ext (show
        (own i).val = (own k).val by omega)])
  junction := by
    rintro (f | f) (g | g) hne
    · exact hc.junction f g fun e => hne (by rw [e])
    · have := hc.fhi_lt f
      simp only [intervalCrossing, BandConfig.glue, Sum.elim_inl, Sum.elim_inr]
      split_ifs <;> omega
    · have := hc.fhi_lt g
      have := hc.flo_lt_fhi g
      simp only [intervalCrossing, BandConfig.glue, Sum.elim_inl, Sum.elim_inr]
      split_ifs <;> omega
    · have := hwg.junction f g fun e => hne (by rw [e])
      simp only [intervalCrossing, BandConfig.glue, Sum.elim_inr] at this ⊢
      simpa using this
  kernel := by
    intro f a
    rw [← glueEquiv.symm.sum_comp, Fintype.sum_sum_type]
    simp only [allVal_glue_symm_inl, allVal_glue_symm_inr]
    rcases f with f | f
    · refine Eq.trans ?_ ((Fintype.sum_sum_type _).symm.trans (hc.kernel f a))
      congr 1
      refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_)
        ((hw.sum_eq fun j => w.allVal j a * c.fcross (Sum.inr (own j)) f).trans ?_)
      · rw [show (c.glue w own).fcross (glueEquiv.symm (Sum.inr j)) (Sum.inl f) =
            if w.allLo j = 0 then c.fcross (Sum.inr (own j)) f else 0 from
          crossing_glue_inr_of_lt hc j ((hc.flo_lt_fhi f).trans (hc.fhi_lt f)) (hc.fhi_lt f)]
        by_cases hj : w.allLo j = 0 <;> simp [hj]
      · exact Finset.sum_congr rfl fun d _ => by rw [hw.val_car, hw.own_car]; rfl
    · rw [Finset.sum_eq_zero fun i _ => ?_, zero_add]
      · refine Eq.trans (Finset.sum_congr rfl fun j _ => congrArg (w.allVal j a * ·) ?_)
          (hwg.kernel f a)
        have h1 := hw.flo_pos f
        have h2 := hc.start_lt (own j)
        have h3 := hwg.flo_lt_fhi f
        rw [fcross, allLo_glue_symm_inr, allHi_glue_symm_inr]
        simp only [fcross, intervalCrossing, BandConfig.glue, Sum.elim_inr]
        by_cases hj : w.allLo j = 0 <;> simp only [hj, if_true, if_false] <;>
          split_ifs <;> omega
      · have := hc.hi_lt i
        refine mul_eq_zero_of_right _ ?_
        simp only [fcross, intervalCrossing, BandConfig.glue, glueEquiv, allLo, allHi,
          Equiv.sumAssoc_symm_apply_inl, Sum.elim_inl, Sum.elim_inr]
        split_ifs <;> omega
  det := by
    have hM : (Matrix.of fun i f => (c.glue w own).fcross (Sum.inl i) f) =
        Matrix.fromBlocks (Matrix.of fun i f => c.fcross (Sum.inl i) f) 0
          (Matrix.of fun j f => (c.glue w own).fcross (Sum.inl (Sum.inr j)) (Sum.inl f))
          (Matrix.of fun j f => w.fcross (Sum.inl j) f) := by
      ext (i | j) (f | f)
      · rfl
      · have := hc.hi_lt i
        simp only [Matrix.of_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, fcross,
          intervalCrossing, BandConfig.glue, allLo, allHi, Sum.elim_inl, Sum.elim_inr]
        split_ifs <;> omega
      · rfl
      · have h1 := hw.flo_pos f
        have h2 := hc.start_lt (own (Sum.inl j))
        have h3 := hwg.flo_lt_fhi f
        simp only [Matrix.of_apply, Matrix.fromBlocks_apply₂₂, fcross, intervalCrossing,
          BandConfig.glue, allLo, allHi, Sum.elim_inl, Sum.elim_inr]
        split_ifs <;> omega
    rw [hM, Matrix.det_fromBlocks_zero₁₂]
    exact hc.det.mul hwg.det

end BandConfig

end Burau
