/-
Doubling a strand of a braid.
-/
import Canon.Lemmas.Braid.DeleteStrand
import Canon.Lemmas.Braid.Combing.Generation

/-!
# Doubling a strand of a braid

The strand that starts at a given place of a braid is followed, and is replaced by two parallel
strands. On pure braids this is a homomorphism to the pure braids on one strand more.

## Main definitions

* `FiniteTypeFoundations.PureBraid.doubleHom`: the action on pairs of a place and a braid.
* `FiniteTypeFoundations.PureBraid.doubled`: the braid with a strand doubled.
* `FiniteTypeFoundations.PureBraid.doubleAt`: the homomorphism of pure braids.

## Main results

* `FiniteTypeFoundations.PureBraid.predAbove_toPerm_doubled`: the permutation.
-/

noncomputable section

open Braid Braid.BraidGroup Braid.Combing

namespace FiniteTypeFoundations.PureBraid

variable {n : ℕ}

/-- The crossing of the places `i` and `i + 1` when the strand at the place `p` is doubled. -/
def doubledGen (n i p : ℕ) : BraidGroup (n + 1) :=
  if p = i then gen (n + 1) (i + 1) * gen (n + 1) i
  else if p = i + 1 then gen (n + 1) i * gen (n + 1) (i + 1)
  else gen (n + 1) (if p < i then i + 1 else i)

theorem doubledGen_left (i : ℕ) :
    doubledGen n i i = gen (n + 1) (i + 1) * gen (n + 1) i := if_pos rfl

theorem doubledGen_right (i : ℕ) :
    doubledGen n i (i + 1) = gen (n + 1) i * gen (n + 1) (i + 1) := by
  rw [doubledGen, if_neg (by omega), if_pos rfl]

theorem doubledGen_of_lt {i p : ℕ} (h : p < i) : doubledGen n i p = gen (n + 1) (i + 1) := by
  rw [doubledGen, if_neg (by omega), if_neg (by omega), if_pos h]

theorem doubledGen_of_gt {i p : ℕ} (h : i + 1 < p) : doubledGen n i p = gen (n + 1) i := by
  rw [doubledGen, if_neg (by omega), if_neg (by omega), if_neg (by omega)]

/-- Crossings that are not neighbours commute with the strand doubled. -/
theorem doubledGen_comm {i j : ℕ} (h : i + 2 ≤ j) (p : ℕ) :
    doubledGen n i p * doubledGen n j (natSwap i p) =
      doubledGen n j p * doubledGen n i (natSwap j p) := by
  have hc : ∀ a b, a + 2 ≤ b → Commute (gen (n + 1) a) (gen (n + 1) b) := gen_commute (n + 1)
  rcases (by omega : p < i ∨ p = i ∨ p = i + 1 ∨ (i + 1 < p ∧ p < j) ∨ p = j ∨ p = j + 1 ∨
      j + 1 < p) with hp | rfl | rfl | ⟨hp, hp'⟩ | rfl | rfl | hp
  · rw [natSwap_of_ne (by omega) (by omega), natSwap_of_ne (by omega) (by omega),
      doubledGen_of_lt hp, doubledGen_of_lt (by omega)]
    exact (hc _ _ (by omega)).eq
  · rw [natSwap_left, natSwap_of_ne (by omega) (by omega), doubledGen_left,
      doubledGen_of_lt (by omega), doubledGen_of_lt (by omega)]
    exact ((hc _ _ (by omega)).mul_left (hc _ _ (by omega))).eq
  · rw [natSwap_right, natSwap_of_ne (by omega) (by omega), doubledGen_right,
      doubledGen_of_lt (by omega), doubledGen_of_lt (by omega)]
    exact ((hc _ _ (by omega)).mul_left (hc _ _ (by omega))).eq
  · rw [natSwap_of_ne (by omega) (by omega), natSwap_of_ne (by omega) (by omega),
      doubledGen_of_gt hp, doubledGen_of_lt hp']
    exact (hc _ _ (by omega)).eq
  · rw [natSwap_left, natSwap_of_ne (by omega) (by omega), doubledGen_left,
      doubledGen_of_gt (by omega), doubledGen_of_gt (by omega)]
    exact ((hc _ _ (by omega)).mul_right (hc _ _ (by omega))).eq
  · rw [natSwap_right, natSwap_of_ne (by omega) (by omega), doubledGen_right,
      doubledGen_of_gt (by omega), doubledGen_of_gt (by omega)]
    exact ((hc _ _ (by omega)).mul_right (hc _ _ (by omega))).eq
  · rw [natSwap_of_ne (by omega) (by omega), natSwap_of_ne (by omega) (by omega),
      doubledGen_of_gt (by omega), doubledGen_of_gt hp]
    exact (hc _ _ (by omega)).eq

/-- The two sides of a braid relation agree with a strand doubled. -/
theorem doubledGen_braid {i : ℕ} (h : i + 2 < n) {p : ℕ} :
    doubledGen n i p * doubledGen n (i + 1) (natSwap i p) *
        doubledGen n i (natSwap (i + 1) (natSwap i p)) =
      doubledGen n (i + 1) p * doubledGen n i (natSwap (i + 1) p) *
        doubledGen n (i + 1) (natSwap i (natSwap (i + 1) p)) := by
  have hb := gen_braid (n + 1) i (by omega)
  have hb' := gen_braid (n + 1) (i + 1) (by omega)
  have hc := (gen_commute (n + 1) i (i + 1 + 1) (by omega)).eq
  rcases (by omega : p < i ∨ p = i ∨ p = i + 1 ∨ p = i + 1 + 1 ∨ i + 2 < p) with
    hlt | rfl | rfl | rfl | hgt
  · simp only [natSwap_of_ne (i := i) (p := p) (by omega) (by omega),
      natSwap_of_ne (i := i + 1) (p := p) (by omega) (by omega),
      doubledGen_of_lt (n := n) (i := i) hlt,
      doubledGen_of_lt (n := n) (i := i + 1) (p := p) (by omega)]
    exact hb'
  · rw [natSwap_left, natSwap_left, natSwap_of_ne (i := p + 1) (p := p) (by omega) (by omega),
      natSwap_left, doubledGen_left, doubledGen_left,
      doubledGen_of_gt (i := p) (p := p + 1 + 1) (by omega),
      doubledGen_of_lt (i := p + 1) (p := p) (by omega)]
    generalize gen (n + 1) p = a at hb hc ⊢
    generalize gen (n + 1) (p + 1) = b at hb hb' ⊢
    generalize gen (n + 1) (p + 1 + 1) = c at hb' hc ⊢
    calc b * a * (c * b) * a = b * (a * c) * b * a := by group
      _ = b * c * (a * b * a) := by rw [hc]; group
      _ = b * c * b * a * b := by rw [hb]; group
      _ = c * b * (c * a) * b := by rw [hb']; group
      _ = c * (b * a) * (c * b) := by rw [← hc]; group
  · rw [natSwap_right, natSwap_of_ne (i := i + 1) (p := i) (by omega) (by omega), natSwap_left,
      natSwap_of_ne (i := i) (p := i + 1 + 1) (by omega) (by omega), doubledGen_right,
      doubledGen_left, doubledGen_left, doubledGen_of_lt (i := i + 1) (p := i) (by omega),
      doubledGen_of_gt (i := i) (p := i + 1 + 1) (by omega), doubledGen_right]
    generalize gen (n + 1) i = a at hb hc ⊢
    generalize gen (n + 1) (i + 1) = b at hb hb' ⊢
    generalize gen (n + 1) (i + 1 + 1) = c at hb' hc ⊢
    calc a * b * c * (b * a) = a * (b * c * b) * a := by group
      _ = (a * c) * b * (c * a) := by rw [hb']; group
      _ = (c * a) * b * (a * c) := congrArg₂ (fun u v => u * b * v) hc hc.symm
      _ = c * (a * b * a) * c := by group
      _ = c * b * a * (b * c) := by rw [hb]; group
  · rw [natSwap_of_ne (i := i) (p := i + 1 + 1) (by omega) (by omega), natSwap_right,
      natSwap_right, doubledGen_of_gt (i := i) (p := i + 1 + 1) (by omega), doubledGen_right,
      doubledGen_right, doubledGen_of_lt (i := i + 1) (p := i) (by omega)]
    generalize gen (n + 1) i = a at hb hc ⊢
    generalize gen (n + 1) (i + 1) = b at hb hb' ⊢
    generalize gen (n + 1) (i + 1 + 1) = c at hb' hc ⊢
    calc a * (b * c) * (a * b) = a * b * (c * a) * b := by group
      _ = a * b * a * c * b := by rw [← hc]; group
      _ = b * a * (b * c * b) := by rw [hb]; group
      _ = b * (a * c) * b * c := by rw [hb']; group
      _ = b * c * (a * b) * c := by rw [hc]; group
  · simp only [natSwap_of_ne (i := i) (p := p) (by omega) (by omega),
      natSwap_of_ne (i := i + 1) (p := p) (by omega) (by omega),
      doubledGen_of_gt (n := n) (i := i) (p := p) (by omega),
      doubledGen_of_gt (n := n) (i := i + 1) (p := p) (by omega)]
    exact hb

/-- The step of one crossing: the tracked place moves and the doubled crossing is appended. -/
def doubleStep (n : ℕ) (i : Fin (n - 1)) : Equiv.Perm (Fin n × BraidGroup (n + 1)) where
  toFun x := (adjSwap n i x.1, x.2 * doubledGen n i x.1)
  invFun x := (adjSwap n i x.1, x.2 * (doubledGen n i (adjSwap n i x.1))⁻¹)
  left_inv x := by simp [adjSwap, mul_assoc]
  right_inv x := by simp [adjSwap, mul_assoc]

/-- The action of the braid group on pairs of a tracked place and a braid with one strand
more. -/
def doubleHom (n : ℕ) : BraidGroup n →* (Equiv.Perm (Fin n × BraidGroup (n + 1)))ᵐᵒᵖ :=
  BraidGroup.lift (fun i => MulOpposite.op (doubleStep n i))
    (fun i j h => by
      rw [← MulOpposite.op_mul, ← MulOpposite.op_mul]
      refine congrArg MulOpposite.op (Equiv.ext fun x => Prod.ext
        (congrArg (fun e : Equiv.Perm (Fin n) => e x.1) (adjSwap_comm n i j h).symm) ?_)
      have key := doubledGen_comm (n := n) h x.1.val
      simp only [Equiv.Perm.mul_apply, doubleStep, Equiv.coe_fn_mk, val_adjSwap_apply]
      simp only [natSwap] at key
      rw [mul_assoc, mul_assoc, key])
    (fun i j h => by
      obtain ⟨j, hj⟩ := j
      obtain rfl : j = i.val + 1 := h.symm
      rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, ← MulOpposite.op_mul,
        ← MulOpposite.op_mul, ← mul_assoc, ← mul_assoc]
      refine congrArg MulOpposite.op (Equiv.ext fun x => Prod.ext
        (congrArg (fun e : Equiv.Perm (Fin n) => e x.1) (adjSwap_braid n i _ h)) ?_)
      have key := doubledGen_braid (n := n) (i := i.val) (by omega) (p := x.1.val)
      simp only [Equiv.Perm.mul_apply, doubleStep, Equiv.coe_fn_mk, val_adjSwap_apply]
      simp only [natSwap] at key
      simp only [mul_assoc] at key ⊢
      exact congrArg (x.2 * ·) key)

/-- The braid with the strand that starts at the place `p` doubled. -/
def doubled (p : Fin n) (b : BraidGroup n) : BraidGroup (n + 1) :=
  ((doubleHom n b).unop (p, 1)).2

theorem doubleStep_fst {k : ℕ} (h : k < n - 1) (x : Fin n × BraidGroup (n + 1)) :
    (doubleStep n ⟨k, h⟩ x).1 = (toPerm n (gen n k)) x.1 := by
  rw [toPerm_gen h]
  rfl

theorem unop_doubleHom_gen {k : ℕ} (h : k < n - 1) (x : Fin n × BraidGroup (n + 1)) :
    (doubleHom n (gen n k)).unop x = doubleStep n ⟨k, h⟩ x := by
  rw [gen_of_lt h, doubleHom, BraidGroup.lift_σ, MulOpposite.unop_op]

/-- The action: the place follows the strand and the doubled braid is appended. -/
theorem unop_doubleHom (b : BraidGroup n) (p : Fin n) (x : BraidGroup (n + 1)) :
    (doubleHom n b).unop (p, x) = ((toPerm n b).symm p, x * doubled p b) := by
  have key : ∀ (q : Fin n) (y z : BraidGroup (n + 1)),
      (doubleHom n b).unop (q, y * z) =
        (((doubleHom n b).unop (q, z)).1, y * ((doubleHom n b).unop (q, z)).2) ∧
        ((doubleHom n b).unop (q, z)).1 = (toPerm n b).symm q := by
    induction b using gen_induction with
    | one => simp [Equiv.Perm.one_def]
    | mul_gen g i hi ih =>
      intro q y z
      rw [map_mul, MulOpposite.unop_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
        (ih q y z).1, unop_doubleHom_gen hi, unop_doubleHom_gen hi, map_mul]
      refine ⟨Prod.ext rfl (mul_assoc _ _ _), ?_⟩
      rw [doubleStep_fst, (ih q y z).2, toPerm_gen hi]
      rfl
    | mul_gen_inv g i hi ih =>
      intro q y z
      rw [map_mul, map_inv, MulOpposite.unop_mul, MulOpposite.unop_inv, Equiv.Perm.mul_apply,
        Equiv.Perm.mul_apply, (ih q y z).1, map_mul, map_inv]
      have e : ∀ w, (doubleHom n (gen n i)).unop⁻¹ w = (doubleStep n ⟨i, hi⟩).symm w := fun w => by
        rw [Equiv.Perm.inv_eq_iff_eq, unop_doubleHom_gen hi, Equiv.apply_symm_apply]
      rw [e, e]
      refine ⟨Prod.ext rfl (mul_assoc _ _ _), ?_⟩
      show adjSwap n ⟨i, hi⟩ ((doubleHom n g).unop (q, z)).1 = _
      rw [(ih q y z).2, toPerm_gen hi]
      rfl
  have h := key p x 1
  rw [mul_one] at h
  rw [h.1, h.2]
  rfl

/-- Doubling in a product: the place follows the strand. -/
theorem doubled_mul (p : Fin n) (a b : BraidGroup n) :
    doubled p (a * b) = doubled p a * doubled ((toPerm n a).symm p) b := by
  show ((doubleHom n (a * b)).unop (p, 1)).2 = _
  rw [map_mul, MulOpposite.unop_mul, Equiv.Perm.mul_apply, unop_doubleHom a, unop_doubleHom b,
    one_mul]

@[simp]
theorem doubled_one (p : Fin n) : doubled p (1 : BraidGroup n) = 1 := by
  simp [doubled]

theorem doubled_inv (p : Fin n) (a : BraidGroup n) :
    doubled p a⁻¹ = (doubled (toPerm n a p) a)⁻¹ := by
  have h := doubled_mul p a⁻¹ a
  rw [inv_mul_cancel, doubled_one, map_inv] at h
  exact eq_inv_of_mul_eq_one_left h.symm

theorem doubled_gen {k : ℕ} (h : k < n - 1) (p : Fin n) :
    doubled p (gen n k) = doubledGen n k p := by
  rw [doubled, unop_doubleHom_gen h]
  exact one_mul _

/-- The permutation of a crossing with a strand doubled. -/
theorem predAbove_toPerm_doubledGen {k : ℕ} (hk : k < n - 1) (q : Fin n) :
    toPerm (n + 1) (doubled q (gen n k)) ((toPerm n (gen n k)).symm q).castSucc = q.castSucc ∧
      toPerm (n + 1) (doubled q (gen n k)) ((toPerm n (gen n k)).symm q).succ = q.succ ∧
      ∀ x, q.predAbove (toPerm (n + 1) (doubled q (gen n k)) x) =
        toPerm n (gen n k) (((toPerm n (gen n k)).symm q).predAbove x) := by
  have hq := q.isLt
  have hdata : ∀ x : Fin (n + 1), (toPerm (n + 1) (doubledGen n k q) x : ℕ) =
      if (q : ℕ) = k then
        (if (x : ℕ) = k then k + 2 else if (x : ℕ) = k + 1 then k
          else if (x : ℕ) = k + 2 then k + 1 else x)
      else if (q : ℕ) = k + 1 then
        (if (x : ℕ) = k then k + 1 else if (x : ℕ) = k + 1 then k + 2
          else if (x : ℕ) = k + 2 then k else x)
      else natSwap (if (q : ℕ) < k then k + 1 else k) x := by
    intro x
    have hx := x.isLt
    rcases (by omega : (q : ℕ) = k ∨ (q : ℕ) = k + 1 ∨ (q : ℕ) < k ∨ k + 1 < (q : ℕ)) with
      e | e | e | e
    · rw [e, doubledGen_left, map_mul, Equiv.Perm.mul_apply, toPerm_gen (by omega),
        toPerm_gen (by omega)]
      simp only [Combing.val_swap_apply]
      split_ifs <;> omega
    · rw [e, doubledGen_right, map_mul, Equiv.Perm.mul_apply, toPerm_gen (by omega),
        toPerm_gen (by omega)]
      simp only [Combing.val_swap_apply]
      split_ifs <;> omega
    · rw [doubledGen_of_lt e, toPerm_gen (by omega)]
      simp only [Combing.val_swap_apply, natSwap]
      split_ifs <;> omega
    · rw [doubledGen_of_gt e, toPerm_gen (by omega)]
      simp only [Combing.val_swap_apply, natSwap]
      split_ifs <;> omega
  have hs : (toPerm n (gen n k)).symm = toPerm n (gen n k) := by
    rw [toPerm_gen hk, Equiv.symm_swap]
  have hv : ∀ y : Fin n, (toPerm n (gen n k) y : ℕ) = natSwap k y := fun y => by
    rw [toPerm_gen hk, Combing.val_swap_apply]
    rfl
  rw [doubled_gen hk, hs]
  refine ⟨?_, ?_, fun x => ?_⟩
  · refine Fin.ext ?_
    simp only [hdata, Fin.val_castSucc, hv, natSwap]
    split_ifs <;> omega
  · refine Fin.ext ?_
    simp only [hdata, Fin.val_succ, hv, natSwap]
    split_ifs <;> omega
  · have hy := hdata x
    generalize toPerm (n + 1) (doubledGen n k q) x = y at hy
    have hpa : ∀ (r : Fin n) (z : Fin (n + 1)),
        (r.predAbove z : ℕ) = if (r : ℕ) < z then (z : ℕ) - 1 else z := fun r z => by
      simp only [Fin.predAbove, Fin.lt_def, Fin.val_castSucc]
      split_ifs <;> rfl
    refine Fin.ext ?_
    rw [hpa, hv, hpa, hv]
    generalize (y : ℕ) = b at hy
    generalize (x : ℕ) = a at hy ⊢
    subst hy
    rcases (by omega : (q : ℕ) = k ∨ (q : ℕ) = k + 1 ∨ (q : ℕ) < k ∨ k + 1 < (q : ℕ)) with
      e | e | e | e
    all_goals
      rcases (by omega : a = k ∨ a = k + 1 ∨ a = k + 2 ∨ a < k ∨ k + 2 < a) with
        e' | e' | e' | e' | e'
      all_goals
        grind [natSwap]

/-- The permutation of a braid with a strand doubled carries the pair to the pair and covers
that of the braid. -/
theorem predAbove_toPerm_doubled (b : BraidGroup n) (p : Fin n) :
    toPerm (n + 1) (doubled p b) ((toPerm n b).symm p).castSucc = p.castSucc ∧
      toPerm (n + 1) (doubled p b) ((toPerm n b).symm p).succ = p.succ ∧
      ∀ x, p.predAbove (toPerm (n + 1) (doubled p b) x) =
        toPerm n b (((toPerm n b).symm p).predAbove x) := by
  have hmul : ∀ a c : BraidGroup n,
      (∀ q, toPerm (n + 1) (doubled q a) ((toPerm n a).symm q).castSucc = q.castSucc ∧
        toPerm (n + 1) (doubled q a) ((toPerm n a).symm q).succ = q.succ ∧
        ∀ x, q.predAbove (toPerm (n + 1) (doubled q a) x) =
          toPerm n a (((toPerm n a).symm q).predAbove x)) →
      (∀ q, toPerm (n + 1) (doubled q c) ((toPerm n c).symm q).castSucc = q.castSucc ∧
        toPerm (n + 1) (doubled q c) ((toPerm n c).symm q).succ = q.succ ∧
        ∀ x, q.predAbove (toPerm (n + 1) (doubled q c) x) =
          toPerm n c (((toPerm n c).symm q).predAbove x)) →
      ∀ q, toPerm (n + 1) (doubled q (a * c)) ((toPerm n (a * c)).symm q).castSucc = q.castSucc ∧
        toPerm (n + 1) (doubled q (a * c)) ((toPerm n (a * c)).symm q).succ = q.succ ∧
        ∀ x, q.predAbove (toPerm (n + 1) (doubled q (a * c)) x) =
          toPerm n (a * c) (((toPerm n (a * c)).symm q).predAbove x) := by
    intro a c ha hc q
    have e : (toPerm n (a * c)).symm q = (toPerm n c).symm ((toPerm n a).symm q) := by
      rw [map_mul]; rfl
    obtain ⟨a1, a2, a3⟩ := ha q
    obtain ⟨c1, c2, c3⟩ := hc ((toPerm n a).symm q)
    rw [e, doubled_mul, map_mul]
    refine ⟨?_, ?_, fun x => ?_⟩
    · rw [Equiv.Perm.mul_apply, c1, a1]
    · rw [Equiv.Perm.mul_apply, c2, a2]
    · rw [Equiv.Perm.mul_apply, a3, c3, map_mul, Equiv.Perm.mul_apply]
  have hgen := fun k hk q => predAbove_toPerm_doubledGen (n := n) (k := k) hk q
  induction b using gen_induction generalizing p with
  | one => simp [Equiv.Perm.one_def]
  | mul_gen g i hi ih => exact hmul g _ ih (hgen i hi) p
  | mul_gen_inv g i hi ih =>
    refine hmul g _ ih (fun q => ?_) p
    obtain ⟨h1, h2, h3⟩ := hgen i hi (toPerm n (gen n i) q)
    rw [Equiv.symm_apply_apply] at h1 h2 h3
    have e : (toPerm n (gen n i)⁻¹).symm q = toPerm n (gen n i) q := by rw [map_inv]; rfl
    rw [doubled_inv, map_inv, e]
    refine ⟨Equiv.Perm.inv_eq_iff_eq.2 h1.symm, Equiv.Perm.inv_eq_iff_eq.2 h2.symm, fun x => ?_⟩
    have h := h3 ((toPerm (n + 1) (doubled (toPerm n (gen n i) q) (gen n i)))⁻¹ x)
    simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h
    simp [h, Equiv.Perm.inv_def]

/-- A pure braid with a strand doubled is pure. -/
theorem doubled_mem (p : Fin n) {b : BraidGroup n} (hb : b ∈ PureBraidGroup n) :
    doubled p b ∈ PureBraidGroup (n + 1) := by
  obtain ⟨h1, h2, h3⟩ := predAbove_toPerm_doubled b p
  have hb1 : toPerm n b = 1 := hb
  have hs : (toPerm n b).symm p = p := by rw [hb1]; rfl
  rw [hs] at h1 h2 h3
  rw [hb1] at h3
  show toPerm (n + 1) (doubled p b) = 1
  refine Equiv.ext fun x => ?_
  rw [Equiv.Perm.coe_one, id_eq]
  by_cases hc : x = p.castSucc
  · rw [hc, h1]
  by_cases hs' : x = p.succ
  · rw [hs', h2]
  have hy1 : toPerm (n + 1) (doubled p b) x ≠ p.castSucc := fun e =>
    hc ((toPerm (n + 1) (doubled p b)).injective (e.trans h1.symm))
  have hy2 : toPerm (n + 1) (doubled p b) x ≠ p.succ := fun e =>
    hs' ((toPerm (n + 1) (doubled p b)).injective (e.trans h2.symm))
  have h := h3 x
  rw [Equiv.Perm.coe_one, id_eq] at h
  generalize toPerm (n + 1) (doubled p b) x = y at h hy1 hy2 ⊢
  simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at hc hs' hy1 hy2
  simp only [Fin.predAbove, Fin.lt_def, Fin.val_castSucc] at h
  refine Fin.ext ?_
  split_ifs at h <;> simp only [Fin.ext_iff, Fin.coe_castPred, Fin.val_pred] at h <;> omega

/-- **Doubling a strand** of pure braids. -/
def doubleAt (p : Fin n) : ↥(PureBraidGroup n) →* ↥(PureBraidGroup (n + 1)) :=
  MonoidHom.mk' (fun x => ⟨doubled p x.1, doubled_mem p x.2⟩) fun x y => Subtype.ext (by
    show doubled p (x.1 * y.1) = doubled p x.1 * doubled p y.1
    rw [doubled_mul, show (toPerm n x.1).symm p = p by rw [show toPerm n x.1 = 1 from x.2]; rfl])

theorem coe_doubleAt (p : Fin n) (x : ↥(PureBraidGroup n)) :
    ((doubleAt p x : ↥(PureBraidGroup (n + 1))) : BraidGroup (n + 1)) = doubled p x := rfl

end FiniteTypeFoundations.PureBraid

end
