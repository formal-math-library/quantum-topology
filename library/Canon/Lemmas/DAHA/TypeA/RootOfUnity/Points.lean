/-
The points of the finite quotient of the polynomial representation at roots of unity.
-/
import Canon.Lemmas.DAHA.TypeA.Evaluation
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# The finite quotient at roots of unity: its points

Let `q` be a primitive `M`-th root of unity, `v² = q^β` and `N β < M`, `N = n + 1`.  A point is a
tuple `p` of residues modulo `M`, standing for `X_(j+1) = v^(-n) q^(p_j)`; it is admissible if
`β ≤ p_b - p_a < M - β` for `a < b`.  The Laurent polynomials that vanish at all admissible
points form a submodule of the polynomial representation at `e = 1`.

## Main definitions

* `DAHA.TypeA.evalPoint x`: the evaluation at a point `x`.
* `DAHA.TypeA.IsAdmissiblePoint β p`: admissibility.
* `DAHA.TypeA.pointCoord q v p`: the coordinates of the point of `p`.
* `DAHA.TypeA.rhoPoint n M β`: the point of `t^(-ρ)`.
* `DAHA.TypeA.vanishingSubmodule q v β M`: the polynomials that vanish at the admissible points.

## Main results

* `DAHA.TypeA.polynomialRep_mem_vanishingSubmodule`: it is a submodule of the representation.
-/

noncomputable section

namespace DAHA.TypeA

variable {K : Type*} [Field K] {n : ℕ}

/-- Evaluation at the point with coordinates `x`. -/
def evalPoint (x : Fin (n + 1) → Kˣ) : Laurent K n →ₐ[K] K :=
  AddMonoidAlgebra.lift K K (Exponent n)
    { toFun := fun a => ((∏ j, x j ^ a.toAdd j : Kˣ) : K)
      map_one' := by simp
      map_mul' := fun a b => by
        simp [zpow_add, Finset.prod_mul_distrib] }

/-- The value of a monomial at a point. -/
theorem evalPoint_mon (x : Fin (n + 1) → Kˣ) (a : Exponent n) :
    evalPoint x (mon a) = ((∏ j, x j ^ a j : Kˣ) : K) := by
  simp [evalPoint, mon]

/-- The value of a variable at a point. -/
theorem evalPoint_mon_eps (x : Fin (n + 1) → Kˣ) (j : Fin (n + 1)) :
    evalPoint x (mon (eps j)) = (x j : K) := by
  rw [evalPoint_mon, Fintype.prod_eq_single j (fun i hi => by simp [eps, hi]), eps,
    Pi.single_eq_same, zpow_one]

/-- The evaluation at the exchanged point is that of the exchanged polynomial. -/
theorem evalPoint_simpleSwap (x : Fin (n + 1) → Kˣ) (i : Fin n) (f : Laurent K n) :
    evalPoint x (simpleSwap i f) = evalPoint (x ∘ Equiv.swap i.castSucc i.succ) f := by
  refine AlgHom.congr_fun (φ₁ := (evalPoint x).comp (simpleSwap i).toAlgHom)
    (laurent_algHom_ext fun j => ?_) f
  simp [simpleSwap_mon, swapExponent_eps, evalPoint_mon_eps]

/-- The value of the divided difference at a point. -/
theorem evalPoint_dividedDifference (x : Fin (n + 1) → Kˣ) (i : Fin n) (f : Laurent K n) :
    ((x i.castSucc : K) / (x i.succ : K) - 1) * evalPoint x (dividedDifference i f) =
      evalPoint (x ∘ Equiv.swap i.castSucc i.succ) f - evalPoint x f := by
  have h := congrArg (evalPoint x) (dividedDifference_spec i f)
  rw [map_mul, map_sub, map_sub, map_one, evalPoint_simpleSwap] at h
  rw [← h, evalPoint_mon]
  congr 2
  have hne : i.castSucc ≠ i.succ := Fin.castSucc_lt_succ.ne
  rw [Fintype.prod_eq_mul i.castSucc i.succ hne (fun j hj => by simp [root, eps, hj.1, hj.2])]
  simp [root, eps, hne, hne.symm, div_eq_mul_inv]

/-- The value of the Demazure–Lusztig operator at a point with two different coordinates. -/
theorem evalPoint_demazureLusztig (v : Kˣ) (x : Fin (n + 1) → Kˣ) (i : Fin n) (f : Laurent K n)
    (hne : x i.castSucc ≠ x i.succ) :
    evalPoint x (demazureLusztig v i f) =
      ((v : K) * x i.castSucc - (↑v⁻¹ : K) * x i.succ) / ((x i.castSucc : K) - x i.succ) *
          evalPoint (x ∘ Equiv.swap i.castSucc i.succ) f -
        ((v : K) - (↑v⁻¹ : K)) * x i.succ / ((x i.castSucc : K) - x i.succ) * evalPoint x f := by
  have hd : (x i.castSucc : K) - x i.succ ≠ 0 := sub_ne_zero.2 fun h => hne (Units.ext h)
  have h := evalPoint_dividedDifference x i f
  rw [div_sub_one (x i.succ).ne_zero, div_mul_eq_mul_div, div_eq_iff (x i.succ).ne_zero] at h
  rw [demazureLusztig]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, smul_eq_mul,
    AlgEquiv.toLinearMap_apply, evalPoint_simpleSwap]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_div, eq_div_iff hd]
  linear_combination ((v : K) - (↑v⁻¹ : K)) * h

/-- The rotated point: the first coordinate moves to the last place and is scaled by `q⁻¹`. -/
def rotateCoord (q : Kˣ) (x : Fin (n + 1) → Kˣ) : Fin (n + 1) → Kˣ :=
  fun j => if j = Fin.last n then q⁻¹ * x 0 else x (finRotate (n + 1) j)

/-- The evaluation at the rotated point is that of the shifted polynomial. -/
theorem evalPoint_shift (q : Kˣ) (x : Fin (n + 1) → Kˣ) (f : Laurent K n) :
    evalPoint x (scaledShift q 1 f) = evalPoint (rotateCoord q x) f := by
  refine AlgHom.congr_fun (φ₁ := (evalPoint x).comp (scaledShift q 1).toAlgHom)
    (laurent_algHom_ext fun j => ?_) f
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, shift_mon, map_smul, rotate_eps,
    evalPoint_mon_eps, shiftScalar_eps, rotateCoord, smul_eq_mul]
  split_ifs with h
  · subst h
    simp
  · simp

/-! ### Admissible points -/

variable {M β : ℕ}

/-- A tuple of residues is admissible if `β ≤ p_b - p_a < M - β` for `a < b`. -/
def IsAdmissiblePoint (β : ℕ) (p : Fin (n + 1) → ZMod M) : Prop :=
  ∀ a b : Fin (n + 1), a < b → β ≤ (p b - p a).val ∧ (p b - p a).val + β < M

/-- The coordinates `v^(-n) q^(p_j)` of the point of a tuple of residues. -/
def pointCoord (q v : Kˣ) (p : Fin (n + 1) → ZMod M) : Fin (n + 1) → Kˣ :=
  fun j => v ^ (-(n : ℤ)) * q ^ (p j).val

/-- The point of `t^(-ρ)`. -/
def rhoPoint (n M β : ℕ) : Fin (n + 1) → ZMod M := fun j => ((β * j : ℕ) : ZMod M)

/-- The point of `t^(-ρ)` is admissible. -/
theorem isAdmissiblePoint_rhoPoint (hM : β * (n + 1) < M) :
    IsAdmissiblePoint β (rhoPoint n M β) := by
  intro a b hab
  have hb : β * (b : ℕ) ≤ β * n := Nat.mul_le_mul_left β (Nat.le_of_lt_succ b.2)
  have hab' : β * ((a : ℕ) + 1) ≤ β * b := Nat.mul_le_mul_left β (by omega)
  rw [Nat.mul_add, Nat.mul_one] at hab' hM
  simp only [rhoPoint]
  rw [← Nat.cast_sub (by omega), ZMod.val_natCast_of_lt (by omega)]
  omega

/-- An exponent of `q` only matters modulo `M`. -/
theorem pow_val_eq_zpow [NeZero M] {q : Kˣ} (hq : q ^ M = 1) (z : ℤ) :
    q ^ ((z : ZMod M)).val = q ^ z := by
  rw [← zpow_natCast, ZMod.val_intCast]
  conv_rhs => rw [← Int.emod_add_mul_ediv z M]
  rw [zpow_add, zpow_mul, zpow_natCast, hq, one_zpow, mul_one]

/-- The powers of a root of unity at a sum of residues. -/
theorem pow_val_add [NeZero M] {q : Kˣ} (hq : q ^ M = 1) (a b : ZMod M) :
    q ^ (a + b).val = q ^ a.val * q ^ b.val := by
  rw [← pow_add, ← zpow_natCast, ← zpow_natCast q (a.val + b.val), ← pow_val_eq_zpow hq,
    ← pow_val_eq_zpow hq ((a.val + b.val : ℕ) : ℤ)]
  simp

/-- The evaluation at the point of `t^(-ρ)` is `evalRho`. -/
theorem evalPoint_rhoPoint [NeZero M] {q v : Kˣ} (hq : q ^ M = 1) (ht : v ^ 2 = q ^ β) :
    evalPoint (pointCoord q v (rhoPoint n M β)) = evalRho v := by
  refine laurent_algHom_ext fun j => ?_
  have h : q ^ (rhoPoint n M β j).val = v ^ (2 * ((j : ℕ) : ℤ)) := by
    rw [zpow_mul, zpow_natCast, show v ^ (2 : ℤ) = q ^ β from mod_cast ht, ← pow_mul, rhoPoint,
      ← Int.cast_natCast, pow_val_eq_zpow hq, zpow_natCast]
  rw [evalPoint_mon_eps, pointCoord, h, ← zpow_add]
  simp [evalRho, mon, rhoScalar, eps, Pi.single_apply, neg_add_eq_sub]

/-- Different residues give different coordinates. -/
theorem pointCoord_injective [NeZero M] {q v : Kˣ} (hq : IsPrimitiveRoot q M)
    {p p' : Fin (n + 1) → ZMod M} {i j : Fin (n + 1)}
    (h : pointCoord q v p i = pointCoord q v p' j) : p i = p' j :=
  ZMod.val_injective M (hq.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) (mul_left_cancel h))

/-- The coordinates of an admissible point are different. -/
theorem IsAdmissiblePoint.coord_ne [NeZero M] (hβ : 0 < β) {p : Fin (n + 1) → ZMod M}
    (hp : IsAdmissiblePoint β p) {a b : Fin (n + 1)} (hab : a < b) : p a ≠ p b := fun h => by
  have := (hp a b hab).1
  rw [h, sub_self, ZMod.val_zero] at this
  omega

/-- The rotated tuple. -/
def rotatePoint (p : Fin (n + 1) → ZMod M) : Fin (n + 1) → ZMod M :=
  fun j => if j = Fin.last n then p 0 - 1 else p (finRotate (n + 1) j)

/-- The tuple that rotates to a given one. -/
def unrotatePoint (p : Fin (n + 1) → ZMod M) : Fin (n + 1) → ZMod M :=
  fun j => if j = 0 then p (Fin.last n) + 1 else p ((finRotate (n + 1)).symm j)

/-- `unrotatePoint` is a right inverse of the rotation. -/
theorem rotatePoint_unrotatePoint (p : Fin (n + 1) → ZMod M) :
    rotatePoint (unrotatePoint p) = p := by
  funext j
  rw [rotatePoint]
  split_ifs with h
  · subst h
    simp [unrotatePoint]
  · rw [unrotatePoint, if_neg, Equiv.symm_apply_apply]
    intro h0
    exact h ((finRotate (n + 1)).injective (h0.trans finRotate_last.symm))

/-- `unrotatePoint` is a left inverse of the rotation. -/
theorem unrotatePoint_rotatePoint (p : Fin (n + 1) → ZMod M) :
    unrotatePoint (rotatePoint p) = p := by
  funext j
  rw [unrotatePoint]
  split_ifs with h
  · subst h
    simp [rotatePoint]
  · rw [rotatePoint, if_neg, Equiv.apply_symm_apply]
    intro h0
    refine h ((finRotate (n + 1)).symm.injective (h0.trans ?_))
    rw [Equiv.eq_symm_apply, finRotate_last]

/-- The rotation of a point is the point of the rotated tuple. -/
theorem rotateCoord_pointCoord [NeZero M] {q v : Kˣ} (hq : q ^ M = 1)
    (p : Fin (n + 1) → ZMod M) :
    rotateCoord q (pointCoord q v p) = pointCoord q v (rotatePoint p) := by
  funext j
  simp only [rotateCoord, pointCoord, rotatePoint]
  split_ifs with h
  · have h1 : q ^ (-1 : ZMod M).val = q⁻¹ := by
      rw [← zpow_neg_one, ← pow_val_eq_zpow hq (-1 : ℤ)]
      simp
    rw [sub_eq_add_neg, pow_val_add hq, h1]
    exact mul_left_comm _ _ _ |>.trans (by rw [mul_comm q⁻¹])
  · rfl

/-- The residue `-d - 1`. -/
theorem val_neg_sub_one [NeZero M] (d : ZMod M) : (-d - 1).val + d.val + 1 = M := by
  have hd := ZMod.val_lt d
  have h : (((M - 1 - d.val : ℕ)) : ZMod M) = -d - 1 := by
    have h' := congrArg (fun m : ℕ => (m : ZMod M))
      (show M - 1 - d.val + d.val + 1 = M by omega)
    simp only [Nat.cast_add, Nat.cast_one, ZMod.natCast_self, ZMod.natCast_zmod_val] at h'
    linear_combination h'
  rw [← h, ZMod.val_natCast_of_lt (by omega)]
  omega

/-- The rotation keeps admissibility. -/
theorem IsAdmissiblePoint.rotate [NeZero M] {p : Fin (n + 1) → ZMod M}
    (hp : IsAdmissiblePoint β p) : IsAdmissiblePoint β (rotatePoint p) := by
  intro a b hab
  have ha : a ≠ Fin.last n := Fin.ne_last_of_lt hab
  simp only [rotatePoint]
  rw [if_neg ha]
  have hra : ((finRotate (n + 1) a : Fin (n + 1)) : ℕ) = a + 1 := coe_finRotate_of_ne_last ha
  by_cases hb : b = Fin.last n
  · rw [if_pos hb]
    have h := hp 0 (finRotate (n + 1) a) (by rw [Fin.lt_def, hra]; simp)
    have h2 := val_neg_sub_one (p (finRotate (n + 1) a) - p 0)
    rw [show p 0 - 1 - p (finRotate (n + 1) a) = -(p (finRotate (n + 1) a) - p 0) - 1 by ring]
    omega
  · rw [if_neg hb]
    refine hp _ _ ?_
    rw [Fin.lt_def, hra, coe_finRotate_of_ne_last hb]
    exact Nat.succ_lt_succ hab

/-- The inverse rotation keeps admissibility. -/
theorem IsAdmissiblePoint.unrotate [NeZero M] {p : Fin (n + 1) → ZMod M}
    (hp : IsAdmissiblePoint β p) : IsAdmissiblePoint β (unrotatePoint p) := by
  intro a b hab
  have hb : b ≠ 0 := (lt_of_le_of_lt (Fin.zero_le a) hab).ne'
  have hs : ∀ j : Fin (n + 1), j ≠ 0 →
      (((finRotate (n + 1)).symm j : Fin (n + 1)) : ℕ) + 1 = j := fun j hj => by
    have hne : (finRotate (n + 1)).symm j ≠ Fin.last n := fun h => hj (by
      rw [← (finRotate (n + 1)).apply_symm_apply j, h, finRotate_last])
    rw [← coe_finRotate_of_ne_last hne, Equiv.apply_symm_apply]
  simp only [unrotatePoint]
  rw [if_neg hb]
  by_cases ha : a = 0
  · rw [if_pos ha]
    have hlt : (finRotate (n + 1)).symm b < Fin.last n := by
      rw [Fin.lt_def, Fin.val_last]
      have := hs b hb
      omega
    have h := hp _ _ hlt
    have h2 := val_neg_sub_one (p (Fin.last n) - p ((finRotate (n + 1)).symm b))
    rw [show p ((finRotate (n + 1)).symm b) - (p (Fin.last n) + 1) =
      -(p (Fin.last n) - p ((finRotate (n + 1)).symm b)) - 1 by ring]
    omega
  · rw [if_neg ha]
    refine hp _ _ ?_
    have := hs a ha
    have := hs b hb
    rw [Fin.lt_def] at hab ⊢
    omega

/-- An exchange that leaves the admissible points meets a gap of exactly `β`. -/
theorem IsAdmissiblePoint.gap_of_not_swap [NeZero M] {p : Fin (n + 1) → ZMod M}
    (hp : IsAdmissiblePoint β p) (i : Fin n)
    (h : ¬ IsAdmissiblePoint β (p ∘ Equiv.swap i.castSucc i.succ)) :
    p i.succ = p i.castSucc + (β : ZMod M) := by
  have hi : i.castSucc < i.succ := Fin.castSucc_lt_succ
  have hd := hp _ _ hi
  by_contra hne
  refine h fun a b hab => ?_
  simp only [Function.comp_apply]
  by_cases hpair : a = i.castSucc ∧ b = i.succ
  · obtain ⟨rfl, rfl⟩ := hpair
    rw [Equiv.swap_apply_left, Equiv.swap_apply_right,
      ← neg_sub (p i.succ) (p i.castSucc)]
    have hdb : (p i.succ - p i.castSucc).val ≠ β := fun he => hne (by
      rw [← he, ZMod.natCast_zmod_val]; ring)
    rcases eq_or_ne (p i.succ - p i.castSucc) 0 with hz | hz
    · rw [hz, ZMod.val_zero] at hdb hd
      omega
    · rw [ZMod.neg_val, if_neg hz]
      omega
  · refine hp _ _ ?_
    rw [Fin.lt_def] at hab ⊢
    simp only [Equiv.swap_apply_def, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at hpair ⊢
    split_ifs <;> (try simp only [Fin.val_castSucc, Fin.val_succ]) <;> omega

/-! ### The submodule -/

variable {q v : Kˣ}

/-- The Laurent polynomials that vanish at every admissible point. -/
def vanishingSubmodule (q v : Kˣ) (β M : ℕ) : Submodule K (Laurent K n) where
  carrier := {f | ∀ p : Fin (n + 1) → ZMod M, IsAdmissiblePoint β p →
    evalPoint (pointCoord q v p) f = 0}
  zero_mem' p _ := map_zero _
  add_mem' hf hg p hp := by rw [map_add, hf p hp, hg p hp, add_zero]
  smul_mem' c f hf p hp := by rw [map_smul, hf p hp, smul_zero]

/-- The submodule is an ideal. -/
theorem mul_mem_vanishingSubmodule (g : Laurent K n) {f : Laurent K n}
    (hf : f ∈ vanishingSubmodule q v β M) : g * f ∈ vanishingSubmodule q v β M :=
  fun p hp => by rw [map_mul, hf p hp, mul_zero]

/-- The Demazure–Lusztig operators keep the vanishing at the admissible points. -/
theorem demazureLusztig_mem_vanishingSubmodule [NeZero M] (hβ : 0 < β)
    (hq : IsPrimitiveRoot q M) (ht : v ^ 2 = q ^ β) (i : Fin n) {f : Laurent K n}
    (hf : f ∈ vanishingSubmodule q v β M) :
    demazureLusztig v i f ∈ vanishingSubmodule q v β M := by
  intro p hp
  have hne : pointCoord q v p i.castSucc ≠ pointCoord q v p i.succ := fun h =>
    hp.coord_ne hβ (Fin.castSucc_lt_succ (i := i)) (pointCoord_injective hq h)
  rw [evalPoint_demazureLusztig v _ i f hne, hf p hp, mul_zero, sub_zero,
    show pointCoord q v p ∘ Equiv.swap i.castSucc i.succ =
      pointCoord q v (p ∘ Equiv.swap i.castSucc i.succ) from rfl]
  by_cases hs : IsAdmissiblePoint β (p ∘ Equiv.swap i.castSucc i.succ)
  · rw [hf _ hs, mul_zero]
  · have hx : pointCoord q v p i.succ = v ^ 2 * pointCoord q v p i.castSucc := by
      simp only [pointCoord]
      rw [hp.gap_of_not_swap i hs, pow_val_add hq.pow_eq_one,
        show q ^ ((β : ZMod M)).val = v ^ 2 by
          rw [ht, ← Int.cast_natCast, pow_val_eq_zpow hq.pow_eq_one, zpow_natCast]]
      rw [mul_comm (q ^ _) (v ^ 2), mul_left_comm]
    have hz : (v : K) * pointCoord q v p i.castSucc -
        (↑v⁻¹ : K) * pointCoord q v p i.succ = 0 := by
      rw [hx, Units.val_mul, Units.val_pow_eq_pow_val, ← mul_assoc, sq, ← mul_assoc,
        Units.inv_mul, one_mul, sub_self]
    rw [hz, zero_div, zero_mul]

/-- The shift and its inverse keep the vanishing at the admissible points. -/
theorem shift_mem_vanishingSubmodule [NeZero M] (hq : q ^ M = 1) {f : Laurent K n}
    (hf : f ∈ vanishingSubmodule q v β M) :
    scaledShift q 1 f ∈ vanishingSubmodule q v β M ∧
      (scaledShift q 1).symm f ∈ vanishingSubmodule q v β M := by
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩
  · rw [evalPoint_shift, rotateCoord_pointCoord hq, hf _ hp.rotate]
  · rw [← rotatePoint_unrotatePoint p, ← rotateCoord_pointCoord hq, ← evalPoint_shift,
      AlgEquiv.apply_symm_apply, hf _ hp.unrotate]

/-- The polynomials that vanish at the admissible points form a submodule of the polynomial
representation. -/
theorem polynomialRep_mem_vanishingSubmodule [NeZero M] (hβ : 0 < β)
    (hq : IsPrimitiveRoot q M) (ht : v ^ 2 = q ^ β) (H : ScaledAlgebra n q 1 v) :
    ∀ f : Laurent K n, f ∈ vanishingSubmodule q v β M →
      scaledRep n q 1 v H f ∈ vanishingSubmodule q v β M := by
  obtain ⟨hux, hup, hut⟩ := polynomialRep_units n q 1 v
  induction H using algebra_induction with
  | hc c =>
    intro f hf
    rw [AlgHom.commutes, Module.algebraMap_end_apply]
    exact Submodule.smul_mem _ c hf
  | hadd a b ha hb =>
    intro f hf
    rw [map_add, LinearMap.add_apply]
    exact add_mem (ha f hf) (hb f hf)
  | hmul a b ha hb =>
    intro f hf
    rw [map_mul, Module.End.mul_apply]
    exact ha _ (hb f hf)
  | ht i hi =>
    intro f hf
    have h : scaledRep n q 1 v (tUnit i : (ScaledAlgebra n q 1 v)ˣ) f =
        demazureLusztig v ⟨i, hi⟩ f :=
      (LinearMap.congr_fun (congrArg Units.val (hut i)) f).trans (heckeUnit_apply v hi f)
    rw [h]
    exact demazureLusztig_mem_vanishingSubmodule hβ hq ht ⟨i, hi⟩ hf
  | hx =>
    intro f hf
    have h : scaledRep n q 1 v (xUnit : (ScaledAlgebra n q 1 v)ˣ) f = mon (eps 0) * f :=
      (LinearMap.congr_fun (congrArg Units.val hux) f).trans (monUnit_apply _ f)
    rw [h]
    exact mul_mem_vanishingSubmodule _ hf
  | hxi =>
    intro f hf
    have h : scaledRep n q 1 v ((xUnit : (ScaledAlgebra n q 1 v)ˣ)⁻¹ : (ScaledAlgebra n q 1 v)ˣ) f =
        mon (-eps 0) * f :=
      LinearMap.congr_fun (congrArg Units.inv hux) f
    rw [h]
    exact mul_mem_vanishingSubmodule _ hf
  | hp =>
    intro f hf
    have h : scaledRep n q 1 v (piUnit : (ScaledAlgebra n q 1 v)ˣ) f = scaledShift q 1 f :=
      (LinearMap.congr_fun (congrArg Units.val hup) f).trans (shiftUnit_apply q 1 f)
    rw [h]
    exact (shift_mem_vanishingSubmodule hq.pow_eq_one hf).1
  | hpi =>
    intro f hf
    have h : scaledRep n q 1 v ((piUnit : (ScaledAlgebra n q 1 v)ˣ)⁻¹ : (ScaledAlgebra n q 1 v)ˣ) f =
        (scaledShift q 1).symm f :=
      LinearMap.congr_fun (congrArg Units.inv hup) f
    rw [h]
    exact (shift_mem_vanishingSubmodule hq.pow_eq_one hf).2

end DAHA.TypeA

end
