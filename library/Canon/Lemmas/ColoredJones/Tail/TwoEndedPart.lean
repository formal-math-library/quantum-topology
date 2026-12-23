/-
Parts of a diagram code that are attached at two darts, and their coloured state sums.
-/
import Canon.Lemmas.ColoredJones.Tail.MapContraction

/-!
# Two-ended parts of a code

A set `L` of crossings with two darts `u`, `v` is a two-ended part when the arcs at its other
darts join these among themselves.  With a vertex of valency two joined to `u` and `v` it is a map
of the kind that can be contracted; the kernel is the product of the weights of the crossings of
`L`, and each of these satisfies the raising identity.

## Main definitions

* `Diagram.PD.localWeight`: the weight of one crossing, for counts in `ℤ`.
* `Diagram.PD.IsTwoEnded`, `Diagram.PD.partState`: two-ended parts and their maps.

## Main results

* `Diagram.PD.vertexWeight_eq_prod_localWeight`: the weight of a state is the product of those
  of its crossings and its turns.
* `Diagram.PD.partState_contractible`: the map of a part is contractible when it is connected,
  satisfies Euler's formula and has the turns of a plane map at its faces.
* `Diagram.PD.partSum_eq`: the state sum of a part is a multiple of a single arc.
-/

open Finset ColoredJones.Tail

namespace Diagram

namespace PD

variable (D : PD)

/-- The first under dart of a crossing. -/
def underStart (c : D.Crossing) : ZMod 4 :=
  if D.oddOver c then 0 else 1

/-- The dart `c, i` is under exactly when `i` is `underStart c` or opposite to it. -/
theorem isOver_underStart (c : D.Crossing) (i : ZMod 4) :
    D.isOver (c, i) = false ↔ i = D.underStart c ∨ i = D.underStart c + 2 := by
  rw [D.isOver_eq, underStart]
  have key : ∀ (b : Bool) (i : ZMod 4), (decide (i = 1 ∨ i = 3) == b) = false ↔
      i = (if b then (0 : ZMod 4) else 1) ∨ i = (if b then (0 : ZMod 4) else 1) + 2 := by decide
  exact key _ _

variable {R : Type*} [CommRing R]

/-- The weight of the crossing `c`, zero where the counts are not those of a state there. -/
noncomputable def localWeight (η A : Rˣ) (φ : PowerSeries ℤ →+* R) (N : ℕ) (m : D.Dart → ℤ)
    (c : D.Crossing) : R :=
  if ∑ i : ZMod 4, m (c, i) = 2 * N then
    crossingWeight η A φ N (m (c, D.underStart c)) (m (c, D.underStart c + 1))
      (m (c, D.underStart c + 2)) (m (c, D.underStart c + 3))
  else 0

omit [CommRing R] in
/-- A sum over a crossing, begun at any of its darts. -/
theorem sum_crossing {M : Type*} [AddCommMonoid M] (f : ZMod 4 → M) (o : ZMod 4) :
    ∑ i, f i = f o + f (o + 1) + f (o + 2) + f (o + 3) := by
  rw [← Equiv.sum_comp (Equiv.addLeft o) f,
    show (univ : Finset (ZMod 4)) = {0, 1, 2, 3} by decide, sum_insert (by decide),
    sum_insert (by decide), sum_insert (by decide), sum_singleton]
  simp [add_assoc]

/-- The bounds on the counts where the weight of a crossing does not vanish. -/
theorem le_of_localWeight_ne_zero {η A : Rˣ} {φ : PowerSeries ℤ →+* R} {N : ℕ} {m : D.Dart → ℤ}
    {c : D.Crossing} (h : D.localWeight η A φ N m c ≠ 0) :
    (∀ i, 0 ≤ m (c, i) ∧ m (c, i) ≤ N) ∧ ∑ i : ZMod 4, m (c, i) = 2 * N ∧
      (N : ℤ) ≤ D.underSum m c := by
  rw [localWeight] at h
  obtain ⟨hs, hw⟩ : ∑ i : ZMod 4, m (c, i) = 2 * N ∧
      crossingWeight η A φ N (m (c, D.underStart c)) (m (c, D.underStart c + 1))
        (m (c, D.underStart c + 2)) (m (c, D.underStart c + 3)) ≠ 0 := by
    by_cases hs : ∑ i : ZMod 4, m (c, i) = 2 * N
    · exact ⟨hs, by rwa [if_pos hs] at h⟩
    · exact absurd (if_neg hs) h
  obtain ⟨h₀, h₁, h₂, h₃, hk⟩ := le_of_crossingWeight_ne_zero hw
  have hsum := sum_crossing (fun i => m (c, i)) (D.underStart c)
  refine ⟨fun i => ?_, hs, ?_⟩
  · obtain rfl | rfl | rfl | rfl : i = D.underStart c ∨ i = D.underStart c + 1 ∨
        i = D.underStart c + 2 ∨ i = D.underStart c + 3 :=
      (by decide : ∀ o i : ZMod 4, i = o ∨ i = o + 1 ∨ i = o + 2 ∨ i = o + 3) _ i
    all_goals omega
  · rw [underSum, sum_crossing _ (D.underStart c)]
    have hu : ∀ j, (j = D.underStart c ∨ j = D.underStart c + 2) →
        D.isOver (c, j) = false := fun j hj => (D.isOver_underStart c j).2 hj
    have ho : ∀ j, (j = D.underStart c + 1 ∨ j = D.underStart c + 3) →
        ¬ D.isOver (c, j) = false := fun j hj hf => by
      have := (D.isOver_underStart c j).1 hf
      clear hf
      revert hj this
      generalize D.underStart c = o
      revert o j
      decide
    rw [if_pos (hu _ (Or.inl rfl)), if_pos (hu _ (Or.inr rfl)), if_neg (ho _ (Or.inl rfl)),
      if_neg (ho _ (Or.inr rfl))]
    omega

/-- **The weight of a state is the product over its crossings, times the turns of its arcs.** -/
theorem vertexWeight_eq_prod_localWeight (η A : Rˣ) (φ : PowerSeries ℤ →+* R) (τ : D.Dart → ℤ)
    {N : ℕ} {m : D.Dart → ℕ} (hm : m ∈ D.vertexStates N) :
    D.vertexWeight η A φ τ N m =
      (∏ c, D.localWeight η A φ N (fun d => (m d : ℤ)) c) *
        ((η ^ ∑ d, τ d * m d : Rˣ) : R) := by
  obtain ⟨-, hsum, hunder⟩ := D.mem_vertexStates.1 hm
  set o := D.underStart with ho
  have hle : ∀ d : D.Dart, m d ≤ N := fun d => by
    have := ((D.mem_vertexStates).1 hm).1 d
    omega
  have hU : ∀ c {M : Type} [AddCommMonoid M] (f : D.Dart → M),
      D.underSum f c = f (c, o c) + f (c, o c + 2) := by
    intro c M _ f
    rw [underSum, sum_crossing _ (o c), if_pos ((D.isOver_underStart c _).2 (Or.inl rfl)),
      if_pos ((D.isOver_underStart c _).2 (Or.inr rfl))]
    have ho' : ∀ j, (j = o c + 1 ∨ j = o c + 3) → ¬ D.isOver (c, j) = false := fun j hj hf => by
      have := (D.isOver_underStart c j).1 hf
      rw [← ho] at this
      clear hf
      revert hj this
      generalize o c = e
      revert e j
      decide
    rw [if_neg (ho' _ (Or.inl rfl)), if_neg (ho' _ (Or.inr rfl))]
    simp
  have hbp : ∀ c, D.bPartner (c, o c) = (c, o c + 3) ∧ D.bPartner (c, o c + 2) = (c, o c + 1) := by
    intro c
    have h₀ := (D.isOver_underStart c (o c)).2 (Or.inl rfl)
    have h₂ := (D.isOver_underStart c (o c + 2)).2 (Or.inr rfl)
    have e₃ : o c + 3 = o c - 1 := by
      rw [sub_eq_add_neg]
      exact congrArg (o c + ·) (by decide : (3 : ZMod 4) = -1)
    have e₁ : o c + 1 = o c + 2 - 1 := by ring
    rw [bPartner, bPartner, smooth, smooth, if_neg (by rw [h₀]; decide),
      if_neg (by rw [h₂]; decide), e₃, e₁]
    exact ⟨rfl, rfl⟩
  have hlocal : ∀ c, D.localWeight η A φ N (fun d => (m d : ℤ)) c =
      ((A ^ ((N : ℤ) ^ 2 - 2 * D.underSum (fun d => ((N : ℤ) - m d) * m (D.bPartner d)) c) *
        η ^ (2 * (D.underSum (fun d => (m d : ℤ)) c - N)) : Rˣ) : R) *
        φ ((qPochhammerSelf PowerSeries.X (m (c, o c)) *
          PowerSeries.invOfUnit (qPochhammerSelf PowerSeries.X (N - m (c, o c))) 1) *
          (qPochhammerSelf PowerSeries.X (m (c, o c + 2)) *
          PowerSeries.invOfUnit (qPochhammerSelf PowerSeries.X (N - m (c, o c + 2))) 1) *
          PowerSeries.invOfUnit (qPochhammerSelf PowerSeries.X (D.underSum m c - N)) 1) := by
    intro c
    have hs : ∑ i : ZMod 4, ((m (c, i) : ℤ)) = 2 * N := by exact_mod_cast hsum c
    have hk := hunder c
    have e₁ := hle (c, o c)
    have e₂ := hle (c, o c + 2)
    rw [localWeight, if_pos hs, crossingWeight, hU c, hU c, hU c, (hbp c).1, (hbp c).2, ← ho]
    rw [hU c] at hk
    simp only [qNum, qDen, nonnegOne, map_mul,
      if_neg (show ¬ (m (c, o c) : ℤ) < 0 by omega),
      if_neg (show ¬ (m (c, o c + 1) : ℤ) < 0 by omega),
      if_neg (show ¬ (m (c, o c + 2) : ℤ) < 0 by omega),
      if_neg (show ¬ (m (c, o c + 3) : ℤ) < 0 by omega),
      if_neg (show ¬ (N : ℤ) - m (c, o c) < 0 by omega),
      if_neg (show ¬ (N : ℤ) - m (c, o c + 2) < 0 by omega),
      if_neg (show ¬ (m (c, o c) : ℤ) + m (c, o c + 2) - N < 0 by omega), Int.toNat_natCast,
      show ((N : ℤ) - m (c, o c)).toNat = N - m (c, o c) by omega,
      show ((N : ℤ) - m (c, o c + 2)).toNat = N - m (c, o c + 2) by omega,
      show ((m (c, o c) : ℤ) + m (c, o c + 2) - N).toNat = m (c, o c) + m (c, o c + 2) - N by
        omega, mul_one]
  simp only [hlocal, prod_mul_distrib, ← map_prod]
  rw [vertexWeight, vertexSeries]
  have hP : ∏ d ∈ D.underDarts, qPochhammerSelf PowerSeries.X (m d) *
      PowerSeries.invOfUnit (qPochhammerSelf (PowerSeries.X : PowerSeries ℤ) (N - m d)) 1 =
      ∏ c, (qPochhammerSelf PowerSeries.X (m (c, o c)) *
          PowerSeries.invOfUnit (qPochhammerSelf PowerSeries.X (N - m (c, o c))) 1) *
          (qPochhammerSelf PowerSeries.X (m (c, o c + 2)) *
          PowerSeries.invOfUnit (qPochhammerSelf PowerSeries.X (N - m (c, o c + 2))) 1) := by
    rw [show D.underDarts = univ.filter fun d => D.isOver d = false from rfl, prod_filter,
      Fintype.prod_prod_type]
    refine prod_congr rfl fun c _ => ?_
    rw [← prod_filter, show (univ.filter fun i => D.isOver (c, i) = false) =
      ({o c, o c + 2} : Finset (ZMod 4)) from ?_, prod_pair ?_]
    · intro e
      exact (by decide : ∀ e : ZMod 4, e ≠ e + 2) _ e
    · ext i
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton,
        D.isOver_underStart, ← ho]
  rw [hP]
  simp only [prod_mul_distrib, map_mul, map_prod]
  rw [← Units.coe_prod, mul_right_comm _ _ ((η ^ _ : Rˣ) : R), ← Units.val_mul]
  congr 2
  rw [weightAExponent, weightTurnExponent, transferSum, cornerForm, D.sum_underDarts]
  simp only [prod_mul_distrib, ContractionState.prod_zpow_eq_zpow_sum, sum_sub_distrib, ← mul_sum,
    sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul, zpow_add]
  simp only [mul_assoc, mul_comm, mul_left_comm]

/-- A set of crossings with two darts such that the other darts are joined among themselves. -/
structure IsTwoEnded (L : Finset D.Crossing) (u v : D.Dart) : Prop where
  mem_left : u.1 ∈ L
  mem_right : v.1 ∈ L
  ne : u ≠ v
  closed : ∀ y, y.1 ∈ L → y ≠ u → y ≠ v →
    (D.edge y).1 ∈ L ∧ D.edge y ≠ u ∧ D.edge y ≠ v

variable {D} {L : Finset D.Crossing} {u v : D.Dart}

/-- The arcs of a part: its two ends are joined to the darts of a new vertex. -/
def partFlipFun (D : PD) (L : Finset D.Crossing) (u v : D.Dart) : D.Dart ⊕ Bool → D.Dart ⊕ Bool
  | Sum.inl y => if y = u then Sum.inr false else if y = v then Sum.inr true
      else if y.1 ∈ L then Sum.inl (D.edge y) else Sum.inl y
  | Sum.inr false => Sum.inl u
  | Sum.inr true => Sum.inl v

/-- The arcs of a two-ended part form an involution. -/
theorem partFlipFun_involutive (h : D.IsTwoEnded L u v) :
    Function.Involutive (partFlipFun D L u v) := by
  rintro (y | _ | _)
  · by_cases h₁ : y = u
    · subst h₁
      simp [partFlipFun]
    by_cases h₂ : y = v
    · subst h₂
      simp [partFlipFun, h₁]
    by_cases h₃ : y.1 ∈ L
    · obtain ⟨e₁, e₂, e₃⟩ := h.closed y h₃ h₁ h₂
      simp [partFlipFun, h₁, h₂, h₃, e₁, e₂, e₃, D.edge_edge]
    · simp [partFlipFun, h₁, h₂, h₃]
  · simp [partFlipFun]
  · simp [partFlipFun, h.ne.symm]

/-- The rotation at the crossings of a part. -/
def partRot (D : PD) (L : Finset D.Crossing) : Equiv.Perm D.Dart where
  toFun d := if d.1 ∈ L then (d.1, d.2 + 1) else d
  invFun d := if d.1 ∈ L then (d.1, d.2 - 1) else d
  left_inv d := by by_cases h : d.1 ∈ L <;> simp [h]
  right_inv d := by by_cases h : d.1 ∈ L <;> simp [h]

/-- The map of a two-ended part, with turns `t` at the darts of the part: `Sum.inr false` is
joined to `u` and `Sum.inr true` to `v`. -/
noncomputable def partState (h : D.IsTwoEnded L u v) (η A : Rˣ) (φ : PowerSeries ℤ →+* R) (N : ℕ)
    (t : D.Dart → ℤ) : ContractionState (D.Dart ⊕ Bool) R where
  rot := Equiv.Perm.sumCongr (D.partRot L) (Equiv.swap false true)
  flip := (partFlipFun_involutive h).toPerm
  corner := Sum.elim (fun d => if d.1 ∈ L then 1 else 0) fun _ => 0
  turn := Sum.elim t fun b => if b then -t v else -t u
  weight m := ∏ c ∈ L, D.localWeight η A φ N (fun d => m (Sum.inl d)) c

/-- The state sum of a part with the value `x` at the new dart next to `u`. -/
noncomputable def partSum (h : D.IsTwoEnded L u v) (η A : Rˣ) (φ : PowerSeries ℤ →+* R) (N : ℕ)
    (t : D.Dart → ℤ) (x : ℤ) : R :=
  (partState h η A φ N t).stateSum η N (Sum.inr false) x

section Part

variable (h : D.IsTwoEnded L u v) (η A : Rˣ) (φ : PowerSeries ℤ →+* R) (N : ℕ) (t : D.Dart → ℤ)

/-- Every dart of the part is live in the map of the part. -/
theorem partFlip_inl_of_mem {y : D.Dart} (hy : y.1 ∈ L) :
    (partState h η A φ N t).flip (Sum.inl y) ≠ Sum.inl y := by
  show partFlipFun D L u v (Sum.inl y) ≠ Sum.inl y
  simp only [partFlipFun, hy, if_true]
  split_ifs <;> simp [D.edge_ne y]

/-- The inner darts of the map of a part are the darts at its crossings. -/
theorem mem_inner_partState {y : D.Dart ⊕ Bool} :
    y ∈ (partState h η A φ N t).inner (Sum.inr false) (Sum.inr true) ↔
      ∃ d : D.Dart, d.1 ∈ L ∧ y = Sum.inl d := by
  rw [ContractionState.mem_inner]
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    match y, h₁, h₂, h₃ with
    | Sum.inr false, _, h₂, _ => exact absurd rfl h₂
    | Sum.inr true, _, _, h₃ => exact absurd rfl h₃
    | Sum.inl d, h₁, _, _ =>
      refine ⟨d, by_contra fun hd => h₁ ?_, rfl⟩
      show partFlipFun D L u v (Sum.inl d) = Sum.inl d
      have e₁ : d ≠ u := fun e => hd (e ▸ h.mem_left)
      have e₂ : d ≠ v := fun e => hd (e ▸ h.mem_right)
      simp [partFlipFun, e₁, e₂, hd]
  · rintro ⟨d, hd, rfl⟩
    exact ⟨partFlip_inl_of_mem h η A φ N t hd, Sum.inl_ne_inr, Sum.inl_ne_inr⟩

/-- A vertex of the map of a part consists of the four darts of a crossing. -/
theorem cycleFinset_partState {d : D.Dart} (hd : d.1 ∈ L) :
    (partState h η A φ N t).rot.cycleFinset (Sum.inl d) =
      univ.image fun i : ZMod 4 => Sum.inl (d.1, i) := by
  ext y
  simp only [Equiv.Perm.mem_cycleFinset, mem_image, mem_univ, true_and]
  constructor
  · intro hy
    obtain ⟨n, rfl⟩ := hy.exists_nat_pow_eq
    clear hy
    induction n with
    | zero => exact ⟨d.2, rfl⟩
    | succ n ih =>
      obtain ⟨i, hi⟩ := ih
      refine ⟨i + 1, ?_⟩
      rw [pow_succ', Equiv.Perm.mul_apply, ← hi]
      simp [partState, partRot, hd]
  · rintro ⟨i, rfl⟩
    obtain ⟨k, rfl⟩ : ∃ k : Fin 4, i = d.2 + ((k : ℕ) : ZMod 4) :=
      (by decide : ∀ o i : ZMod 4, ∃ k : Fin 4, i = o + ((k : ℕ) : ZMod 4)) _ i
    generalize (k : ℕ) = n
    induction n with
    | zero => simpa using Equiv.Perm.SameCycle.refl _ _
    | succ n ih =>
      have e : (Sum.inl (d.1, d.2 + ((n + 1 : ℕ) : ZMod 4)) : D.Dart ⊕ Bool) =
          (partState h η A φ N t).rot (Sum.inl (d.1, d.2 + (n : ZMod 4))) := by
        simp [partState, partRot, hd, add_assoc]
      rw [e]
      exact Equiv.Perm.sameCycle_apply_right.2 ih

/-- A sum over a vertex of the map of a part is a sum over four darts. -/
theorem sum_cycleFinset_partState {M : Type*} [AddCommMonoid M] {d : D.Dart} (hd : d.1 ∈ L)
    (f : D.Dart ⊕ Bool → M) :
    ∑ y ∈ (partState h η A φ N t).rot.cycleFinset (Sum.inl d), f y =
      ∑ i : ZMod 4, f (Sum.inl (d.1, i)) := by
  rw [cycleFinset_partState h η A φ N t hd, sum_image]
  intro i _ j _ e
  exact congrArg Prod.snd (Sum.inl_injective e)

/-- A vertex of the map of a part has four darts. -/
theorem card_cycleFinset_partState {d : D.Dart} (hd : d.1 ∈ L) :
    ((partState h η A φ N t).rot.cycleFinset (Sum.inl d)).card = 4 := by
  rw [card_eq_sum_ones, sum_cycleFinset_partState h η A φ N t hd]
  simp

variable {η A} (hη : (η : R) ^ 4 = -(A : R) ^ 2)
  (hq : φ PowerSeries.X = ((A ^ (-4 : ℤ) : Rˣ) : R))
include hη hq

/-- Each crossing of a part satisfies the raising identity. -/
theorem isRaising_partState {d : D.Dart} (hd : d.1 ∈ L) :
    (partState h η A φ N t).IsRaising η A N (Sum.inl d) := by
  intro m c hm hc
  rw [sum_cycleFinset_partState h η A φ N t hd,
    card_cycleFinset_partState h η A φ N t hd] at hm
  rw [sum_cycleFinset_partState h η A φ N t hd]
  set o := D.underStart d.1 with ho
  set μ : ZMod 4 → ℤ := fun i => m (Sum.inl (d.1, i)) with hμ
  have hsum : μ o + μ (o + 1) + μ (o + 2) + μ (o + 3) = 2 * N + 1 := by
    rw [sum_crossing (fun i => m (Sum.inl (d.1, i))) o] at hm
    push_cast at hm
    simp only [hμ]
    omega
  have hrel : ∀ i, c (Sum.inl (d.1, i + 1)) =
      (raisingRatio η A N 1 (μ i) : R) * c (Sum.inl (d.1, i)) := by
    intro i
    have := hc (Sum.inl (d.1, i)) (Equiv.Perm.mem_cycleFinset.1 (by
      rw [cycleFinset_partState h η A φ N t hd]
      exact mem_image_of_mem _ (mem_univ i)))
    simpa [partState, partRot, hd, hμ] using this
  set rest : R :=
    ∏ c' ∈ L.erase d.1, D.localWeight η A φ N (fun e => m (Sum.inl e)) c' with hrest
  have hsplit : ∀ i, (partState h η A φ N t).weight
      (ContractionState.lower m (Sum.inl (d.1, i))) =
      D.localWeight η A φ N
        (fun e => ContractionState.lower m (Sum.inl (d.1, i)) (Sum.inl e)) d.1 * rest := by
    intro i
    show ∏ c' ∈ L, _ = _
    rw [← mul_prod_erase _ _ hd]
    refine congrArg₂ (· * ·) rfl (prod_congr rfl fun c' hc' => ?_)
    have hne : c' ≠ d.1 := (mem_erase.1 hc').1
    have e : ∀ j : ZMod 4, ContractionState.lower m (Sum.inl (d.1, i)) (Sum.inl (c', j)) =
        m (Sum.inl (c', j)) := fun j =>
      Function.update_of_ne (fun q => hne (congrArg Prod.fst (Sum.inl_injective q))) _ _
    simp only [localWeight, e]
  have hlow : ∀ i j, ContractionState.lower m (Sum.inl (d.1, i)) (Sum.inl (d.1, j)) =
      if j = i then μ j - 1 else μ j := by
    intro i j
    by_cases q : j = i
    · subst q
      simp [ContractionState.lower, hμ]
    · simp [ContractionState.lower, q, hμ]
  have hterm : ∀ i, D.localWeight η A φ N
      (fun e => ContractionState.lower m (Sum.inl (d.1, i)) (Sum.inl e)) d.1 =
      crossingWeight η A φ N (if o = i then μ o - 1 else μ o)
        (if o + 1 = i then μ (o + 1) - 1 else μ (o + 1))
        (if o + 2 = i then μ (o + 2) - 1 else μ (o + 2))
        (if o + 3 = i then μ (o + 3) - 1 else μ (o + 3)) := by
    intro i
    rw [localWeight, if_pos ?_, hlow, hlow, hlow, hlow, ← ho]
    rw [sum_crossing _ o, hlow, hlow, hlow, hlow]
    have key := (by decide : ∀ o i : ZMod 4,
      (o = i ∧ ¬ o + 1 = i ∧ ¬ o + 2 = i ∧ ¬ o + 3 = i) ∨
        (¬ o = i ∧ o + 1 = i ∧ ¬ o + 2 = i ∧ ¬ o + 3 = i) ∨
        (¬ o = i ∧ ¬ o + 1 = i ∧ o + 2 = i ∧ ¬ o + 3 = i) ∨
        (¬ o = i ∧ ¬ o + 1 = i ∧ ¬ o + 2 = i ∧ o + 3 = i)) o i
    rcases key with ⟨a, b, c, e⟩ | ⟨a, b, c, e⟩ | ⟨a, b, c, e⟩ | ⟨a, b, c, e⟩
    · rw [if_pos a, if_neg b, if_neg c, if_neg e]
      omega
    · rw [if_neg a, if_pos b, if_neg c, if_neg e]
      omega
    · rw [if_neg a, if_neg b, if_pos c, if_neg e]
      omega
    · rw [if_neg a, if_neg b, if_neg c, if_pos e]
      omega
  simp only [hsplit, hterm]
  rw [sum_crossing _ o]
  have hne := (by decide : ∀ o : ZMod 4, o ≠ o + 1 ∧ o ≠ o + 2 ∧ o ≠ o + 3 ∧ o + 1 ≠ o + 2 ∧
    o + 1 ≠ o + 3 ∧ o + 2 ≠ o + 3) o
  obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆⟩ := hne
  simp only [n₁, n₂, n₃, n₄, n₅, n₆, n₁.symm, n₂.symm, n₃.symm, n₄.symm, n₅.symm, n₆.symm,
    if_true, if_false]
  have key := crossingWeight_raising (η := η) hη hq N hsum (c₀ := c (Sum.inl (d.1, o)))
    (c₁ := c (Sum.inl (d.1, o + 1))) (c₂ := c (Sum.inl (d.1, o + 2)))
    (c₃ := c (Sum.inl (d.1, o + 3))) (hrel o)
    (by rw [← hrel, add_assoc]; rfl) (by rw [← hrel, add_assoc]; rfl)
  linear_combination rest * key

/-- **The map of a two-ended part is contractible**, when its faces are those of a plane map. -/
theorem partState_contractible {S : ℤ}
    (hodd : ∀ y, y.1 ∈ L → y ≠ u → y ≠ v → t (D.edge y) = -t y)
    (hconn : ∀ s : Finset D.Crossing, s.Nonempty → s ⊆ L →
      (∀ y : D.Dart, y.1 ∈ s → y ≠ u → y ≠ v → (D.edge y).1 ∈ s) → u.1 ∈ s ∨ v.1 ∈ s)
    (heuler : Nat.card (Quotient (Equiv.Perm.SameCycle.setoid
      (partState h η A φ N t).facePerm)) = L.card + 2 + 4 * (D.numCrossings - L.card))
    (hface : ∀ y : D.Dart, y.1 ∈ L →
      ¬ (partState h η A φ N t).facePerm.SameCycle (Sum.inl y) (Sum.inr false) →
      ¬ (partState h η A φ N t).facePerm.SameCycle (Sum.inl y) (Sum.inr true) →
      (partState h η A φ N t).faceSum (Sum.inl y) = 4)
    (hS : (partState h η A φ N t).faceSum (Sum.inr false) = S) :
    (partState h η A φ N t).Contractible η A N (Sum.inr false) (Sum.inr true) S := by
  set P := partState h η A φ N t with hP
  have hinl : ∀ y, P.flip (Sum.inl y) = Sum.inl y ↔ ¬ y.1 ∈ L := fun y => by
    refine ⟨fun e hy => partFlip_inl_of_mem h η A φ N t hy e, fun hy => ?_⟩
    have e₁ : y ≠ u := fun e => hy (e ▸ h.mem_left)
    have e₂ : y ≠ v := fun e => hy (e ▸ h.mem_right)
    show partFlipFun D L u v (Sum.inl y) = Sum.inl y
    simp [partFlipFun, e₁, e₂, hy]
  refine
    { flip_flip := fun y => partFlipFun_involutive h y
      rot_of_flip_eq := ?_
      ne := by simp
      rot_left := by simp [hP, partState]
      rot_right := by simp [hP, partState]
      flip_left := by simp [hP, partState, partFlipFun]
      flip_right := by simp [hP, partState, partFlipFun]
      exists_inner := ⟨Sum.inl u, (mem_inner_partState h η A φ N t).2 ⟨u, h.mem_left, rfl⟩⟩
      even_card := ?_
      sum_corner := ?_
      turn_flip := ?_
      connected := ?_
      euler := ?_
      face_pos := ?_
      face_left := hS
      support := ?_
      raising := ?_
      weight_congr := ?_ }
  · rintro (y | _ | _) hy
    · simp [hP, partState, partRot, (hinl y).1 hy]
    all_goals simp [hP, partState, partFlipFun] at hy
  · intro y hy
    obtain ⟨d, hd, rfl⟩ := (mem_inner_partState h η A φ N t).1 hy
    rw [card_cycleFinset_partState h η A φ N t hd]
    decide
  · intro y hy
    obtain ⟨d, hd, rfl⟩ := (mem_inner_partState h η A φ N t).1 hy
    rw [card_cycleFinset_partState h η A φ N t hd, sum_cycleFinset_partState h η A φ N t hd]
    simp [hP, partState, hd]
  · rintro (y | _ | _) hy
    · have hyL : y.1 ∈ L := not_not.1 fun q => hy ((hinl y).2 q)
      by_cases h₁ : y = u
      · subst h₁
        simp [hP, partState, partFlipFun]
      by_cases h₂ : y = v
      · subst h₂
        simp [hP, partState, partFlipFun, h₁]
      simp [hP, partState, partFlipFun, h₁, h₂, hyL, hodd y hyL h₁ h₂]
    · simp [hP, partState, partFlipFun]
    · simp [hP, partState, partFlipFun]
  · intro s hs hlive hrot hflip
    have hu : Sum.inl u ∈ s → Sum.inr false ∈ s := fun hu => by
      simpa [hP, partState, partFlipFun] using hflip _ hu
    have hv : Sum.inl v ∈ s → Sum.inr false ∈ s := fun hv => by
      have h' : Sum.inr true ∈ s := by
        simpa [hP, partState, partFlipFun, h.ne.symm] using hflip _ hv
      simpa [hP, partState] using hrot _ h'
    by_cases hb : Sum.inr false ∈ s
    · exact hb
    have hb' : Sum.inr true ∉ s := fun h' => hb (by simpa [hP, partState] using hrot _ h')
    have hmemL : ∀ y : D.Dart, Sum.inl y ∈ s → y.1 ∈ L := fun y hy =>
      not_not.1 fun q => ContractionState.mem_live.1 (hlive hy) ((hinl y).2 q)
    have hwhole : ∀ y : D.Dart, Sum.inl y ∈ s → ∀ i, Sum.inl (y.1, i) ∈ s := by
      intro y hy i
      have hyL := hmemL y hy
      obtain ⟨k, rfl⟩ : ∃ k : Fin 4, i = y.2 + ((k : ℕ) : ZMod 4) :=
        (by decide : ∀ o i : ZMod 4, ∃ k : Fin 4, i = o + ((k : ℕ) : ZMod 4)) _ i
      generalize (k : ℕ) = n
      induction n with
      | zero => simpa using hy
      | succ n ih =>
        have := hrot _ ih
        simpa [hP, partState, partRot, hyL, add_assoc] using this
    set S' : Finset D.Crossing := L.filter fun c => Sum.inl (c, (0 : ZMod 4)) ∈ s with hS'
    have hne : S'.Nonempty := by
      obtain ⟨y, hy⟩ := hs
      match y, hy with
      | Sum.inr false, hy => exact absurd hy hb
      | Sum.inr true, hy => exact absurd hy hb'
      | Sum.inl y, hy => exact ⟨y.1, mem_filter.2 ⟨hmemL y hy, hwhole y hy 0⟩⟩
    have hcl : ∀ y : D.Dart, y.1 ∈ S' → y ≠ u → y ≠ v → (D.edge y).1 ∈ S' := by
      intro y hy h₁ h₂
      obtain ⟨hyL, hy0⟩ := mem_filter.1 hy
      have := hflip _ (hwhole (y.1, 0) hy0 y.2)
      rw [show P.flip (Sum.inl y) = Sum.inl (D.edge y) by
        simp [hP, partState, partFlipFun, h₁, h₂, hyL]] at this
      exact mem_filter.2 ⟨(h.closed y hyL h₁ h₂).1, hwhole _ this 0⟩
    rcases hconn S' hne (filter_subset _ _) hcl with h' | h'
    · exact absurd (hu (hwhole (u.1, 0) (mem_filter.1 h').2 u.2)) hb
    · exact absurd (hv (hwhole (v.1, 0) (mem_filter.1 h').2 v.2)) hb
  · have hlive : P.live = insert (Sum.inr false) (insert (Sum.inr true)
        ((univ.filter fun d : D.Dart => d.1 ∈ L).image Sum.inl)) := by
      ext y
      rw [ContractionState.mem_live]
      match y with
      | Sum.inl y => simp [hinl]
      | Sum.inr false => simp [hP, partState, partFlipFun]
      | Sum.inr true => simp [hP, partState, partFlipFun]
    have hcardD : (univ.filter fun d : D.Dart => d.1 ∈ L).card = 4 * L.card := by
      rw [show (univ.filter fun d : D.Dart => d.1 ∈ L) = L ×ˢ (univ : Finset (ZMod 4)) by
        ext; simp, card_product, card_univ, ZMod.card, mul_comm]
    have hlc : P.live.card = 4 * L.card + 2 := by
      rw [hlive, card_insert_of_notMem (by simp), card_insert_of_notMem (by simp),
        card_image_of_injective _ Sum.inl_injective, hcardD]
    have hV : Nat.card (Quotient (Equiv.Perm.SameCycle.setoid P.rot)) =
        L.card + 4 * (D.numCrossings - L.card) + 1 := by
      let lab : D.Dart ⊕ Bool → D.Dart ⊕ Unit := Sum.map
        (fun d => if d.1 ∈ L then (d.1, 0) else d) fun _ => ()
      let T : Finset (D.Dart ⊕ Unit) :=
        ((univ.filter fun d : D.Dart => d.1 ∈ L → d.2 = 0).image Sum.inl) ∪ {Sum.inr ()}
      have hT : ∀ y, lab y ∈ T := by
        rintro (y | y)
        · by_cases hy : y.1 ∈ L <;> simp [lab, T, hy]
        · simp [lab, T]
      have hstep : ∀ y, lab (P.rot y) = lab y := by
        rintro (y | y)
        · by_cases hy : y.1 ∈ L <;> simp [lab, hP, partState, partRot, hy]
        · simp [lab, hP, partState]
      have hiff : ∀ y z, P.rot.SameCycle y z ↔ lab y = lab z := by
        intro y z
        constructor
        · intro hyz
          obtain ⟨n, rfl⟩ := hyz.exists_nat_pow_eq
          clear hyz
          induction n with
          | zero => rfl
          | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, hstep, ← ih]
        · intro e
          match y, z, e with
          | Sum.inl y, Sum.inr z, e => simp [lab] at e
          | Sum.inr y, Sum.inl z, e => simp [lab] at e
          | Sum.inr y, Sum.inr z, e =>
            rcases eq_or_ne y z with rfl | hne
            · exact Equiv.Perm.SameCycle.refl _ _
            · refine ⟨1, ?_⟩
              cases y <;> cases z <;> simp_all [partState]
          | Sum.inl y, Sum.inl z, e =>
            simp only [lab, Sum.map_inl, Sum.inl.injEq] at e
            by_cases hy : y.1 ∈ L <;> by_cases hz : z.1 ∈ L <;>
              simp only [hy, hz, if_true, if_false] at e
            · have e' : z.1 = y.1 := (congrArg Prod.fst e).symm
              rw [← Equiv.Perm.mem_cycleFinset, cycleFinset_partState h η A φ N t hy]
              exact mem_image.2 ⟨z.2, mem_univ _, by rw [← e']⟩
            · exact absurd (congrArg Prod.fst e ▸ hy) hz
            · exact absurd (congrArg Prod.fst e ▸ hz) hy
            · rw [e]
      have hbij : Nat.card (Quotient (Equiv.Perm.SameCycle.setoid P.rot)) = Nat.card T := by
        refine Nat.card_eq_of_bijective (Quotient.lift (fun y => (⟨lab y, hT y⟩ : T))
          fun y z hyz => Subtype.ext ((hiff y z).1 hyz)) ⟨?_, ?_⟩
        · intro p q
          induction p using Quotient.inductionOn with
          | h y =>
            induction q using Quotient.inductionOn with
            | h z =>
              intro e
              exact Quotient.sound ((hiff y z).2 (congrArg Subtype.val e))
        · rintro ⟨z | z, hz⟩
          · refine ⟨Quotient.mk _ (Sum.inl z), Subtype.ext ?_⟩
            simp [T] at hz
            by_cases hy : z.1 ∈ L
            · show lab (Sum.inl z) = Sum.inl z
              simp only [lab, Sum.map_inl, hy, if_true, Sum.inl.injEq]
              exact Prod.ext rfl (hz hy).symm
            · simp [lab, hy]
          · exact ⟨Quotient.mk _ (Sum.inr false), Subtype.ext (by simp [lab])⟩
      rw [hbij, Nat.card_eq_fintype_card, Fintype.card_coe, card_union_of_disjoint (by simp),
        card_image_of_injective _ Sum.inl_injective, card_singleton]
      have hsplit : (univ.filter fun d : D.Dart => d.1 ∈ L → d.2 = 0) =
          (L ×ˢ ({0} : Finset (ZMod 4))) ∪ ((univ \ L) ×ˢ (univ : Finset (ZMod 4))) := by
        ext ⟨c, i⟩
        by_cases hc : c ∈ L <;> simp [hc, eq_comm]
      rw [hsplit, card_union_of_disjoint (disjoint_left.2 fun y hy hy' => by
        simp only [mem_product, mem_sdiff] at hy hy'; exact hy'.1.2 hy.1), card_product,
          card_product, card_sdiff_of_subset
          (subset_univ L)]
      simp [mul_comm]
    have hG : Fintype.card (D.Dart ⊕ Bool) = 4 * D.numCrossings + 2 := by
      simp [mul_comm]
    have hle : L.card ≤ D.numCrossings := by simpa using card_le_univ L
    rw [hV, hlc, hG]
    omega
  · rintro (y | _ | _) hy h₁ h₂
    · exact hface y (not_not.1 fun q => hy ((hinl y).2 q)) h₁ h₂
    · exact absurd (Equiv.Perm.SameCycle.refl _ _) h₁
    · exact absurd (Equiv.Perm.SameCycle.refl _ _) h₂
  · intro m hm y hy
    obtain ⟨d, hd, rfl⟩ := (mem_inner_partState h η A φ N t).1 hy
    have hw : D.localWeight η A φ N (fun e => m (Sum.inl e)) d.1 ≠ 0 := fun e =>
      hm (prod_eq_zero hd e)
    obtain ⟨hb, hs, -⟩ := D.le_of_localWeight_ne_zero hw
    rw [sum_cycleFinset_partState h η A φ N t hd, card_cycleFinset_partState h η A φ N t hd]
    refine ⟨(hb d.2).1, (hb d.2).2, ?_⟩
    push_cast
    linarith
  · intro y hy
    obtain ⟨d, hd, rfl⟩ := (mem_inner_partState h η A φ N t).1 hy
    exact isRaising_partState h φ N t hη hq hd
  · intro m m' hmm
    refine prod_congr rfl fun c hc => ?_
    have e : ∀ i, m (Sum.inl (c, i)) = m' (Sum.inl (c, i)) := fun i =>
      hmm _ ((mem_inner_partState h η A φ N t).2 ⟨(c, i), hc, rfl⟩)
    simp only [localWeight, e]

/-- **The state sum of a contractible part is a multiple of a single arc.** -/
theorem partSum_eq {S : ℤ}
    (hP : (partState h η A φ N t).Contractible η A N (Sum.inr false) (Sum.inr true) S) {x : ℕ}
    (hx : x ≤ N) :
    partSum h η A φ N t x = ((η ^ (-2 * S * x) : Rˣ) : R) * partSum h η A φ N t 0 := by
  have := ContractionState.stateSum_eq hη (fun i => isUnit_raisingFactor hq N i) hP hx
  rw [show (partState h η A φ N t).corner (Sum.inr true) = 0 from rfl, zero_sub] at this
  rw [show -2 * S * (x : ℤ) = 2 * -S * x by ring]
  exact this

end Part

end PD

end Diagram
