/-
The periodic homeomorphism of the flat space that comes from a stretching.
-/
import Canon.Lemmas.BlobComplex.KirbySiebenmann.Regrouping.Product
import Canon.Lemmas.BlobComplex.KirbySiebenmann.Regrouping.Shear

/-!
# The regrouped homeomorphism

A stretching `φ` of a manifold `W` that is flat away from a plane gives a homeomorphism of `ℝ⁵`.
Let `ρ` lower the space between the two flat parts by a large number `N`.  Then `φ⁻¹ ∘ ρ` is the
translation by `-N` on the lower flat part, and takes every point of `W` there after finitely many
steps.  So a point of `ℝ⁵` is translated by `j * N` into the upper flat part, pushed down `2 * j`
times, and translated by `j * N` again; the result does not depend on `j` for `j` large.

## Main results

* `KirbySiebenmann.IsStretching.exists_periodic`.
-/

open Set Topology PLBlob Filter

noncomputable section

namespace KirbySiebenmann

theorem level_add_single (x : Fin 5 → ℝ) {i : Fin 5} (h : i ≠ 0 ∧ i ≠ 1) (s : ℝ) :
    level (x + Pi.single i s) = level x :=
  level_eq (by simp [h.1.symm]) (by simp [h.2.symm])

/-- The region below the lower flat part and far away from the core in the first two directions. -/
def IsLow (R : ℝ) (x : Fin 5 → ℝ) : Prop := x 4 ≤ -level x ∨ R ≤ |x 0| ∨ R ≤ |x 1|

theorem IsLow.sub {R : ℝ} {x : Fin 5 → ℝ} (hx : IsLow R x) {s : ℝ} (hs : 0 ≤ s) :
    IsLow R (x - Pi.single 4 s) := by
  refine hx.imp (fun h => ?_) fun h => by simpa using h
  rw [sub_eq_add_neg, ← Pi.single_neg, level_add_single x (by decide), Pi.add_apply,
    Pi.single_eq_same]
  linarith

theorem isAffineSelectionAt_level (x : Fin 5 → ℝ) : PL.IsAffineSelectionAt id level x := by
  have h (i : Fin 5) : PL.IsAffineSelectionAt id (fun y : Fin 5 → ℝ => |y i|) x :=
    ((PL.isAffineSelectionAt_affine (ι := id) (AffineMap.id ℝ (Fin 5 → ℝ))).apply i).abs
  exact (PL.isAffineSelectionAt_const _).max ((PL.isAffineSelectionAt_const _).min
    ((PL.isAffineSelectionAt_const _).sub (((h 0).max (h 1)).const_mul 3)))

variable {V : Type*} [NormedAddCommGroup V] {W : Set ((Fin 5 → ℝ) × V)}

/-- A point of `ℝ⁵`, raised to the upper flat part of `W`. -/
def IsFlatOutside.lift (hW : IsFlatOutside W) (x : Fin 5 → ℝ) : W :=
  ⟨(x + Pi.single 4 (max 0 (level x - x 4)), 0), (hW.mem_iff _ _ (isFar_one (by
    rw [level_add_single _ (by decide)]
    refine le_trans ?_ (le_abs_self _)
    rw [Pi.add_apply, Pi.single_eq_same]
    linarith [le_max_right 0 (level x - x 4)]))).2 rfl⟩

theorem IsFlatOutside.coe_lift (hW : IsFlatOutside W) {x : Fin 5 → ℝ} (h : level x ≤ x 4) :
    (hW.lift x).1 = (x, 0) := by
  simp [lift, max_eq_left (sub_nonpos.2 h)]

theorem IsFlatOutside.continuous_lift (hW : IsFlatOutside W) : Continuous hW.lift := by
  have := continuous_level
  refine (Continuous.prodMk ?_ continuous_const).subtype_mk _
  exact continuous_id.add ((continuous_single 4).comp (by fun_prop))

variable [NormedSpace ℝ V]

theorem IsFlatOutside.isAffineSelectionAt_lift (hW : IsFlatOutside W) (x : Fin 5 → ℝ) :
    PL.IsAffineSelectionAt id (fun y => (hW.lift y).1) x := by
  have h : PL.IsAffineSelectionAt id (fun y : Fin 5 → ℝ => y) x :=
    PL.isAffineSelectionAt_affine (ι := id) (AffineMap.id ℝ (Fin 5 → ℝ))
  exact (h.add (((PL.isAffineSelectionAt_const _).max
    ((isAffineSelectionAt_level x).sub (h.apply 4))).linear
      (LinearMap.single ℝ (fun _ : Fin 5 => ℝ) 4))).prodMk (PL.isAffineSelectionAt_const _)

/-- A vertical homeomorphism, followed by the inverse of a stretching. -/
def push (φ ρ : PLHomeo W W) (p : W) : W := φ.symm (ρ p)

/-- A stretching `φ`, with a vertical homeomorphism `ρ` that lowers the space between the flat parts
by more than the size of its support. -/
structure IsRegrouping (φ ρ : PLHomeo W W) (R N : ℝ) : Prop extends IsStretching φ R where
  flat : IsFlatOutside W
  coe_apply : ∀ p : W, (ρ p).1 = (shear N p.1.1, p.1.2)
  two_le : 2 ≤ R
  add_two_le : R + 2 ≤ N

variable {φ ρ : PLHomeo W W} {R N : ℝ} {p q : W} {x y : Fin 5 → ℝ}

namespace IsRegrouping

variable (h : IsRegrouping φ ρ R N)
include h

theorem three_le : 3 ≤ N := by linarith [h.two_le, h.add_two_le]

theorem pos : 0 < N := by linarith [h.three_le]

theorem snd_eq_zero (hp : level p.1.1 ≤ |p.1.1 4|) : p.1.2 = 0 :=
  (h.flat.mem_iff _ _ (isFar_one hp)).1 p.2

theorem snd_eq_zero_of_isLow (hp : IsLow R p.1.1) : p.1.2 = 0 := by
  rcases hp with hp | hp | hp
  · exact h.snd_eq_zero ((le_neg_of_le_neg hp).trans (neg_le_abs _))
  · exact (h.flat.mem_iff _ _ (.inl (by linarith [h.two_le]))).1 p.2
  · exact (h.flat.mem_iff _ _ (.inr (.inl (by linarith [h.two_le])))).1 p.2

theorem symm_eq_self (hp : IsFar R p.1.1) : φ.symm p = p := by
  conv_lhs => rw [← h.eq_self p hp]
  exact φ.symm_apply_apply p

/-- What lies below the upper flat part comes from the lower flat part. -/
theorem symm_le_neg (hp : p.1.1 4 ≤ level p.1.1) : (φ.symm p).1.1 4 ≤ -level (φ.symm p).1.1 :=
  ((h.cover (φ.symm p)).resolve_left (by simpa using hp)).le

theorem symm_le {m : ℝ} (hm : N ≤ m) (hp : p.1.1 4 ≤ level p.1.1 + m) :
    (φ.symm p).1.1 4 ≤ level (φ.symm p).1.1 + m := by
  by_cases hq : IsFar R (φ.symm p).1.1
  · have := h.eq_self _ hq
    rw [φ.apply_symm_apply] at this
    rwa [← this]
  · simp only [IsFar, not_or, not_le] at hq
    linarith [le_abs_self ((φ.symm p).1.1 4), hq.2.2, neg_one_le_level (φ.symm p).1.1,
      h.add_two_le]

/-- On the low region the push is a translation. -/
theorem push_of_isLow (hp : IsLow R p.1.1) : (push φ ρ p).1 = (p.1.1 - Pi.single 4 N, 0) := by
  have h1 : (ρ p).1 = (p.1.1 - Pi.single 4 N, 0) := by
    rw [h.coe_apply, shear_eq_sub h.pos, h.snd_eq_zero_of_isLow hp]
    rcases hp with hp | hp | hp
    exacts [.inr (.inr (.inl hp)), .inl (h.two_le.trans hp), .inr (.inl (h.two_le.trans hp))]
  rw [push, h.symm_eq_self, h1]
  rw [h1]
  rcases hp with hp | hp | hp
  · refine .inr (.inr (le_abs.2 (.inr ?_)))
    simp only [Pi.sub_apply, Pi.single_eq_same]
    linarith [neg_one_le_level p.1.1, h.add_two_le]
  · exact .inl (by simpa using hp)
  · exact .inr (.inl (by simpa using hp))

theorem iterate_push (hp : IsLow R p.1.1) (n : ℕ) :
    ((push φ ρ)^[n] p).1 = (p.1.1 - Pi.single 4 (n * N), 0) := by
  induction n with
  | zero => simp [← h.snd_eq_zero_of_isLow hp]
  | succ n ih =>
    rw [Function.iterate_succ_apply', h.push_of_isLow, ih]
    · simp only [sub_sub, ← Pi.single_add]
      congr 3
      push_cast
      ring
    · rw [ih]
      exact hp.sub (mul_nonneg n.cast_nonneg h.pos.le)

/-- The push takes everything below a height into the lower flat part. -/
theorem apply_le (hp : p.1.1 4 ≤ level p.1.1 + N) : (ρ p).1.1 4 ≤ level (ρ p).1.1 := by
  rw [h.coe_apply, level_shear, shear_four_le_iff h.pos]
  exact hp

theorem push_le {m : ℝ} (hm : N ≤ m) (hp : p.1.1 4 ≤ level p.1.1 + (m + N)) :
    (push φ ρ p).1.1 4 ≤ level (push φ ρ p).1.1 + m := by
  refine h.symm_le hm ?_
  rcases le_total (p.1.1 4) (level p.1.1 + N) with h' | h'
  · linarith [h.apply_le h', h.pos]
  · rw [h.coe_apply, level_shear, shear_eq_sub h.pos (.inr (.inr (.inr h')))]
    simp only [Pi.sub_apply, Pi.single_eq_same]
    linarith

theorem iterate_push_le (n : ℕ) (hp : p.1.1 4 ≤ level p.1.1 + (n + 1) * N) :
    ((push φ ρ)^[n] p).1.1 4 ≤ level ((push φ ρ)^[n] p).1.1 + N := by
  induction n generalizing p with
  | zero => simpa using hp
  | succ n ih =>
    refine ih (h.push_le (by nlinarith [h.pos, n.cast_nonneg (α := ℝ)]) ?_)
    push_cast at hp
    linarith

/-- The push cancels a translation above the level. -/
theorem push_lift (hx : level x ≤ x 4) :
    push φ ρ (φ.symm (h.flat.lift (x + Pi.single 4 N))) = φ.symm (h.flat.lift x) := by
  have h4 : (x + Pi.single 4 N : Fin 5 → ℝ) 4 = x 4 + N := by simp
  have hl : level (x + Pi.single 4 N) = level x := level_add_single x (by decide) N
  have h1 := h.flat.coe_lift (x := x + Pi.single 4 N) (by linarith [h.pos])
  have h2 : φ.symm (h.flat.lift (x + Pi.single 4 N)) = h.flat.lift (x + Pi.single 4 N) := by
    refine h.symm_eq_self (.inr (.inr (le_abs.2 (.inl ?_))))
    rw [h1]
    exact h4.ge.trans' (by linarith [neg_one_le_level x, h.add_two_le])
  refine congrArg φ.symm (Subtype.ext ?_)
  rw [h2, h.coe_apply, h1, h.flat.coe_lift hx,
    shear_eq_sub h.pos (.inr (.inr (.inr (by linarith)))), add_sub_cancel_right]

/-- The point `x` is translated by `j` steps into the upper flat part, then pushed down `2 * j`
times. -/
def approx (j : ℕ) (x : Fin 5 → ℝ) : W :=
  (push φ ρ)^[2 * j] (φ.symm (h.flat.lift (x + Pi.single 4 (j * N))))

/-- The `j`-th approximation of the regrouped homeomorphism. -/
def regroup (j : ℕ) (x : Fin 5 → ℝ) : Fin 5 → ℝ := (h.approx j x).1.1 + Pi.single 4 (j * N)

/-- At `x` the approximations do not change from the `j`-th one on. -/
def IsStable (j : ℕ) (x : Fin 5 → ℝ) : Prop :=
  level x ≤ x 4 + j * N ∧ IsLow R (h.approx j x).1.1

variable {h}

theorem IsStable.succ {j : ℕ} (hj : h.IsStable j x) :
    h.IsStable (j + 1) x ∧ h.regroup (j + 1) x = h.regroup j x := by
  have e : ((j + 1 : ℕ) * N : ℝ) = j * N + N := by push_cast; ring
  have h1 : h.approx (j + 1) x = push φ ρ (h.approx j x) := by
    have h2 := h.push_lift (x := x + Pi.single 4 (j * N))
      (by rw [level_add_single x (by decide)]; simpa using hj.1)
    rw [add_assoc, ← Pi.single_add] at h2
    rw [approx, approx, ← h2, e]
    exact Function.iterate_succ_apply' _ (2 * j) _
  have h2 := h.push_of_isLow hj.2
  rw [← h1] at h2
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [e]
    linarith [hj.1, h.pos]
  · rw [h2]
    exact hj.2.sub h.pos.le
  · rw [regroup, h2, e, add_comm (j * N : ℝ), Pi.single_add, ← add_assoc, sub_add_cancel, regroup]

theorem IsStable.of_le {i j : ℕ} (hi : h.IsStable i x) (hij : i ≤ j) :
    h.IsStable j x ∧ h.regroup j x = h.regroup i x := by
  induction j, hij using Nat.le_induction with
  | base => exact ⟨hi, rfl⟩
  | succ j _ ih => exact ⟨ih.1.succ.1, ih.1.succ.2.trans ih.2⟩

theorem IsStable.eq {i j : ℕ} (hi : h.IsStable i x) (hj : h.IsStable j x) :
    h.regroup i x = h.regroup j x :=
  (hi.of_le (le_max_left i j)).2.symm.trans (hj.of_le (le_max_right i j)).2

variable (h)

/-- A point that is lifted above the level by less than `N` times the number of pushes ends in the
lower flat part. -/
theorem iterate_push_lift_le {n : ℕ} (hx : level x ≤ x 4) (hx' : x 4 ≤ level x + (n + 1) * N) :
    ((push φ ρ)^[n] (φ.symm (h.flat.lift x))).1.1 4 ≤
      level ((push φ ρ)^[n] (φ.symm (h.flat.lift x))).1.1 + N := by
  refine h.iterate_push_le n (h.symm_le ?_ ?_)
  · nlinarith [h.pos, n.cast_nonneg (α := ℝ)]
  · rwa [h.flat.coe_lift hx]

theorem isStable {k : ℕ} (hx : |x 4| ≤ k) : h.IsStable (k + 1) x := by
  have h3 := h.three_le
  have hk := k.cast_nonneg (α := ℝ)
  have hx' := abs_le.1 hx
  have h0 : level x ≤ x 4 + (k + 1 : ℕ) * N := by
    push_cast
    nlinarith [level_le_two x]
  refine ⟨h0, ?_⟩
  have h1 := h.iterate_push_lift_le (x := x + Pi.single 4 ((k + 1 : ℕ) * N)) (n := 2 * k + 1)
    (by rw [level_add_single x (by decide)]; simpa using h0) (by
      rw [level_add_single x (by decide), Pi.add_apply, Pi.single_eq_same]
      push_cast
      nlinarith [neg_one_le_level x])
  rw [show h.approx (k + 1) x = φ.symm (ρ _) from Function.iterate_succ_apply' _ (2 * k + 1) _]
  exact .inl (h.symm_le_neg (h.apply_le h1))

omit h in
theorem isPL_push_iterate (n : ℕ) : IsPL (push φ ρ)^[n] := by
  induction n with
  | zero => exact isPL_id
  | succ n ih => exact ih.comp (φ.symm.isPL.comp ρ.isPL)

theorem continuous_lift_add (s : Fin 5 → ℝ) : Continuous fun y => h.flat.lift (y + s) :=
  h.flat.continuous_lift.comp (continuous_id.add continuous_const)

theorem continuous_regroup (j : ℕ) : Continuous (h.regroup j) :=
  ((continuous_fst.comp continuous_subtype_val).comp ((isPL_push_iterate _).continuous.comp
    (φ.symm.isPL.continuous.comp (h.continuous_lift_add _)))).add continuous_const

theorem isAffineSelectionAt_regroup (j : ℕ) (x : Fin 5 → ℝ) :
    PL.IsAffineSelectionAt id (h.regroup j) x := by
  have h1 : PL.IsAffineSelectionAt id (fun y : Fin 5 → ℝ => y + Pi.single 4 (j * N)) x :=
    (PL.isAffineSelectionAt_affine (ι := id) (AffineMap.id ℝ (Fin 5 → ℝ))).add
      (PL.isAffineSelectionAt_const _)
  have h2 := (h.flat.isAffineSelectionAt_lift _).comp h1
    (continuous_id.add continuous_const).continuousAt
  have h3 := (isPL_push_iterate (φ := φ) (ρ := ρ) (2 * j)).comp φ.symm.isPL
  have h4 := ((isPL_iff.1 h3).2 _).comp h2
    (h.continuous_lift_add (Pi.single 4 (j * N))).continuousAt
  exact (h4.linear (LinearMap.fst ℝ (Fin 5 → ℝ) V)).add (PL.isAffineSelectionAt_const _)

/-- The approximations have continuous right inverses. -/
theorem exists_rightInverse (k : ℕ) : ∃ g : {y : Fin 5 → ℝ | |y 4| ≤ k} → Fin 5 → ℝ,
    Continuous g ∧ ∀ y, h.IsStable (k + 1) (g y) ∧ h.regroup (k + 1) (g y) = y.1 := by
  have h3 := h.three_le
  have hk := k.cast_nonneg (α := ℝ)
  have hlow (y : {y : Fin 5 → ℝ | |y 4| ≤ k}) :
      (y.1 - Pi.single 4 ((k + 1 : ℕ) * N) : Fin 5 → ℝ) 4 ≤
        -level (y.1 - Pi.single 4 ((k + 1 : ℕ) * N)) := by
    have := (abs_le.1 y.2.out).2
    rw [Pi.sub_apply, Pi.single_eq_same]
    push_cast
    nlinarith [level_le_two (y.1 - Pi.single 4 ((k + 1) * N))]
  let q (y : {y : Fin 5 → ℝ | |y 4| ≤ k}) : W :=
    ⟨(y.1 - Pi.single 4 ((k + 1 : ℕ) * N), 0), (h.flat.mem_iff _ _ (isFar_one
      ((le_neg_of_le_neg (hlow y)).trans (neg_le_abs _)))).2 rfl⟩
  have hq : Continuous q := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  let p (y : {y : Fin 5 → ℝ | |y 4| ≤ k}) : W := φ ((fun z => ρ.symm (φ z))^[2 * (k + 1)] (q y))
  have hp : Continuous p := φ.isPL.continuous.comp
    (((ρ.symm.isPL.continuous.comp φ.isPL.continuous).iterate _).comp hq)
  have hpq (y) : (push φ ρ)^[2 * (k + 1)] (φ.symm (p y)) = q y := by
    rw [φ.symm_apply_apply]
    refine Function.RightInverse.iterate (fun z => ?_) _ _
    simp [push]
  have hup (y) : level (p y).1.1 ≤ (p y).1.1 4 := by
    by_contra! hy
    have h1 := h.symm_le_neg hy.le
    have h2 := h.iterate_push (.inl h1) (2 * (k + 1))
    rw [hpq] at h2
    have h4 : y.1 4 - (k + 1 : ℕ) * N = (φ.symm (p y)).1.1 4 - (2 * (k + 1) : ℕ) * N := by
      simpa [q] using congrFun (congrArg Prod.fst h2) 4
    have := (abs_le.1 y.2.out).1
    push_cast at h4
    nlinarith [neg_one_le_level (φ.symm (p y)).1.1]
  refine ⟨fun y => (p y).1.1 - Pi.single 4 ((k + 1 : ℕ) * N),
    (continuous_fst.comp (continuous_subtype_val.comp hp)).sub continuous_const, fun y => ?_⟩
  have hl : h.approx (k + 1) ((p y).1.1 - Pi.single 4 ((k + 1 : ℕ) * N)) = q y := by
    rw [approx, sub_add_cancel, ← hpq]
    refine congrArg _ (congrArg _ (Subtype.ext ((h.flat.coe_lift (hup y)).trans ?_)))
    exact Prod.ext rfl (h.snd_eq_zero ((hup y).trans (le_abs_self _))).symm
  refine ⟨⟨?_, hl ▸ .inl (hlow y)⟩, ?_⟩
  · rw [level_eq (y := (p y).1.1) (by simp) (by simp)]
    simpa using hup y
  · rw [regroup, hl]
    exact sub_add_cancel _ _

theorem regroup_injective {j : ℕ} (hx : h.IsStable j x) (hy : h.IsStable j y)
    (e : h.regroup j x = h.regroup j y) : x = y := by
  have h1 (z) (hz : h.IsStable j z) : (h.approx j z).1.2 = 0 := h.snd_eq_zero_of_isLow hz.2
  have h2 : h.approx j x = h.approx j y :=
    Subtype.ext (Prod.ext (add_right_cancel e) ((h1 x hx).trans (h1 y hy).symm))
  have h3 := φ.symm.injective ((φ.symm.injective.comp ρ.injective).iterate _ h2)
  have h4 (z) (hz : h.IsStable j z) : (h.flat.lift (z + Pi.single 4 (j * N))).1.1 =
      z + Pi.single 4 (j * N) := by
    rw [h.flat.coe_lift]
    rw [level_add_single z (by decide)]
    simpa using hz.1
  have h5 := congrArg (fun p : W => p.1.1) h3
  simp only [h4 x hx, h4 y hy] at h5
  exact add_right_cancel h5

/-- The approximations fit together to a homeomorphism. -/
theorem exists_homeo_eq_regroup : ∃ F : (Fin 5 → ℝ) ≃ₜ (Fin 5 → ℝ),
    (∀ x, PL.IsAffineSelectionAt id F x) ∧ ∀ j x, h.IsStable j x → F x = h.regroup j x := by
  let f (x : Fin 5 → ℝ) : Fin 5 → ℝ := h.regroup (⌈|x 4|⌉₊ + 1) x
  have hf {j x} (hj : h.IsStable j x) : f x = h.regroup j x := (h.isStable (Nat.le_ceil _)).eq hj
  have hf' {k : ℕ} {x : Fin 5 → ℝ} (hx : |x 4| ≤ k) : f x = h.regroup (k + 1) x :=
    hf (h.isStable hx)
  have near (x : Fin 5 → ℝ) : ∃ k : ℕ, ∀ᶠ y in 𝓝 x, |y 4| ≤ (k : ℝ) :=
    (exists_nat_gt |x 4|).imp fun k hk =>
      ((continuous_apply 4).abs.continuousAt.eventually_lt_const hk).mono fun _ => le_of_lt
  have hfe (x) : ∃ k : ℕ, f =ᶠ[𝓝 x] h.regroup k := by
    obtain ⟨k, hk⟩ := near x
    exact ⟨k + 1, hk.mono fun y => hf'⟩
  have hinj : Function.Injective f := fun x y e => by
    obtain ⟨k, hk⟩ := exists_nat_ge (max |x 4| |y 4|)
    have hx := (le_max_left _ _).trans hk
    have hy := (le_max_right _ _).trans hk
    rw [hf' hx, hf' hy] at e
    exact h.regroup_injective (h.isStable hx) (h.isStable hy) e
  choose g hg hgf using h.exists_rightInverse
  let e : (Fin 5 → ℝ) ≃ (Fin 5 → ℝ) := .ofBijective f ⟨hinj, fun y =>
    ⟨g ⌈|y 4|⌉₊ ⟨y, Nat.le_ceil |y 4|⟩, (hf (hgf _ _).1).trans (hgf _ _).2⟩⟩
  refine ⟨⟨e, continuous_iff_continuousAt.2 fun x => ?_, continuous_iff_continuousAt.2 fun y => ?_⟩,
    fun x => ?_, fun j x => hf⟩
  · obtain ⟨k, hk⟩ := hfe x
    exact (h.continuous_regroup k).continuousAt.congr hk.symm
  · obtain ⟨k, hk⟩ := near y
    refine ContinuousOn.continuousAt (continuousOn_iff_continuous_domRestrict.2 ?_) hk
    refine (hg k).congr fun z => ?_
    exact e.eq_symm_apply.2 ((hf (hgf _ _).1).trans (hgf _ _).2)
  · obtain ⟨k, hk⟩ := hfe x
    exact (h.isAffineSelectionAt_regroup k x).congr_of_eventuallyEq hk

section Periodic

variable {i : Fin 5} {n : ℤ} (hi : i = 2 ∨ i = 3)
include hi

theorem symm_add (hq : q.1 = p.1 + (Pi.single i (n : ℝ), 0)) :
    (φ.symm q).1 = (φ.symm p).1 + (Pi.single i (n : ℝ), 0) := by
  have e : φ ⟨_, h.flat.add_mem _ (φ.symm p).2 i n hi⟩ = q :=
    Subtype.ext (by rw [h.map_add (φ.symm p) _ i n hi rfl, φ.apply_symm_apply, hq])
  rw [← e, φ.symm_apply_apply]

theorem iterate_push_add (hq : q.1 = p.1 + (Pi.single i (n : ℝ), 0)) (m : ℕ) :
    ((push φ ρ)^[m] q).1 = ((push φ ρ)^[m] p).1 + (Pi.single i (n : ℝ), 0) := by
  induction m with
  | zero => exact hq
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    refine h.symm_add hi ?_
    rw [h.coe_apply, h.coe_apply, ih]
    exact Prod.ext (shear_add hi _) rfl

theorem regroup_add (j : ℕ) (x : Fin 5 → ℝ) :
    h.regroup j (x + Pi.single i (n : ℝ)) = h.regroup j x + Pi.single i (n : ℝ) := by
  have hi' : i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 4 := by rcases hi with rfl | rfl <;> decide
  have e (y : Fin 5 → ℝ) : (h.flat.lift (y + Pi.single i (n : ℝ))).1 =
      (h.flat.lift y).1 + (Pi.single i (n : ℝ), 0) := by
    refine Prod.ext ?_ (add_zero _).symm
    show _ + _ = _ + _ + _
    rw [level_add_single _ ⟨hi'.1, hi'.2.1⟩, Pi.add_apply, Pi.single_eq_of_ne hi'.2.2.symm,
      add_zero, add_right_comm]
  have e' := h.iterate_push_add hi (h.symm_add hi (e (x + Pi.single 4 (j * N)))) (2 * j)
  rw [add_right_comm] at e'
  rw [regroup, approx, e', regroup]
  exact add_right_comm _ _ _

end Periodic

theorem regroup_succ_add_single {j : ℕ} (hj : h.IsStable j (x + Pi.single 4 N)) :
    h.regroup (j + 1) x + Pi.single 4 N = h.regroup j (x + Pi.single 4 N) := by
  have h1 : h.approx (j + 1) x = (push φ ρ)^[2] (h.approx j (x + Pi.single 4 N)) := by
    rw [approx, approx, ← Function.iterate_add_apply, add_assoc, ← Pi.single_add, mul_add_one,
      add_comm]
    push_cast
    rw [add_one_mul, add_comm N]
  rw [regroup, regroup, h1, h.iterate_push hj.2]
  ext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.single_apply]
  split_ifs <;> push_cast <;> ring

/-- Far away in the first two directions the approximations are the identity. -/
theorem regroup_eq_self {j : ℕ} (hx : R ≤ |x 0| ∨ R ≤ |x 1|) (hj : level x ≤ x 4 + j * N) :
    h.regroup j x = x := by
  have h1 : (h.flat.lift (x + Pi.single 4 (j * N))).1 = (x + Pi.single 4 (j * N), 0) := by
    refine h.flat.coe_lift ?_
    rw [level_add_single x (by decide)]
    simpa using hj
  have h2 : R ≤ |(x + Pi.single 4 (j * N) : Fin 5 → ℝ) 0| ∨
      R ≤ |(x + Pi.single 4 (j * N) : Fin 5 → ℝ) 1| := by simpa using hx
  rw [regroup, approx, h.symm_eq_self (by rw [h1]; exact h2.imp_right .inl),
    h.iterate_push (by rw [h1]; exact .inr h2), h1]
  ext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.single_apply]
  split_ifs <;> push_cast <;> ring

theorem regroup_eq_iff {j : ℕ} (hj : h.IsStable j x) (hp : IsLow R p.1.1) :
    h.regroup j x = p.1.1 ↔ (push φ ρ)^[j] p = h.approx j x := by
  rw [Subtype.ext_iff, h.iterate_push hp, Prod.ext_iff, sub_eq_iff_eq_add, eq_comm]
  exact (and_iff_left (h.snd_eq_zero_of_isLow hj.2).symm).symm

theorem iterate_push_lift (hx : level x ≤ x 4) (j : ℕ) :
    (push φ ρ)^[j] (φ.symm (h.flat.lift (x + Pi.single 4 (j * N)))) = φ.symm (h.flat.lift x) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 := h.push_lift (x := x + Pi.single 4 (j * N)) (by
      rw [level_add_single x (by decide), Pi.add_apply, Pi.single_eq_same]
      linarith [mul_nonneg j.cast_nonneg h.pos.le])
    rw [add_assoc, ← Pi.single_add, ← add_one_mul] at h1
    rw [Function.iterate_succ_apply]
    push_cast
    rw [h1, ih]

end IsRegrouping

/-- **Regrouping.**  A stretching gives a piecewise-linear homeomorphism of `ℝ⁵` that is periodic in
the last three directions.  It is the inverse of the stretching on the level, and carries what lies
below the level onto the preimage of what lies below the upper flat part. -/
theorem IsStretching.exists_periodic (hW : IsFlatOutside W) (hφ : IsStretching φ R) :
    ∃ (N : ℕ) (C : ℝ) (F : (Fin 5 → ℝ) ≃ₜ (Fin 5 → ℝ)), 0 < N ∧
      (∀ x, PL.IsAffineSelectionAt id F x) ∧
      (∀ x (i : Fin 5) (n : ℤ), i = 2 ∨ i = 3 →
        F (x + Pi.single i (n : ℝ)) = F x + Pi.single i (n : ℝ)) ∧
      (∀ x (n : ℤ), F (x + Pi.single 4 (n * N : ℝ)) = F x + Pi.single 4 (n * N : ℝ)) ∧
      (∀ x, C ≤ |x 0| ∨ C ≤ |x 1| → F x = x) ∧
      (∀ p : W, p.1.1 4 = level p.1.1 → F p.1.1 = (φ.symm p).1.1) ∧
      ∀ x, x 4 ≤ level x ↔ ∃ p : W, p.1.1 4 ≤ level p.1.1 ∧ (φ.symm p).1.1 = F x := by
  obtain ⟨N, hN⟩ := exists_nat_ge (max R 2 + 2)
  have h2 := le_max_right R 2
  obtain ⟨ρ, hρ⟩ := hW.exists_shear (N := N) (by linarith)
  have h : IsRegrouping φ ρ (max R 2) N :=
    { hφ with
      eq_self := fun p hp => hφ.eq_self p (hp.mono (le_max_left R 2))
      flat := hW
      coe_apply := hρ
      two_le := h2
      add_two_le := hN }
  obtain ⟨F, hF, e⟩ := h.exists_homeo_eq_regroup
  refine ⟨N, max R 2, F, by exact_mod_cast h.pos, hF, fun x i n hi => ?_, fun x n => ?_,
    fun x hx => ?_, fun p hp => ?_, fun x => ⟨fun hx => ?_, ?_⟩⟩
  · obtain ⟨k, hk⟩ := exists_nat_ge |x 4|
    rw [e _ _ (h.isStable hk), ← h.regroup_add hi]
    refine e _ _ (h.isStable ?_)
    rwa [Pi.add_apply, Pi.single_eq_of_ne (by rcases hi with rfl | rfl <;> decide), add_zero]
  · have hper : Function.Periodic (fun x => F x - x) (Pi.single 4 (N : ℝ)) := fun x => by
      obtain ⟨k, hk⟩ := exists_nat_ge (max |x 4| |x 4 + N|)
      have h1 := h.isStable (x := x + Pi.single 4 (N : ℝ)) (k := k)
        (by simpa using (le_max_right _ _).trans hk)
      have h3 := (h.isStable ((le_max_left _ _).trans hk)).succ.1
      show F _ - _ = F _ - _
      rw [e _ _ h1, ← h.regroup_succ_add_single h1, e _ _ h3]
      exact add_sub_add_right_eq_sub _ _ _
    have h1 := hper.zsmul n x
    rw [← Pi.single_smul, zsmul_eq_mul] at h1
    linear_combination h1
  · obtain ⟨k, hk⟩ := exists_nat_ge |x 4|
    rw [e _ _ (h.isStable hk), h.regroup_eq_self hx (h.isStable hk).1]
  · have h0 : h.approx 0 p.1.1 = φ.symm p := by
      have h1 : h.flat.lift p.1.1 = p := Subtype.ext ((h.flat.coe_lift hp.ge).trans
        (Prod.ext rfl (h.snd_eq_zero (hp.ge.trans (le_abs_self _))).symm))
      simp [IsRegrouping.approx, h1]
    have h1 : h.IsStable 0 p.1.1 := ⟨by simp [hp], by rw [h0]; exact .inl (h.symm_le_neg hp.le)⟩
    rw [e _ _ h1, IsRegrouping.regroup, h0]
    simp
  · obtain ⟨k, hk⟩ := exists_nat_ge |x 4|
    have hs := h.isStable hk
    have h1 := h.iterate_push_lift_le (x := x + Pi.single 4 ((k + 1 : ℕ) * (N : ℝ))) (n := k)
      (by rw [level_add_single x (by decide)]; simpa using hs.1)
      (by rw [level_add_single x (by decide)]; simpa using hx)
    refine ⟨_, h.apply_le h1, ?_⟩
    rw [e _ _ hs, eq_comm, h.regroup_eq_iff hs (.inl (h.symm_le_neg (h.apply_le h1))),
      IsRegrouping.approx, two_mul, Function.iterate_add_apply _ (k + 1) (k + 1)]
    exact congrArg _ (Function.iterate_succ_apply' (push φ ρ) k _).symm
  · rintro ⟨p, hp, hpF⟩
    by_contra! hx
    obtain ⟨k, hk⟩ := exists_nat_ge |x 4|
    have hs := h.isStable hk
    rw [e _ _ hs, eq_comm, h.regroup_eq_iff hs (.inl (h.symm_le_neg hp)), IsRegrouping.approx,
      two_mul, Function.iterate_add_apply _ (k + 1) (k + 1), h.iterate_push_lift hx.le] at hpF
    have h1 := φ.symm.injective ((φ.symm.injective.comp ρ.injective).iterate _ hpF)
    rw [h1, h.flat.coe_lift hx.le] at hp
    exact hx.not_ge hp

end KirbySiebenmann
