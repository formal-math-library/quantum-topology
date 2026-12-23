/-
Vectors transported along runs of a permutation of a finite set.
-/
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Runs of a permutation

A permutation of a finite set and a set of matched points cut the matched points into runs and
closed cycles.  Given linear transports along the permutation and conditions at the first and at
the last point of a run, the compatible families of vectors are the vectors at the starts of the
runs without condition and the fixed vectors of the transport around the closed cycles.

## Main definitions

* `BorderedFloer.CurvePairing.RunSystem`: the data.
* `BorderedFloer.CurvePairing.RunSystem.compatible`: the compatible families.
* `BorderedFloer.CurvePairing.RunSystem.compatibleEquiv`: their description.

## Main statements

* `BorderedFloer.CurvePairing.RunSystem.finrank_compatible`: their dimension.
-/

noncomputable section

namespace BorderedFloer.CurvePairing

universe u v

/-- A permutation with matched points, transports of vectors and the places where a family has to
vanish at a start or at an end of a run. -/
structure RunSystem (K : Type v) [Field K] (X : Type u) (M : Type u) [AddCommGroup M]
    [Module K M] where
  /-- The step. -/
  step : Equiv.Perm X
  /-- The matched points. -/
  matched : X → Prop
  /-- The transport of a step. -/
  transport : X → M ≃ₗ[K] M
  /-- A family vanishes here if a run starts here. -/
  zeroStart : X → Prop
  /-- A family vanishes here if a run ends here. -/
  zeroEnd : X → Prop

namespace RunSystem

variable {K : Type v} [Field K] {X M : Type u} [AddCommGroup M] [Module K M]
  (R : RunSystem K X M)

/-- The compatible families. -/
def compatible : Submodule K (X → M) where
  carrier := {f | ∀ x, (¬ R.matched x → f x = 0) ∧
    (R.matched x → R.matched (R.step x) → f (R.step x) = R.transport x (f x)) ∧
    (R.matched x → ¬ R.matched (R.step.symm x) → R.zeroStart x → f x = 0) ∧
    (R.matched x → ¬ R.matched (R.step x) → R.zeroEnd x → f x = 0)}
  zero_mem' x := ⟨fun _ => rfl, fun _ _ => (map_zero (R.transport x)).symm, fun _ _ _ => rfl,
    fun _ _ _ => rfl⟩
  add_mem' {f g} hf hg x := ⟨fun h => by simp [(hf x).1 h, (hg x).1 h],
    fun h h' => by simp [(hf x).2.1 h h', (hg x).2.1 h h'],
    fun h h' h'' => by simp [(hf x).2.2.1 h h' h'', (hg x).2.2.1 h h' h''],
    fun h h' h'' => by simp [(hf x).2.2.2 h h' h'', (hg x).2.2.2 h h' h'']⟩
  smul_mem' c f hf x := ⟨fun h => by simp [(hf x).1 h],
    fun h h' => by simp [(hf x).2.1 h h'],
    fun h h' h'' => by simp [(hf x).2.2.1 h h' h''],
    fun h h' h'' => by simp [(hf x).2.2.2 h h' h'']⟩

/-- The transport of `n` steps. -/
def along (x : X) : ℕ → M ≃ₗ[K] M
  | 0 => LinearEquiv.refl K M
  | n + 1 => (along x n).trans (R.transport (R.step^[n] x))

/-- The transport of a sum of numbers of steps. -/
theorem along_add (x : X) (a b : ℕ) (u : M) :
    R.along x (a + b) u = R.along (R.step^[a] x) b (R.along x a u) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    show R.transport (R.step^[a + b] x) (R.along x (a + b) u) =
      R.transport (R.step^[b] (R.step^[a] x)) (R.along (R.step^[a] x) b (R.along x a u))
    rw [ih, ← Function.iterate_add_apply, add_comm b a]

/-- A compatible family is transported along matched points. -/
theorem apply_iterate {f : X → M} (hf : f ∈ R.compatible) {x : X} :
    ∀ {n : ℕ}, (∀ i ≤ n, R.matched (R.step^[i] x)) → f (R.step^[n] x) = R.along x n (f x)
  | 0, _ => rfl
  | n + 1, h => by
    have h' := (hf (R.step^[n] x)).2.1 (h n n.le_succ)
      (by rw [← Function.iterate_succ_apply' R.step]; exact h _ le_rfl)
    rw [Function.iterate_succ_apply', h',
      apply_iterate hf fun i hi => h i (hi.trans n.le_succ)]
    rfl

/-- The point lies on a cycle of matched points. -/
def IsCyclic (x : X) : Prop :=
  ∀ n, R.matched (R.step^[n] x)

/-- Steps back and forth cancel. -/
theorem iterate_step_symm (x : X) (n : ℕ) : R.step^[n] (R.step.symm^[n] x) = x :=
  (Function.LeftInverse.iterate R.step.apply_symm_apply n) x

variable [Finite X]

/-- A step back is an iterate of the step. -/
theorem exists_iterate_eq_symm_iterate (x : X) (n : ℕ) :
    ∃ k, R.step^[k] x = R.step.symm^[n] x := by
  have hs : R.step.symm = R.step ^ (orderOf R.step - 1) :=
    eq_comm.1 (inv_eq_of_mul_eq_one_left (by
      rw [← pow_succ, Nat.sub_add_cancel (orderOf_pos _), pow_orderOf_eq_one])).symm
  exact ⟨(orderOf R.step - 1) * n, by
    rw [hs, Equiv.Perm.coe_pow, Function.iterate_mul]⟩

omit [Finite X] in
/-- Being on a matched cycle does not change along the step. -/
theorem isCyclic_iterate {x : X} (h : R.IsCyclic x) (n : ℕ) : R.IsCyclic (R.step^[n] x) :=
  fun i => by rw [← Function.iterate_add_apply]; exact h _

/-- Being on a matched cycle does not change along the step back. -/
theorem isCyclic_symm {x : X} (h : R.IsCyclic x) (n : ℕ) : R.IsCyclic (R.step.symm^[n] x) := by
  obtain ⟨k, hk⟩ := R.exists_iterate_eq_symm_iterate x n
  exact hk ▸ R.isCyclic_iterate h k

/-- Off the cycles some point behind is not matched. -/
theorem exists_not_matched_behind {x : X} (h : ¬ R.IsCyclic x) :
    R.matched x → ∃ n, ¬ R.matched (R.step.symm^[n + 1] x) := by
  intro hx
  by_contra hc
  simp only [not_exists, not_not] at hc
  refine h fun i => ?_
  obtain ⟨k, hk⟩ := R.exists_iterate_eq_symm_iterate (R.step^[i] x) i
  have hback : R.step.symm^[i] (R.step^[i] x) = x :=
    (Function.LeftInverse.iterate R.step.symm_apply_apply i) x
  have hper : ∃ p, 0 < p ∧ R.step^[p] x = x := ⟨orderOf R.step, orderOf_pos _, by
    rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one]; rfl⟩
  obtain ⟨p, hp, hpx⟩ := hper
  have hi : R.step^[i] x = R.step.symm^[(p - 1) * i] x := by
    have e : R.step^[(p - 1) * i] (R.step^[i] x) = x := by
      rw [← Function.iterate_add_apply, show (p - 1) * i + i = p * i by
        conv_rhs => rw [show p = p - 1 + 1 by omega, add_mul, one_mul]]
      exact (Function.IsPeriodicPt.mul_const hpx i)
    conv_rhs => rw [← e]
    exact ((Function.LeftInverse.iterate R.step.symm_apply_apply _) _).symm
  rw [hi]
  rcases Nat.eq_zero_or_pos ((p - 1) * i) with h0 | h0
  · rw [h0]; exact hx
  · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' h0
    rw [hm]; exact hc m

open Classical in
/-- The number of matched points behind a point in its run. -/
def back (x : X) : ℕ :=
  if h : ∃ n, ¬ R.matched (R.step.symm^[n + 1] x) then Nat.find h else 0

open Classical in
/-- The number of matched points ahead of a point in its run. -/
def ahead (x : X) : ℕ :=
  if h : ∃ n, ¬ R.matched (R.step^[n + 1] x) then Nat.find h else 0

/-- The first point of the run. -/
def first (x : X) : X :=
  R.step.symm^[R.back x] x

/-- The last point of the run. -/
def last (x : X) : X :=
  R.step^[R.ahead x] x

/-- The points behind in the run are matched and the first one starts it. -/
theorem back_spec {x : X} (hx : R.matched x) (h : ¬ R.IsCyclic x) :
    (∀ i ≤ R.back x, R.matched (R.step.symm^[i] x)) ∧
      ¬ R.matched (R.step.symm^[R.back x + 1] x) := by
  classical
  have he := R.exists_not_matched_behind h hx
  simp only [back, dif_pos he]
  refine ⟨fun i hi => ?_, Nat.find_spec he⟩
  rcases i with - | i
  · exact hx
  · exact not_not.1 (Nat.find_min he (Nat.lt_of_succ_le hi))

omit [Finite X] in
/-- The points ahead in the run are matched and the last one ends it. -/
theorem ahead_spec {x : X} (hx : R.matched x) (h : ¬ R.IsCyclic x) :
    (∀ i ≤ R.ahead x, R.matched (R.step^[i] x)) ∧
      ¬ R.matched (R.step^[R.ahead x + 1] x) := by
  classical
  have he : ∃ n, ¬ R.matched (R.step^[n + 1] x) := by
    by_contra hc
    simp only [not_exists, not_not] at hc
    refine h fun i => ?_
    rcases i with - | i
    · exact hx
    · exact hc i
  simp only [ahead, dif_pos he]
  refine ⟨fun i hi => ?_, Nat.find_spec he⟩
  rcases i with - | i
  · exact hx
  · exact not_not.1 (Nat.find_min he (Nat.lt_of_succ_le hi))

omit [Finite X] in
/-- One step ahead increases the number of points behind by one. -/
theorem back_step {x : X} (_hx : R.matched x) (n : ℕ)
    (hn : (∀ i ≤ n, R.matched (R.step.symm^[i] x)) ∧ ¬ R.matched (R.step.symm^[n + 1] x)) :
    R.back (R.step x) = n + 1 := by
  classical
  have hshift : ∀ i, R.step.symm^[i + 1] (R.step x) = R.step.symm^[i] x := fun i => by
    rw [Function.iterate_succ_apply, Equiv.symm_apply_apply]
  have he : ∃ i, ¬ R.matched (R.step.symm^[i + 1] (R.step x)) :=
    ⟨n + 1, by rw [hshift]; exact hn.2⟩
  simp only [back, dif_pos he]
  refine (Nat.find_eq_iff he).2 ⟨by rw [hshift]; exact hn.2, fun i hi => ?_⟩
  rw [hshift, not_not]
  exact hn.1 i (Nat.lt_succ_iff.1 hi)

omit [Finite X] in
/-- One step ahead decreases the number of points ahead by one. -/
theorem last_step {x : X} (n : ℕ) (hn : R.matched (R.step x))
    (h : (∀ i ≤ n, R.matched (R.step^[i] x)) ∧ ¬ R.matched (R.step^[n + 1] x)) :
    R.last (R.step x) = R.step^[n] x := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := by
    rcases n with - | n
    · exact absurd hn h.2
    · exact ⟨n, rfl⟩
  have hshift : ∀ i, R.step^[i] (R.step x) = R.step^[i + 1] x :=
    fun i => (Function.iterate_succ_apply _ _ _).symm
  have he : ∃ i, ¬ R.matched (R.step^[i + 1] (R.step x)) :=
    ⟨m, by rw [hshift]; exact h.2⟩
  have : Nat.find he = m := (Nat.find_eq_iff he).2 ⟨by rw [hshift]; exact h.2, fun i hi => by
    rw [hshift, not_not]; exact h.1 _ (by omega)⟩
  rw [last, ahead, dif_pos he, this, hshift]

/-- The starts of the runs that carry a free vector. -/
def FreeStart : Type u :=
  {x : X // R.matched x ∧ ¬ R.matched (R.step.symm x) ∧ ¬ R.zeroStart x ∧ ¬ R.zeroEnd (R.last x)}

/-- The matched cycles. -/
def MatchedCycle : Type u :=
  {c : Quotient (Equiv.Perm.SameCycle.setoid R.step) // R.IsCyclic c.out}

instance : Finite R.FreeStart := Subtype.finite

instance : Finite R.MatchedCycle := Subtype.finite

/-- The chosen point of a matched cycle. -/
def base (c : R.MatchedCycle) : X :=
  c.1.out

/-- The transport around a matched cycle. -/
def monodromy (c : R.MatchedCycle) : M ≃ₗ[K] M :=
  R.along (R.base c) (Function.minimalPeriod R.step (R.base c))

/-- The vectors fixed by the transport around a matched cycle. -/
def fixed (c : R.MatchedCycle) : Submodule K M :=
  LinearMap.ker ((R.monodromy c : M →ₗ[K] M) - LinearMap.id)

omit [Finite X] in
theorem mem_fixed {c : R.MatchedCycle} {u : M} : u ∈ R.fixed c ↔ R.monodromy c u = u := by
  simp [fixed, sub_eq_zero]

/-- A fixed vector is transported to one value at each point of the cycle. -/
theorem along_eq_of_iterate_eq {c : R.MatchedCycle} {u : M} (hu : u ∈ R.fixed c) {a b : ℕ}
    (h : R.step^[a] (R.base c) = R.step^[b] (R.base c)) :
    R.along (R.base c) a u = R.along (R.base c) b u := by
  set p := Function.minimalPeriod R.step (R.base c) with hp
  have hq : ∀ q r, R.along (R.base c) (p * q + r) u = R.along (R.base c) r u := by
    intro q r
    induction q with
    | zero => rw [Nat.mul_zero, Nat.zero_add]
    | succ q ih =>
      rw [show p * (q + 1) + r = p + (p * q + r) by ring, along_add, hp,
        Function.iterate_minimalPeriod]
      rw [← hp, show R.along (R.base c) p u = u from R.mem_fixed.1 hu]
      exact ih
  have hpos : 0 < p := Function.minimalPeriod_pos_of_mem_periodicPts
    ⟨orderOf R.step, orderOf_pos _, by
      show R.step^[orderOf R.step] (R.base c) = R.base c
      rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one]; rfl⟩
  rw [← Nat.div_add_mod a p, ← Nat.div_add_mod b p, hq, hq]
  congr 2
  rw [← Function.iterate_mod_minimalPeriod_eq (n := a),
    ← Function.iterate_mod_minimalPeriod_eq (n := b), ← hp] at h
  exact (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod (Nat.mod_lt _ hpos)
    (Nat.mod_lt _ hpos)).1 h

/-- The cycle through a cyclic point is matched. -/
theorem isCyclic_out {x : X} (h : R.IsCyclic x) :
    R.IsCyclic (Quotient.mk (Equiv.Perm.SameCycle.setoid R.step) x).out ∧
      ∃ n, R.step^[n] (Quotient.mk (Equiv.Perm.SameCycle.setoid R.step) x).out = x := by
  have hs : R.step.SameCycle (Quotient.mk (Equiv.Perm.SameCycle.setoid R.step) x).out x :=
    Quotient.mk_out (s := Equiv.Perm.SameCycle.setoid R.step) x
  obtain ⟨i, hi⟩ := hs.symm.exists_nat_pow_eq
  obtain ⟨j, hj⟩ := hs.exists_nat_pow_eq
  rw [Equiv.Perm.coe_pow] at hi hj
  exact ⟨hi ▸ R.isCyclic_iterate h i, j, hj⟩

/-- The cycle of a cyclic point. -/
def cycleOf {x : X} (h : R.IsCyclic x) : R.MatchedCycle :=
  ⟨Quotient.mk _ x, (R.isCyclic_out h).1⟩

/-- A number of steps from the chosen point of its cycle to a cyclic point. -/
def offset {x : X} (h : R.IsCyclic x) : ℕ :=
  Classical.choose (R.isCyclic_out h).2

theorem iterate_offset {x : X} (h : R.IsCyclic x) :
    R.step^[R.offset h] (R.base (R.cycleOf h)) = x :=
  Classical.choose_spec (R.isCyclic_out h).2

open Classical in
/-- The family with given vectors at the free starts and on the cycles. -/
def extend (v : R.FreeStart → M) (w : ∀ c, R.fixed c) (x : X) : M :=
  if hc : R.IsCyclic x then R.along (R.base (R.cycleOf hc)) (R.offset hc) (w (R.cycleOf hc))
  else if R.matched x then
    R.along (R.first x) (R.back x)
      (if h : R.matched (R.first x) ∧ ¬ R.matched (R.step.symm (R.first x)) ∧
        ¬ R.zeroStart (R.first x) ∧ ¬ R.zeroEnd (R.last (R.first x)) then v ⟨R.first x, h⟩ else 0)
  else 0

/-- A start of a run is not cyclic. -/
theorem not_isCyclic_of_start {x : X} (h : ¬ R.matched (R.step.symm x)) : ¬ R.IsCyclic x :=
  fun hc => h (R.isCyclic_symm hc 1 0)

omit [Finite X] in
/-- The first point of a run is its own first point. -/
theorem back_eq_zero {x : X} (h : ¬ R.matched (R.step.symm x)) : R.back x = 0 := by
  classical
  have he : ∃ n, ¬ R.matched (R.step.symm^[n + 1] x) := ⟨0, h⟩
  simp only [back, dif_pos he]
  exact (Nat.find_eq_zero he).2 h

/-- The last point does not change along a run. -/
theorem last_iterate {x : X} (hc : ¬ R.IsCyclic x) :
    ∀ {n : ℕ}, (∀ i ≤ n, R.matched (R.step^[i] x)) → R.last (R.step^[n] x) = R.last x
  | 0, _ => rfl
  | n + 1, h => by
    have hn : R.matched (R.step^[n] x) := h n n.le_succ
    have hcn : ¬ R.IsCyclic (R.step^[n] x) := fun hh => hc (by
      have := R.isCyclic_symm hh n
      rwa [show R.step.symm^[n] (R.step^[n] x) = x from
        (Function.LeftInverse.iterate R.step.symm_apply_apply n) x] at this)
    rw [Function.iterate_succ_apply', R.last_step _ (by
      rw [← Function.iterate_succ_apply' R.step]; exact h _ le_rfl) (R.ahead_spec hn hcn)]
    exact last_iterate hc fun i hi => h i (hi.trans n.le_succ)

/-- The extension is compatible. -/
theorem extend_mem (v : R.FreeStart → M) (w : ∀ c, R.fixed c) :
    R.extend v w ∈ R.compatible := by
  classical
  intro x
  refine ⟨fun hx => ?_, fun hx hx' => ?_, fun hx hx' hz => ?_, fun hx hx' hz => ?_⟩
  · rw [extend, dif_neg (fun hc => hx (hc 0) : ¬ R.IsCyclic x), if_neg hx]
  · by_cases hc : R.IsCyclic x
    · have hc' : R.IsCyclic (R.step x) := R.isCyclic_iterate hc 1
      rw [extend, extend, dif_pos hc, dif_pos hc']
      have he : R.cycleOf hc' = R.cycleOf hc := Subtype.ext
        (Quotient.sound (show R.step.SameCycle (R.step x) x from ⟨-1, by simp⟩))
      have key : ∀ c, c = R.cycleOf hc → R.step^[R.offset hc'] (R.base c) = R.step x →
          R.along (R.base c) (R.offset hc') (w c : M) =
            R.transport x (R.along (R.base (R.cycleOf hc)) (R.offset hc) (w (R.cycleOf hc))) := by
        rintro c rfl h
        rw [R.along_eq_of_iterate_eq (w _).2 (b := R.offset hc + 1)
          (by rw [h, Function.iterate_succ_apply', R.iterate_offset hc])]
        show R.transport (R.step^[R.offset hc] _) _ = _
        rw [R.iterate_offset hc]
        rfl
      exact key _ he (R.iterate_offset hc')
    · have hc' : ¬ R.IsCyclic (R.step x) := fun h => hc (by
        simpa using R.isCyclic_symm h 1)
      have hb := R.back_step hx _ (R.back_spec hx hc)
      have hfirst : R.first (R.step x) = R.first x := by
        rw [first, first, hb, Function.iterate_succ_apply, Equiv.symm_apply_apply]
      rw [extend, extend, dif_neg hc, dif_neg hc', if_pos hx, if_pos hx', hfirst, hb]
      show R.transport (R.step^[R.back x] (R.first x)) _ = _
      rw [first, R.iterate_step_symm]
      rfl
  · rw [extend, dif_neg (R.not_isCyclic_of_start hx'), if_pos hx, first, R.back_eq_zero hx',
      dif_neg fun h => h.2.2.1 hz]
    rfl
  · have hc : ¬ R.IsCyclic x := fun h => hx' (h 1)
    obtain ⟨h₁, -⟩ := R.back_spec hx hc
    rw [extend, dif_neg hc, if_pos hx, dif_neg, map_zero]
    rintro ⟨-, -, -, h⟩
    refine h ?_
    have hlast : R.last (R.first x) = R.last x := by
      have := R.last_iterate (x := R.first x) (fun h' => hc (by
        have := R.isCyclic_iterate h' (R.back x)
        rwa [first, R.iterate_step_symm] at this)) (n := R.back x) (fun i hi => by
          rw [first, show R.back x = i + (R.back x - i) by omega, Function.iterate_add_apply,
            R.iterate_step_symm]
          exact h₁ _ (by omega))
      rw [first, R.iterate_step_symm] at this
      exact this.symm
    have : R.ahead x = 0 := by
      have he : ∃ n, ¬ R.matched (R.step^[n + 1] x) := ⟨0, hx'⟩
      simp only [ahead, dif_pos he]
      exact (Nat.find_eq_zero he).2 hx'
    rwa [hlast, last, this]

/-- Compatible families are the vectors at the free starts and the fixed vectors on the cycles. -/
def compatibleEquiv :
    R.compatible ≃ₗ[K] (R.FreeStart → M) × ((c : R.MatchedCycle) → R.fixed c) where
  toFun f := (fun s => f.1 s.1, fun c => ⟨f.1 (R.base c), by
    rw [R.mem_fixed, monodromy,
      ← R.apply_iterate f.2 fun i _ => (show R.IsCyclic (R.base c) from c.2) i,
      Function.iterate_minimalPeriod]⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun vw := ⟨R.extend vw.1 vw.2, R.extend_mem _ _⟩
  left_inv f := by
    classical
    refine Subtype.ext (funext fun x => ?_)
    simp only [extend]
    split_ifs with hc hx h
    · rw [← R.apply_iterate f.2 fun i _ =>
        (show R.IsCyclic (R.base (R.cycleOf hc)) from (R.cycleOf hc).2) i]
      exact congrArg f.1 (R.iterate_offset hc)
    · rw [← R.apply_iterate f.2 fun i hi => ?_, first, R.iterate_step_symm]
      rw [first, show R.back x = i + (R.back x - i) by omega, Function.iterate_add_apply,
        R.iterate_step_symm]
      exact (R.back_spec hx hc).1 _ (by omega)
    · rw [map_zero]
      obtain ⟨h₁, h₂⟩ := R.back_spec hx hc
      have hrun : ∀ i ≤ R.back x, R.matched (R.step^[i] (R.first x)) := fun i hi => by
        rw [first, show R.back x = i + (R.back x - i) by omega, Function.iterate_add_apply,
          R.iterate_step_symm]
        exact h₁ _ (by omega)
      have hs : ¬ R.matched (R.step.symm (R.first x)) := by
        rwa [first, ← Function.iterate_succ_apply' R.step.symm]
      have hfx : f.1 x = R.along (R.first x) (R.back x) (f.1 (R.first x)) := by
        rw [← R.apply_iterate f.2 hrun, first, R.iterate_step_symm]
      have hf0 : f.1 (R.first x) = 0 := by
        have hm : R.matched (R.first x) := hrun 0 (Nat.zero_le _)
        by_cases hz : R.zeroStart (R.first x)
        · exact (f.2 _).2.2.1 hm hs hz
        · have hz' : R.zeroEnd (R.last (R.first x)) := by
            by_contra hz'
            exact h ⟨hm, hs, hz, hz'⟩
          obtain ⟨a₁, a₂⟩ := R.ahead_spec hm (R.not_isCyclic_of_start hs)
          have := (f.2 _).2.2.2 (a₁ _ le_rfl)
            (by rwa [← Function.iterate_succ_apply' R.step]) hz'
          rw [R.apply_iterate f.2 a₁] at this
          exact (R.along _ _).map_eq_zero_iff.1 this
      rw [hfx, hf0, map_zero]
    · exact ((f.2 x).1 hx).symm
  right_inv vw := by
    classical
    refine Prod.ext (funext fun s => ?_) (funext fun c => Subtype.ext ?_)
    · obtain ⟨x, h₁, h₂, h₃⟩ := s
      show R.extend vw.1 vw.2 x = _
      rw [extend, dif_neg (R.not_isCyclic_of_start h₂), if_pos h₁]
      have h0 := R.back_eq_zero h₂
      have hx : R.first x = x := by rw [first, h0]; rfl
      simp only [hx, h0]
      rw [dif_pos ⟨h₁, h₂, h₃⟩]
      rfl
    · have hc : R.IsCyclic (R.base c) := c.2
      show R.extend vw.1 vw.2 (R.base c) = _
      rw [extend, dif_pos hc]
      have he : R.cycleOf hc = c := Subtype.ext (Quotient.out_eq c.1)
      have key : ∀ d, d = c → R.step^[R.offset hc] (R.base d) = R.base c →
          R.along (R.base d) (R.offset hc) (vw.2 d : M) = (vw.2 c : M) := by
        rintro d rfl h
        exact R.along_eq_of_iterate_eq (vw.2 _).2 (b := 0) h
      exact key _ he (R.iterate_offset hc)

/-- The dimension of the space of compatible families. -/
theorem finrank_compatible [Fintype R.FreeStart] [Fintype R.MatchedCycle]
    [FiniteDimensional K M] :
    Module.finrank K R.compatible =
      Fintype.card R.FreeStart * Module.finrank K M + ∑ c, Module.finrank K (R.fixed c) := by
  rw [R.compatibleEquiv.finrank_eq, Module.finrank_prod, Module.finrank_pi_fintype,
    Module.finrank_pi_fintype]
  simp

end RunSystem

end BorderedFloer.CurvePairing
