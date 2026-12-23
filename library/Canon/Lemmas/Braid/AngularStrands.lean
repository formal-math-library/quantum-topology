import Canon.Braid.Closure
import Canon.Lemmas.Braid.ConfLoop
import Canon.Knot.Basic
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# The strands of a link in angular form

A link in angular form winds around the vertical axis of `ℝ³`: its component `i` is
`t ↦ (ρ i t * cos (d i * t), ρ i t * sin (d i * t), ζ i t)` with a positive integer `d i` and
`ρ i > 0`. Such a link meets every half-plane bounded by the axis in `∑ i, d i` points, and as
the half-plane turns around the axis these points form a loop of configurations
(`Braid.IsConfLoop`), from which the link is recovered.

## Main definitions and results

* `Braid.AngularStrands.blockRotate d`: the monodromy, which rotates the `d i` strands of each
  component.
* `Braid.AngularStrands.spread d g`: a function of the parameter of the components, read on the
  strands as a function of the angle.
* `Braid.exists_confLoop_of_angular_form`: the strands of a link in angular form are a loop of
  configurations, and each component is the closed curve of one of its strands.
-/

open scoped Manifold ContDiff
open Real

namespace Braid

namespace AngularStrands

variable {m : ℕ}

/-- The position reached from `k` by `j` steps of the rotation of `Fin n`. -/
theorem val_finRotate_pow (n j : ℕ) (k : Fin n) :
    ((finRotate n ^ j) k).val = (k.val + j) % n := by
  cases n with
  | zero => exact k.elim0
  | succ n =>
    induction j with
    | zero => simp [Nat.mod_eq_of_lt k.isLt]
    | succ j ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, finRotate_apply, Fin.val_add, ih]
      simp only [Fin.val_one', Nat.add_mod_mod, Nat.mod_add_mod]
      rw [Nat.add_assoc]

/-- The permutation of the strands `(i, k)`, `k < d i`, that rotates each block `i`. -/
def blockRotate (d : Fin m → ℕ) : Equiv.Perm (Σ i : Fin m, Fin (d i)) :=
  Equiv.sigmaCongrRight fun i => finRotate (d i)

/-- The rotation of the blocks sends `(i, k)` to `(i, k + 1)`, cyclically. -/
theorem blockRotate_apply (d : Fin m → ℕ) (a : Σ i : Fin m, Fin (d i)) :
    blockRotate d a = ⟨a.1, finRotate (d a.1) a.2⟩ := rfl

/-- The powers of the rotation of the blocks. -/
theorem blockRotate_pow_apply (d : Fin m → ℕ) (j : ℕ) (a : Σ i : Fin m, Fin (d i)) :
    (blockRotate d ^ j) a = ⟨a.1, (finRotate (d a.1) ^ j) a.2⟩ := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, blockRotate_apply, pow_succ',
      Equiv.Perm.mul_apply]

/-- The powers of the rotation of the blocks, on a strand given by its block and its place. -/
theorem blockRotate_pow_mk (d : Fin m → ℕ) (j : ℕ) (i : Fin m) (k : Fin (d i)) :
    (blockRotate d ^ j) ⟨i, k⟩ = ⟨i, (finRotate (d i) ^ j) k⟩ :=
  blockRotate_pow_apply d j ⟨i, k⟩

/-- One step of the rotation of `Fin n`. -/
theorem val_finRotate (n : ℕ) (k : Fin n) : (finRotate n k).val = (k.val + 1) % n := by
  have h := val_finRotate_pow n 1 k
  rwa [pow_one] at h

/-- The functions `g i` of the parameter of the components, spread over the strands: the strand
`(i, k)` at the angle `θ` takes the value of `g i` at the parameter `(θ + 2πk) / d i`, the
`k`-th of the `d i` parameters at which the component `i` is at the angle `θ`. -/
noncomputable def spread (d : Fin m → ℕ) (g : Fin m → ℝ → ℝ) (a : Σ i : Fin m, Fin (d i))
    (θ : ℝ) : ℝ :=
  g a.1 ((θ + 2 * π * a.2.val) / d a.1)

/-- After a full turn a strand continues as the next strand of its block. -/
theorem spread_add_two_pi (d : Fin m → ℕ) (hd : ∀ i, 0 < d i) {g : Fin m → ℝ → ℝ}
    (hg : ∀ i, Function.Periodic (g i) (2 * π)) (a : Σ i : Fin m, Fin (d i)) (θ : ℝ) :
    spread d g a (θ + 2 * π) = spread d g (blockRotate d a) θ := by
  obtain ⟨i, k⟩ := a
  have hD : (d i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hd i).ne'
  simp only [spread, blockRotate_apply, val_finRotate]
  have hdm := Nat.div_add_mod (k.val + 1) (d i)
  have hdm' : ((k.val : ℝ) + 1) = d i * ((k.val + 1) / d i : ℕ) + ((k.val + 1) % d i : ℕ) := by
    exact_mod_cast hdm.symm
  have hx : (θ + 2 * π + 2 * π * (k.val : ℝ)) / d i =
      (θ + 2 * π * ((k.val + 1) % d i : ℕ)) / d i + ((k.val + 1) / d i : ℕ) * (2 * π) := by
    field_simp
    linear_combination (2 * π) * hdm'
  rw [hx]
  exact (hg i).nat_mul _ _

/-- Smooth functions spread over the strands are smooth. -/
theorem contDiff_spread (d : Fin m → ℕ) {g : Fin m → ℝ → ℝ} (hg : ∀ i, ContDiff ℝ ∞ (g i))
    (a : Σ i : Fin m, Fin (d i)) : ContDiff ℝ ∞ (spread d g a) := by
  unfold spread
  exact (hg a.1).comp ((contDiff_id.add contDiff_const).div_const _)

/-- The strand of the block `c` that passes through the point of parameter `0` of the component
`c`. -/
def anchor (d : Fin m → ℕ) (hd : ∀ i, 0 < d i) (c : Fin m) : Σ i : Fin m, Fin (d i) :=
  ⟨c, ⟨0, hd c⟩⟩

/-- On its anchor strand the component `c` is parametrised by the angle divided by `d c`. -/
theorem spread_anchor (d : Fin m → ℕ) (hd : ∀ i, 0 < d i) (g : Fin m → ℝ → ℝ) (c : Fin m)
    (t : ℝ) : spread d g (anchor d hd c) (d c * t) = g c t := by
  have hD : (d c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hd c).ne'
  simp only [spread, anchor, Nat.cast_zero, mul_zero, add_zero]
  rw [mul_div_cancel_left₀ _ hD]

/-- A strand lies in the cycle of the anchor of its block, and of no other anchor. -/
theorem sameCycle_anchor_iff (d : Fin m → ℕ) (hd : ∀ i, 0 < d i) (c : Fin m)
    (a : Σ i : Fin m, Fin (d i)) : (blockRotate d).SameCycle (anchor d hd c) a ↔ c = a.1 := by
  constructor
  · intro h
    obtain ⟨j, hj⟩ := h.exists_nat_pow_eq
    rw [blockRotate_pow_apply] at hj
    rw [← hj]
    rfl
  · intro h
    obtain ⟨i, k⟩ := a
    simp only at h
    subst h
    refine ⟨(k.val : ℤ), ?_⟩
    rw [zpow_natCast]
    show (blockRotate d ^ k.val) ⟨c, ⟨0, hd c⟩⟩ = ⟨c, k⟩
    rw [blockRotate_pow_mk]
    congr 1
    apply Fin.ext
    rw [val_finRotate_pow, zero_add]
    exact Nat.mod_eq_of_lt k.isLt

/-- The cycle of the anchor of the block `c` has `d c` strands. -/
theorem minimalPeriod_anchor (d : Fin m → ℕ) (hd : ∀ i, 0 < d i) (c : Fin m) :
    Function.minimalPeriod (blockRotate d) (anchor d hd c) = d c := by
  have key : ∀ j : ℕ, Function.IsPeriodicPt (blockRotate d) j (anchor d hd c) ↔ d c ∣ j := by
    intro j
    rw [Function.IsPeriodicPt, Function.IsFixedPt, Equiv.Perm.iterate_eq_pow]
    show (blockRotate d ^ j) ⟨c, ⟨0, hd c⟩⟩ = ⟨c, ⟨0, hd c⟩⟩ ↔ d c ∣ j
    rw [blockRotate_pow_mk]
    constructor
    · intro h
      have h2 : ((finRotate (d c) ^ j) ⟨0, hd c⟩).val = 0 :=
        congrArg Fin.val (eq_of_heq (Sigma.mk.inj h).2)
      rw [val_finRotate_pow, zero_add] at h2
      exact Nat.dvd_of_mod_eq_zero h2
    · intro h
      congr 1
      apply Fin.ext
      rw [val_finRotate_pow, zero_add]
      exact Nat.mod_eq_zero_of_dvd h
  apply Nat.dvd_antisymm
  · exact Function.IsPeriodicPt.minimalPeriod_dvd ((key _).mpr dvd_rfl)
  · exact (key _).mp (Function.isPeriodicPt_minimalPeriod _ _)

/-- The strands of a link in angular form are a loop of configurations, whose monodromy rotates
the strands of each component. -/
theorem isConfLoop_spread (d : Fin m → ℕ) (ρ ζ : Fin m → ℝ → ℝ)
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m)
    (hd : ∀ i, 0 < d i) (hρ : ∀ i, ContDiff ℝ ∞ (ρ i)) (hζ : ∀ i, ContDiff ℝ ∞ (ζ i))
    (hρp : ∀ i, Function.Periodic (ρ i) (2 * π)) (hζp : ∀ i, Function.Periodic (ζ i) (2 * π))
    (hpos : ∀ i t, 0 < ρ i t)
    (hL : ∀ i t, (L i t) 0 = ρ i t * cos (d i * t) ∧ (L i t) 1 = ρ i t * sin (d i * t) ∧
      (L i t) 2 = ζ i t) :
    IsConfLoop (blockRotate d) (spread d ρ) (spread d ζ) where
  contDiff_r := contDiff_spread d hρ
  contDiff_z := contDiff_spread d hζ
  pos a θ := hpos _ _
  inj θ a b hr hz := by
    obtain ⟨i, k⟩ := a
    obtain ⟨j, l⟩ := b
    have hDi : (d i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hd i).ne'
    have hDj : (d j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hd j).ne'
    simp only [spread] at hr hz
    have hsd : (d i : ℝ) * ((θ + 2 * π * (k.val : ℝ)) / d i) = θ + (k.val : ℕ) * (2 * π) := by
      field_simp
    have htd : (d j : ℝ) * ((θ + 2 * π * (l.val : ℝ)) / d j) = θ + (l.val : ℕ) * (2 * π) := by
      field_simp
    have hpt : L i ((θ + 2 * π * (k.val : ℝ)) / d i) = L j ((θ + 2 * π * (l.val : ℝ)) / d j) := by
      apply PiLp.ext
      intro c
      fin_cases c
      · show (L i _) 0 = (L j _) 0
        rw [(hL i _).1, (hL j _).1, hsd, htd, cos_add_nat_mul_two_pi, cos_add_nat_mul_two_pi, hr]
      · show (L i _) 1 = (L j _) 1
        rw [(hL i _).2.1, (hL j _).2.1, hsd, htd, sin_add_nat_mul_two_pi, sin_add_nat_mul_two_pi,
          hr]
      · show (L i _) 2 = (L j _) 2
        rw [(hL i _).2.2, (hL j _).2.2, hz]
    obtain ⟨hij, q, hq⟩ := L.injective hpt
    subst hij
    have hkl : (k.val : ℤ) - l.val = q * d i := by
      have h2pi : (2 * π) ≠ 0 := by positivity
      have h1 : ((k.val : ℝ) - l.val) = q * d i := by
        field_simp at hq
        apply mul_left_cancel₀ h2pi
        linear_combination hq
      exact_mod_cast h1
    have hzero : (k.val : ℤ) - l.val = 0 := by
      apply Int.eq_zero_of_abs_lt_dvd (m := (d i : ℤ))
      · exact ⟨q, by rw [hkl]; exact mul_comm _ _⟩
      · have hk := k.isLt
        have hl := l.isLt
        rw [abs_lt]
        constructor <;> omega
    have hkl' : k = l := Fin.ext (by omega)
    rw [hkl']
  shift_r := spread_add_two_pi d hd hρp
  shift_z := spread_add_two_pi d hd hζp

end AngularStrands

open AngularStrands ClosedBraid in
/-- **A link in angular form is swept by a loop of configurations.** Let the component `i` of a
link wind `d i` times around the vertical axis at constant angular speed, at the distance
`ρ i > 0` from the axis and at the height `ζ i`. Then the points of the link in the half-planes
bounded by the axis form a loop of configurations of `∑ i, d i` strands, whose monodromy rotates
the `d i` strands of each component `i`, and the component `i` is the closed curve of the strand
that passes through its point of parameter `0`. -/
theorem exists_confLoop_of_angular_form {m : ℕ} (d : Fin m → ℕ) (ρ ζ : Fin m → ℝ → ℝ)
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m)
    (hd : ∀ i, 0 < d i) (hρ : ∀ i, ContDiff ℝ ∞ (ρ i)) (hζ : ∀ i, ContDiff ℝ ∞ (ζ i))
    (hρp : ∀ i, Function.Periodic (ρ i) (2 * π)) (hζp : ∀ i, Function.Periodic (ζ i) (2 * π))
    (hpos : ∀ i t, 0 < ρ i t)
    (hL : ∀ i t, (L i t) 0 = ρ i t * cos (d i * t) ∧ (L i t) 1 = ρ i t * sin (d i * t) ∧
      (L i t) 2 = ζ i t) :
    ∃ (r z : (Σ i : Fin m, Fin (d i)) → ℝ → ℝ) (f : Fin m → Σ i : Fin m, Fin (d i)),
      IsConfLoop (blockRotate d) r z ∧
      (∀ a, ∃! c, (blockRotate d).SameCycle (f c) a) ∧
      ∀ c t, L c t =
        cyl (r (f c) (Function.minimalPeriod (blockRotate d) (f c) * t),
          z (f c) (Function.minimalPeriod (blockRotate d) (f c) * t))
          (Function.minimalPeriod (blockRotate d) (f c) * t) := by
  refine ⟨spread d ρ, spread d ζ, anchor d hd,
    isConfLoop_spread d ρ ζ L hd hρ hζ hρp hζp hpos hL, fun a => ?_, fun c t => ?_⟩
  · refine ⟨a.1, (sameCycle_anchor_iff d hd a.1 a).mpr rfl, fun c hc => ?_⟩
    exact (sameCycle_anchor_iff d hd c a).mp hc
  · rw [minimalPeriod_anchor, spread_anchor, spread_anchor]
    apply PiLp.ext
    intro k
    fin_cases k
    · exact (hL c t).1
    · exact (hL c t).2.1
    · exact (hL c t).2.2

end Braid
