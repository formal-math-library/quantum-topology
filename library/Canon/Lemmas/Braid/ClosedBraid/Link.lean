import Canon.Braid.Closure
import Canon.Lemmas.Knot.CurveFamily
import Canon.Lemmas.Knot.Reparam
import Canon.Lemmas.Knot.Isotopy
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Data.Finset.Sort

/-!
# Links that wind around an axis

A family of `n` strands that wind around the vertical axis of `ℝ³` is described, in cylindrical
coordinates, by the radius and height `P k θ` of the strand `k` at the angle `θ`. If a full turn
carries every strand to the strand of its image under a permutation `ρ` of the slots, the
strands close up to a link with one component for each cycle of `ρ`. This file constructs that
link and proves the isotopy lemmas by which closed braids are compared.

## Main definitions and results

* `Braid.ClosedBraid.strandLink`: the link of a family of strands, its components taken through
  given base slots that meet every cycle of `ρ` once.
* `Braid.ClosedBraid.isotopic_of_strandFamily`: a smooth family of families of strands with the
  same permutation gives an isotopy of their links.
* `Braid.ClosedBraid.isotopic_of_strand_segment`: the special case of strands moved along
  straight segments in their half-planes.
* `Braid.ClosedBraid.equivalent_of_strands`: another choice of base slots gives an equivalent
  oriented link.
* `Braid.ClosedBraid.cycleMin`: the least slots of the cycles, a choice of base slots that
  always exists; `Braid.ClosedBraid.numCycles` is their number.
-/

open scoped Manifold ContDiff

namespace Braid

namespace ClosedBraid

variable {n : ℕ}


/-! ### Cylindrical coordinates -/

/-- The first coordinate of a point given in cylindrical coordinates. -/
theorem cyl_apply_zero (p : ℝ × ℝ) (θ : ℝ) : cyl p θ 0 = p.1 * Real.cos θ := rfl

/-- The second coordinate of a point given in cylindrical coordinates. -/
theorem cyl_apply_one (p : ℝ × ℝ) (θ : ℝ) : cyl p θ 1 = p.1 * Real.sin θ := rfl

/-- The height of a point given in cylindrical coordinates. -/
theorem cyl_apply_two (p : ℝ × ℝ) (θ : ℝ) : cyl p θ 2 = p.2 := rfl

/-- A point whose radius, height and angle depend smoothly on a parameter depends smoothly on
it. -/
theorem contDiff_cyl {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ × ℝ}
    {g : E → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ fun x => cyl (f x) (g x) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · simpa [cyl] using hf.fst.mul (Real.contDiff_cos.comp hg)
  · simpa [cyl] using hf.fst.mul (Real.contDiff_sin.comp hg)
  · simpa [cyl] using hf.snd

/-- Away from the axis cylindrical coordinates are unique: two points at positive distance from
the axis are equal only if they have the same radius and height and their angles differ by a
multiple of the full turn. -/
theorem cyl_eq_cyl {p p' : ℝ × ℝ} {θ θ' : ℝ} (hp : 0 < p.1) (hp' : 0 < p'.1)
    (h : cyl p θ = cyl p' θ') : p = p' ∧ ∃ m : ℤ, θ - θ' = m * (2 * Real.pi) := by
  have h0 : p.1 * Real.cos θ = p'.1 * Real.cos θ' := by
    have := congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => (v : Fin 3 → ℝ)) h) 0
    simpa [cyl] using this
  have h1 : p.1 * Real.sin θ = p'.1 * Real.sin θ' := by
    have := congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => (v : Fin 3 → ℝ)) h) 1
    simpa [cyl] using this
  have h2 : p.2 = p'.2 := by
    have := congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => (v : Fin 3 → ℝ)) h) 2
    simpa [cyl] using this
  have hsq : p.1 ^ 2 = p'.1 ^ 2 := by
    have e1 := Real.cos_sq_add_sin_sq θ
    have e2 := Real.cos_sq_add_sin_sq θ'
    have : (p.1 * Real.cos θ) ^ 2 + (p.1 * Real.sin θ) ^ 2 =
        (p'.1 * Real.cos θ') ^ 2 + (p'.1 * Real.sin θ') ^ 2 := by rw [h0, h1]
    nlinarith
  have hr : p.1 = p'.1 := by nlinarith
  have hc : Real.cos θ = Real.cos θ' := by
    rw [hr] at h0
    exact mul_left_cancel₀ hp'.ne' h0
  have hs : Real.sin θ = Real.sin θ' := by
    rw [hr] at h1
    exact mul_left_cancel₀ hp'.ne' h1
  refine ⟨Prod.ext hr h2, ?_⟩
  obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hc hs)
  exact ⟨m, by rw [hm]; ring⟩

/-- Adding full turns to the angle does not move a point. -/
theorem cyl_add_int_mul_two_pi (p : ℝ × ℝ) (θ : ℝ) (m : ℤ) :
    cyl p (θ + m * (2 * Real.pi)) = cyl p θ := by
  simp only [cyl, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

/-- The two horizontal coordinates of the velocity of a point that winds around the axis at
angular speed `d`, in terms of the rate of change of its radius. -/
theorem deriv_cyl_apply {P : ℝ → ℝ × ℝ} (hP : ContDiff ℝ ∞ P) (d t : ℝ) :
    deriv (fun t : ℝ => cyl (P (d * t)) (d * t)) t 0 =
        deriv (fun t : ℝ => (P (d * t)).1) t * Real.cos (d * t) +
          (P (d * t)).1 * (-Real.sin (d * t) * d) ∧
      deriv (fun t : ℝ => cyl (P (d * t)) (d * t)) t 1 =
        deriv (fun t : ℝ => (P (d * t)).1) t * Real.sin (d * t) +
          (P (d * t)).1 * (Real.cos (d * t) * d) := by
  have hγc : ContDiff ℝ ∞ fun t : ℝ => cyl (P (d * t)) (d * t) :=
    contDiff_cyl (hP.comp (contDiff_const.mul contDiff_id)) (contDiff_const.mul contDiff_id)
  have hγ' : HasDerivAt (fun t : ℝ => cyl (P (d * t)) (d * t))
      (deriv (fun t : ℝ => cyl (P (d * t)) (d * t)) t) t :=
    ((hγc.differentiable (by simp)) t).hasDerivAt
  have hr' : HasDerivAt (fun t : ℝ => (P (d * t)).1) (deriv (fun t : ℝ => (P (d * t)).1) t) t :=
    (((hP.fst.comp (contDiff_const.mul contDiff_id)).differentiable (by simp)) t).hasDerivAt
  have hlin : HasDerivAt (fun t : ℝ => d * t) d t := by
    simpa using (hasDerivAt_id t).const_mul d
  have hcos := hr'.mul ((Real.hasDerivAt_cos _).comp t hlin)
  have hsin := hr'.mul ((Real.hasDerivAt_sin _).comp t hlin)
  have hcoord : ∀ i : Fin 3, HasDerivAt (fun t : ℝ => cyl (P (d * t)) (d * t) i)
      (deriv (fun t : ℝ => cyl (P (d * t)) (d * t)) t i) t := by
    intro i
    have h1 := (hasFDerivWithinAt_euclidean.1 hγ'.hasFDerivAt.hasFDerivWithinAt i).hasFDerivAt
      Filter.univ_mem
    simpa using h1.hasDerivAt
  exact ⟨(hcoord 0).unique hcos, (hcoord 1).unique hsin⟩

/-- A point that winds around the axis at angular speed `d` sweeps the horizontal plane, seen
from above, at the rate `r ^ 2 * d`, where `r` is its distance from the axis: for `d > 0` it
turns counterclockwise. -/
theorem cyl_mul_deriv_sub {P : ℝ → ℝ × ℝ} (hP : ContDiff ℝ ∞ P) (d t : ℝ) :
    cyl (P (d * t)) (d * t) 0 * deriv (fun t : ℝ => cyl (P (d * t)) (d * t)) t 1 -
        cyl (P (d * t)) (d * t) 1 * deriv (fun t : ℝ => cyl (P (d * t)) (d * t)) t 0 =
      (P (d * t)).1 ^ 2 * d := by
  rw [(deriv_cyl_apply hP d t).1, (deriv_cyl_apply hP d t).2, cyl_apply_zero, cyl_apply_one]
  have hcs := Real.cos_sq_add_sin_sq (d * t)
  linear_combination (P (d * t)).1 ^ 2 * d * hcs

/-- A point that winds around the axis at angular speed `d > 0`, at positive distance from it,
has nonzero velocity. -/
theorem deriv_cyl_ne_zero {P : ℝ → ℝ × ℝ} (hP : ContDiff ℝ ∞ P) (hpos : ∀ θ, 0 < (P θ).1)
    {d : ℝ} (hd : 0 < d) (t : ℝ) : deriv (fun t : ℝ => cyl (P (d * t)) (d * t)) t ≠ 0 := by
  intro h0
  have h := cyl_mul_deriv_sub hP d t
  rw [h0] at h
  have hpos' := mul_pos (pow_pos (hpos (d * t)) 2) hd
  have h00 : (0 : EuclideanSpace ℝ (Fin 3)) 0 = 0 := rfl
  have h01 : (0 : EuclideanSpace ℝ (Fin 3)) 1 = 0 := rfl
  rw [h00, h01] at h
  linarith

/-! ### Periods of the slots under a permutation -/

/-- Every slot returns to itself after finitely many applications of a permutation of the
slots: its period is positive. -/
theorem minimalPeriod_pos (ρ : Equiv.Perm (Fin n)) (k : Fin n) :
    0 < Function.minimalPeriod ρ k := by
  apply Function.minimalPeriod_pos_of_mem_periodicPts
  refine Function.mk_mem_periodicPts (orderOf_pos ρ) ?_
  rw [Function.IsPeriodicPt, Function.IsFixedPt, Equiv.Perm.iterate_eq_pow, pow_orderOf_eq_one]
  rfl

/-- A permutation of the slots, applied as many times as the period of a slot, brings the slot
back to itself. -/
theorem pow_minimalPeriod_apply (ρ : Equiv.Perm (Fin n)) (k : Fin n) :
    (ρ ^ Function.minimalPeriod ρ k) k = k := by
  have h := Function.isPeriodicPt_minimalPeriod ρ k
  rw [Function.IsPeriodicPt, Function.IsFixedPt, Equiv.Perm.iterate_eq_pow] at h
  exact h

/-- A power of a permutation that fixes a slot has an exponent divisible by the period of the
slot. -/
theorem minimalPeriod_dvd_of_zpow_apply (ρ : Equiv.Perm (Fin n)) (k : Fin n) {m : ℤ}
    (h : (ρ ^ m) k = k) : (Function.minimalPeriod ρ k : ℤ) ∣ m := by
  have key : ∀ j : ℕ, (ρ ^ j) k = k → Function.minimalPeriod ρ k ∣ j := by
    intro j hj
    apply Function.IsPeriodicPt.minimalPeriod_dvd
    rw [Function.IsPeriodicPt, Function.IsFixedPt, Equiv.Perm.iterate_eq_pow]
    exact hj
  rcases Int.natAbs_eq m with hm | hm
  · rw [hm] at h ⊢
    rw [zpow_natCast] at h
    exact Int.natCast_dvd_natCast.2 (key _ h)
  · rw [hm] at h ⊢
    rw [zpow_neg, zpow_natCast, Equiv.Perm.inv_eq_iff_eq] at h
    exact (Int.dvd_neg).2 (Int.natCast_dvd_natCast.2 (key _ h.symm))

/-- Slots of the same cycle of a permutation have the same period. -/
theorem minimalPeriod_eq_of_sameCycle {ρ : Equiv.Perm (Fin n)} {k l : Fin n}
    (h : ρ.SameCycle k l) : Function.minimalPeriod ρ k = Function.minimalPeriod ρ l := by
  obtain ⟨j, rfl⟩ := h
  apply Nat.dvd_antisymm
  · apply Function.IsPeriodicPt.minimalPeriod_dvd
    rw [Function.IsPeriodicPt, Function.IsFixedPt, Equiv.Perm.iterate_eq_pow]
    have h1 := pow_minimalPeriod_apply ρ ((ρ ^ j) k)
    have h2 : (ρ ^ Function.minimalPeriod ρ ((ρ ^ j) k)) ((ρ ^ j) k) =
        (ρ ^ j) ((ρ ^ Function.minimalPeriod ρ ((ρ ^ j) k)) k) := by
      rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← zpow_natCast, ← zpow_add, ← zpow_add,
        add_comm]
    rw [h2] at h1
    exact (ρ ^ j).injective h1
  · apply Function.IsPeriodicPt.minimalPeriod_dvd
    rw [Function.IsPeriodicPt, Function.IsFixedPt, Equiv.Perm.iterate_eq_pow]
    have h1 := pow_minimalPeriod_apply ρ k
    rw [← Equiv.Perm.mul_apply, ← zpow_natCast, ← zpow_add, add_comm, zpow_add, zpow_natCast,
      Equiv.Perm.mul_apply, h1]

/-! ### Families of strands around the axis -/

/-- A family of strands in which a full turn carries every strand to the strand of its image
under a permutation `ρ` is carried by `j` full turns to the strands of the images under
`ρ ^ j`. -/
theorem apply_add_nat_mul_two_pi (ρ : Equiv.Perm (Fin n)) (P : Fin n → ℝ → ℝ × ℝ)
    (hρ : ∀ k θ, P k (θ + 2 * Real.pi) = P (ρ k) θ) (j : ℕ) (k : Fin n) (θ : ℝ) :
    P k (θ + j * (2 * Real.pi)) = P ((ρ ^ j) k) θ := by
  induction j generalizing k θ with
  | zero => simp
  | succ j ih =>
    have : θ + ((j + 1 : ℕ) : ℝ) * (2 * Real.pi) = θ + j * (2 * Real.pi) + 2 * Real.pi := by
      push_cast; ring
    rw [this, hρ, ih, pow_succ, Equiv.Perm.mul_apply]

/-- The same for any integer number of full turns, forwards or backwards. -/
theorem apply_add_int_mul_two_pi (ρ : Equiv.Perm (Fin n)) (P : Fin n → ℝ → ℝ × ℝ)
    (hρ : ∀ k θ, P k (θ + 2 * Real.pi) = P (ρ k) θ) (m : ℤ) (k : Fin n) (θ : ℝ) :
    P k (θ + m * (2 * Real.pi)) = P ((ρ ^ m) k) θ := by
  obtain ⟨j, rfl | rfl⟩ := Int.eq_nat_or_neg m
  · simpa using apply_add_nat_mul_two_pi ρ P hρ j k θ
  · have h := apply_add_nat_mul_two_pi ρ P hρ j ((ρ ^ j)⁻¹ k)
      (θ + ((-(j : ℤ) : ℤ) : ℝ) * (2 * Real.pi))
    have h1 : (ρ ^ j) ((ρ ^ j)⁻¹ k) = k := by simp
    rw [h1] at h
    rw [zpow_neg, zpow_natCast, ← h]
    congr 1
    push_cast
    ring



/-! ### The closed curves of a family of strands -/

/-- The strand of the slot `k`, followed for as many turns as the period of `k` under the
permutation of the slots, is a closed curve. -/
theorem periodic_strandCurve (ρ : Equiv.Perm (Fin n)) (P : Fin n → ℝ → ℝ × ℝ)
    (hρ : ∀ k θ, P k (θ + 2 * Real.pi) = P (ρ k) θ) (k : Fin n) :
    Function.Periodic (fun t : ℝ => cyl (P k (Function.minimalPeriod ρ k * t))
      (Function.minimalPeriod ρ k * t)) (2 * Real.pi) := by
  intro t
  have h1 : (Function.minimalPeriod ρ k : ℝ) * (t + 2 * Real.pi) =
      Function.minimalPeriod ρ k * t + (Function.minimalPeriod ρ k : ℕ) * (2 * Real.pi) := by
    ring
  have h2 := cyl_add_int_mul_two_pi (P k (Function.minimalPeriod ρ k * t))
    (Function.minimalPeriod ρ k * t) (Function.minimalPeriod ρ k : ℤ)
  simp only [Int.cast_natCast] at h2
  simp only
  rw [h1, apply_add_nat_mul_two_pi ρ P hρ, pow_minimalPeriod_apply, h2]

/-- Base slots that meet every cycle of the permutation of the slots once lie in different
cycles. -/
theorem eq_of_sameCycle_base {ρ : Equiv.Perm (Fin n)} {m : ℕ} {f : Fin m → Fin n}
    (hf : ∀ k : Fin n, ∃! c : Fin m, ρ.SameCycle (f c) k) {c c' : Fin m}
    (h : ρ.SameCycle (f c) (f c')) : c = c' :=
  (hf (f c')).unique h (Equiv.Perm.SameCycle.refl ρ (f c'))

/-- The closed curves of the strands through base slots that meet every cycle once are pairwise
disjoint, and each of them passes only once through each of its points. -/
theorem strandCurve_eq_imp (ρ : Equiv.Perm (Fin n)) (P : Fin n → ℝ → ℝ × ℝ)
    (hρ : ∀ k θ, P k (θ + 2 * Real.pi) = P (ρ k) θ)
    (hinj : ∀ θ, Function.Injective fun k => P k θ) (hpos : ∀ k θ, 0 < (P k θ).1)
    {m : ℕ} {f : Fin m → Fin n} (hf : ∀ k : Fin n, ∃! c : Fin m, ρ.SameCycle (f c) k)
    {c c' : Fin m} {s t : ℝ}
    (h : cyl (P (f c) (Function.minimalPeriod ρ (f c) * s)) (Function.minimalPeriod ρ (f c) * s) =
      cyl (P (f c') (Function.minimalPeriod ρ (f c') * t))
        (Function.minimalPeriod ρ (f c') * t)) :
    c = c' ∧ ∃ j : ℤ, s - t = j * (2 * Real.pi) := by
  obtain ⟨hp, q, hq⟩ := cyl_eq_cyl (hpos _ _) (hpos _ _) h
  have hθ : (Function.minimalPeriod ρ (f c) : ℝ) * s =
      Function.minimalPeriod ρ (f c') * t + q * (2 * Real.pi) := by linarith
  rw [hθ, apply_add_int_mul_two_pi ρ P hρ] at hp
  have hk : (ρ ^ q) (f c) = f c' := hinj _ hp
  have hc : c = c' := eq_of_sameCycle_base hf ⟨q, hk⟩
  subst hc
  refine ⟨rfl, ?_⟩
  obtain ⟨j, rfl⟩ := minimalPeriod_dvd_of_zpow_apply ρ (f c) hk
  refine ⟨j, ?_⟩
  have hd : (0 : ℝ) < Function.minimalPeriod ρ (f c) := by
    exact_mod_cast minimalPeriod_pos ρ (f c)
  have : (Function.minimalPeriod ρ (f c) : ℝ) * (s - t) =
      Function.minimalPeriod ρ (f c) * (j * (2 * Real.pi)) := by
    push_cast at hθ
    linarith
  exact mul_left_cancel₀ hd.ne' this

/-- The link formed by a family of `n` strands that wind around the vertical axis. The strand
`k` is at the angle `θ` at the radius and height `P k θ`; a full turn carries every strand to
the strand of its image under the permutation `ρ`, distinct strands never meet, and all strands
stay away from the axis. The component `c` of the link is the closed curve of the strand through
the base slot `f c`, the base slots meeting every cycle of `ρ` once. -/
noncomputable def strandLink (ρ : Equiv.Perm (Fin n)) (P : Fin n → ℝ → ℝ × ℝ) {m : ℕ}
    (f : Fin m → Fin n) (hf : ∀ k : Fin n, ∃! c : Fin m, ρ.SameCycle (f c) k)
    (hP : ∀ k, ContDiff ℝ ∞ (P k)) (hρ : ∀ k θ, P k (θ + 2 * Real.pi) = P (ρ k) θ)
    (hinj : ∀ θ, Function.Injective fun k => P k θ) (hpos : ∀ k θ, 0 < (P k θ).1) :
    Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m :=
  Knot.Link.ofContDiff
    (fun c t => cyl (P (f c) (Function.minimalPeriod ρ (f c) * t))
      (Function.minimalPeriod ρ (f c) * t))
    (fun c => contDiff_cyl ((hP (f c)).comp (contDiff_const.mul contDiff_id))
      (contDiff_const.mul contDiff_id))
    (fun c => periodic_strandCurve ρ P hρ (f c))
    (fun c t => deriv_cyl_ne_zero (hP (f c)) (hpos (f c))
      (Nat.cast_pos.2 (minimalPeriod_pos ρ (f c))) t)
    (fun _ _ _ _ h => strandCurve_eq_imp ρ P hρ hinj hpos hf h)

/-- The components of the link of a family of strands. -/
theorem strandLink_apply (ρ : Equiv.Perm (Fin n)) (P : Fin n → ℝ → ℝ × ℝ) {m : ℕ}
    (f : Fin m → Fin n) (hf : ∀ k : Fin n, ∃! c : Fin m, ρ.SameCycle (f c) k)
    (hP : ∀ k, ContDiff ℝ ∞ (P k)) (hρ : ∀ k θ, P k (θ + 2 * Real.pi) = P (ρ k) θ)
    (hinj : ∀ θ, Function.Injective fun k => P k θ) (hpos : ∀ k θ, 0 < (P k θ).1) (c : Fin m)
    (t : ℝ) : strandLink ρ P f hf hP hρ hinj hpos c t =
      cyl (P (f c) (Function.minimalPeriod ρ (f c) * t)) (Function.minimalPeriod ρ (f c) * t) :=
  rfl

/-- A link that winds around the axis along a family of strands consists of the points of the
strands: its image is the set of the points at the angle `θ`, radius and height `P k θ`. -/
theorem carrier_eq_of_strands (ρ : Equiv.Perm (Fin n)) (P : Fin n → ℝ → ℝ × ℝ)
    (hρ : ∀ k θ, P k (θ + 2 * Real.pi) = P (ρ k) θ) {m : ℕ} {f : Fin m → Fin n}
    (hf : ∀ k : Fin n, ∃! c : Fin m, ρ.SameCycle (f c) k)
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m)
    (hL : ∀ c t, L c t = cyl (P (f c) (Function.minimalPeriod ρ (f c) * t))
      (Function.minimalPeriod ρ (f c) * t)) :
    L.carrier = {x | ∃ (k : Fin n) (θ : ℝ), x = cyl (P k θ) θ} := by
  ext x
  simp only [Knot.Link.carrier, Set.mem_iUnion, Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨c, t, rfl⟩
    exact ⟨f c, _, hL c t⟩
  · rintro ⟨k, θ, rfl⟩
    obtain ⟨c, ⟨j, hj⟩, -⟩ := hf k
    have hd : (0 : ℝ) < Function.minimalPeriod ρ (f c) := by
      exact_mod_cast minimalPeriod_pos ρ (f c)
    refine ⟨c, (θ + j * (2 * Real.pi)) / Function.minimalPeriod ρ (f c), ?_⟩
    rw [hL, mul_div_cancel₀ _ hd.ne', apply_add_int_mul_two_pi ρ P hρ, hj,
      cyl_add_int_mul_two_pi]



/-! ### Isotopies of families of strands -/

/-- **Isotopy of links that wind around the axis.** Let `P u` be a family of families of strands
that depends smoothly on the parameter `u` and on the angle. Suppose that for every `u` in
`[0, 1]` a full turn carries every strand to the strand of its image under the fixed
permutation `ρ`, distinct strands never meet, and all strands stay away from the axis. Then the
link along the strands of `P 0` is isotopic to the link along the strands of `P 1`, the
components being taken through the same base slots. -/
theorem isotopic_of_strandFamily (ρ : Equiv.Perm (Fin n)) {m : ℕ} (f : Fin m → Fin n)
    (hf : ∀ k : Fin n, ∃! c : Fin m, ρ.SameCycle (f c) k) (P : ℝ → Fin n → ℝ → ℝ × ℝ)
    (hP : ∀ k, ContDiff ℝ ∞ fun p : ℝ × ℝ => P p.1 k p.2)
    (hρ : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ k θ, P u k (θ + 2 * Real.pi) = P u (ρ k) θ)
    (hinj : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ θ, Function.Injective fun k => P u k θ)
    (hpos : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ k θ, 0 < (P u k θ).1)
    (L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m)
    (hL : ∀ c t, L c t = cyl (P 0 (f c) (Function.minimalPeriod ρ (f c) * t))
      (Function.minimalPeriod ρ (f c) * t))
    (hL' : ∀ c t, L' c t = cyl (P 1 (f c) (Function.minimalPeriod ρ (f c) * t))
      (Function.minimalPeriod ρ (f c) * t)) :
    L.IsotopicB L' := by
  have hPu : ∀ u k, ContDiff ℝ ∞ (P u k) := fun u k =>
    (hP k).comp (contDiff_const.prodMk contDiff_id)
  refine Knot.Link.isotopic_of_curveFamily L L'
    (fun u c t => cyl (P u (f c) (Function.minimalPeriod ρ (f c) * t))
      (Function.minimalPeriod ρ (f c) * t)) ?_ ?_ ?_ ?_ (fun c t => (hL c t).symm)
    (fun c t => (hL' c t).symm)
  · intro c
    exact contDiff_cyl ((hP (f c)).comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)))
      (contDiff_const.mul contDiff_snd)
  · intro u hu c
    exact periodic_strandCurve ρ (P u) (hρ u hu) (f c)
  · intro u hu c t
    exact deriv_cyl_ne_zero (hPu u (f c)) (hpos u hu (f c))
      (Nat.cast_pos.2 (minimalPeriod_pos ρ (f c))) t
  · intro u hu c c' s t h
    exact strandCurve_eq_imp ρ (P u) (hρ u hu) (hinj u hu) (hpos u hu) hf h

/-- **Straight-line isotopy of strands.** Two families of strands with the same permutation
`ρ`, both away from the axis, give isotopic links if, while every strand of the first family is
moved along a straight segment in its half-plane to the strand of the second family with the same
slot, distinct strands never meet. -/
theorem isotopic_of_strand_segment (ρ : Equiv.Perm (Fin n)) {m : ℕ} (f : Fin m → Fin n)
    (hf : ∀ k : Fin n, ∃! c : Fin m, ρ.SameCycle (f c) k) (P P' : Fin n → ℝ → ℝ × ℝ)
    (hP : ∀ k, ContDiff ℝ ∞ (P k)) (hP' : ∀ k, ContDiff ℝ ∞ (P' k))
    (hρ : ∀ k θ, P k (θ + 2 * Real.pi) = P (ρ k) θ)
    (hρ' : ∀ k θ, P' k (θ + 2 * Real.pi) = P' (ρ k) θ)
    (hpos : ∀ k θ, 0 < (P k θ).1) (hpos' : ∀ k θ, 0 < (P' k θ).1)
    (hne : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ (θ : ℝ) (k l : Fin n), k ≠ l →
      (1 - a) • P k θ + a • P' k θ ≠ (1 - a) • P l θ + a • P' l θ)
    (L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m)
    (hL : ∀ c t, L c t = cyl (P (f c) (Function.minimalPeriod ρ (f c) * t))
      (Function.minimalPeriod ρ (f c) * t))
    (hL' : ∀ c t, L' c t = cyl (P' (f c) (Function.minimalPeriod ρ (f c) * t))
      (Function.minimalPeriod ρ (f c) * t)) :
    L.IsotopicB L' := by
  refine isotopic_of_strandFamily ρ f hf (fun a k θ => (1 - a) • P k θ + a • P' k θ) ?_ ?_ ?_ ?_
    L L' ?_ ?_
  · intro k
    exact ((contDiff_const.sub contDiff_fst).smul ((hP k).comp contDiff_snd)).add
      (contDiff_fst.smul ((hP' k).comp contDiff_snd))
  · intro a _ k θ
    simp only [hρ, hρ']
  · intro a ha θ k l h
    by_contra hkl
    exact hne a ha θ k l hkl h
  · intro a ha k θ
    have h1 := hpos k θ
    have h2 := hpos' k θ
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    rcases eq_or_lt_of_le ha.1 with h0 | h0
    · rw [← h0]; simpa using h1
    · have := mul_pos h0 h2
      have := mul_nonneg (sub_nonneg.2 ha.2) h1.le
      linarith
  · intro c t
    simpa using hL c t
  · intro c t
    simpa using hL' c t

/-- To move the strands of one family along straight segments to the strands of another family
with the same permutation, it is enough that distinct strands do not meet during the first
turn: the other turns repeat it with the strands renamed. -/
theorem segment_ne_of_first_turn (ρ : Equiv.Perm (Fin n)) (P P' : Fin n → ℝ → ℝ × ℝ)
    (hρ : ∀ k θ, P k (θ + 2 * Real.pi) = P (ρ k) θ)
    (hρ' : ∀ k θ, P' k (θ + 2 * Real.pi) = P' (ρ k) θ)
    (hne : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi), ∀ k l : Fin n, k ≠ l →
      (1 - a) • P k θ + a • P' k θ ≠ (1 - a) • P l θ + a • P' l θ)
    (a : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1) (θ : ℝ) (k l : Fin n) (hkl : k ≠ l) :
    (1 - a) • P k θ + a • P' k θ ≠ (1 - a) • P l θ + a • P' l θ := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hθ : θ = 2 * Real.pi * Int.fract (θ / (2 * Real.pi)) +
      (⌊θ / (2 * Real.pi)⌋ : ℤ) * (2 * Real.pi) := by
    have := Int.fract_add_floor (θ / (2 * Real.pi))
    field_simp at this ⊢
    linarith
  have hmem : 2 * Real.pi * Int.fract (θ / (2 * Real.pi)) ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := by
    constructor
    · exact mul_nonneg hpi.le (Int.fract_nonneg _)
    · have := Int.fract_lt_one (θ / (2 * Real.pi))
      nlinarith
  have key := hne a ha _ hmem ((ρ ^ ⌊θ / (2 * Real.pi)⌋) k) ((ρ ^ ⌊θ / (2 * Real.pi)⌋) l)
    (fun h => hkl ((ρ ^ ⌊θ / (2 * Real.pi)⌋).injective h))
  rw [← apply_add_int_mul_two_pi ρ P hρ, ← apply_add_int_mul_two_pi ρ P hρ,
    ← apply_add_int_mul_two_pi ρ P' hρ', ← apply_add_int_mul_two_pi ρ P' hρ', ← hθ] at key
  exact key

/-! ### Change of the base slots -/

/-- Two choices of base slots for the cycles of a permutation are matched by an injection: every
base slot of the second choice lies in the cycle of exactly one base slot of the first. -/
theorem exists_injective_sameCycle {ρ : Equiv.Perm (Fin n)} {m m' : ℕ} {f : Fin m → Fin n}
    {f' : Fin m' → Fin n} (hf : ∀ k : Fin n, ∃! c : Fin m, ρ.SameCycle (f c) k)
    (hf' : ∀ k : Fin n, ∃! c : Fin m', ρ.SameCycle (f' c) k) :
    ∃ σ : Fin m' → Fin m, Function.Injective σ ∧ ∀ c, ρ.SameCycle (f (σ c)) (f' c) := by
  choose σ hσ _ using fun c : Fin m' => hf (f' c)
  refine ⟨σ, ?_, hσ⟩
  intro c c' h
  have h1 := hσ c
  have h2 := hσ c'
  rw [h] at h1
  exact eq_of_sameCycle_base hf' (h1.symm.trans h2)

/-- Any two choices of base slots for the cycles of a permutation have the same number of
slots. -/
theorem card_eq_of_base {ρ : Equiv.Perm (Fin n)} {m m' : ℕ} {f : Fin m → Fin n}
    {f' : Fin m' → Fin n} (hf : ∀ k : Fin n, ∃! c : Fin m, ρ.SameCycle (f c) k)
    (hf' : ∀ k : Fin n, ∃! c : Fin m', ρ.SameCycle (f' c) k) : m = m' := by
  obtain ⟨σ, hσ, -⟩ := exists_injective_sameCycle hf hf'
  obtain ⟨τ, hτ, -⟩ := exists_injective_sameCycle hf' hf
  have h1 := Fintype.card_le_of_injective σ hσ
  have h2 := Fintype.card_le_of_injective τ hτ
  simp only [Fintype.card_fin] at h1 h2
  omega

/-- Base slots that meet every cycle of a permutation once are as many as the cycles. -/
theorem card_quotient_sameCycle_eq {ρ : Equiv.Perm (Fin n)} {m : ℕ} {f : Fin m → Fin n}
    (hf : ∀ k : Fin n, ∃! c : Fin m, ρ.SameCycle (f c) k) :
    Nat.card (Quotient (Equiv.Perm.SameCycle.setoid ρ)) = m := by
  have hbij : Function.Bijective
      (fun c : Fin m => (Quotient.mk (Equiv.Perm.SameCycle.setoid ρ) (f c))) := by
    constructor
    · intro c c' h
      exact eq_of_sameCycle_base hf (Quotient.exact h)
    · intro q
      induction q using Quotient.inductionOn with
      | h k =>
        obtain ⟨c, hc, -⟩ := hf k
        exact ⟨c, Quotient.sound hc⟩
  rw [← Nat.card_eq_of_bijective _ hbij, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Two links along the same strands, with components through two choices of base slots, differ
by a renumbering of the components and shifts of their parameters. -/
theorem exists_perm_shift_of_strands (ρ : Equiv.Perm (Fin n)) (P : Fin n → ℝ → ℝ × ℝ)
    (hρ : ∀ k θ, P k (θ + 2 * Real.pi) = P (ρ k) θ) {m : ℕ} {f f' : Fin m → Fin n}
    (hf : ∀ k : Fin n, ∃! c : Fin m, ρ.SameCycle (f c) k)
    (hf' : ∀ k : Fin n, ∃! c : Fin m, ρ.SameCycle (f' c) k)
    (L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m)
    (hL : ∀ c t, L c t = cyl (P (f c) (Function.minimalPeriod ρ (f c) * t))
      (Function.minimalPeriod ρ (f c) * t))
    (hL' : ∀ c t, L' c t = cyl (P (f' c) (Function.minimalPeriod ρ (f' c) * t))
      (Function.minimalPeriod ρ (f' c) * t)) :
    ∃ (σ : Equiv.Perm (Fin m)) (s : Fin m → ℝ), ∀ c t, L' c t = L (σ c) (t + s c) := by
  obtain ⟨σ, hσ, hsc⟩ := exists_injective_sameCycle hf hf'
  choose j hj using hsc
  refine ⟨Equiv.ofBijective σ (Finite.injective_iff_bijective.1 hσ),
    fun c => j c * (2 * Real.pi) / Function.minimalPeriod ρ (f (σ c)), ?_⟩
  intro c t
  have hd : (0 : ℝ) < Function.minimalPeriod ρ (f (σ c)) := by
    exact_mod_cast minimalPeriod_pos ρ (f (σ c))
  have hper : Function.minimalPeriod ρ (f' c) = Function.minimalPeriod ρ (f (σ c)) :=
    (minimalPeriod_eq_of_sameCycle ⟨j c, hj c⟩).symm
  have harg : (Function.minimalPeriod ρ (f (σ c)) : ℝ) *
      (t + j c * (2 * Real.pi) / Function.minimalPeriod ρ (f (σ c))) =
      Function.minimalPeriod ρ (f (σ c)) * t + j c * (2 * Real.pi) := by
    field_simp
  show L' c t = L (σ c) (t + j c * (2 * Real.pi) / Function.minimalPeriod ρ (f (σ c)))
  rw [hL', hL, hper, harg, apply_add_int_mul_two_pi ρ P hρ, hj c, cyl_add_int_mul_two_pi]

/-- **The link of a family of strands does not depend on the base slots**, up to a renumbering
of the components and isotopy: two links along the same strands, with components through two
choices of base slots, are equivalent as oriented links. -/
theorem equivalent_of_strands (ρ : Equiv.Perm (Fin n)) (P : Fin n → ℝ → ℝ × ℝ)
    (hρ : ∀ k θ, P k (θ + 2 * Real.pi) = P (ρ k) θ) {m : ℕ} {f f' : Fin m → Fin n}
    (hf : ∀ k : Fin n, ∃! c : Fin m, ρ.SameCycle (f c) k)
    (hf' : ∀ k : Fin n, ∃! c : Fin m, ρ.SameCycle (f' c) k)
    (L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m)
    (hL : ∀ c t, L c t = cyl (P (f c) (Function.minimalPeriod ρ (f c) * t))
      (Function.minimalPeriod ρ (f c) * t))
    (hL' : ∀ c t, L' c t = cyl (P (f' c) (Function.minimalPeriod ρ (f' c) * t))
      (Function.minimalPeriod ρ (f' c) * t)) :
    L.Equivalent L' := by
  obtain ⟨σ, s, h⟩ := exists_perm_shift_of_strands ρ P hρ hf hf' L L' hL hL'
  exact ⟨σ, Knot.Link.isotopic_shift s h⟩

/-! ### Base slots: the least slots of the cycles -/

/-- The least slots of the cycles of a permutation of the slots. -/
def cycleMins (ρ : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun k => ∀ j, ρ.SameCycle k j → k ≤ j

/-- The number of cycles of a permutation of the slots, fixed slots included. -/
def numCycles (ρ : Equiv.Perm (Fin n)) : ℕ := (cycleMins ρ).card

/-- The least slot of the `c`-th cycle of a permutation of the slots, the cycles being numbered
in the order of their least slots. -/
def cycleMin (ρ : Equiv.Perm (Fin n)) (c : Fin (numCycles ρ)) : Fin n :=
  (cycleMins ρ).orderEmbOfFin rfl c

/-- The least slots of the cycles meet every cycle once: every slot lies in the cycle of exactly
one of them. -/
theorem existsUnique_sameCycle_cycleMin (ρ : Equiv.Perm (Fin n)) (k : Fin n) :
    ∃! c : Fin (numCycles ρ), ρ.SameCycle (cycleMin ρ c) k := by
  have hmem : ∀ c, cycleMin ρ c ∈ cycleMins ρ := fun c => Finset.orderEmbOfFin_mem _ _ _
  have hne : (Finset.univ.filter fun j => ρ.SameCycle k j).Nonempty :=
    ⟨k, by simp [Equiv.Perm.SameCycle.refl]⟩
  obtain ⟨hk0, hmin⟩ : ρ.SameCycle k ((Finset.univ.filter fun j => ρ.SameCycle k j).min' hne) ∧
      ∀ j, ρ.SameCycle k j → (Finset.univ.filter fun j => ρ.SameCycle k j).min' hne ≤ j := by
    refine ⟨?_, fun j hj => Finset.min'_le _ _ (by simpa using hj)⟩
    have := Finset.min'_mem _ hne
    simpa using this
  set k₀ := (Finset.univ.filter fun j => ρ.SameCycle k j).min' hne with hk₀
  have hk₀mem : k₀ ∈ cycleMins ρ := by
    simp only [cycleMins, Finset.mem_filter, Finset.mem_univ, true_and]
    exact fun j hj => hmin j (hk0.trans hj)
  have hrange : k₀ ∈ Set.range ((cycleMins ρ).orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]
    exact hk₀mem
  obtain ⟨c, hc⟩ := hrange
  refine ⟨c, ?_, ?_⟩
  · show ρ.SameCycle ((cycleMins ρ).orderEmbOfFin rfl c) k
    rw [hc]
    exact hk0.symm
  · intro c' hc'
    have h1 := hmem c
    have h2 := hmem c'
    simp only [cycleMins, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    have hcc : ρ.SameCycle (cycleMin ρ c') (cycleMin ρ c) := by
      refine hc'.trans ?_
      show ρ.SameCycle k ((cycleMins ρ).orderEmbOfFin rfl c)
      rw [hc]
      exact hk0
    have : cycleMin ρ c' = cycleMin ρ c := le_antisymm (h2 _ hcc) (h1 _ hcc.symm)
    exact ((cycleMins ρ).orderEmbOfFin rfl).injective this

end ClosedBraid

end Braid
