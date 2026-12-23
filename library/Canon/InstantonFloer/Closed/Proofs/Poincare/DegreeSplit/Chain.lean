/-
The exact change of a defect along a chain of slides and exchanges.
-/
import Canon.Lemmas.Gauge.SeifertFlow.Chain

/-!
# The exact cost of a chain of slides

A defect that exchanges do not change and that a slide raises by twice a sum of steps is twice
the sum of the potentials of the steps. The exact value keeps what is lost modulo eight.

## Main definitions and results

* `InstantonFloer.Closed.Poincare.slideCost`: the cost of one fibre.
* `InstantonFloer.Closed.Poincare.eventually_chain_sub_eq`: the change of the defect.
-/

open Finset Gauge.SeifertFlow

namespace InstantonFloer.Closed.Poincare

/-- The potential of the steps of the slides at one fibre, zero at zero. -/
def slidePotential (a b : ℤ) (u m : ℕ) (k : ℤ) : ℤ :=
  ∑ j ∈ range k.toNat, slideStep a b u m j -
    ∑ j ∈ range (-k).toNat, slideStep a b u m (-(j : ℤ) - 1)

/-- The potential of the steps vanishes at zero. -/
theorem slidePotential_zero (a b : ℤ) (u m : ℕ) : slidePotential a b u m 0 = 0 := by
  simp [slidePotential]

/-- The potential of the steps grows from `k` to `k + 1` by the step at `k`. -/
theorem slidePotential_add_one (a b : ℤ) (u m : ℕ) (k : ℤ) :
    slidePotential a b u m (k + 1) = slidePotential a b u m k + slideStep a b u m k := by
  rcases le_or_gt 0 k with hk | hk
  · rw [slidePotential, slidePotential, show (k + 1).toNat = k.toNat + 1 by omega,
      show (-(k + 1)).toNat = 0 by omega, show (-k).toNat = 0 by omega, sum_range_succ,
      show (k.toNat : ℤ) = k by omega]
    simp
  · rw [slidePotential, slidePotential, show (k + 1).toNat = 0 by omega,
      show k.toNat = 0 by omega, show (-k).toNat = (-(k + 1)).toNat + 1 by omega, sum_range_succ,
      show -((-(k + 1)).toNat : ℤ) - 1 = k by omega]
    simp

/-- The exact cost at one fibre of the chain from the trivial lifts to `(u + m, -u)`, halved. -/
def slideCost (a b : ℤ) (u m : ℕ) : ℤ :=
  slidePotential a b u m ((u : ℤ) + m) + slidePotential a b u m (-(u : ℤ))

/-- A multiple of `a` added to `b` adds a constant to every step. -/
theorem slideStep_add_mul {a : ℤ} (ha : a ≠ 0) (b t : ℤ) (u m : ℕ) (k : ℤ) :
    slideStep a (b + a * t) u m k = slideStep a b u m k - 2 * t * m := by
  have h : ∀ z, floorCeil a (z * (b + a * t)) = floorCeil a (z * b) + 2 * (z * t) := fun z => by
    rw [floorCeil, floorCeil, show z * (b + a * t) = z * b + a * (z * t) by ring,
      show -(z * b + a * (z * t)) = -(z * b) + a * -(z * t) by ring,
      Int.add_mul_ediv_left _ _ ha, Int.add_mul_ediv_left _ _ ha]
    ring
  simp only [slideStep, show ∀ x y c : ℤ, x * c - y * c = (x - y) * c from fun x y c => by ring,
    ← neg_mul]
  rw [h, h, h]
  ring

/-- A multiple of `a` added to `b` changes the cost independently of `u`. -/
theorem slideCost_add_mul {a : ℤ} (ha : a ≠ 0) (b t : ℤ) (u m : ℕ) :
    slideCost a (b + a * t) u m = slideCost a b u m - 2 * t * m ^ 2 := by
  have h : ∀ k : ℤ, slidePotential a (b + a * t) u m k =
      slidePotential a b u m k - 2 * t * m * k := by
    intro k
    induction k using Int.induction_on with
    | zero => simp [slidePotential_zero]
    | succ n ih =>
      rw [slidePotential_add_one, slidePotential_add_one, slideStep_add_mul ha, ih]
      ring
    | pred n ih =>
      have h₁ := slidePotential_add_one a (b + a * t) u m (-(n : ℤ) - 1)
      have h₂ := slidePotential_add_one a b u m (-(n : ℤ) - 1)
      rw [sub_add_cancel, slideStep_add_mul ha] at h₁
      rw [sub_add_cancel] at h₂
      linarith
  rw [slideCost, slideCost, h, h]
  ring

/-- **The exact change of the defect.** If `p` holds at zero and exchanges and slides keep it, and
near the limit of `l` the functions `H k` are invariant under exchanges and grow under a slide by
twice the sum of the steps, then the change from zero to `(u + m, -u)` is twice the sum of the
costs. -/
theorem eventually_chain_sub_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ι → ℤ)
    (u : ι → ℕ) (m : ℕ) {X : Type*} (l : Filter X) (p : (ι → ℤ × ℤ) → Prop) (hp₀ : p 0)
    (hpswap : ∀ k i, p (Function.update k i (k i).swap) ↔ p k)
    (hpslide : ∀ k, p (fun i => ((k i).1 + 1, (k i).2)) ↔ p k) (H : (ι → ℤ × ℤ) → X → ℤ)
    (hswap : ∀ k i, p k → ∀ᶠ x in l, H (Function.update k i (k i).swap) x = H k x)
    (hslide : ∀ k, p k → ∀ᶠ x in l, H (fun i => ((k i).1 + 1, (k i).2)) x =
      H k x + 2 * ∑ i, slideStep (a i) (b i) (u i) m (k i).1) :
    ∀ᶠ x in l, H (fun i => ((u i : ℤ) + m, -(u i : ℤ))) x - H 0 x =
      2 * ∑ i, slideCost (a i) (b i) (u i) m := by
  classical
  let P : ι → ℤ → ℤ := fun i => slidePotential (a i) (b i) (u i) m
  let Q : (ι → ℤ × ℤ) → ℤ := fun k => 2 * ∑ i, (P i (k i).1 + P i (k i).2)
  let G : (ι → ℤ × ℤ) → Prop × Filter.Germ l ℤ := fun k =>
    (p k, ((fun x => if p k then H k x - Q k else 0 : X → ℤ) : Filter.Germ l ℤ))
  have hG := chain_eq G (fun k i => by
    refine Prod.ext (propext (hpswap k i)) (Filter.Germ.coe_eq.mpr ?_)
    by_cases hk : p k
    · have e : Q (Function.update k i (k i).swap) = Q k := by
        refine congrArg (2 * ·) (Finset.sum_congr rfl fun j _ => ?_)
        rcases eq_or_ne j i with rfl | hj
        · simp [add_comm]
        · simp [Function.update_of_ne hj]
      filter_upwards [hswap k i hk] with x hx
      simp only [if_pos ((hpswap k i).mpr hk), if_pos hk, hx, e]
    · exact Filter.Eventually.of_forall fun x => by simp [hk, hpswap k i]) (fun k => by
    refine Prod.ext (propext (hpslide k)) (Filter.Germ.coe_eq.mpr ?_)
    by_cases hk : p k
    · have e : Q (fun i => ((k i).1 + 1, (k i).2)) =
          Q k + 2 * ∑ i, slideStep (a i) (b i) (u i) m (k i).1 := by
        simp only [Q, P, slidePotential_add_one, sum_add_distrib]
        ring
      filter_upwards [hslide k hk] with x hx
      simp only [if_pos ((hpslide k).mpr hk), if_pos hk, hx, e]
      ring
    · exact Filter.Eventually.of_forall fun x => by simp [hk, hpslide k]) u m
  have hp₁ : p fun i => ((u i : ℤ) + m, -(u i : ℤ)) :=
    (iff_of_eq (congrArg Prod.fst hG)).mpr hp₀
  have hQ₀ : Q 0 = 0 := by simp [Q, P, slidePotential_zero]
  filter_upwards [Filter.Germ.coe_eq.mp (congrArg Prod.snd hG)] with x hx
  simp only [if_pos hp₁, if_pos hp₀, hQ₀, sub_zero] at hx
  rw [← hx, sub_sub_cancel]
  rfl

end InstantonFloer.Closed.Poincare
