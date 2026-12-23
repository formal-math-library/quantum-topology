/-
The singularities of the front of a Legendrian link.
-/
import Canon.Knot.Legendrian
import Canon.Lemmas.Checks.GenericFront.Cusps
import Canon.Lemmas.Legendrian.Desingularise

/-!
# Generic fronts

The front of a Legendrian link in `ℝ³` is its image in the plane of `x` and `z`.  No front has a
vertical tangent.  A front is generic when it is an immersed curve with transverse double points,
apart from cusps, each of which looks like `s ↦ (s ^ 2, s ^ 3)` and lies on one branch only.  We
show that `Knot.Link.HasGenericFront`, which speaks of `x''` at the cusps, says exactly this.

## Main definitions and results

* `Checks.GenericFront.front`: the front of a link.
* `Checks.GenericFront.deriv_front_eq_zero`: no tangent of a front is vertical.
* `Checks.GenericFront.hasGenericFront_iff`: the singularities of a generic front.
-/

open Set Knot
open Diagram (SameParam)
open scoped ContDiff Manifold

namespace Checks.GenericFront

variable {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- The front of a link of `ℝ³`: its projection to the plane of the coordinates `x` and `z`. -/
def front (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  !₂[L i t 0, L i t 2]

/-- The velocity of the front. -/
theorem deriv_front (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n) (t : ℝ) :
    deriv (front L i) t = !₂[deriv (L i) t 0, deriv (L i) t 2] := by
  have h := (L.contDiff i).differentiable (by simp) t
  have hf : DifferentiableAt ℝ (front L i) t := by
    rw [differentiableAt_euclidean]
    intro c
    fin_cases c
    exacts [differentiableAt_euclidean.1 h 0, differentiableAt_euclidean.1 h 2]
  ext c
  rw [deriv_euclidean_apply hf]
  fin_cases c
  exacts [(deriv_euclidean_apply h 0).symm, (deriv_euclidean_apply h 2).symm]

/-- Two points of the front agree when their coordinates do. -/
theorem front_eq_iff {i j : Fin n} {s t : ℝ} :
    front L i s = front L j t ↔ L i s 0 = L j t 0 ∧ L i s 2 = L j t 2 := by
  refine ⟨fun h => ⟨by simpa [front] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h,
    by simpa [front] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h⟩, fun h => ?_⟩
  rw [front, front, h.1, h.2]

/-- **No tangent of a front is vertical**: where `x` is stationary, the front is. -/
theorem deriv_front_eq_zero (hL : L.IsLegendrian) {i : Fin n} {t : ℝ}
    (h : deriv (front L i) t 0 = 0) : deriv (front L i) t = 0 := by
  rw [deriv_front] at h ⊢
  have h : deriv (L i) t 0 = 0 := h
  ext c
  fin_cases c
  exacts [h, (hL i t).trans (by rw [h, mul_zero]; rfl)]

/-- The front of a Legendrian link is stationary exactly where `x` is. -/
theorem deriv_front_eq_zero_iff (hL : L.IsLegendrian) {i : Fin n} {t : ℝ} :
    deriv (front L i) t = 0 ↔ deriv (L i) t 0 = 0 := by
  have h : deriv (front L i) t 0 = deriv (L i) t 0 := by
    rw [deriv_front]
    rfl
  exact ⟨fun h0 => by rw [← h, h0]; rfl, fun h0 => deriv_front_eq_zero hL (h.trans h0)⟩

/-- **The singularities of a generic front.**  A Legendrian link has a generic front exactly when
its front is immersed apart from semicubical cusps, crosses itself transversally in immersed points,
and passes through no point three times. -/
theorem hasGenericFront_iff (hL : L.IsLegendrian) : L.HasGenericFront ↔
    (∀ i t, deriv (front L i) t = 0 → IsSemicubicalCusp (front L i) t) ∧
    (∀ i j s t, front L i s = front L j t → ¬ SameParam i j s t →
      LinearIndependent ℝ ![deriv (front L i) s, deriv (front L j) t]) ∧
    ∀ i j k s t u, front L i s = front L j t → front L j t = front L k u →
      SameParam i j s t ∨ SameParam j k t u ∨ SameParam i k s u := by
  have hc : ∀ i k, ContDiff ℝ ∞ fun t => L i t k := fun i k => contDiff_euclidean.1 (L.contDiff i) k
  have hd : ∀ i t k, deriv (L i) t k = deriv (fun t => L i t k) t := fun i t k =>
    deriv_euclidean_apply ((L.contDiff i).differentiable (by simp) t) k
  let e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ :=
    (EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.piFinTwo ℝ fun _ => ℝ)
  have hcusp : ∀ i t, deriv (L i) t 0 = 0 → (IsSemicubicalCusp (front L i) t ↔
      deriv (fun u => deriv (L i) u 0) t ≠ 0) := fun i t h => by
    rw [← isSemicubicalCusp_comp_iff e]
    simp only [hd _ _ 0] at h ⊢
    refine isSemicubicalCusp_iff (hc i 0) (hc i 1) (hc i 2) (fun t => ?_) h fun h1 => ?_
    · rw [← hd, ← hd, hL]
    · refine L.deriv_ne_zero i t (PiLp.ext fun k => ?_)
      rw [← hd] at h h1
      fin_cases k
      exacts [h, h1, (hL i t).trans (by rw [h, mul_zero]; rfl)]
  constructor
  · rintro ⟨-, h1, h2, h3⟩
    refine ⟨fun i t h => (hcusp i t ((deriv_front_eq_zero_iff hL).1 h)).2
      (h1 i t ((deriv_front_eq_zero_iff hL).1 h)), fun i j s t h hne => ?_,
      fun i j k s t u h h' => ?_⟩
    · obtain ⟨e0, e2⟩ := front_eq_iff.1 h
      have hy := sub_ne_zero.2 (Link.apply_one_ne_of_frontDouble e0 e2 hne)
      have hi := h2 i j s t e0 e2 hne
      have hj := h2 j i t s e0.symm e2.symm fun h => hne h.symm
      refine LinearIndependent.pair_iff.2 fun a b hab => ?_
      have hab0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hab
      have hab2 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hab
      simp only [deriv_front, hL i s, hL j t, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply,
        smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one] at hab0 hab2
      have ha : a = 0 := by
        have : a * (deriv (L i) s 0 * (L i s 1 - L j t 1)) = 0 := by
          linear_combination hab2 - L j t 1 * hab0
        exact (mul_eq_zero.1 this).resolve_right (mul_ne_zero hi hy)
      refine ⟨ha, ?_⟩
      simpa [ha, hj] using hab0
    · obtain ⟨e0, e2⟩ := front_eq_iff.1 h
      obtain ⟨e0', e2'⟩ := front_eq_iff.1 h'
      exact h3 i j k s t u e0 e2 e0' e2'
  · rintro ⟨h1, h2, h3⟩
    exact ⟨hL, fun i t h => (hcusp i t h).1 (h1 i t ((deriv_front_eq_zero_iff hL).2 h)),
      fun i j s t e0 e2 hne h => (h2 i j s t (front_eq_iff.2 ⟨e0, e2⟩) hne).ne_zero 0
        ((deriv_front_eq_zero_iff hL).2 h), fun i j k s t u e0 e2 e0' e2' =>
        h3 i j k s t u (front_eq_iff.2 ⟨e0, e2⟩) (front_eq_iff.2 ⟨e0', e2'⟩)⟩

end Checks.GenericFront
