/-
The length function of a closed curve is the length of the closed geodesic in its class.
-/
import Canon.Lemmas.Teichmuller.Penner.LengthTrace

/-!
# Lengths of closed geodesics

Fock and Goncharov measure a closed curve on a hyperbolic surface by the closed geodesic in its
class. The length function of the Teichmüller space, an infimum over the class, has this value.

## Main results

* `Checks.GeodesicLength.lengthFunction_eq`: the value is the length of the closed geodesic.
-/

open UpperHalfPlane hiding mk
open Teichmuller Teichmuller.FiniteAreaSpace

namespace Checks.GeodesicLength

/-- An isometry that moves a geodesic line along itself by `a` moves every point by `|a|` or
more. -/
theorem abs_le_dist {X : Type*} [PseudoMetricSpace X] {f : X → X} (hf : Isometry f) {γ : ℝ → X}
    (hγ : Isometry γ) {a : ℝ} (h : ∀ s, f (γ s) = γ (s + a)) (x : X) : |a| ≤ dist x (f x) := by
  have hn : ∀ n : ℕ, Isometry f^[n] := fun n => by
    induction n with
    | zero => exact isometry_id
    | succ n ih => exact ih.comp hf
  have h1 : ∀ n : ℕ, f^[n] (γ 0) = γ (n * a) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, h]
      push_cast
      ring_nf
  have h2 : ∀ n : ℕ, dist x (f^[n] x) ≤ n * dist x (f x) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      have h3 : dist (f^[n] x) (f^[n + 1] x) = dist x (f x) := by
        rw [Function.iterate_succ_apply]
        exact (hn n).dist_eq _ _
      push_cast
      linarith [dist_triangle x (f^[n] x) (f^[n + 1] x)]
  have h4 : ∀ n : ℕ, n * (|a| - dist x (f x)) ≤ 2 * dist x (γ 0) := fun n => by
    have h5 : dist (γ 0) (f^[n] (γ 0)) = n * |a| := by
      rw [h1, hγ.dist_eq, Real.dist_eq, zero_sub, abs_neg, abs_mul, Nat.abs_cast]
    have h6 := dist_triangle4 (γ 0) x (f^[n] x) (f^[n] (γ 0))
    rw [h5, (hn n).dist_eq, dist_comm (γ 0) x] at h6
    linarith [h2 n]
  by_contra! h7
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * dist x (γ 0) / (|a| - dist x (f x)))
  rw [div_lt_iff₀ (by linarith)] at hn
  linarith [h4 n]

variable {S : Type*} [TopologicalSpace S] [T2Space S]

/-- **The length of the geodesic**: if a closed curve can be moved to a closed geodesic of length
`a`, run through at constant speed, then the length function has the value `a`. -/
theorem lengthFunction_eq {p : ℍ → S} (hp : IsFiniteAreaUniformization p) {c c' : C(Circle, S)}
    (hc : c'.Homotopic c) {γ : ℝ → ℍ} (hγ : Isometry γ) {a : ℝ} (ha : 0 < a)
    (h : ∀ s : ℝ, p (γ (a * s)) = c' (Circle.exp (2 * Real.pi * s))) :
    lengthFunction c (mk p hp) = a := by
  obtain ⟨⟨Δ, hΔ⟩, -⟩ := id hp
  let l : C(ℝ, ℍ) := ⟨fun s => γ (a * s), hγ.continuous.comp (continuous_const_mul a)⟩
  obtain ⟨M, hM, hMl⟩ := (hΔ.2.2.2 (l 0) (l 1)).1 ((h 0).trans (.trans (by simp) (h 1).symm))
  have hMγ : ∀ s, M • γ s = γ (s + a) := fun s => by
    have h1 := hΔ.lift_add_one h hM hMl (s / a)
    simp only [l, ContinuousMap.coe_mk] at h1
    rw [mul_add, mul_div_cancel₀ _ ha.ne', mul_one] at h1
    exact h1.symm
  have e1 : {r | ∃ p' hp', mk p' hp' = mk p hp ∧ r ∈ straightenedLengths p' c} =
      straightenedLengths p c := Set.Subset.antisymm
    (fun r ⟨p', hp', he, hr⟩ => straightenedLengths_subset_of_mk_eq he c hr)
    fun r hr => ⟨p, hp, rfl, hr⟩
  have e2 : straightenedLengths p c = straightenedLengths p c' := Set.Subset.antisymm
    (fun r ⟨b, m, hb, h1⟩ => ⟨b, m, hb.trans hc.symm, h1⟩)
    fun r ⟨b, m, hb, h1⟩ => ⟨b, m, hb.trans hc, h1⟩
  rw [lengthFunction, e1, e2, straightenedLengths_eq_range hΔ h hM hMl]
  refine IsLeast.csInf_eq ⟨⟨γ 0, ?_⟩, ?_⟩
  · change dist (γ 0) (M • γ 0) = a
    rw [hMγ, hγ.dist_eq, Real.dist_eq, zero_add, zero_sub, abs_neg, abs_of_pos ha]
  · rintro _ ⟨z, rfl⟩
    exact (le_abs_self a).trans (abs_le_dist (isometry_smul ℍ M) hγ hMγ z)

end Checks.GeodesicLength
