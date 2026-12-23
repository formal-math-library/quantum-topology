/-
A kink next to the axis is pulled straight with a set away from the axis at rest.
-/
import Canon.Lemmas.Braid.ConfLoop.Kink
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Marked.Section

/-!
# Kinks with a set at rest

A kink lies in a thin solid cylinder about the axis and is pulled straight inside it.  If the
straight link has at some distance `R₀` from the axis, or nearer, a point at which its height is
stationary, this cylinder is thinner than `R₀`, so a set farther from the axis than `R₀` stays at
rest.

## Main results

* `FieldTheoryResults.Orbifold.exists_isotopyRel_of_kinkRelated`: the isotopy.
-/

open Set Function
open Braid IsotopyExtension
open scoped ContDiff Manifold

noncomputable section

namespace FieldTheoryResults.Orbifold

/-- The height of the velocity repeats after full turns. -/
theorem deriv_apply_two_add_int {m : ℕ}
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m) (i : Fin m)
    (t : ℝ) (k : ℤ) : deriv (L i) (t + k * (2 * Real.pi)) 2 = deriv (L i) t 2 := by
  rw [(Knot.Link.deriv_periodic_of_periodic (L.periodic i)).int_mul k t]

/-- **A kink pulled straight rel a set.**  The isotopy fixes the frontier of a closed set whose
points are farther than `R₀` from the axis and that the straight link misses, if this link has a
point with stationary height at distance at most `R₀`. -/
theorem exists_isotopyRel_of_kinkRelated {ε R₀ : ℝ} {m : ℕ}
    {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (h : KinkRelated ε L L') {B : Set (EuclideanSpace ℝ (Fin 3))} (hB : IsClosed B)
    (hBR : ∀ x ∈ B, R₀ ^ 2 < x 0 ^ 2 + x 1 ^ 2) (hLB : ∀ i t, L i t ∉ B)
    (hflat : ∃ i t, L i t 0 ^ 2 + L i t 1 ^ 2 ≤ R₀ ^ 2 ∧ deriv (L i) t 2 = 0) :
    ∃ (ψ : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (φ : Fin m → ℝ → ℝ),
      (∀ i, ContDiff ℝ ∞ (φ i) ∧ (∀ t, 0 < deriv (φ i) t) ∧
        ∀ t, φ i (t + 2 * Real.pi) = φ i t + 2 * Real.pi) ∧
      IsAmbientIsotopyRel B ψ ∧ ∀ i t, ψ 1 (L i t) = L' i (φ i t) := by
  obtain ⟨φ, hφ, hpos, hper, c₀, a, b, ρ, hoff, hon⟩ := h
  set K := L'.reparam φ hφ hpos hper
  have hL := hon L (List.mem_cons_self ..)
  have hK := hon K (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  -- the cylinder is thinner than `R₀`
  have hρ : ρ ^ 2 < R₀ ^ 2 := by
    obtain ⟨i, t, hr, hd⟩ := hflat
    by_cases hio : i = c₀ → ∀ k : ℤ, t + k * (2 * Real.pi) ∉ Icc a b
    · exact (hoff i t hio).2.trans_le hr
    · push Not at hio
      obtain ⟨rfl, k, hk⟩ := hio
      have := (hL _ hk).2
      rw [deriv_apply_two_add_int, hd, mul_zero] at this
      exact absurd this (lt_irrefl 0)
  set ℓ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := ε • EuclideanSpace.proj (2 : Fin 3)
  have hagree := fun i t h => (hoff i t h).1
  let τ : ℝ → ℝ := Real.smoothTransition
  have hτ : ∀ u, τ u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  let g : Fin m → ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun i u t =>
    (1 - τ u) • L i t + τ u • K i t
  have hτs : ContDiff ℝ ∞ fun x : ℝ × ℝ => τ x.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  have hg : ∀ i, ContDiff ℝ ∞ fun x : ℝ × ℝ => g i x.1 x.2 := fun i =>
    ((contDiff_const.sub hτs).smul ((L.contDiff i).comp contDiff_snd)).add
      (hτs.smul ((K.contDiff i).comp contDiff_snd))
  have hgB : ∀ i u t, g i u t ∉ B := fun i u t hmem => by
    by_cases hio : i = c₀ → ∀ k : ℤ, t + k * (2 * Real.pi) ∉ Icc a b
    · refine hLB i t ?_
      simpa only [g, hagree i t hio, ← add_smul, sub_add_cancel, one_smul] using hmem
    · push Not at hio
      obtain ⟨rfl, k, hk⟩ := hio
      have h1 := (hL _ hk).1
      have h2 := (hK _ hk).1
      rw [(L.periodic i).int_mul k t] at h1
      rw [(K.periodic i).int_mul k t] at h2
      have h3 := convex_solidCylinder ρ h1 h2 (sub_nonneg.2 (hτ u).2) (hτ u).1 (sub_add_cancel 1 _)
      exact absurd ((hBR _ hmem).trans_le h3) (not_lt.2 hρ.le)
  obtain ⟨ψ, hψ, hψ1⟩ := exists_isotopyRel_of_closedFamily hB hg
    (fun i u t => by simp only [g, L.periodic i t, K.periodic i t])
    (fun u i j s t e => Knot.Link.segment_injective_of_arc L K c₀ hagree (convex_solidCylinder ρ)
      (fun t ht => (hL t ht).1) (fun t ht => (hK t ht).1) (fun i t h => not_le.2 (hoff i t h).2) ℓ
      (fun t ht => (hL t ht).2) (fun t ht => (hK t ht).2) (hτ u) i j s t e)
    (fun i u t => by
      have h : HasDerivAt (g i u) ((1 - τ u) • deriv (L i) t + τ u • deriv (K i) t) t :=
        ((((L.contDiff i).differentiable (by simp)) t).hasDerivAt.const_smul (1 - τ u)).add
          ((((K.contDiff i).differentiable (by simp)) t).hasDerivAt.const_smul (τ u))
      rw [h.deriv]
      exact Knot.Link.segment_deriv_ne_zero_of_arc L K c₀ hagree ℓ (fun t ht => (hL t ht).2)
        (fun t ht => (hK t ht).2) (hτ u) i t)
    hgB
  refine ⟨ψ, φ, fun i => ⟨hφ i, hpos i, hper i⟩, hψ, fun i t => ?_⟩
  have := hψ1 i t
  simp only [g, τ, Real.smoothTransition.zero, Real.smoothTransition.one] at this
  simp only [sub_zero, sub_self, one_smul, zero_smul, add_zero, zero_add] at this
  exact this

end FieldTheoryResults.Orbifold

end
