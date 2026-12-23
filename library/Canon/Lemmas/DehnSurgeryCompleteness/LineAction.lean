/-
The group of a cusp does not translate a curve along itself.
-/
import Canon.Hyperbolic.GeneralizedDehnSurgery
import Canon.Lemmas.Hyperbolic.CuspSlope
import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-!
# The group of a cusp and curves

The group of a cusp of a hyperbolic 3-manifold is free abelian of rank two and acts properly
discontinuously.  Two translations of the real line generate a group that is not discrete or not
free of rank two, so the group of a cusp does not act on a curve by translations.  It does not act
on a cylinder by translations either.

## Main results

* `ComparisonTheorems.CompleteEnd.false_of_apply_apply_eq`
* `ComparisonTheorems.CompleteEnd.false_of_apply_apply_eq_of_periodic`
-/

open Filter Set Topology
open Hyperbolic

namespace ComparisonTheorems.CompleteEnd

/-- If an isometry acts on the points `Q v` as the translation of `v` by `x`, its powers act as the
translations by the multiples of `x`. -/
theorem zpow_apply_eq {V : Type*} [AddCommGroup V] {f : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    {Q : V → UpperHalfSpace} {x : V} (h : ∀ v, f (Q v) = Q (v + x)) (n : ℤ) (v : V) :
    (f ^ n) (Q v) = Q (v + n • x) := by
  induction n generalizing v with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, IsometryEquiv.mul_apply, h, ih, add_zsmul, one_zsmul, add_assoc,
      add_comm x]
  | pred n ih =>
    have h1 : f⁻¹ (Q v) = Q (v - x) := by
      rw [← sub_add_cancel v x, ← h, IsometryEquiv.inv_apply_self, sub_add_cancel]
    rw [zpow_sub_one, IsometryEquiv.mul_apply, h1, ih, sub_zsmul, one_zsmul]
    congr 1
    abel

/-- Some integral combination of two real numbers with coefficients that do not both vanish is
arbitrarily small. -/
theorem exists_ne_zero_abs_lt (x y : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ n : ℤ × ℤ, n ≠ 0 ∧ |n.1 * x + n.2 * y| < δ := by
  by_cases hy : y = 0
  · exact ⟨(0, 1), by simp, by simpa [hy] using hδ⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (|y| / δ)
  have hN0 : (0 : ℝ) < N := (by positivity : 0 ≤ |y| / δ).trans_lt hN
  obtain ⟨j, k, hk, -, hjk⟩ := Real.exists_int_int_abs_mul_sub_le (x / y) (Nat.cast_pos.1 hN0)
  refine ⟨(k, -j), fun h => hk.ne' (congrArg Prod.fst h), ?_⟩
  have e : (k : ℝ) * x + ((-j : ℤ) : ℝ) * y = (k * (x / y) - j) * y := by
    push_cast
    field_simp
    ring
  rw [e, abs_mul]
  rw [div_lt_iff₀ hδ] at hN
  calc |k * (x / y) - j| * |y| ≤ 1 / (N + 1) * |y| := by gcongr
    _ < δ := by
      rw [one_div_mul_eq_div, div_lt_iff₀ (by positivity)]
      linarith

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {m l : S.Γ}

/-- Let the squares of the generators of the group of a cusp act on the points `Q v` as two
translations. Then the points that the products of their powers make of `Q 0` do not come
arbitrarily near to `Q 0`. -/
theorem false_of_forall_exists_norm_lt (h : S.IsCuspGenerators m l) {V : Type*}
    [NormedAddCommGroup V] {Q : V → UpperHalfSpace} (hQ : Continuous Q) {x y : V}
    (hm : ∀ v, (m : UpperHalfSpace ≃ᵢ UpperHalfSpace)
      ((m : UpperHalfSpace ≃ᵢ UpperHalfSpace) (Q v)) = Q (v + x))
    (hl : ∀ v, (l : UpperHalfSpace ≃ᵢ UpperHalfSpace)
      ((l : UpperHalfSpace ≃ᵢ UpperHalfSpace) (Q v)) = Q (v + y))
    (hxy : ∀ δ > 0, ∃ n : ℤ × ℤ, n ≠ 0 ∧ ∃ v : V, ‖v‖ < δ ∧ Q (n.1 • x + n.2 • y) = Q v) :
    False := by
  obtain ⟨g, a, b, hab, hma, hlb, -⟩ := h
  obtain ⟨U, hU, hUΓ⟩ := S.proj_isQuotientCoveringMap.disjoint (Q 0)
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.1 (hQ.continuousAt.preimage_mem_nhds hU)
  obtain ⟨n, hn, v, hvδ, hv⟩ := hxy δ hδ
  have hγ : ((m * m) ^ n.1 * (l * l) ^ n.2 : S.Γ) = 1 := hUΓ _
    ⟨Q v, ⟨Q 0, mem_of_mem_nhds hU, ?_⟩, hδU (by rwa [Metric.mem_ball, dist_zero_right])⟩
  · have h2 : ∀ {γ : S.Γ} {w : ℂ},
        (∀ p, (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g • p) = g • UpperHalfSpace.shift w p) →
        ∀ p, ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) * γ) (g • p) =
          g • UpperHalfSpace.shift (w + w) p := fun {γ w} h p => by
      rw [IsometryEquiv.mul_apply, h, h]
      exact congrArg (g • ·) (UpperHalfSpace.ext (add_assoc _ _ _) rfl)
    refine zpow_mul_zpow_apply_ne (h2 hma) (h2 hlb) ?_ (x := n.1) (y := n.2) ?_ (Q 0)
      (congrArg (fun γ : S.Γ => (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (Q 0)) hγ)
    · refine LinearIndependent.pair_iff.2 fun s t hst => ?_
      have h1 := LinearIndependent.pair_iff.1 hab (s + s) (t + t) (by rw [← hst]; module)
      exact ⟨self_eq_neg.1 (eq_neg_of_add_eq_zero_left h1.1),
        self_eq_neg.1 (eq_neg_of_add_eq_zero_left h1.2)⟩
    · by_contra hn0
      push Not at hn0
      exact hn (Prod.ext hn0.1 hn0.2)
  · have h1 := zpow_apply_eq (f := (m : UpperHalfSpace ≃ᵢ UpperHalfSpace) * m) hm n.1 (0 + n.2 • y)
    rw [← zpow_apply_eq (f := (l : UpperHalfSpace ≃ᵢ UpperHalfSpace) * l) hl n.2 0, zero_add,
      add_comm, hv] at h1
    exact h1

/-- **The group of a cusp does not translate a curve along itself.** The squares of the generators
of the group of a cusp do not both move the points `Q t` of a continuous curve `Q` to points
`Q (t + x)` and `Q (t + y)`: some products of their powers would move `Q 0` by less than any given
distance. -/
theorem false_of_apply_apply_eq (h : S.IsCuspGenerators m l) {Q : ℝ → UpperHalfSpace}
    (hQ : Continuous Q) {x y : ℝ}
    (hm : ∀ t, (m : UpperHalfSpace ≃ᵢ UpperHalfSpace)
      ((m : UpperHalfSpace ≃ᵢ UpperHalfSpace) (Q t)) = Q (t + x))
    (hl : ∀ t, (l : UpperHalfSpace ≃ᵢ UpperHalfSpace)
      ((l : UpperHalfSpace ≃ᵢ UpperHalfSpace) (Q t)) = Q (t + y)) : False := by
  refine false_of_forall_exists_norm_lt h hQ hm hl fun δ hδ => ?_
  obtain ⟨n, hn, hnδ⟩ := exists_ne_zero_abs_lt x y hδ
  exact ⟨n, hn, _, hnδ, by simp⟩

/-- **The group of a cusp does not act on a cylinder by translations.** Let the points `Q v` depend
continuously on the complex number `v` and let the imaginary number `θ * I` be a period of `Q`. The
squares of the generators of the group of a cusp do not both move the points `Q v` to points
`Q (v + x)` and `Q (v + y)`. -/
theorem false_of_apply_apply_eq_of_periodic (h : S.IsCuspGenerators m l) {Q : ℂ → UpperHalfSpace}
    (hQ : Continuous Q) {x y : ℂ}
    (hm : ∀ v, (m : UpperHalfSpace ≃ᵢ UpperHalfSpace)
      ((m : UpperHalfSpace ≃ᵢ UpperHalfSpace) (Q v)) = Q (v + x))
    (hl : ∀ v, (l : UpperHalfSpace ≃ᵢ UpperHalfSpace)
      ((l : UpperHalfSpace ≃ᵢ UpperHalfSpace) (Q v)) = Q (v + y))
    {θ : ℝ} (hθ : θ ≠ 0) (hper : Function.Periodic Q (θ * Complex.I)) : False := by
  refine false_of_forall_exists_norm_lt h hQ hm hl fun δ hδ => ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * |θ| / δ)
  have hN0 : (0 : ℝ) < N := (by positivity : 0 ≤ 2 * |θ| / δ).trans_lt hN
  rw [div_lt_iff₀ hδ] at hN
  obtain ⟨w, hw, hwδ⟩ := exists_ne_zero_abs_lt x.re y.re (δ := δ / (2 * N)) (by positivity)
  obtain ⟨s, hs⟩ : ∃ s, s = w.1 • x + w.2 • y := ⟨_, rfl⟩
  obtain ⟨j, k, hk0, hkN, hjk⟩ := Real.exists_int_int_abs_mul_sub_le (s.im / θ)
    (Nat.cast_pos.1 hN0)
  have hk : (k : ℝ) ≤ N := by exact_mod_cast hkN
  have hk0' : (0 : ℝ) < k := by exact_mod_cast hk0
  refine ⟨k • w, smul_ne_zero hk0.ne' hw, k • s - j • (θ * Complex.I : ℂ), ?_, ?_⟩
  · refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    have h1 : |(k • s - j • (θ * Complex.I : ℂ)).re| < δ / 2 := by
      have e : (k • s - j • (θ * Complex.I : ℂ)).re = k * (w.1 * x.re + w.2 * y.re) := by
        simp [hs, mul_add]
      rw [e, abs_mul, abs_of_pos hk0']
      calc k * |w.1 * x.re + w.2 * y.re| < k * (δ / (2 * N)) := by gcongr
        _ ≤ N * (δ / (2 * N)) := by gcongr
        _ = δ / 2 := by field_simp
    have h2 : |(k • s - j • (θ * Complex.I : ℂ)).im| < δ / 2 := by
      have e : (k • s - j • (θ * Complex.I : ℂ)).im = (k * (s.im / θ) - j) * θ := by
        simp
        field_simp
      rw [e, abs_mul]
      calc |k * (s.im / θ) - j| * |θ| ≤ 1 / (N + 1) * |θ| := by gcongr
        _ < δ / 2 := by
          rw [one_div_mul_eq_div, div_lt_iff₀ (by positivity)]
          linarith
    linarith
  · have h1 := (hper.zsmul j) (k • s - j • (θ * Complex.I : ℂ))
    rw [sub_add_cancel] at h1
    rw [← h1, hs, smul_add, smul_smul, smul_smul]
    rfl

end ComparisonTheorems.CompleteEnd
