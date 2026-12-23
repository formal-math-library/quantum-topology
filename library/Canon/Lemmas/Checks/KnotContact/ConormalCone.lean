/-
The cone over the unit conormal lift of a knot is Lagrangian.
-/
import Canon.Lemmas.Checks.KnotContact.LagrangianProjection

/-!
# The cone over the unit conormal lift

The tangent vectors of the cone over the unit conormal lift of a knot at a covector `p` over the
point `γ s` are the `(a γ', w)` with `w · γ' + a p · γ'' = 0`.  They form a space that is its own
orthogonal space for the form `dp ∧ dq`, so the cone is Lagrangian.

## Main results

* `Checks.LagrangianProjection.mem_tangentConeAt_conormalCone`: the tangent vectors.
* `Checks.LagrangianProjection.mem_tangentConeAt_conormalCone_iff_liouvillePairing`: the tangent
  spaces are Lagrangian.
-/

open Set Filter Topology
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace Checks.LagrangianProjection

open KnotContact ReebChordIndex

variable {K : SpaceKnot}

/-- The tangent vectors of the cone over the unit conormal lift. -/
theorem mem_tangentConeAt_conormalCone {s : ℝ} {p : Space} (hp : p ≠ 0)
    (hs : ⟪p, deriv (K 0) s⟫ = 0) {v : Phase} :
    v ∈ tangentConeAt ℝ (conormalCone K) (K 0 s, p) ↔ ∃ a : ℝ, v.1 = a • deriv (K 0) s ∧
      ⟪v.2, deriv (K 0) s⟫ + a * ⟪p, deriv (deriv (K 0)) s⟫ = 0 := by
  have hK (u : ℝ) : HasDerivAt (K 0) (deriv (K 0) u) u :=
    ((K.contDiff 0).differentiable (by simp) u).hasDerivAt
  have hK' (u : ℝ) : HasDerivAt (deriv (K 0)) (deriv (deriv (K 0)) u) u :=
    ((contDiff_infty_iff_deriv.1 (K.contDiff 0)).2.differentiable (by simp) u).hasDerivAt
  constructor
  · intro hv
    obtain ⟨σ, U, hU, hsU, hσ, hσs, -, hσK⟩ := Compactness.exists_smooth_parameter K s
    have h1 : HasFDerivAt (fun x : Phase => x.1) (.fst ℝ Space Space) (K 0 s, p) := hasFDerivAt_fst
    have h2 : HasFDerivAt (fun x : Phase => x.2) (.snd ℝ Space Space) (K 0 s, p) := hasFDerivAt_snd
    have h3 : HasFDerivAt (fun x : Phase => σ x.1) ((fderiv ℝ σ (K 0 s)).comp (.fst ℝ Space Space))
        (K 0 s, p) :=
      ((hσ.contDiffAt (hU.mem_nhds hsU)).differentiableAt (by simp)).hasFDerivAt.comp (K 0 s, p) h1
    have hnear : ∀ᶠ x : Phase in 𝓝[conormalCone K] (K 0 s, p), K 0 (σ x.1) = x.1 := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds ((hU.preimage continuous_fst).mem_nhds hsU),
        self_mem_nhdsWithin] with x hx hxL
      obtain ⟨-, s', hs', -⟩ := hxL
      exact hσK _ hx ⟨s', hs'⟩
    have e1 := apply_eq_zero (h1.sub ((hK _).hasFDerivAt.comp _ h3)) (by
      filter_upwards [hnear] with x hx
      simp [hx, hσs]) hv
    have e3 := apply_eq_zero (h2.inner ℝ ((hK' _).hasFDerivAt.comp _ h3)) (by
      filter_upwards [hnear, self_mem_nhdsWithin] with x hx hxL
      obtain ⟨-, t, ht, hpt⟩ := hxL
      have h4 : deriv (K 0) (σ x.1) = deriv (K 0) t := by
        rw [← (deriv_parameter K (σ x.1)).1, hx, ← ht, (deriv_parameter K t).1]
      simp [h4, hpt, hσs, hs]) hv
    refine ⟨fderiv ℝ σ (K 0 s) v.1, ?_, ?_⟩
    · simpa [sub_eq_zero, hσs] using e1
    · simpa [hσs, real_inner_smul_right, add_comm] using e3
  · rintro ⟨a, h1, h3⟩
    set T : ℝ → Space := fun r => deriv (K 0) (s + r * a)
    have hT : HasDerivAt T (a • deriv (deriv (K 0)) (s + 0 * a)) 0 :=
      (hK' _).scomp 0 (hasDerivAt_line s a 0)
    have hT0 : T 0 = deriv (K 0) s := by simp [T]
    have hTT (r : ℝ) : ⟪T r, T r⟫ ≠ 0 := inner_self_ne_zero.2 (K.deriv_ne_zero 0 _)
    have hw : HasDerivAt (fun r : ℝ => p + r • v.2) v.2 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v.2).const_add p
    set P : ℝ → Space := fun r => p + r • v.2 - (⟪p + r • v.2, T r⟫ / ⟪T r, T r⟫) • T r
    have hPT (r : ℝ) : ⟪P r, T r⟫ = 0 := by
      rw [inner_sub_left, real_inner_smul_left, div_mul_cancel₀ _ (hTT r), sub_self]
    have hP0 : P 0 = p := by simp [P, hT0, hs]
    have hP : HasDerivAt P v.2 0 := by
      refine (hw.sub (((hw.inner ℝ hT).div (hT.inner ℝ hT) (hTT 0)).smul hT)).congr_deriv ?_
      simp [hT0, hs, real_inner_smul_right, add_comm _ ⟪v.2, _⟫, h3]
    have hq : HasDerivAt (fun r => K 0 (s + r * a)) (a • deriv (K 0) (s + 0 * a)) 0 :=
      (hK _).scomp 0 (hasDerivAt_line s a 0)
    rw [show v = (a • deriv (K 0) (s + 0 * a), v.2) from
      Prod.ext (h1.trans (by rw [zero_mul, add_zero])) rfl]
    refine mem_tangentConeAt_of_hasDerivAt (hq.prodMk hP) (by simp [hP0]) ?_
    filter_upwards [hP.continuousAt.eventually_ne (by simpa [hP0] using hp : P 0 ≠ 0)] with r hr
    exact ⟨hr, s + r * a, rfl, hPT r⟩

/-- **The cone over the unit conormal lift is Lagrangian**: each of its tangent spaces consists of
the vectors on which `dp ∧ dq` vanishes against all of it. -/
theorem mem_tangentConeAt_conormalCone_iff_liouvillePairing {x : Phase} (hx : x ∈ conormalCone K)
    {v : Phase} : v ∈ tangentConeAt ℝ (conormalCone K) x ↔
      ∀ w ∈ tangentConeAt ℝ (conormalCone K) x, liouvillePairing v w = 0 := by
  obtain ⟨q, p⟩ := x
  obtain ⟨hp, s, rfl, hs⟩ := hx
  simp only [mem_tangentConeAt_conormalCone hp hs]
  have hT : ⟪deriv (K 0) s, deriv (K 0) s⟫ ≠ 0 := inner_self_ne_zero.2 (K.deriv_ne_zero 0 s)
  constructor
  · rintro ⟨a, hv, h1⟩ w ⟨b, hw, h2⟩
    rw [liouvillePairing, hv, hw, real_inner_smul_right, real_inner_smul_right]
    linear_combination b * h1 - a * h2
  · intro h
    have h0 (z : Space) (hz : ⟪z, deriv (K 0) s⟫ = 0) : ⟪z, v.1⟫ = 0 := by
      simpa [liouvillePairing] using h (0, z) ⟨0, by simp, by simp [hz]⟩
    set a : ℝ := ⟪v.1, deriv (K 0) s⟫ / ⟪deriv (K 0) s, deriv (K 0) s⟫ with ha
    have hz : ⟪v.1 - a • deriv (K 0) s, deriv (K 0) s⟫ = 0 := by
      rw [inner_sub_left, real_inner_smul_left, ha, div_mul_cancel₀ _ hT, sub_self]
    have hv : v.1 = a • deriv (K 0) s := by
      refine sub_eq_zero.1 (inner_self_eq_zero (𝕜 := ℝ).1 ?_)
      rw [inner_sub_right, h0 _ hz, real_inner_smul_right, hz, mul_zero, sub_zero]
    refine ⟨a, hv, ?_⟩
    set c : ℝ := -⟪p, deriv (deriv (K 0)) s⟫ / ⟪deriv (K 0) s, deriv (K 0) s⟫ with hc
    have h1 := h (deriv (K 0) s, c • deriv (K 0) s) ⟨1, by simp, by
      rw [real_inner_smul_left, hc, div_mul_cancel₀ _ hT]
      ring⟩
    rw [liouvillePairing, hv, real_inner_smul_left, real_inner_smul_right, hc] at h1
    field_simp at h1
    linarith

end Checks.LagrangianProjection

end
