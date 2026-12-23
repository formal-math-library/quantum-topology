/-
The type of a closed orbit and its rotation number.
-/
import Canon.Lemmas.EmbeddedContact.Ends.Covers
import Canon.Lemmas.EmbeddedContact.Ends.FlowParameters
import Canon.Lemmas.EmbeddedContact.Ends.RotationNumber
import Canon.Lemmas.EmbeddedContact.SheetedEnd.ChartFlow
import Canon.Lemmas.EmbeddedContact.SheetedEnd.Winding
import Canon.Lemmas.Manifold3.ReebReturn
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Rational rotation numbers

If a multiple of the rotation number of a nondegenerate closed orbit is an integer, then some vector
makes full turns under the linearised flow along a cover of the orbit. So the linearised return map
has a real eigenvalue, and the orbit is hyperbolic.

## Main results

* `EmbeddedContact.Ends.exists_apply_one_eq_smul`: the eigenvalue.
* `EmbeddedContact.Ends.IsFibredChart.isNondegenerateTube`: the covers are nondegenerate.
* `EmbeddedContact.Ends.IsFibredChart.isHyperbolicOrbit`
-/

open Complex Function Manifold3 Set FarFloer.Taubes
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact.Ends

section Plane

variable {S : ℝ → ℂ →L[ℝ] ℂ} {Φ : ℝ → ℂ →L[ℝ] ℂ} (hS : IsSymmetricLoop S)
  (h0 : Φ 0 = ContinuousLinearMap.id ℝ ℂ) (hΦ : ∀ t, HasDerivAt Φ (I • (S t).comp (Φ t)) t)
include hS h0 hΦ

/-- If a cover of a nondegenerate orbit has an even index, then the return map of the orbit has a
real eigenvalue. -/
theorem exists_apply_one_eq_smul (hn : ∀ k : ℕ, 0 < k → ∀ v, Φ k v = v → v = 0) {k : ℕ} (hk : 0 < k)
    {j : ℤ} (h : conleyZehnderIndex Φ k = 2 * j) :
    ∃ (v : ℂ) (r : ℝ), v ≠ 0 ∧ r ≠ 1 ∧ r ≠ -1 ∧ Φ 1 v = r • v := by
  have hc : Continuous Φ := continuous_iff_continuousAt.2 fun t => (hΦ t).continuousAt
  have hinj := injective_flow hS h0 hΦ
  obtain ⟨v, hv, n, hvn⟩ : ∃ v : ℂ, ‖v‖ = 1 ∧ ∃ n : ℤ, turns Φ k v = n := by
    by_contra! h1
    rw [conleyZehnderIndex_eq_two_mul_add_one fun v hv =>
      turns_mem_Ioo hc hinj k.cast_nonneg h1 hv] at h
    lia
  have hv0 : v ≠ 0 := norm_ne_zero_iff.1 (by simp [hv])
  obtain ⟨l, -, hl⟩ := exists_apply_eq_smul h0 hc k.cast_nonneg
    (fun t h => hv0 (hinj t (h.trans (map_zero _).symm))) hvn
  have hadd (m : ℕ) (z : ℂ) : Φ (m + 1 : ℕ) z = Φ m (Φ 1 z) := by
    simpa using flow_add_intCast hS h0 hΦ m 1 z
  have hadd' (m : ℕ) (z : ℂ) : Φ (m + m : ℕ) z = Φ m (Φ m z) := by
    simpa using flow_add_intCast hS h0 hΦ m m z
  have hn' (m : ℕ) (hm : 0 < m) {r : ℝ} (h : Φ m v = r • v) : r ^ 2 ≠ 1 := fun h1 =>
    hv0 (hn (m + m) (by lia) v (by rw [hadd', h, map_smul, h, smul_smul, ← sq, h1, one_smul]))
  have h1 : Φ k (Φ 1 v) = l • Φ 1 v := by
    have h2 := flow_add_intCast hS h0 hΦ 1 k v
    rw [← hadd, ← map_smul, ← hl]
    simpa [add_comm] using h2
  -- the eigenspace is a line
  have h2 := cross_map (Φ k : ℂ →ₗ[ℝ] ℂ) v (Φ 1 v)
  rw [det_flow hS h0 hΦ, one_mul, ContinuousLinearMap.coe_coe, hl, h1] at h2
  have h3 : (l ^ 2 - 1) * cross v (Φ 1 v) = 0 := by
    simp only [cross_eq, smul_re, smul_im, smul_eq_mul] at h2 ⊢
    linear_combination h2
  have h4 := (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 (hn' k hk hl))
  have h5 : Φ 1 v = (Φ 1 v / v).re • v := by
    have h6 : (Φ 1 v / v).im = 0 := by
      rw [cross_eq] at h4
      rw [div_im, ← sub_div, div_eq_zero_iff]
      exact .inl (by linarith)
    rw [real_smul, show ((Φ 1 v / v).re : ℂ) = Φ 1 v / v from Complex.ext rfl h6.symm,
      div_mul_cancel₀ _ hv0]
  have h6 := hn' 1 one_pos (by rwa [Nat.cast_one])
  exact ⟨v, _, hv0, fun h => h6 (by rw [h, one_pow]), fun h => h6 (by rw [h, neg_one_sq]), h5⟩

end Plane

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {C : Set M} {σ : ℤˣ} {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ}
  {Φ : ℝ × ℝ × ℂ → ℝ × M} {θ : ℝ}

/-- Eigenvectors of the linear flow of the normal term give those of the linearised Reeb flow. -/
theorem IsFibredChart.exists_flowDifferential_eq_smul (hα : IsContactForm o α) {φ : ℝ → M → M}
    (hφ : IsReebFlow α φ) (hΦ : IsFibredChart α (complexStructure α J) σ C K Φ) {c : ℝ}
    (hc : c ≠ 0) (hr : ∀ (a : ℝ) p, Φ (p + (a, 0, 0)) = raise (c * a) (Φ p)) {γ : ℝ → M}
    (hγ : IsReebTrajectory α γ) (h0 : ∀ t : ℝ, (Φ (0, t, 0)).2 = γ (c * t)) {Ψ : ℝ → ℂ →L[ℝ] ℂ}
    (hΨ0 : Ψ 0 = ContinuousLinearMap.id ℝ ℂ)
    (hΨ : ∀ t, HasDerivAt Ψ (I • (normalTerm K t).comp (Ψ t)) t) {k : ℤ} {x : ℂ} (hx : x ≠ 0)
    {r : ℝ} (h : Ψ k x = r • x) : ∃ v : EuclideanSpace ℝ (Fin 3), v ≠ 0 ∧
      α (γ 0) (fun _ => v) = 0 ∧ flowDifferential φ (c * k) (γ 0) v = r • v := by
  set D := modelDeriv (fun q => (Φ (0, q)).2) (0, 0) with hD
  have hΦ0 : (Φ (0, 0, 0)).2 = γ 0 := (h0 0).trans (by rw [mul_zero])
  have hD1 : D (1, 0) = c • reebVector α (γ 0) := by
    have h1 := hΦ.modelDeriv_apply hr (p := (0, 0)) (by simp)
    rwa [hΦ.apply_height, hΦ0] at h1
  have hDk : modelDeriv (fun q => (Φ (0, q)).2) (k, 0) = D := by
    simpa using hΦ.modelDeriv_add_intCast (0, 0) k
  have hDc (a : ℝ) (w : ℂ) : contactCovector α (γ 0) (D (a, w)) =
      a * c + contactCovector α (γ 0) (D (0, w)) := by
    have h1 : (a, w) = a • ((1 : ℝ), (0 : ℂ)) + (0, w) := by ext <;> simp
    rw [h1, map_add, map_add, map_smul, hD1, map_smul, map_smul, contactCovector_apply,
      (isReebVector_reebVector hα _).1, smul_eq_mul, smul_eq_mul, mul_one]
  set b := contactCovector α (γ 0) (D (0, x)) with hb
  obtain ⟨a, h3, h4⟩ := hΦ.exists_flowDifferential_eq hr hα hφ hγ hc h0 hΨ0 hΨ (-(c⁻¹ * b), x) k
  have h2 : contactCovector α (γ 0) (D (-(c⁻¹ * b), x)) = 0 := by
    rw [hDc, neg_mul, mul_right_comm, inv_mul_cancel₀ hc, one_mul, neg_add_cancel]
  have h5 : (a, Ψ k x) = r • (-(c⁻¹ * b), x) := by
    have h7 : (Φ (0, k, 0)).2 = γ 0 := by
      rw [← hΦ0]
      simpa using congrArg Prod.snd (Periodic.zsmul hΦ.map_add_one k (0, 0, 0))
    have h8 : ((0 : ℝ), r • x) = r • (0, x) := by simp
    rw [h7, hΦ0, hDk, ← hD, h2, h, hDc, h8, map_smul, map_smul, ← hb, smul_eq_mul] at h4
    refine Prod.ext ?_ h
    change a = r * -(c⁻¹ * b)
    field_simp
    exact add_eq_zero_iff_eq_neg.1 h4
  refine ⟨D (-(c⁻¹ * b), x), fun h => hx ?_, (contactCovector_apply _ _).symm.trans h2, ?_⟩
  · exact (Prod.ext_iff.1 ((hΦ.bijective_modelDeriv hr hc (by simp)).1
      (h.trans (map_zero _).symm))).2
  · rw [h3, hDk, h5, map_smul]

/-- **Nondegenerate orbits** in a fibred chart: the linear flow of the normal term has no periodic
vectors. -/
theorem IsFibredChart.eq_zero_of_apply_eq (hα : IsContactForm o α) (hn : IsNondegenerateReeb α)
    (hΦ : IsFibredChart α (complexStructure α J) σ C K Φ) {Ψ : ℝ → ℂ →L[ℝ] ℂ}
    (hΨ0 : Ψ 0 = ContinuousLinearMap.id ℝ ℂ)
    (hΨ : ∀ t, HasDerivAt Ψ (I • (normalTerm K t).comp (Ψ t)) t) {m : ℤ} (hm : m ≠ 0) {x : ℂ}
    (h : Ψ m x = x) : x = 0 := by
  obtain ⟨φ, hφ, hn⟩ := hn
  obtain ⟨γ, T, hγ, -, h0, hr⟩ := hΦ.exists_isReebOrbit
  have hc : (σ : ℤ) * T ≠ 0 := mul_ne_zero (Int.cast_ne_zero.2 σ.ne_zero) hγ.1.ne'
  by_contra hx
  obtain ⟨v, hv, hαv, hvm⟩ := hΦ.exists_flowDifferential_eq_smul hα hφ hc hr hγ.2.1
    (fun t => congrArg Prod.snd (h0 0 t)) hΨ0 hΨ hx (r := 1) (by rwa [one_smul])
  rw [one_smul] at hvm
  refine hv (hn (γ 0) _ (mul_ne_zero hc (Int.cast_ne_zero.2 hm)) ?_ v hαv hvm)
  have h1 := (hγ.2.2.1.int_mul ((σ : ℤ) * m)).eq
  rw [Reeb.flow_trajectory hα hφ hγ.2.1, add_zero, mul_right_comm]
  exact_mod_cast h1

/-- The covers of the orbit of a fibred chart are nondegenerate. -/
theorem IsFibredChart.isNondegenerateTube (hα : IsContactForm o α) (hn : IsNondegenerateReeb α)
    (hΦ : IsFibredChart α (complexStructure α J) σ C K Φ) (N : ℕ) : IsNondegenerateTube N K := by
  obtain ⟨Ψ, hΨ0, hΨ⟩ := exists_linearFlow hΦ.isSymmetricLoop.contDiff.continuous
  exact fun m hm _ hS => injective_loopOperator_pulledBack hΦ.toIsTubeStructure hΨ0 hΨ
    (fun v hv => hΦ.eq_zero_of_apply_eq hα hn hΨ0 hΨ (m := m) (Int.natCast_ne_zero.2 hm.ne') hv) hS

/-- **Rotation numbers** of elliptic orbits are irrational. -/
theorem IsFibredChart.isHyperbolicOrbit (hα : IsContactForm o α) (hn : IsNondegenerateReeb α)
    (hΦ : IsFibredChart α (complexStructure α J) σ C K Φ) (hθ : HasRotation K θ) {k : ℕ}
    (hk : 0 < k) {j : ℤ} (h : k * θ = j) : IsHyperbolicOrbit α C := by
  obtain ⟨Ψ, hΨ0, hΨ, hΨi⟩ := hθ
  obtain ⟨x, r, hx, hr1, hr2, hxr⟩ := exists_apply_one_eq_smul hΦ.isSymmetricLoop hΨ0 hΨ
    (fun m hm v hv => hΦ.eq_zero_of_apply_eq hα hn hΨ0 hΨ (m := m)
      (Int.natCast_ne_zero.2 hm.ne') hv) hk (j := j)
    (by rw [hΨi k hk, h, Int.floor_intCast, Int.ceil_intCast, two_mul])
  obtain ⟨φ, hφ, -⟩ := hn
  obtain ⟨γ, T, hγ, rfl, h0, hr⟩ := hΦ.exists_isReebOrbit
  have hc : (σ : ℤ) * T ≠ 0 := mul_ne_zero (Int.cast_ne_zero.2 σ.ne_zero) hγ.1.ne'
  have key {m : ℤ} {x : ℂ} (hx : x ≠ 0) {r : ℝ} (h : Ψ m x = r • x) :=
    hΦ.exists_flowDifferential_eq_smul hα hφ hc hr hγ.2.1 (fun t => congrArg Prod.snd (h0 0 t)) hΨ0
      hΨ hx h
  rw [Reeb.isHyperbolicOrbit_range_iff hα hφ hγ]
  obtain rfl | rfl := Int.units_eq_one_or σ
  · obtain ⟨v, hv, hαv, h1⟩ := key (m := 1) hx (by simpa using hxr)
    exact ⟨v, r, hv, hr1, hr2, hαv, by simpa using h1⟩
  · have h1 := flow_add_intCast hΦ.isSymmetricLoop hΨ0 hΨ (-1) 1 x
    rw [Int.cast_one, neg_add_cancel, hΨ0, hxr, map_smul] at h1
    have hr0 : r ≠ 0 := fun h => hx (by simpa [h] using h1)
    obtain ⟨v, hv, hαv, h2⟩ := key (m := -1) hx (r := r⁻¹) (by
      rw [eq_inv_smul_iff₀ hr0]
      simpa using h1.symm)
    exact ⟨v, r⁻¹, hv, by simpa using hr1, fun h => hr2 (by rw [← inv_inv r, h, inv_neg_one]), hαv,
      by simpa using h2⟩

end EmbeddedContact.Ends
