import Canon.Hyperbolic.BlochInvariant
import Canon.Lemmas.Hyperbolic.ThickTriangulation.TubeFrames

/-!
# Isotropy groups of a Kleinian group on the sphere at infinity

Neumann and Yang use, for a torsion-free Kleinian group and the set of its parabolic fixed points,
that the isotropy group of every other point of the sphere at infinity is trivial or infinite
cyclic.  This is proved here for the parabolic fixed points of the library.

## Main results

* `Checks.IsotropyGroups.exists_isotropy_eq_zpowers`: the isotropy groups off the parabolic fixed
  points.
-/

namespace Checks.IsotropyGroups

open Hyperbolic FiniteTypeFoundations Matrix ThickTriangulation Jorgensen
open scoped MatrixGroups OnePoint

/-- The isotropy group in `Γ` of a point of the sphere at infinity. -/
noncomputable def isotropy (Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)) (p : OnePoint ℂ) :
    Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace) :=
  (Γ.comap moebius ⊓
    (MulAction.stabilizer (GL (Fin 2) ℂ) p).comap Matrix.SpecialLinearGroup.toGL).map moebius

/-- The elements of the isotropy group. -/
theorem mem_isotropy {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)} {p : OnePoint ℂ}
    {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace} :
    γ ∈ isotropy Γ p ↔ ∃ A : SL(2, ℂ), moebius A ∈ Γ ∧ moebiusAtInfinity A p = p ∧ moebius A = γ :=
  ⟨fun ⟨A, ⟨h1, h2⟩, h3⟩ => ⟨A, h1, h2, h3⟩, fun ⟨A, h1, h2, h3⟩ => ⟨A, ⟨h1, h2⟩, h3⟩⟩

/-- A group of nonzero complex numbers whose elements of modulus one are signs, and in which the
logarithms of the other moduli are bounded away from zero, consists of the powers of one element up
to sign. -/
theorem exists_generator {D : Subgroup ℂˣ}
    (h1 : ∀ u ∈ D, ‖(u : ℂ)‖ = 1 → (u : ℂ) ^ 2 = 1)
    (h2 : ∃ a > 0, ∀ u ∈ D, Real.log ‖(u : ℂ)‖ ≠ 0 → a ≤ |Real.log ‖(u : ℂ)‖|) :
    ∃ u₀ ∈ D, ∀ u ∈ D, ∃ k : ℤ, u = u₀ ^ k ∨ u = -u₀ ^ k := by
  have hpos : ∀ u : ℂˣ, ‖(u : ℂ)‖ ≠ 0 := fun u => norm_ne_zero_iff.2 u.ne_zero
  let M : AddSubgroup ℝ :=
    { carrier := {s | ∃ u ∈ D, Real.log ‖(u : ℂ)‖ = s}
      zero_mem' := ⟨1, one_mem _, by simp⟩
      add_mem' := by
        rintro _ _ ⟨u, hu, rfl⟩ ⟨w, hw, rfl⟩
        exact ⟨u * w, mul_mem hu hw, by
          rw [Units.val_mul, norm_mul, Real.log_mul (hpos u) (hpos w)]⟩
      neg_mem' := by
        rintro _ ⟨u, hu, rfl⟩
        exact ⟨u⁻¹, inv_mem hu, by rw [Units.val_inv_eq_inv_val, norm_inv, Real.log_inv]⟩ }
  obtain ⟨a, ha, hiso⟩ := h2
  obtain ⟨b, hb⟩ := AddSubgroup.cyclic_of_isolated_zero (H := M) ha (by
    rw [Set.disjoint_left]
    rintro _ ⟨u, hu, rfl⟩ ⟨h0, h1⟩
    have := hiso u hu h0.ne'
    rw [abs_of_pos h0] at this
    linarith)
  obtain ⟨u₀, hu₀, he₀⟩ : b ∈ M := hb ▸ AddSubgroup.subset_closure (Set.mem_singleton b)
  refine ⟨u₀, hu₀, fun u hu => ?_⟩
  have hM : Real.log ‖(u : ℂ)‖ ∈ M := ⟨u, hu, rfl⟩
  rw [hb, AddSubgroup.mem_closure_singleton] at hM
  obtain ⟨k, hk⟩ := hM
  have hnorm : ‖((u * (u₀ ^ k)⁻¹ : ℂˣ) : ℂ)‖ = 1 := by
    refine Real.eq_one_of_pos_of_log_eq_zero (norm_pos_iff.2 (Units.ne_zero _)) ?_
    rw [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val, norm_mul, norm_inv,
      norm_zpow, Real.log_mul (hpos u) (inv_ne_zero (zpow_ne_zero _ (hpos u₀))), Real.log_inv,
      Real.log_zpow, ← hk, he₀, zsmul_eq_mul, add_neg_cancel]
  refine ⟨k, ?_⟩
  rcases sq_eq_one_iff.1 (h1 _ (mul_mem hu (inv_mem (zpow_mem hu₀ k))) hnorm) with h | h
  · exact Or.inl (mul_inv_eq_one.1 (Units.ext h))
  · have h' : u * (u₀ ^ k)⁻¹ = -1 := Units.ext h
    exact Or.inr (by rw [← neg_one_mul, ← h', inv_mul_cancel_right])

/-- The action at infinity of a product. -/
theorem moebiusAtInfinity_mul (A B : SL(2, ℂ)) (p : OnePoint ℂ) :
    moebiusAtInfinity (A * B) p = moebiusAtInfinity A (moebiusAtInfinity B p) := by
  rw [moebiusAtInfinity, map_mul, mul_smul]
  rfl

/-- The image of a finite point under a matrix. -/
theorem moebiusAtInfinity_coe (M : SL(2, ℂ)) (z : ℂ) :
    (M 1 0 * z + M 1 1 = 0 ∧ moebiusAtInfinity M (z : OnePoint ℂ) = ∞) ∨
      M 1 0 * z + M 1 1 ≠ 0 ∧ moebiusAtInfinity M (z : OnePoint ℂ) =
        ((M 0 0 * z + M 0 1) / (M 1 0 * z + M 1 1) : ℂ) := by
  classical
  have h : moebiusAtInfinity M (z : OnePoint ℂ) = _ := OnePoint.smul_some_eq_ite
  by_cases h0 : M 1 0 * z + M 1 1 = 0
  · exact Or.inl ⟨h0, h.trans (if_pos h0)⟩
  · exact Or.inr ⟨h0, h.trans (if_neg h0)⟩

/-- The fixed points of a diagonal matrix with distinct eigenvalues are `∞` and `0`. -/
theorem eq_infty_or_eq_zero {u : ℂˣ} (hu : (u : ℂ) ^ 2 ≠ 1) {q : OnePoint ℂ}
    (h : moebiusAtInfinity (diagHom u) q = q) : q = ∞ ∨ q = (0 : ℂ) := by
  obtain ⟨d00, d01, d10, d11⟩ := diagHom_apply u
  induction q with
  | infty => exact Or.inl rfl
  | coe z =>
    refine Or.inr ?_
    rcases moebiusAtInfinity_coe (diagHom u) z with ⟨-, e⟩ | ⟨h0, e⟩
    · exact absurd (e.symm.trans h) (OnePoint.infty_ne_coe z)
    · have h3 := OnePoint.coe_injective (e.symm.trans h)
      rw [div_eq_iff h0, d00, d01, d10, d11] at h3
      have h4 : ((u : ℂ) ^ 2 - 1) * z = 0 := by
        have := u.ne_zero
        field_simp at h3
        linear_combination h3
      rw [(mul_eq_zero.1 h4).resolve_left (sub_ne_zero.2 hu)]

/-- A matrix that fixes `∞` or `0` is triangular. -/
theorem apply_mul_apply_eq_zero {M : SL(2, ℂ)} {q : OnePoint ℂ} (hq : q = ∞ ∨ q = (0 : ℂ))
    (h : moebiusAtInfinity M q = q) : M 0 1 * M 1 0 = 0 := by
  rcases hq with rfl | rfl
  · exact mul_eq_zero_of_right _ (OnePoint.smul_infty_eq_self_iff.1 h)
  · rcases moebiusAtInfinity_coe M 0 with ⟨-, e⟩ | ⟨h0, e⟩
    · exact absurd (e.symm.trans h) (OnePoint.infty_ne_coe _)
    · have h3 := OnePoint.coe_injective (e.symm.trans h)
      rw [div_eq_iff h0, mul_zero, zero_add, zero_mul] at h3
      exact mul_eq_zero_of_left h3 _

/-- A diagonal matrix fixes `∞` and `0`. -/
theorem moebiusAtInfinity_diagHom (v : ℂˣ) {q : OnePoint ℂ} (hq : q = ∞ ∨ q = (0 : ℂ)) :
    moebiusAtInfinity (diagHom v) q = q := by
  obtain ⟨d00, d01, d10, d11⟩ := diagHom_apply v
  rcases hq with rfl | rfl
  · exact OnePoint.smul_infty_eq_self_iff.2 d10
  · rcases moebiusAtInfinity_coe (diagHom v) 0 with ⟨h0, -⟩ | ⟨-, e⟩
    · rw [d10, d11, mul_zero, zero_add] at h0
      exact absurd h0 (inv_ne_zero v.ne_zero)
    · rw [e, d00, d01, mul_zero, zero_add, zero_div]

/-- **The isotropy groups.** In a torsion-free Kleinian group the isotropy group of a point that is
no parabolic fixed point is trivial or infinite cyclic. -/
theorem exists_isotropy_eq_zpowers {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
    (hΓ : IsTorsionFreeKleinian Γ) {p : OnePoint ℂ} (hp : ¬ IsParabolicFixedPoint Γ p) :
    ∃ γ₀ : UpperHalfSpace ≃ᵢ UpperHalfSpace, isotropy Γ p = Subgroup.zpowers γ₀ ∧
      (γ₀ = 1 ∨ ¬ IsOfFinOrder γ₀) := by
  have hH : IsLift (Γ.comap moebius) := by
    refine ⟨(discreteTopology_comap_moebius_iff hΓ.le_range).2 hΓ.properlyDiscontinuous, ?_, ?_⟩
    · rw [Subgroup.mem_comap, moebius_neg, map_one]
      exact Γ.one_mem
    · exact fun g hg k hk hgk => (moebius_eq_one_iff g).1
        (eq_one_of_isOfFinOrder_of_forall_fixed_eq_one hΓ.le_range hΓ.free hg
          (isOfFinOrder_iff_pow_eq_one.2 ⟨k, hk, by rw [← map_pow, hgk, map_one]⟩))
  have htf : ∀ γ ∈ Γ, γ = 1 ∨ ¬ IsOfFinOrder γ := fun γ hγ => or_iff_not_imp_right.2 fun h =>
    eq_one_of_isOfFinOrder_of_forall_fixed_eq_one hΓ.le_range hΓ.free hγ (not_not.1 h)
  by_cases hall : ∀ A : SL(2, ℂ), moebius A ∈ Γ → moebiusAtInfinity A p = p → moebius A = 1
  · refine ⟨1, ?_, Or.inl rfl⟩
    rw [Subgroup.zpowers_one_eq_bot, eq_bot_iff]
    intro γ hγ
    obtain ⟨A, h1, h2, rfl⟩ := mem_isotropy.1 hγ
    exact hall A h1 h2
  push Not at hall
  obtain ⟨A, hA, hAp, hA1⟩ := hall
  rw [Ne, moebius_eq_one_iff, not_or] at hA1
  obtain ⟨P, ⟨u, hu, hPA⟩ | ⟨s, hs, hPA⟩⟩ := exists_conj_normalForm hA1.1 hA1.2
  · have hAP : A = P⁻¹ * diagHom u * P := by rw [← hPA]; group
    have hfix : ∀ B : SL(2, ℂ), moebiusAtInfinity B p = p →
        moebiusAtInfinity (P * B * P⁻¹) (moebiusAtInfinity P p) = moebiusAtInfinity P p := by
      intro B hB
      rw [← moebiusAtInfinity_mul, inv_mul_cancel_right, moebiusAtInfinity_mul, hB]
    have hq := eq_infty_or_eq_zero hu (hPA ▸ hfix A hAp)
    have hdiag : ∀ B : SL(2, ℂ), moebius B ∈ Γ → moebiusAtInfinity B p = p →
        ∃ v ∈ axialGroup (Γ.comap moebius) P, B = P⁻¹ * diagHom v * P := by
      intro B hB hBp
      have := hH.discrete
      have := discreteTopology_map_conj (Γ.comap moebius) P
      refine exists_mem_axialGroup_of_isAxial hH hB (Or.inl (offDiag_eq_zero hu ?_))
      exact commute_diag (torsionFree_map_conj hH.eq_of_pow P) ⟨A, hA, hPA⟩ ⟨B, hB, rfl⟩ hu
        (apply_mul_apply_eq_zero hq (hfix B hBp))
    obtain ⟨u₀, hu₀, hgen⟩ := exists_generator (D := axialGroup (Γ.comap moebius) P)
      (fun v hv h => sq_eq_one_of_norm_eq_one hH hv h) (exists_pos_le_abs_log_norm hH P)
    have hmem : moebius (P⁻¹ * diagHom u₀ * P) ∈ isotropy Γ p := by
      refine mem_isotropy.2 ⟨_, mem_axialGroup.1 hu₀, ?_, rfl⟩
      rw [moebiusAtInfinity_mul, moebiusAtInfinity_mul, moebiusAtInfinity_diagHom u₀ hq,
        ← moebiusAtInfinity_mul, inv_mul_cancel, moebiusAtInfinity, map_one, one_smul]
    refine ⟨_, le_antisymm ?_ (Subgroup.zpowers_le.2 hmem), htf _ (mem_axialGroup.1 hu₀)⟩
    intro γ hγ
    obtain ⟨B, hB, hBp, rfl⟩ := mem_isotropy.1 hγ
    obtain ⟨v, hv, rfl⟩ := hdiag B hB hBp
    obtain ⟨k, hk⟩ := hgen v hv
    have e : (P⁻¹ * diagHom u₀ * P) ^ k = P⁻¹ * diagHom (u₀ ^ k) * P := by
      have := conj_zpow (i := k) (a := P⁻¹) (b := diagHom u₀)
      rwa [inv_inv, ← map_zpow] at this
    refine ⟨k, (map_zpow moebius _ k).symm.trans ?_⟩
    rw [e]
    rcases hk with rfl | rfl
    · rfl
    · have hneg : diagHom (-u₀ ^ k) = -diagHom (u₀ ^ k) := by
        obtain ⟨a, b, c, d⟩ := diagHom_apply (-u₀ ^ k)
        obtain ⟨a', b', c', d'⟩ := diagHom_apply (u₀ ^ k)
        refine ext_two ?_ ?_ ?_ ?_ <;>
          simp only [SpecialLinearGroup.coe_neg, Matrix.neg_apply, a, b, c, d, a', b', c', d',
            Units.val_neg, neg_zero, inv_neg]
      rw [hneg, mul_neg, neg_mul, moebius_neg]
  · refine absurd ⟨A, hA, ?_, hAp⟩ hp
    obtain ⟨j00, j01, j10, j11⟩ := jordanBlock_apply s hs
    have hJ : (P * A * P⁻¹ : SL(2, ℂ)).val.IsParabolic := by
      rw [hPA, isParabolic_iff_of_upperTriangular j10]
      exact ⟨j00.trans j11.symm, by rw [j01]; exact one_ne_zero⟩
    refine (isParabolic_conj_iff (SpecialLinearGroup.toGL P)).1 ?_
    rw [← Matrix.coe_units_inv, ← map_inv]
    exact hJ

end Checks.IsotropyGroups
