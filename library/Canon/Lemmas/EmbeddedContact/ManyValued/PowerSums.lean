/-
Tuples of complex numbers without order and their power sums.
-/
import Canon.Lemmas.RiemannSurface.Similarity.PlaneCurves
import Canon.Lemmas.Soergel.SymmetricValues.PowerSums
import Canon.Lemmas.SymmetricProduct.Basic

/-!
# Power sums

The power sums of `N` complex numbers with the exponents `1, …, N` determine them up to order, and
the numbers depend continuously on them.  A continuous function on a punctured disc has a limit if a
power of it has one.

## Main results

* `EmbeddedContact.exists_perm_of_sum_pow_eq`: power sums determine the numbers.
* `EmbeddedContact.exists_forall_norm_sub_le_of_tendsto_sum_pow`: continuity.
* `EmbeddedContact.exists_mul_norm_pow_le`: a bound for the numbers.
* `EmbeddedContact.exists_tendsto_of_tendsto_pow`: limits of roots.
-/

open Filter Metric Set Topology

noncomputable section

namespace EmbeddedContact

variable {N : ℕ}

open Polynomial in
/-- The power sums with small exponents determine the numbers up to order. -/
theorem exists_perm_of_sum_pow_eq {x y : Fin N → ℂ}
    (h : ∀ k : Fin N, ∑ i, x i ^ (k + 1 : ℕ) = ∑ i, y i ^ (k + 1 : ℕ)) :
    ∃ σ : Equiv.Perm (Fin N), y = x ∘ σ := by
  have hs : ∀ k ≤ N, ∑ i, x i ^ k = ∑ i, y i ^ k := fun k hk => by
    rcases k with _ | k
    · simp
    · exact h ⟨k, hk⟩
  have hprod : ∏ i, (X - C (x i)) = ∏ i, (X - C (y i)) := by
    have := Soergel.map_symmetric_of_psum (x := fun i => X - C (x i)) (y := fun i => X - C (y i))
      (fun k _ hk => ?_) (MvPolynomial.eval₂Hom (Int.castRingHom ℂ[X]) fun i => X - C (x i))
      (MvPolynomial.eval₂Hom (Int.castRingHom ℂ[X]) fun i => X - C (y i)) (fun i => by simp)
      (fun i => by simp) (∏ i, MvPolynomial.X i) (fun σ => by
        simp only [map_prod, MvPolynomial.rename_X]
        exact Equiv.prod_comp σ _)
    · simpa using this
    · rw [Fintype.card_fin] at hk
      simp only [sub_eq_add_neg, add_comm X, ← C_neg, add_pow, ← C_pow]
      rw [Finset.sum_comm, Finset.sum_comm (s := .univ)]
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [← Finset.sum_mul, ← map_sum, neg_pow (x _), neg_pow (y _), ← Finset.mul_sum]
      rw [hs j ((Finset.mem_range_succ_iff.1 hj).trans hk)]
  have hroots : ∀ z : Fin N → ℂ, (∏ i, (X - C (z i))).roots = (List.ofFn z : Multiset ℂ) :=
    fun z => by
      rw [← Fin.univ_val_map, ← roots_multiset_prod_X_sub_C (Finset.univ.val.map z),
        Multiset.map_map]
      rfl
  refine (SymmetricProductSpace.mk_eq_mk_iff x y).1 (SymmetricProductSpace.ext ?_)
  rw [SymmetricProductSpace.points_mk, SymmetricProductSpace.points_mk, ← hroots, ← hroots, hprod]

/-- The numbers depend continuously on their power sums. -/
theorem exists_forall_norm_sub_le_of_tendsto_sum_pow {α : Type*} {l : Filter α} [l.NeBot]
    {x : α → Fin N → ℂ} {w : Fin N → ℂ} {B : ℝ} (hB : ∀ᶠ t in l, ‖x t‖ ≤ B)
    (h : ∀ k : Fin N, Tendsto (fun t => ∑ i, x t i ^ (k + 1 : ℕ)) l (𝓝 (w k))) :
    ∃ d : Fin N → ℂ, (∀ k : Fin N, ∑ i, d i ^ (k + 1 : ℕ) = w k) ∧ ∀ η > 0, ∀ᶠ t in l,
      ∃ σ : Equiv.Perm (Fin N), ∀ i, ‖x t (σ i) - d i‖ ≤ η := by
  set P : (Fin N → ℂ) → Fin N → ℂ := fun x k => ∑ i, x i ^ (k + 1 : ℕ)
  have hP : Continuous P := by fun_prop
  have hl : Tendsto (fun t => P (x t)) l (𝓝 w) := tendsto_pi_nhds.2 h
  have hw : w ∈ P '' closedBall 0 B := by
    refine ((isCompact_closedBall _ _).image hP).isClosed.mem_of_tendsto hl ?_
    filter_upwards [hB] with t ht
    exact mem_image_of_mem P (mem_closedBall_zero_iff.2 ht)
  obtain ⟨d, -, hd⟩ := hw
  refine ⟨d, fun k => congrFun hd k, fun η hη => ?_⟩
  set A : Set (Fin N → ℂ) := {z | ∀ σ : Equiv.Perm (Fin N), η ≤ ‖z ∘ σ - d‖}
  have hA : IsClosed A := by
    simp only [A, ofPred_forall]
    refine isClosed_iInter fun σ => isClosed_le continuous_const ?_
    exact ((continuous_pi fun i => continuous_apply (σ i)).sub continuous_const).norm
  have hK : IsCompact (P '' (closedBall 0 B ∩ A)) :=
    ((isCompact_closedBall _ _).inter_right hA).image hP
  have hwK : w ∉ P '' (closedBall 0 B ∩ A) := by
    rintro ⟨z, ⟨-, hz⟩, hzw⟩
    obtain ⟨σ, hσ⟩ := exists_perm_of_sum_pow_eq (x := z) (y := d) fun k =>
      congrFun (hzw.trans hd.symm) k
    have := hz σ
    rw [← hσ, sub_self, norm_zero] at this
    exact absurd hη this.not_gt
  filter_upwards [hl.eventually (hK.isClosed.isOpen_compl.mem_nhds hwK), hB] with t ht htB
  have h1 : x t ∉ A := fun hA => ht ⟨x t, ⟨mem_closedBall_zero_iff.2 htB, hA⟩, rfl⟩
  simp only [A, mem_ofPred_eq, not_forall, not_le] at h1
  obtain ⟨σ, hσ⟩ := h1
  exact ⟨σ, fun i => (norm_le_pi_norm (x t ∘ σ - d) i).trans hσ.le⟩

/-- The numbers are bounded by powers of their power sums. -/
theorem exists_mul_norm_pow_le (N : ℕ) : ∃ c > 0, ∀ x : Fin N → ℂ, c * ‖x‖ ^ N.factorial ≤
    ‖fun k : Fin N => (∑ i, x i ^ (k + 1 : ℕ)) ^ (N.factorial / (k + 1))‖ := by
  set P : (Fin N → ℂ) → Fin N → ℂ := fun x k =>
    (∑ i, x i ^ (k + 1 : ℕ)) ^ (N.factorial / (k + 1))
  have hdvd : ∀ k : Fin N, (k + 1 : ℕ) * (N.factorial / (k + 1)) = N.factorial := fun k =>
    Nat.mul_div_cancel' (Nat.dvd_factorial k.val.succ_pos k.isLt)
  have hP : Continuous P := by fun_prop
  have hP0 : ∀ x, P x = 0 → x = 0 := fun x hx => by
    obtain ⟨σ, hσ⟩ := exists_perm_of_sum_pow_eq (x := 0) (y := x) fun k => by
      have := eq_zero_of_pow_eq_zero (congrFun hx k)
      simp [this]
    rw [hσ]
    rfl
  have hsmul : ∀ (t : ℝ) x, P ((t : ℂ) • x) = (t : ℂ) ^ N.factorial • P x := fun t x => by
    ext k
    simp only [P, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, ← pow_mul, hdvd]
  rcases N.eq_zero_or_pos with rfl | hN
  · exact ⟨1, one_pos, fun x => by simp [Subsingleton.elim x 0, Pi.norm_def]⟩
  have : NeZero N := ⟨hN.ne'⟩
  obtain ⟨z, hz, hmin⟩ := (isCompact_sphere (0 : Fin N → ℂ) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.2 zero_le_one) hP.norm.continuousOn
  have hz0 : 0 < ‖P z‖ := norm_pos_iff.2 fun h => by
    rw [hP0 z h] at hz
    simp at hz
  refine ⟨‖P z‖, hz0, fun x => ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Nat.factorial_ne_zero]
  have hx' := norm_pos_iff.2 hx
  have h1 : ((‖x‖⁻¹ : ℝ) : ℂ) • x ∈ sphere (0 : Fin N → ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_real, norm_inv, norm_norm,
      inv_mul_cancel₀ hx'.ne']
  have h2 : ‖P z‖ ≤ ‖P (((‖x‖⁻¹ : ℝ) : ℂ) • x)‖ := hmin h1
  rw [hsmul, norm_smul, norm_pow, Complex.norm_real, norm_inv, norm_norm, inv_pow,
    inv_mul_eq_div, le_div_iff₀ (by positivity)] at h2
  exact h2

/-- A continuous function on a punctured disc has a limit if a power of it has one. -/
theorem exists_tendsto_of_tendsto_pow {w : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hw : ContinuousOn w (ball 0 r \ {0})) {m : ℕ} (hm : m ≠ 0) {e : ℂ}
    (h : Tendsto (fun x => w x ^ m) (𝓝[≠] 0) (𝓝 e)) : ∃ ω, Tendsto w (𝓝[≠] 0) (𝓝 ω) := by
  rcases eq_or_ne e 0 with rfl | he
  · refine ⟨0, Metric.tendsto_nhds.2 fun ε hε => ?_⟩
    filter_upwards [Metric.tendsto_nhds.1 h (ε ^ m) (by positivity)] with x hx
    rw [dist_zero_right, norm_pow] at hx
    rw [dist_zero_right]
    exact lt_of_pow_lt_pow_left₀ m hε.le hx
  set u : ℂ → ℂ := fun x => (w x ^ m / e) ^ ((m : ℂ)⁻¹)
  have h1 : Tendsto (fun x => w x ^ m / e) (𝓝[≠] 0) (𝓝 1) := by
    simpa [he] using h.div_const e
  have hu : Tendsto u (𝓝[≠] 0) (𝓝 1) := by
    simpa using h1.cpow (tendsto_const_nhds (x := (m : ℂ)⁻¹)) Complex.one_mem_slitPlane
  obtain ⟨ρ, hρ, hρs⟩ : ∃ ρ > 0, ∀ x ∈ ball (0 : ℂ) ρ \ {0}, w x ^ m / e ∈ Complex.slitPlane := by
    obtain ⟨ρ, hρ, h2⟩ := Metric.mem_nhdsWithin_iff.1 (h1.eventually
      (Complex.isOpen_slitPlane.mem_nhds Complex.one_mem_slitPlane))
    exact ⟨ρ, hρ, fun x hx => h2 hx⟩
  set s := ball (0 : ℂ) (min r ρ) \ {0}
  have hsr : s ⊆ ball 0 r \ {0} := sdiff_subset_sdiff_left (ball_subset_ball (min_le_left _ _))
  have hsρ : s ⊆ ball 0 ρ \ {0} := sdiff_subset_sdiff_left (ball_subset_ball (min_le_right _ _))
  have hum : ∀ x, u x ^ m = w x ^ m / e := fun x => Complex.cpow_nat_inv_pow _ hm
  have hu0 : ∀ x ∈ s, u x ≠ 0 := fun x hx h0 => by
    have := hum x
    rw [h0, zero_pow hm] at this
    exact Complex.slitPlane_ne_zero (hρs x (hsρ hx)) this.symm
  have hcu : ContinuousOn u s :=
    (((hw.mono hsr).pow m).div_const e).cpow_const fun x hx => hρs x (hsρ hx)
  have hfin : {z : ℂ | z ^ m = e}.Finite :=
    (Polynomial.nthRoots m e).toFinset.finite_toSet.subset fun z hz => by
      simpa [Polynomial.mem_nthRoots (Nat.pos_of_ne_zero hm)] using hz
  have hconst : ∀ x ∈ s, ∀ y ∈ s, w x / u x = w y / u y := fun x hx y hy =>
    (CauchyTransform.isPreconnected_ball_diff_center (0 : ℂ) (lt_min hr hρ)).constant_of_mapsTo
      hfin.isDiscrete ((hw.mono hsr).div hcu hu0) (fun x hx => by
        rw [mem_ofPred_eq, Pi.div_apply, div_pow, hum, div_div_cancel₀]
        exact fun h0 => Complex.slitPlane_ne_zero (hρs x (hsρ hx)) (by rw [h0, zero_div])) hx hy
  have hs : s ∈ 𝓝[≠] (0 : ℂ) :=
    sdiff_mem_nhdsWithin_compl (ball_mem_nhds 0 (lt_min hr hρ)) _
  obtain ⟨x₀, hx₀⟩ := (inferInstance : (𝓝[≠] (0 : ℂ)).NeBot).nonempty_of_mem hs
  refine ⟨w x₀ / u x₀, ?_⟩
  have := hu.const_mul (w x₀ / u x₀)
  rw [mul_one] at this
  refine this.congr' ?_
  filter_upwards [hs] with x hx
  rw [hconst x₀ hx₀ x hx, div_mul_cancel₀ _ (hu0 x hx)]

end EmbeddedContact
