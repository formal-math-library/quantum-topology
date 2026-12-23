import Canon.Lemmas.ComplementaryLemmas.FreeField.Field

/-!
# Uniqueness of the vacuum of the free scalar field

A state of the free scalar field that is invariant under translations has total momentum zero.
Particles on the mass shell have positive energy, so there are none in such a state, and it is a
multiple of the vacuum.
-/

open MeasureTheory Complex
open scoped InnerProductSpace

noncomputable section

namespace ComplementaryLemmas

/-- Multiplication by a phase, as a unitary operator. -/
def phase (K : Type*) [NormedAddCommGroup K] [InnerProductSpace ℂ K] (z : Circle) : K ≃ₗᵢ[ℂ] K :=
  { LinearEquiv.smulOfNeZero ℂ K (z : ℂ) (Circle.coe_ne_zero z) with
    norm_map' := fun v => by
      change ‖(z : ℂ) • v‖ = ‖v‖
      rw [norm_smul, Circle.norm_coe, one_mul] }

namespace FockSpace

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- The powers are homogeneous. -/
theorem power_smul (k : ℕ) (c : ℂ) (v : K) : power k (c • v) = c ^ k • power k v :=
  ext_power fun n w => by
    rw [inner_smul_right, inner_power, inner_power, inner_smul_right]
    split_ifs with h
    · rw [h]
      ring
    · simp

/-- A state that does not change when every boson is multiplied by a phase is a multiple of the
vacuum. -/
theorem eq_smul_vacuum_of_phase {ψ : Fock K}
    (h : ∀ z, secondQuantisation (phase K z) ψ = ψ) : ψ = ⟪vacuum K, ψ⟫_ℂ • vacuum K := by
  refine ext_power fun k v => ?_
  rcases eq_or_ne k 0 with rfl | hk
  · rw [power_zero, inner_smul_right, inner_self_eq_norm_sq_to_K, norm_vacuum]
    simp
  · have h₁ : ⟪power k v, ψ⟫_ℂ = 0 := by
      set z := Circle.exp (Real.pi / k)
      have hz : (z : ℂ) ^ k = -1 := by
        rw [Circle.coe_exp, ← Complex.exp_nat_mul, ← exp_pi_mul_I]
        congr 1
        push_cast
        field_simp
      have h₂ := (secondQuantisation (phase K z)).inner_map_map (power k v) ψ
      rw [h, secondQuantisation_power] at h₂
      change ⟪power k ((z : ℂ) • v), ψ⟫_ℂ = _ at h₂
      rw [power_smul, hz, inner_smul_left] at h₂
      have h₃ : -⟪power k v, ψ⟫_ℂ = ⟪power k v, ψ⟫_ℂ := by simpa using h₂
      exact neg_eq_self.1 h₃
    rw [h₁, inner_smul_right, vacuum, inner_power, if_neg hk, mul_zero]

end FockSpace

namespace FreeField

open FockSpace (Fock vacuum)

variable {n : ℕ} {m : ℝ}

/-- A phase whose integral over a finite measure is the total mass is one almost everywhere. -/
theorem ae_eq_one_of_integral {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {c : α → ℂ} (hc : Measurable c) (h₁ : ∀ q, ‖c q‖ = 1) (h : ∫ q, c q ∂μ = ∫ _, 1 ∂μ) :
    ∀ᵐ q ∂μ, c q = 1 := by
  have hi : Integrable c μ := Integrable.of_bound hc.aestronglyMeasurable 1
    (ae_of_all _ fun q => (h₁ q).le)
  have hre : Integrable (fun q => (c q).re) μ := hi.re
  have hle (q : α) : (c q).re ≤ 1 := (re_le_norm _).trans (h₁ q).le
  have h₂ : ∫ q, 1 - (c q).re ∂μ = 0 := by
    have h₃ : ∫ q, (c q).re ∂μ = (∫ q, c q ∂μ).re := integral_re hi
    rw [integral_sub (integrable_const _) hre, h₃, h]
    simp
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun q => sub_nonneg.2 (hle q))
    ((integrable_const _).sub hre)).1 h₂] with q hq
  have h₃ : (c q).re = 1 := (sub_eq_zero.1 hq).symm
  have h₄ := Complex.sq_norm_sub_sq_re (c q)
  rw [h₁, h₃] at h₄
  refine Complex.ext h₃ ?_
  simpa using h₄.symm

/-- There is a vector that pairs positively with every vector of the forward cone. -/
theorem exists_forall_pairing_pos (n : ℕ) :
    ∃ η : Fin n → ℝ, ∀ p ∈ Lorentz.futureCone n, 0 < Minkowski.pairing n p η := by
  cases n with
  | zero => exact ⟨0, fun p hp => absurd hp.1 (by simp [← pairing_self, pairing_apply])⟩
  | succ n => exact ⟨timeVector n, fun p hp => pairing_pos hp timeVector_mem⟩

/-- The total momenta of finitely many particles, with the number of the particles: they have
positive energy, unless there are no particles. -/
def positiveEnergy (η : Fin n → ℝ) : AddSubmonoid ((Fin n → ℝ) × ℕ) where
  carrier := {q | q = 0 ∨ 0 < Minkowski.pairing n q.1 η}
  zero_mem' := Or.inl rfl
  add_mem' := by
    rintro p q (rfl | hp) (rfl | hq)
    · exact Or.inl (add_zero 0)
    · exact Or.inr (by simpa using hq)
    · exact Or.inr (by simpa using hp)
    · exact Or.inr (by simpa using add_pos hp hq)

/-- A state of the free scalar field that is invariant under translations is a multiple of the
vacuum. -/
theorem eq_smul_vacuum (hm : 0 < m) {ψ : Fock (OneParticle n m)}
    (h : ∀ a, translationRep n m a ψ = ψ) :
    ψ = ⟪vacuum (OneParticle n m), ψ⟫_ℂ • vacuum (OneParticle n m) := by
  obtain ⟨η, hη⟩ := exists_forall_pairing_pos n
  obtain ⟨μ, hμ, hC, hT⟩ := FockSpace.exists_measure_inner_secondQuantisation (shellMeasure n m)
    (p := fun x => (x, (1 : ℕ))) (measurable_id.prodMk measurable_const) ψ
  have hc : Continuous fun p : Fin n → ℝ => Minkowski.pairing n p η := by
    simp only [pairing_apply]
    fun_prop
  have h₀ : ∀ᵐ q ∂μ, q = 0 ∨ 0 < Minkowski.pairing n q.1 η :=
    hC (positiveEnergy η) ((measurableSet_singleton 0).union
      ((isOpen_lt continuous_const hc).measurableSet.preimage measurable_fst))
      ((ae_shellMeasure hm).mono fun p hp => Or.inr (hη p hp.1))
  have h₁ : ⟪ψ, ψ⟫_ℂ = ∫ _, 1 ∂μ := by
    have h₂ := hT 1 1 (by simp) fun v => by simp
    simpa using h₂
  have h₂ (j : ℕ) : ∀ᵐ q ∂μ, planeWave ((j + 1 : ℝ)⁻¹ • η) q.1 = 1 := by
    have hm : Measurable fun q : (Fin n → ℝ) × ℕ => planeWave ((j + 1 : ℝ)⁻¹ • η) q.1 :=
      (continuous_planeWave.comp (.prodMk_right _)).measurable.comp measurable_fst
    refine ae_eq_one_of_integral hm (fun q => norm_planeWave _ _) ?_
    have h₃ := hT ((planeChar ((j + 1 : ℝ)⁻¹ • η)).compAddMonoidHom (AddMonoidHom.fst _ _))
      (translate n m (.ofAdd ((j + 1 : ℝ)⁻¹ • η))) (by simpa [coe_planeChar] using! hm)
      fun v => by simpa [coe_planeChar] using! coeFn_translate (.ofAdd ((j + 1 : ℝ)⁻¹ • η)) v
    have h₄ : ⟪ψ, translationRep n m (.ofAdd ((j + 1 : ℝ)⁻¹ • η)) ψ⟫_ℂ =
        ∫ q, planeWave ((j + 1 : ℝ)⁻¹ • η) q.1 ∂μ :=
      h₃.trans (integral_congr_ae (ae_of_all _ fun q => coe_planeChar _ q.1))
    rw [← h₄, h, h₁]
  have h₃ : ∀ᵐ q ∂μ, q = 0 := by
    filter_upwards [h₀, ae_all_iff.2 h₂] with q hq hj
    refine hq.resolve_right fun hs => ?_
    set s := Minkowski.pairing n q.1 η
    obtain ⟨j, hjs⟩ := exists_nat_gt (s / (2 * Real.pi))
    obtain ⟨N, hN⟩ := Complex.exp_eq_one_iff.1 (hj j)
    have h₃ : (j + 1 : ℝ)⁻¹ * s = N * (2 * Real.pi) := by
      rw [map_smul, smul_eq_mul] at hN
      have : I * (((j + 1 : ℝ)⁻¹ * s : ℝ) : ℂ) = I * ((N * (2 * Real.pi) : ℝ) : ℂ) := by
        rw [hN]
        push_cast
        ring
      exact_mod_cast mul_left_cancel₀ I_ne_zero this
    have h₄ : 0 < (j + 1 : ℝ)⁻¹ * s := by positivity
    have h₅ : (j + 1 : ℝ)⁻¹ * s < 1 * (2 * Real.pi) := by
      rw [inv_mul_lt_iff₀ (by positivity), one_mul]
      rw [div_lt_iff₀ (by positivity)] at hjs
      nlinarith [Real.pi_pos]
    rw [h₃] at h₄ h₅
    have h₆ : (0 : ℝ) < N := pos_of_mul_pos_left h₄ (by positivity)
    have h₇ : (N : ℝ) < 1 := lt_of_mul_lt_mul_right h₅ (by positivity)
    have h₈ : 0 < N := by exact_mod_cast h₆
    have h₉ : N < 1 := by exact_mod_cast h₇
    omega
  refine FockSpace.eq_smul_vacuum_of_phase fun z => ?_
  have h₄ := hT
    { toFun := fun q => z ^ q.2
      map_zero_eq_one' := pow_zero z
      map_add_eq_mul' := fun p q => pow_add z p.2 q.2 } (phase _ z) ?_ fun v => ?_
  · have h₅ : ⟪ψ, FockSpace.secondQuantisation (phase _ z) ψ⟫_ℂ = ⟪ψ, ψ⟫_ℂ := by
      rw [h₄, h₁]
      exact integral_congr_ae (h₃.mono fun q hq => by simp [hq])
    refine eq_of_norm_le_re_inner_eq_norm_sq (𝕜 := ℂ) (LinearIsometryEquiv.norm_map _ _).le ?_
    rw [← inner_conj_symm, h₅, inner_conj_symm, inner_self_eq_norm_sq]
  · exact (measurable_of_countable fun k : ℕ => ((z ^ k : Circle) : ℂ)).comp measurable_snd
  · filter_upwards [Lp.coeFn_smul (z : ℂ) v] with x hx
    refine hx.trans ?_
    simp

end FreeField

end ComplementaryLemmas
