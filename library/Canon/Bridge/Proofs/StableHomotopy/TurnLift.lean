/-
Systems of lifted plane rotations on compact groups over the orthogonal group.
-/
import Canon.Lemmas.SymmetryType.SpinCover.TurnSystem
import Canon.Other.Proofs.Lemmas.StableHomotopy.PlaneLift

/-!
# The lifted plane rotations of a compact group over `O(n)`

A compact group with a faithful orthogonal representation and a homomorphism to `O(n)` whose
image contains `SO(n)` has a `TurnSystem`: the lift of the rotations of a plane is the
one-parameter group whose generator is orthogonal to the Lie algebra of the kernel for the trace
form of the representation.  It depends continuously on the plane and the angle.
-/

noncomputable section

open Filter Topology
open scoped Matrix Matrix.Norms.Operator

namespace TurnSystem

open Canon.StableHomotopy

variable {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G] {N n : ℕ}
  {φ : G →* Matrix.orthogonalGroup (Fin N) ℝ} {ρ : G →* Matrix.orthogonalGroup (Fin n) ℝ}

/-- The perpendicular generators are closed under linear combinations. -/
theorem isPerpGenerator_sum (hφ : Continuous φ) (hρ : Continuous ρ) {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) {X : ι → Matrix (Fin N) (Fin N) ℝ} {J : ι → Matrix (Fin n) (Fin n) ℝ}
    (h : ∀ i, IsPerpGenerator φ ρ (X i) (J i)) :
    IsPerpGenerator φ ρ (∑ i ∈ s, c i • X i) (∑ i ∈ s, c i • J i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simpa using isGenerator_zero, fun Z _ => by simp⟩
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    refine ⟨((h i).1.smul (c i)).add hφ hρ ih.1, fun Z hZ => ?_⟩
    rw [Matrix.transpose_add, add_mul, Matrix.trace_add, ih.2 Z hZ, Matrix.transpose_smul,
      smul_mul_assoc, Matrix.trace_smul, (h i).2 Z hZ, smul_zero, add_zero]

/-- The tangent of a rotation in coordinate generators. -/
theorem planeTangent_eq_sum (u v : Fin n → ℝ) : Matrix.planeTangent u v =
    ∑ p : Fin n × Fin n, (u p.1 * v p.2) • planeGenerator p.1 p.2 := by
  ext r c
  simp [Matrix.planeTangent, planeGenerator, Matrix.vecMulVec_apply, Fintype.sum_prod_type,
    Matrix.sum_apply, Pi.single_apply, mul_sub, Finset.sum_sub_distrib, mul_comm]

/-- Every plane has a perpendicular generator. -/
theorem exists_perpGenerator (hφ : Continuous φ) (hρ : Continuous ρ)
    (hsurj : ∀ A : Matrix.orthogonalGroup (Fin n) ℝ,
      (A : Matrix (Fin n) (Fin n) ℝ).det = 1 → ∃ g, ρ g = A) :
    ∃ X : Fin n × Fin n → Matrix (Fin N) (Fin N) ℝ, ∀ u v : Fin n → ℝ,
      IsPerpGenerator φ ρ (∑ p, (u p.1 * v p.2) • X p) (Matrix.planeTangent u v) := by
  have hex : ∀ p : Fin n × Fin n, ∃ X, IsPerpGenerator φ ρ X (planeGenerator p.1 p.2) := by
    rintro ⟨i, j⟩
    by_cases hij : i = j
    · subst hij
      exact ⟨0, by simpa [planeGenerator] using isGenerator_zero, fun Z _ => by simp⟩
    · obtain ⟨X, hX⟩ := exists_isGenerator hφ hρ hsurj hij
      exact hX.exists_perp hφ hρ
  choose X hX using hex
  exact ⟨X, fun u v => planeTangent_eq_sum u v ▸ isPerpGenerator_sum hφ hρ _ _ hX⟩

omit [TopologicalSpace G] [CompactSpace G] in
/-- A rotation is the exponential of its tangent. -/
theorem exp_smul_planeTangent {u v : Fin n → ℝ} (h : Matrix.IsOrthoPair u v) (θ : ℝ) :
    NormedSpace.exp (θ • Matrix.planeTangent u v) = Matrix.rotationIn u v θ := by
  have hd : HasDerivAt (fun t => Matrix.rotationIn u v (t * θ))
      (θ • Matrix.planeTangent u v) 0 := by
    have hc := ((hasDerivAt_mul_const θ).cos (x := (0 : ℝ))).sub_const (1 : ℝ)
    have hs := (hasDerivAt_mul_const θ).sin (x := (0 : ℝ))
    have := ((hc.smul_const (Matrix.planeProjection u v)).const_add 1).add
      (hs.smul_const (Matrix.planeTangent u v))
    simp only [zero_mul, Real.sin_zero, neg_zero, Real.cos_zero, zero_smul, one_mul,
      zero_add] at this
    exact this
  have hpow : ∀ (t : ℝ) (k : ℕ),
      Matrix.rotationIn u v t ^ k = Matrix.rotationIn u v (k * t) := fun t k => by
    induction k with
    | zero => simp [Matrix.rotationIn_zero]
    | succ k ih => rw [pow_succ, ih, Matrix.rotationIn_mul h]; congr 1; push_cast; ring
  have hlim : Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ) •
      (Matrix.rotationIn u v (((k + 1 : ℕ) : ℝ)⁻¹ * θ) - 1)) atTop
      (𝓝 (θ • Matrix.planeTangent u v)) := by
    have := tendsto_smul_sub_of_hasDerivAt hd
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    simp only [Function.comp_def, zero_mul, Matrix.rotationIn_zero] at this
    exact this
  refine tendsto_nhds_unique (tendsto_pow_exp norm_one_le (tendsto_add_atTop_nat 1) hlim) ?_
  refine tendsto_const_nhds.congr fun k => ?_
  rw [hpow, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.2 k.succ_ne_zero), one_mul]

/-- A compact group with a faithful orthogonal representation over `O(n)`, onto `SO(n)`, has a
system of lifted plane rotations that depends continuously on plane and angle. -/
theorem exists_of_compact [T2Space G] (hφ : Continuous φ) (hρ : Continuous ρ)
    (hφi : Function.Injective φ)
    (hsurj : ∀ A : Matrix.orthogonalGroup (Fin n) ℝ,
      (A : Matrix (Fin n) (Fin n) ℝ).det = 1 → ∃ g, ρ g = A) :
    ∃ T : TurnSystem n G, T.π = ρ ∧ Continuous
      fun p : {q : (Fin n → ℝ) × (Fin n → ℝ) // Matrix.IsOrthoPair q.1 q.2} × ℝ =>
        T.turn p.1.1.1 p.1.1.2 p.2 := by
  obtain ⟨X, hX⟩ := exists_perpGenerator hφ hρ hsurj
  choose F hF hF' using fun u v t => (hX u v).1 t
  refine ⟨{ π := ρ
            turn := F
            turn_add := fun {u v} _ s t => hφi (Subtype.ext ?_)
            coe_π_turn := fun {u v} h t => (hF' u v t).trans (exp_smul_planeTangent h t)
            conj_turn := fun g {u v} _ t => hφi (Subtype.ext ?_)
            turn_neg_right := fun {u v} _ t => hφi (Subtype.ext ?_) }, rfl, ?_⟩
  · rw [map_mul, Submonoid.coe_mul, hF, hF, hF, add_smul]
    exact Matrix.exp_add_of_commute _ _
      (((Commute.refl (∑ p, (u p.1 * v p.2) • X p)).smul_left s).smul_right t)
  · have hJ : (ρ g).1 * Matrix.planeTangent u v * (ρ g).1ᵀ =
        Matrix.planeTangent ((ρ g).1 *ᵥ u) ((ρ g).1 *ᵥ v) := by
      simp only [Matrix.planeTangent, mul_sub, sub_mul, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
        Matrix.vecMul_transpose]
    have e := (hX ((ρ g).1 *ᵥ u) ((ρ g).1 *ᵥ v)).eq hφ hρ (hJ ▸ (hX u v).conj g)
    rw [map_mul, map_mul, map_inv, Submonoid.coe_mul, Submonoid.coe_mul, coe_inv_orthogonal, hF,
      hF, e, ← exp_conj_orthogonal, mul_smul_comm, smul_mul_assoc]
  · have e := (hX u (-v)).eq hφ hρ (Matrix.planeTangent_neg_right u v ▸ (hX u v).neg)
    rw [hF, hF, e, smul_neg, neg_smul]
  · refine (hφ.isClosedEmbedding hφi).isEmbedding.continuous_iff.2 (continuous_induced_rng.2 ?_)
    show Continuous fun p : {q : (Fin n → ℝ) × (Fin n → ℝ) // Matrix.IsOrthoPair q.1 q.2} × ℝ =>
      (φ (F p.1.1.1 p.1.1.2 p.2)).1
    simp only [hF]
    exact NormedSpace.exp_continuous.comp (by fun_prop)

end TurnSystem

end
