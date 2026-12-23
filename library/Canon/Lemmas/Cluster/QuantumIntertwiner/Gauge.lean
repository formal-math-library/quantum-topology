/-
The monomial part of a mutation after quadratic changes of the realisation.
-/
import Canon.Lemmas.Cluster.QuantumIntertwiner.Inverse
import Canon.Lemmas.Cluster.QuantumIntertwiner.Monomial

/-!
# Intertwiners of the monomial part in other realisations

Conjugating the operators of the double of the two feeds of a mutation by multiplications with
`exp (iF)` and `exp (iG)` gives other realisations, among them (68). The pull-back along the
monomial part, between the two phases, moves the generators `x` and the functions `b` of such
realisations by the monomial part of the mutation, and up to a scalar it is the only operator that
does. So this is the operator `K'` of the realisation, whatever the phases are.

## Main results

* `Cluster.RationalFeed.conjugatePullback_comp_generators`: the three rules for the generators.
* `Cluster.RationalFeed.exists_eq_smul_conjugatePullback`: uniqueness.
-/

noncomputable section

open MeasureTheory QuantumTeichmuller WeylSystem

namespace Schrodinger

variable {I : Type*} [Fintype I]

/-- Multiplications by phases multiply by adding the exponents. -/
theorem phase_mul_phase (F G : C(I → ℝ, ℝ)) : phase F * phase G = phase (F + G) := by
  have h := phase_translation_mul_phase_translation F G 0 0
  rw [add_zero, phase_mul_translation_zero, phase_mul_translation_zero,
    phase_mul_translation_zero] at h
  rw [h]
  congr 1
  ext a
  simp

/-- The trivial phase is the identity. -/
theorem phase_of_zero : phase (0 : C(I → ℝ, ℝ)) = 1 := by
  refine ContinuousLinearMap.ext fun h => Lp.ext ?_
  filter_upwards [coeFn_phase (0 : C(I → ℝ, ℝ)) h] with a ha
  simp [ha]

end Schrodinger

namespace Cluster.RationalFeed

open Schrodinger

/-- A pair with product one cancels in front of a product. -/
private theorem mul_mul_eq_of_mul_eq_one {M : Type*} [Monoid M] {a b : M} (h : a * b = 1) (c : M) :
    a * (b * c) = c := by
  rw [← mul_assoc, h, one_mul]

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The multiplication by `exp (i t a_p)` is in the system of the double. -/
theorem doubleSystem_smul_doubleB (f : RationalFeed I) (ħ : ℝ) (p : I) (t : ℝ) :
    f.doubleSystem ħ (t • doubleB p) = positionGroup p (2 * t) := by
  refine ContinuousLinearMap.ext fun h => Lp.ext ?_
  rw [doubleSystem, map_smul, phaseMap_doubleB, Prod.smul_mk, smul_zero, ← Pi.single_smul]
  filter_upwards [coeFn_schrodinger ((Pi.single p (t • (2 : ℝ)) : I → ℝ), (0 : I → ℝ)) h,
    coeFn_phase ⟨fun x => 2 * t * x p, by fun_prop⟩ h] with a h1 h2
  rw [h1, positionGroup, h2]
  simp [single_dotProduct, mul_comm t 2]

/-- An operator that commutes with the groups of all `x_p` and of all coordinates is a scalar. -/
theorem exists_eq_smul_one_of_commute_generators (f : RationalFeed I) {ħ : ℝ} (hħ : 0 < ħ)
    {S : Schrodinger.L2 I →L[ℂ] Schrodinger.L2 I}
    (hx : ∀ p t, Commute S (f.xGroup ħ p t)) (ha : ∀ p t, Commute S (positionGroup p t)) :
    ∃ a : ℂ, S = a • 1 := by
  refine f.schur_doubleSystem hħ S fun v => ?_
  have hW := f.weylSystem_doubleSystem ħ
  have hadd : ∀ u w, Commute S (f.doubleSystem ħ u) → Commute S (f.doubleSystem ħ w) →
      Commute S (f.doubleSystem ħ (u + w)) := fun u w hu hw => by
    have h := hu.mul_right hw
    rw [hW.map_mul] at h
    simpa [smul_smul, Complex.exp_ne_zero] using
      h.smul_right (Complex.exp ((-(doubleForm ħ f.ε (fun q => (f.d q : ℝ)) u w) / 2 : ℝ) *
        Complex.I))⁻¹
  have hx' : ∀ p (t : ℝ), Commute S (f.doubleSystem ħ (t • doubleX p)) := fun p t => by
    have := hx p t
    rwa [f.xGroup_eq ħ p] at this
  have hb' : ∀ p (t : ℝ), Commute S (f.doubleSystem ħ (t • doubleB p)) := fun p t => by
    rw [f.doubleSystem_smul_doubleB]
    exact ha p (2 * t)
  have hv : v = ∑ p, v.1 p • doubleX p + ∑ p, v.2 p • doubleB p := by
    refine Prod.ext (funext fun q => ?_) (funext fun q => ?_) <;>
      simp [doubleX, doubleB, xFrame, Prod.fst_sum, Prod.snd_sum, Pi.single_apply]
  have h0 : Commute S (f.doubleSystem ħ 0) := by
    rw [hW.map_zero]
    exact Commute.one_right S
  rw [hv]
  exact hadd _ _
    (Finset.sum_induction _ (fun w => Commute S (f.doubleSystem ħ w)) hadd h0 fun p _ => hx' p _)
    (Finset.sum_induction _ (fun w => Commute S (f.doubleSystem ħ w)) hadd h0 fun p _ => hb' p _)

/-- In the realisations conjugated by `exp (iF)` and `exp (iG)` the pull-back between the phases
carries `x'_k` to `-x_k`, `x'_i` to `x_i + [ε_ik]₊ x_k` in the Weyl ordering, and every
coordinate to its image under the monomial part. -/
theorem conjugatePullback_comp_generators (f : RationalFeed I) (ħ : ℝ) (k : I)
    (F G : C(I → ℝ, ℝ)) :
    let g := ClusterTransformation.mutation f k
    let T := phase F ∘L f.mutationPullback k (Equiv.refl I) ∘L phase (-G)
    let X := fun p t => phase F * f.xGroup ħ p t * phase (-F)
    let X' := fun p t => phase G * g.xGroup ħ p t * phase (-G)
    (∀ t, T ∘L X' k t = X k (-t) ∘L T) ∧
      (∀ i, i ≠ k → ∀ t, T ∘L X' i t =
        Complex.exp (((Real.pi * (ħ / f.d k) * max (f.ε i k) 0 * f.ε i k * t ^ 2 : ℝ) : ℂ) *
            Complex.I) • ((X i t * X k ((max (f.ε i k) 0 : ℤ) * t)) ∘L T)) ∧
      ∀ p t, T ∘L positionGroup p t =
        phase ((⟨fun x => t * x p, by fun_prop⟩ : C(I → ℝ, ℝ)).comp ⟨f.logMutationPrime k,
          (f.logMutationPrime k).continuous_of_finiteDimensional⟩) ∘L T := by
  intro g T X X'
  have hG : phase (-G) * phase G = 1 := by rw [phase_mul_phase, neg_add_cancel, phase_of_zero]
  have hF : phase (-F) * phase F = 1 := by rw [phase_mul_phase, neg_add_cancel, phase_of_zero]
  have hk : ∀ t, f.mutationPullback k (Equiv.refl I) * g.xGroup ħ k t =
      f.xGroup ħ k (-t) * f.mutationPullback k (Equiv.refl I) := fun t => by
    refine ContinuousLinearMap.ext fun h => ?_
    simp only [mul_apply_eq_comp, g, xGroup_eq]
    rw [f.intertwines_mutationPullback ħ k, map_smul, doubleMap_doubleX, frameMutation_self,
      smul_neg, neg_smul]
  refine ⟨fun t => ?_, fun i hi t => ?_, fun p t => ?_⟩ <;>
    simp only [T, X, X', ← ContinuousLinearMap.mul_def]
  · calc phase F * (f.mutationPullback k (Equiv.refl I) * phase (-G)) *
          (phase G * g.xGroup ħ k t * phase (-G))
        = phase F * (f.mutationPullback k (Equiv.refl I) * g.xGroup ħ k t) * phase (-G) := by
          simp only [mul_assoc, mul_mul_eq_of_mul_eq_one hG]
      _ = _ := by simp only [hk, mul_assoc, mul_mul_eq_of_mul_eq_one hF]
  · have h := f.mutationPullback_comp_xGroup_of_ne ħ hi t
    rw [← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def] at h
    calc phase F * (f.mutationPullback k (Equiv.refl I) * phase (-G)) *
          (phase G * g.xGroup ħ i t * phase (-G))
        = phase F * (f.mutationPullback k (Equiv.refl I) * g.xGroup ħ i t) * phase (-G) := by
          simp only [mul_assoc, mul_mul_eq_of_mul_eq_one hG]
      _ = _ := by
          simp only [g, h, mul_assoc, mul_smul_comm, smul_mul_assoc, mul_mul_eq_of_mul_eq_one hF]
  · have h : f.mutationPullback k (Equiv.refl I) * positionGroup p t =
        phase ((⟨fun x => t * x p, by fun_prop⟩ : C(I → ℝ, ℝ)).comp ⟨f.logMutationPrime k,
          (f.logMutationPrime k).continuous_of_finiteDimensional⟩) *
            f.mutationPullback k (Equiv.refl I) := by
      rw [positionGroup, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
        f.phase_comp_mutationPullback k _ ⟨fun x => t * x p, by fun_prop⟩, sub_self, phase_of_zero]
      rfl
    set P : C(I → ℝ, ℝ) := (⟨fun x => t * x p, by fun_prop⟩ : C(I → ℝ, ℝ)).comp
      ⟨f.logMutationPrime k, (f.logMutationPrime k).continuous_of_finiteDimensional⟩
    have e1 : phase (-G) * positionGroup p t = positionGroup p t * phase (-G) := by
      simp only [positionGroup, phase_mul_phase, add_comm]
    have e2 : phase F * phase P = phase P * phase F := by
      simp only [phase_mul_phase, add_comm]
    rw [← mul_assoc (phase P), ← e2]
    simp only [mul_assoc, e1]
    rw [← mul_assoc (f.mutationPullback k (Equiv.refl I)), h, mul_assoc]

/-- An operator that moves the generators of the conjugated realisations by the monomial part of
the mutation is a multiple of the pull-back between the phases. -/
theorem exists_eq_smul_conjugatePullback (f : RationalFeed I) {ħ : ℝ} (hħ : 0 < ħ) (k : I)
    (F G : C(I → ℝ, ℝ)) {T : Schrodinger.L2 I →L[ℂ] Schrodinger.L2 I}
    (hk : ∀ t, T ∘L (phase G * (ClusterTransformation.mutation f k).xGroup ħ k t * phase (-G)) =
      (phase F * f.xGroup ħ k (-t) * phase (-F)) ∘L T)
    (hne : ∀ i, i ≠ k → ∀ t,
      T ∘L (phase G * (ClusterTransformation.mutation f k).xGroup ħ i t * phase (-G)) =
        Complex.exp (((Real.pi * (ħ / f.d k) * max (f.ε i k) 0 * f.ε i k * t ^ 2 : ℝ) : ℂ) *
            Complex.I) • (((phase F * f.xGroup ħ i t * phase (-F)) *
              (phase F * f.xGroup ħ k ((max (f.ε i k) 0 : ℤ) * t) * phase (-F))) ∘L T))
    (ha : ∀ p t, T ∘L positionGroup p t =
      phase ((⟨fun x => t * x p, by fun_prop⟩ : C(I → ℝ, ℝ)).comp ⟨f.logMutationPrime k,
        (f.logMutationPrime k).continuous_of_finiteDimensional⟩) ∘L T) :
    ∃ a : ℂ, T = a • (phase F ∘L f.mutationPullback k (Equiv.refl I) ∘L phase (-G)) := by
  obtain ⟨rk, rne, ra⟩ := f.conjugatePullback_comp_generators ħ k F G
  set g := ClusterTransformation.mutation f k
  set K := f.mutationPullback k (Equiv.refl I)
  simp only [← ContinuousLinearMap.mul_def] at hk hne ha rk rne ra ⊢
  set T₀ := phase F * (K * phase (-G))
  set R := phase G * (K * phase (-F))
  have hF : phase F * phase (-F) = 1 := by rw [phase_mul_phase, add_neg_cancel, phase_of_zero]
  have hF' : phase (-F) * phase F = 1 := by rw [phase_mul_phase, neg_add_cancel, phase_of_zero]
  have hG : phase G * phase (-G) = 1 := by rw [phase_mul_phase, add_neg_cancel, phase_of_zero]
  have hG' : phase (-G) * phase G = 1 := by rw [phase_mul_phase, neg_add_cancel, phase_of_zero]
  have hK : K * K = 1 := f.mutationPullback_comp_self k
  have hR : R * T₀ = 1 := by
    simp only [R, T₀, mul_assoc, mul_mul_eq_of_mul_eq_one hF', mul_mul_eq_of_mul_eq_one hK, hG]
  have hR' : T₀ * R = 1 := by
    simp only [R, T₀, mul_assoc, mul_mul_eq_of_mul_eq_one hG', mul_mul_eq_of_mul_eq_one hK, hF]
  have key : ∀ {A B}, T * A = B * T → T₀ * A = B * T₀ → Commute (R * T) A := fun {A B} h h₀ => by
    have e : R * B = A * R := by
      have := congrArg (fun Z => R * Z * R) h₀
      simp only [← mul_assoc, hR, one_mul] at this
      simp only [mul_assoc, hR', mul_one] at this
      exact this.symm
    rw [Commute, SemiconjBy, mul_assoc, h, ← mul_assoc, e, mul_assoc]
  have hx : ∀ p t, Commute (R * T) (phase G * g.xGroup ħ p t * phase (-G)) := fun p t => by
    rcases eq_or_ne p k with rfl | hp
    · exact key (hk t) (rk t)
    · exact key ((hne p hp t).trans (smul_mul_assoc _ _ _).symm)
        ((rne p hp t).trans (smul_mul_assoc _ _ _).symm)
  have hconj : ∀ {A}, Commute (R * T) (phase G * A * phase (-G)) →
      Commute (phase (-G) * (R * T) * phase G) A := fun {A} h => by
    have := congrArg (fun Z => phase (-G) * Z * phase G) h.eq
    simpa only [Commute, SemiconjBy, mul_assoc, mul_mul_eq_of_mul_eq_one hG', hG', mul_one]
      using this
  obtain ⟨a, hS⟩ := g.exists_eq_smul_one_of_commute_generators hħ
    (fun p t => hconj (hx p t)) fun p t => hconj (by
      have e : phase G * positionGroup p t * phase (-G) = positionGroup p t := by
        simp only [positionGroup, phase_mul_phase]
        congr 1
        abel
      rw [e]
      exact key (ha p t) (ra p t))
  refine ⟨a, ?_⟩
  have := congrArg (fun Z => T₀ * (phase G * Z * phase (-G))) hS
  simp only [mul_smul_comm, smul_mul_assoc, mul_one, hG] at this
  rw [← this]
  simp only [mul_assoc, hG, mul_one, mul_mul_eq_of_mul_eq_one hG, ← mul_assoc T₀ R, hR', one_mul]

end Cluster.RationalFeed

end
