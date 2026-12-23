/-
Polynomial fields along the centralisers of a compact Lie group.
-/
import Canon.Goldman.Ergodicity.Proofs.Compact.Torus.Regular
import Mathlib.Algebra.Module.LinearMap.Polynomial
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.LinearAlgebra.Eigenspace.Zero

/-!
# Fields along centralisers

An element `k` of a compact connected Lie group fixes at least as many vectors as the rank `r`,
and exactly as many when it is regular.  Divide the characteristic polynomial of `1 - Ad k` by
`X ^ r` and evaluate the quotient at `1 - Ad k`.  Because this endomorphism is semisimple, the
result takes its values in the vectors fixed by `Ad k`, is a non-zero multiple of the projection
onto them when `k` is regular and is zero otherwise.  It is a polynomial in `Ad k`, so it is
analytic in a representation.  No equivariance is asked for, which is what allows such fields
at regular elements with disconnected centraliser.

## Main results

* `Goldman.CompactErgodicity.exists_centralizerFields`
-/

open Function Module NormedSpace Set LieGroup LieGroup.ChartCalculus Matrix
open scoped Manifold ContDiff Topology Matrix.Norms.L2Operator

noncomputable section

namespace Goldman.CompactErgodicity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- An analytic function of an endomorphism which, for a semisimple endomorphism with kernel of
dimension at least `r`, takes values in the kernel, is onto it when the dimension is `r`, and
vanishes when it is larger. -/
private theorem exists_kernelField (r : ℕ) :
    ∃ Q : (E →L[ℝ] E) → E →L[ℝ] E, AnalyticOnNhd ℝ Q univ ∧
      ∀ T : E →L[ℝ] E, r ≤ finrank ℝ (LinearMap.ker T.toLinearMap) →
        (∀ x, T (T x) = 0 → T x = 0) → (∀ w, T (Q T w) = 0) ∧
          (finrank ℝ (LinearMap.ker T.toLinearMap) ≤ r → ∀ x, T x = 0 → ∃ w, Q T w = x) ∧
            (r < finrank ℝ (LinearMap.ker T.toLinearMap) → Q T = 0) := by
  let φ : (E →L[ℝ] E) →ₗ[ℝ] Module.End ℝ E := ContinuousLinearMap.coeLM ℝ
  let b := Module.finBasis ℝ (E →L[ℝ] E)
  let c : ℕ → (E →L[ℝ] E) → ℝ := fun i T => (φ T).charpoly.coeff i
  have hc : ∀ i, AnalyticOnNhd ℝ (c i) univ := fun i => by
    have h : c i = fun T => MvPolynomial.eval (b.equivFun T) ((φ.polyCharpoly b).coeff i) :=
      funext fun T => (φ.polyCharpoly_coeff_eval b T i).symm
    exact h ▸ AnalyticOnNhd.eval_linearMap b.equivFun.toLinearMap _
  refine ⟨fun T => ∑ i ∈ Finset.range (finrank ℝ E + 1), c (i + r) T • T ^ i,
    Finset.analyticOnNhd_fun_sum _ fun i _ => (hc _).smul (analyticOnNhd_id.pow i),
    fun T hr hss => ?_⟩
  set m := finrank ℝ (LinearMap.ker T.toLinearMap)
  have hgen : ∀ x : E, ∀ n : ℕ, (T ^ n) x = 0 → T x = 0 := fun x n => by
    induction n generalizing x with
    | zero => intro h; simp_all
    | succ n ih => intro h; rw [pow_succ] at h; exact hss x (ih (T x) h)
  have htd : (φ T).charpoly.natTrailingDegree = m := by
    have h : Module.End.maxGenEigenspace (φ T) 0 = LinearMap.ker T.toLinearMap := by
      ext x
      simp only [Module.End.mem_maxGenEigenspace, zero_smul, sub_zero, LinearMap.mem_ker]
      exact ⟨fun ⟨n, hn⟩ => hgen x n (by simpa [φ, ← ContinuousLinearMap.toLinearMap_pow] using hn),
        fun h => ⟨1, by simpa [φ] using h⟩⟩
    rw [← LinearMap.finrank_maxGenEigenspace_zero_eq, h]
  obtain ⟨q, hq⟩ : Polynomial.X ^ r ∣ (φ T).charpoly := Polynomial.X_pow_dvd_iff.2 fun d hd =>
    Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (by omega)
  have hcq : ∀ i, c (i + r) T = q.coeff i := fun i => by
    simp [c, hq, Polynomial.coeff_X_pow_mul]
  have hdeg : q.natDegree < finrank ℝ E + 1 := by
    rcases eq_or_ne q 0 with rfl | hq0
    · simp
    · have h := congrArg Polynomial.natDegree hq
      rw [LinearMap.charpoly_natDegree, Polynomial.natDegree_mul
        (pow_ne_zero _ Polynomial.X_ne_zero) hq0] at h
      omega
  have hQ : ∀ w, (∑ i ∈ Finset.range (finrank ℝ E + 1), c (i + r) T • T ^ i) w =
      Polynomial.aeval (φ T) q w := fun w => by
    rw [Polynomial.aeval_eq_sum_range' hdeg]
    simp [hcq, φ, ← ContinuousLinearMap.toLinearMap_pow]
  have hfix : ∀ w, T (Polynomial.aeval (φ T) q w) = 0 := fun w => by
    refine hgen _ r ?_
    have h := LinearMap.congr_fun (LinearMap.aeval_self_charpoly (φ T)) w
    rw [hq, map_mul, map_pow, Polynomial.aeval_X] at h
    simpa [φ, ← ContinuousLinearMap.toLinearMap_pow] using h
  refine ⟨fun w => hQ w ▸ hfix w, fun hle x hx => ?_, fun hlt => ?_⟩
  · have h0 : q.coeff 0 ≠ 0 := by
      rw [← hcq 0, Nat.zero_add]
      have h := Polynomial.trailingCoeff_nonzero_iff_nonzero.2
        (LinearMap.charpoly_monic (φ T)).ne_zero
      rw [Polynomial.trailingCoeff, htd, le_antisymm hle hr] at h
      exact h
    refine ⟨(q.coeff 0)⁻¹ • x, ?_⟩
    have hpow : ∀ i, i ≠ 0 → ((φ T) ^ i) x = 0 := fun i hi => by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
      rw [pow_succ, Module.End.mul_apply]
      simp [φ, hx]
    rw [hQ, map_smul, Polynomial.aeval_eq_sum_range' hdeg, LinearMap.sum_apply,
      Finset.sum_eq_single 0 (fun i _ hi => by simp [hpow i hi]) (by simp)]
    simp [smul_smul, inv_mul_cancel₀ h0]
  · have h0 : q.coeff 0 = 0 := by
      rw [← hcq 0, Nat.zero_add]
      exact Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (by omega)
    obtain ⟨q', rfl⟩ := Polynomial.X_dvd_iff.2 h0
    ext w
    simp only [_root_.zero_apply, hQ]
    have h := hfix w
    simp only [map_mul, Polynomial.aeval_X, Module.End.mul_apply] at h ⊢
    exact hss _ h

omit [FiniteDimensional ℝ E] in
/-- Conjugation by a point and the image of the point under a linear map is analytic in it. -/
private theorem analyticAt_quadratic {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (Ψ : (A →L[ℝ] A) →L[ℝ] E →L[ℝ] E) (σ : A →L[ℝ] A) (M : A) :
    AnalyticAt ℝ (fun M => Ψ (ContinuousLinearMap.mulLeftRight ℝ A M (σ M))) M := by
  let μ : A →L[ℝ] A →L[ℝ] A →L[ℝ] A := ContinuousLinearMap.mulLeftRight ℝ A
  have h1 : AnalyticAt ℝ (fun M : A => (M, σ M)) M := analyticAt_id.prod (σ.analyticAt M)
  have h2 : AnalyticAt ℝ (fun p : A × A => μ p.1 p.2) (M, σ M) := μ.analyticAt_bilinear (M, σ M)
  have h3 : AnalyticAt ℝ (fun M : A => μ M (σ M)) M := h2.comp (f := fun M => (M, σ M)) h1
  exact AnalyticAt.comp (f := fun M => μ M (σ M)) (Ψ.analyticAt _) h3

variable {G : Type*} [TopologicalSpace G] [T2Space G] [CompactSpace G]
  [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] [ConnectedSpace G] {N : ℕ}
  {ι : G →* Matrix (Fin N) (Fin N) ℂ} (hι : Continuous ι) (hinj : Injective ι)
  (hunit : ∀ g, ι g ∈ unitaryGroup (Fin N) ℂ) (Bc : E →L[ℝ] E →L[ℝ] ℝ)
  (hB : ∀ (k : G) (a b : E), Bc (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = Bc a b)
  (hsym : ∀ a b : E, Bc a b = Bc b a) (hpos : ∀ a : E, a ≠ 0 → 0 < Bc a a)

include hι hinj hunit hB hsym hpos in
/-- **Fields along centralisers.**  An analytic function of the value in a faithful unitary
representation gives at every element vectors fixed by its adjoint action, at a regular element
all of them, among them the logarithm of the element, and at the other elements zero. -/
theorem exists_centralizerFields :
    ∃ Λ : Matrix (Fin N) (Fin N) ℂ → E →L[ℝ] E, AnalyticOnNhd ℝ Λ univ ∧
      (∀ k w, chartAd 𝓘(ℝ, E) k (Λ (ι k) w) = Λ (ι k) w) ∧
      (∀ k : G, (∀ x y, chartAd 𝓘(ℝ, E) k x = x → chartAd 𝓘(ℝ, E) k y = y →
          structureForm 𝓘(ℝ, E) G x y = 0) →
        (∀ x, chartAd 𝓘(ℝ, E) k x = x → ∃ w, Λ (ι k) w = x) ∧
          ∃ w, ι k = exp (repDeriv ι (Λ (ι k) w))) ∧
      ∀ k : G, ¬ (∀ x y, chartAd 𝓘(ℝ, E) k x = x → chartAd 𝓘(ℝ, E) k y = y →
          structureForm 𝓘(ℝ, E) G x y = 0) → Λ (ι k) = 0 := by
  obtain ⟨t, -, habel, hmax⟩ := exists_maximalAbelian (G := G) (s := (⊥ : Submodule ℝ E))
    fun x hx y _ => by simp [(Submodule.mem_bot ℝ).1 hx]
  obtain ⟨Q, hQan, hQ⟩ := exists_kernelField E (finrank ℝ t)
  obtain ⟨L, hL⟩ := (repDeriv (E := E) ι).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (repDeriv_injective hι hinj))
  let A := Matrix (Fin N) (Fin N) ℂ
  let Ψ : (A →L[ℝ] A) →L[ℝ] E →L[ℝ] E := LinearMap.toContinuousLinearMap
    { toFun := fun S => L.toContinuousLinearMap ∘L S ∘L repDeriv ι
      map_add' := fun S S' => by ext; simp
      map_smul' := fun a S => by ext; simp }
  let σ : A →L[ℝ] A := LinearMap.toContinuousLinearMap (starLinearEquiv ℝ (A := A)).toLinearMap
  let Φ : A → E →L[ℝ] E := fun M =>
    ContinuousLinearMap.id ℝ E - Ψ (ContinuousLinearMap.mulLeftRight ℝ A M (σ M))
  have hΦan : AnalyticOnNhd ℝ Φ univ := fun M _ =>
    analyticAt_const.sub (analyticAt_quadratic Ψ σ M)
  have hΦ : ∀ k w, Φ (ι k) w = w - chartAd 𝓘(ℝ, E) k w := fun k w => by
    have hs : σ (ι k) = ι k⁻¹ := by
      refine left_inv_eq_right_inv (Matrix.mem_unitaryGroup_iff'.1 (hunit k)) ?_
      rw [← map_mul, mul_inv_cancel, map_one]
    show w - L (ι k * repDeriv ι w * σ (ι k)) = _
    rw [hs, ← repDeriv_chartAd hι]
    exact congrArg (w - ·) (LinearMap.congr_fun hL _)
  have hker : ∀ (k : G) x, x ∈ LinearMap.ker (Φ (ι k)).toLinearMap ↔
      chartAd 𝓘(ℝ, E) k x = x := fun k x => by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hΦ, sub_eq_zero, eq_comm]
  have hreg : ∀ k : G, (∀ x y, chartAd 𝓘(ℝ, E) k x = x → chartAd 𝓘(ℝ, E) k y = y →
      structureForm 𝓘(ℝ, E) G x y = 0) ↔
        finrank ℝ (LinearMap.ker (Φ (ι k)).toLinearMap) ≤ finrank ℝ t := fun k => by
    rw [regular_iff_finrank_fixed_le Bc hB hpos habel hmax hsym]
    refine iff_of_eq (congrArg (fun S : Submodule ℝ E => finrank ℝ S ≤ finrank ℝ t) ?_)
    ext x
    simp [hker, sub_eq_zero]
  have hge : ∀ k : G, finrank ℝ t ≤ finrank ℝ (LinearMap.ker (Φ (ι k)).toLinearMap) := fun k => by
    obtain ⟨t', hfix, habel', hmax'⟩ := exists_maximalAbelian_fixed Bc hB hpos k
    rw [← finrank_eq_of_maximalAbelian Bc hB hpos habel hmax hsym habel' hmax']
    exact Submodule.finrank_mono fun x hx => (hker k x).2 (hfix x hx)
  have hss : ∀ (k : G) x, Φ (ι k) (Φ (ι k) x) = 0 → Φ (ι k) x = 0 := fun k x hx => by
    simp only [hΦ, sub_eq_zero] at hx ⊢
    by_contra hne
    refine (hpos _ (sub_ne_zero.2 hne)).ne' ?_
    set u := x - chartAd 𝓘(ℝ, E) k x with hu
    have h := hB k x u
    rw [← hx] at h
    rw [show Bc u u = Bc x u - Bc (chartAd 𝓘(ℝ, E) k x) u by simp [hu], h, sub_self]
  refine ⟨fun M => Q (Φ M), fun M _ => (hQan _ trivial).comp (hΦan M trivial), fun k w => ?_,
    fun k hk => ?_, fun k hk => (hQ _ (hge k) (hss k)).2.2 (not_le.1 fun h => hk ((hreg k).2 h))⟩
  · exact (hker k _).1 ((hQ _ (hge k) (hss k)).1 w)
  · have hspan : ∀ x, chartAd 𝓘(ℝ, E) k x = x → ∃ w, Q (Φ (ι k)) w = x := fun x hx =>
      (hQ _ (hge k) (hss k)).2.1 ((hreg k).1 hk) x ((hker k x).2 hx)
    obtain ⟨v, hv⟩ := exists_rep_eq_exp (E := E) hι hinj hunit k
    obtain ⟨γ, hγ, -, -, hadd, hfix, -⟩ := exists_oneParameter_of_injective hι hinj v
    have h1 : γ 1 = k := hinj (by rw [hγ, one_smul, hv])
    obtain ⟨w, hw⟩ := hspan v ((hfix k).2 fun s => by
      rw [← h1, commute_iff_eq, ← hadd, ← hadd, add_comm])
    exact ⟨hspan, w, by rw [hw, hv]⟩

end Goldman.CompactErgodicity
