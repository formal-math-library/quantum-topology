/-
The renormalisation group flows of interactions compose.
-/
import Canon.Lemmas.Checks.ExponentialFlow.Characterisation
import Canon.Lemmas.FieldTheory.BV.Quantum.Contraction.Linear
import Canon.Lemmas.FieldTheory.BV.Quantum.Flow.Glue
import Canon.Lemmas.FieldTheory.BV.Quantum.SecondOrder.Commute

/-!
# The flows of interactions compose

For interactions with compact supports the flow is conjugate to the exponential of the contraction,
and the exponentials of commuting operators compose.  A coefficient of the flow depends on the
interaction over a compact set alone, so the flows of all interactions compose.

## Main results

* `BVTheory.IsRGFlow.trans`: the flow with `P` followed by that with `Q` is that with `P + Q`.
-/

open scoped Manifold ContDiff Nat
open Set Filter Finset PowerSeries

noncomputable section

universe u

namespace Checks.ExponentialFlow

/-- A double sum over a square, of which only the terms below the diagonal count, by diagonals. -/
theorem sum_antidiagonal_eq_sum_square {V : Type*} [AddCommMonoid V] {F : ℕ → ℕ → V} {N : ℕ}
    (h : ∀ a b, N ≤ a + b → F a b = 0) :
    ∑ k ∈ range N, ∑ p ∈ antidiagonal k, F p.1 p.2 = ∑ a ∈ range N, ∑ b ∈ range N, F a b := by
  rw [← Finset.sum_product', Finset.sum_sigma']
  refine Finset.sum_bij_ne_zero (fun p _ _ => p.2) (fun p hp _ => ?_) (fun p hp _ q hq _ e => ?_)
    (fun p hp hne => ⟨⟨p.1 + p.2, p⟩, ?_, hne, rfl⟩) fun _ _ _ => rfl
  · simp only [Finset.mem_sigma, Finset.mem_range, HasAntidiagonal.mem_antidiagonal] at hp
    simp only [Finset.mem_product, Finset.mem_range]
    omega
  · simp only [Finset.mem_sigma, HasAntidiagonal.mem_antidiagonal] at hp hq
    obtain ⟨k, p⟩ := p
    obtain ⟨l, q⟩ := q
    obtain rfl : p = q := e
    obtain rfl : k = l := hp.2.symm.trans hq.2
    rfl
  · simp only [Finset.mem_sigma, Finset.mem_range, HasAntidiagonal.mem_antidiagonal, and_true]
    by_contra hN
    exact hne (h p.1 p.2 (not_lt.1 hN))

/-- **Exponentials of commuting operators compose** on an element killed by high powers. -/
theorem eventually_sum_add_pow {V : Type*} [AddCommGroup V] [Module ℝ V] {D D' : V →ₗ[ℝ] V}
    (h : Commute D D') {x : V} (hD : ∀ᶠ N in atTop, (D ^ N) x = 0)
    (hD' : ∀ᶠ N in atTop, (D' ^ N) x = 0) :
    ∀ᶠ N in atTop, ∑ k ∈ range N, (k ! : ℝ)⁻¹ • ((D + D') ^ k) x =
      ∑ b ∈ range N, (b ! : ℝ)⁻¹ • (D' ^ b) (∑ a ∈ range N, (a ! : ℝ)⁻¹ • (D ^ a) x) := by
  obtain ⟨N₁, h₁⟩ := eventually_atTop.1 hD
  obtain ⟨N₂, h₂⟩ := eventually_atTop.1 hD'
  filter_upwards [eventually_ge_atTop (N₁ + N₂)] with N hN
  let F : ℕ → ℕ → V := fun a b => ((a ! : ℝ)⁻¹ * (b ! : ℝ)⁻¹) • (D' ^ b) ((D ^ a) x)
  have hF : ∀ a b, N ≤ a + b → F a b = 0 := fun a b hab => by
    rcases le_or_gt N₁ a with ha | ha
    · simp [F, h₁ a ha]
    · have e : (D' ^ b) ((D ^ a) x) = (D ^ a) ((D' ^ b) x) :=
        congrArg (· x) (h.pow_pow a b).symm.eq
      simp [F, e, h₂ b (by omega)]
  have hk : ∀ k, (k ! : ℝ)⁻¹ • ((D + D') ^ k) x = ∑ p ∈ antidiagonal k, F p.1 p.2 := fun k => by
    rw [h.add_pow', LinearMap.sum_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    obtain rfl := HasAntidiagonal.mem_antidiagonal.1 hp
    have e : (D ^ p.1 * D' ^ p.2) x = (D' ^ p.2) ((D ^ p.1) x) :=
      congrArg (· x) (h.pow_pow p.1 p.2).eq
    rw [LinearMap.smul_apply, e, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    congr 1
    rw [Nat.cast_add_choose]
    field_simp
  rw [Finset.sum_congr rfl fun k _ => hk k, sum_antidiagonal_eq_sum_square hF, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [map_smul, smul_smul, mul_comm]

/-- **The exponential of a sum** of power series without constant terms. -/
theorem expSeries_add {R : Type*} [CommRing R] [Algebra ℝ R] {f g : R⟦X⟧}
    (hf : constantCoeff f = 0) (hg : constantCoeff g = 0) :
    expSeries (f + g) = expSeries f * expSeries g := by
  ext r
  have hr := Nat.lt_succ_self r
  have hfg : constantCoeff (f + g) = 0 := by rw [map_add, hf, hg, add_zero]
  rw [coeff_expSeries hfg hr, coeff_expSeries_mul hf _ hr, mul_comm, coeff_expSeries_mul hg _ hr]
  let F : ℕ → ℕ → R := fun a b => coeff r (((a ! : ℝ)⁻¹ * (b ! : ℝ)⁻¹) • (f ^ a * g ^ b))
  have hF : ∀ a b, r + 1 ≤ a + b → F a b = 0 := fun a b hab => by
    have h : X ^ (a + b) ∣ f ^ a * g ^ b := pow_add (X : R⟦X⟧) a b ▸
      mul_dvd_mul (pow_dvd_pow_of_dvd (X_dvd_iff.2 hf) a) (pow_dvd_pow_of_dvd (X_dvd_iff.2 hg) b)
    show coeff r _ = 0
    rw [coeff_smul, X_pow_dvd_iff.1 h r (by omega), smul_zero]
  have e := sum_antidiagonal_eq_sum_square hF
  rw [Finset.sum_comm] at e
  rw [expSum, expSum, expSum, Finset.sum_mul_sum, map_sum, map_sum]
  refine (Finset.sum_congr rfl fun k _ => ?_).trans (e.trans (Finset.sum_congr rfl fun b _ => ?_))
  · rw [(Commute.all f g).add_pow', Finset.smul_sum, map_sum]
    refine Finset.sum_congr rfl fun p hp => congrArg _ ?_
    obtain rfl := HasAntidiagonal.mem_antidiagonal.1 hp
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    congr 1
    rw [Nat.cast_add_choose]
    field_simp
  · rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [smul_mul_smul_comm, mul_comm (g ^ b), mul_comm (b ! : ℝ)⁻¹]

/-- High powers of an operator kill an element on which its exponential is a finite sum. -/
theorem eventually_pow_eq_zero {V : Type*} [AddCommGroup V] [Module ℝ V] {D : V →ₗ[ℝ] V} {x y : V}
    (h : ∀ᶠ N in atTop, ∑ k ∈ range N, (k ! : ℝ)⁻¹ • (D ^ k) x = y) :
    ∀ᶠ N in atTop, (D ^ N) x = 0 := by
  filter_upwards [h, (tendsto_add_atTop_nat 1).eventually h] with N h₁ h₂
  rw [Finset.sum_range_succ, h₁, add_eq_left] at h₂
  exact (smul_eq_zero.1 h₂).resolve_left (by positivity)

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] {E : BVTheory.FieldBundle n M} {P Q : BVTheory.Kernel E 2}

open BVTheory

/-- The contraction is additive in the propagator. -/
theorem contraction_add (hP : IsContractionKernel P) (hQ : IsContractionKernel Q) :
    contraction (hP.add hQ) = contraction hP + contraction hQ := by
  refine LinearMap.ext fun X => jet_injective (funext fun m => funext fun w => ?_)
  rw [LinearMap.add_apply, map_add, jet_contraction, jet_contraction, jet_contraction]
  show onSmooth _ w = onSmooth _ w + onSmooth _ w
  by_cases hw : IsSmoothKernel w
  swap
  · simp only [onSmooth_of_not _ hw, add_zero]
  obtain ⟨hF, hc, -, -⟩ := mem_observableJets.1 (jet_mem X) (2 + m)
  have h : ∀ {R : Kernel E 2}, IsContractionKernel R →
      IsAdmissible (jet X (2 + m)) (insertKernel R w) := fun hR =>
    (isAdmissible_iff hc.isCompact_distSupport).2 (hR.isSmoothKernel.insertKernel hw)
  simp only [onSmooth_apply _ hw, contract]
  rw [insertKernel_add_left, hF.map_add _ _ (h hP) (h hQ), mul_add]

/-- Contractions commute. -/
theorem commute_contraction (hP : IsContractionKernel P) (hQ : IsContractionKernel Q) :
    Commute (contraction hP) (contraction hQ) :=
  LinearMap.ext fun X => jet_injective (by
    rw [Module.End.mul_apply, Module.End.mul_apply]
    simp only [jet_contraction]
    exact observableContract_observableContract hP.isSmoothKernel hP.apply_eq_zero hQ.isSmoothKernel
      X.2)

/-- **Flows compose**, from interactions with compact supports. -/
theorem isRGFlow_add (hP : IsContractionKernel P) (hQ : IsContractionKernel Q) {A B C : Series E}
    (hA : IsInteraction A) (hAc : ∀ i k, HasCompactSupportIn (A i k) Set.univ)
    (h₁ : IsRGFlow P A B) (h₂ : IsRGFlow Q B C) : IsRGFlow (P + Q) A C := by
  have hI : ∀ {R : Kernel E 2} {A' B' : Series E}, IsRGFlow R A' B' → IsInteraction B' :=
    fun ⟨γ, _, h1, hγ, _⟩ => h1 ▸ hγ 1
  have hc : ∀ {R : Kernel E 2} {A' B' : Series E}, IsContractionKernel R → IsInteraction A' →
      (∀ i k, HasCompactSupportIn (A' i k) Set.univ) → IsRGFlow R A' B' →
        ∀ i k, HasCompactSupportIn (B' i k) Set.univ := fun hR hA' hAc' h =>
    have ⟨B'', hB'', hBc''⟩ := exists_isRGFlow hR hA' hAc'
    h.unique hB'' ▸ hBc''
  have hB := hI h₁
  have hBc := hc hP hA hAc h₁
  have hC := hI h₂
  have hCc := hc hQ hB hBc h₂
  obtain ⟨c₁, hc₁, e₁⟩ := exists_constants_of_isRGFlow hP hA hAc hB hBc h₁
  obtain ⟨c₂, hc₂, e₂⟩ := exists_constants_of_isRGFlow hQ hB hBc hC hCc h₂
  obtain ⟨A', h₃, hAc'⟩ := exists_isRGFlow hQ hA hAc
  obtain ⟨c₃, -, e₃⟩ := exists_constants_of_isRGFlow hQ hA hAc (hI h₃) hAc' h₃
  have hmap : ∀ {c : ℝ⟦X⟧}, constantCoeff c = 0 →
      constantCoeff (PowerSeries.map (algebraMap ℝ (Observables E)) c) = 0 := fun {c} h => by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, h,
      map_zero]
  have hexp : ∀ {c : ℝ⟦X⟧}, constantCoeff c = 0 →
      expSeries (PowerSeries.map (algebraMap ℝ (Observables E)) c) =
        PowerSeries.map (algebraMap ℝ (Observables E)) (expSeries c) := fun h =>
    (map_expSeries (Algebra.ofId ℝ (Observables E)) h).symm
  refine (isRGFlow_iff_expSeries (hP.add hQ) hA hAc hC hCc).2 ⟨c₂ + c₁, by rw [map_add, hc₁, hc₂,
    add_zero], fun r => ?_⟩
  have h0 : constantCoeff (rescaled (coefficients hC hCc) +
      PowerSeries.map (algebraMap ℝ (Observables E)) c₂) = 0 := by
    rw [map_add, constantCoeff_rescaled, hmap hc₂, add_zero]
  rw [map_add, ← add_assoc, expSeries_add h0 (hmap hc₁), hexp hc₁, coeff_mul]
  filter_upwards [eventually_sum_add_pow (commute_contraction hP hQ) (eventually_pow_eq_zero (e₁ r))
    (eventually_pow_eq_zero (e₃ r)), e₁ r,
    (eventually_all_finset (HasAntidiagonal.antidiagonal r)).2 fun p _ => e₂ p.1] with N h h₁ h₂
  rw [contraction_add hP hQ, h, h₁, expSeries_add (constantCoeff_rescaled hB hBc) (hmap hc₁),
    hexp hc₁, coeff_mul]
  simp only [map_sum, coeff_map, mul_comm _ (algebraMap ℝ (Observables E) _), ← Algebra.smul_def,
    map_smul]
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [← h₂ p hp, Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ => smul_comm _ _ _

end Checks.ExponentialFlow

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] {E : FieldBundle n M} {P Q : Kernel E 2} {A B C : Series E}

/-- **The flows of interactions compose.** -/
theorem IsRGFlow.trans (hP : IsContractionKernel P) (hQ : IsContractionKernel Q)
    (h₁ : IsRGFlow P A B) (h₂ : IsRGFlow Q B C) : IsRGFlow (P + Q) A C := by
  obtain ⟨γ₁, hγ₁, rfl, rfl⟩ := isRGFlow_iff_isInteractionLine.1 h₁
  obtain ⟨γ₂, hγ₂, h0, rfl⟩ := isRGFlow_iff_isInteractionLine.1 h₂
  have hA := hγ₁.isInteraction 0
  have hB := hγ₁.isInteraction 1
  obtain ⟨γ, hγ, h0'⟩ := exists_isInteractionLine (hP.add hQ) hA
  suffices γ 1 = γ₂ 1 from this ▸ isRGFlow_iff_isInteractionLine.2 ⟨γ, hγ, h0', rfl⟩
  refine funext fun i => funext fun m => (hγ.isInteraction 1).ext_of_testKernel
    (hγ₂.isInteraction 1) fun hm w hw => ?_
  obtain ⟨K, hK, hwK⟩ := exists_meets_compact hw.2 hm
  obtain ⟨L, hL, hloc⟩ := exists_eqOver_interactionLine (hP.add hQ) hA.hasProperSupport (i, m) hK
  obtain ⟨L₂, hL₂, hloc₂⟩ := exists_eqOver_interactionLine hQ hB.hasProperSupport (i, m) hK
  obtain ⟨s, hs⟩ := exists_finset_weight_le (2 * i + m)
  choose L₁ hL₁ hloc₁ using fun b : s =>
    exists_eqOver_interactionLine hP hA.hasProperSupport b.1 hL₂
  obtain ⟨A', hA', hAc, -, hAA'⟩ := hA.exists_hasCompactSupportIn (hL.union (isCompact_iUnion hL₁))
  have hover : ∀ {D : Set M}, D ⊆ L ∪ ⋃ b, L₁ b → ∀ b : ℕ × ℕ,
      EqOver D (γ₁ 0 b.1 b.2) (A' b.1 b.2) := fun hD b v hv hvD =>
    (hAA' _ _ v hv.1 fun x hx => (hvD x hx).imp fun _ h => hD h).symm
  obtain ⟨δ₁, hδ₁, hδ₁0⟩ := exists_isInteractionLine hP hA'
  obtain ⟨δ₂, hδ₂, hδ₂0⟩ := exists_isInteractionLine hQ (hδ₁.isInteraction 1)
  obtain ⟨δ, hδ, hδ0⟩ := exists_isInteractionLine (hP.add hQ) hA'
  have e : δ 1 = δ₂ 1 := IsRGFlow.unique (isRGFlow_iff_isInteractionLine.2 ⟨δ, hδ, hδ0, rfl⟩)
    (Checks.ExponentialFlow.isRGFlow_add hP hQ hA' hAc
      (isRGFlow_iff_isInteractionLine.2 ⟨δ₁, hδ₁, hδ₁0, rfl⟩)
      (isRGFlow_iff_isInteractionLine.2 ⟨δ₂, hδ₂, hδ₂0, rfl⟩))
  rw [hloc γ δ hγ hδ (fun b => by rw [h0']) (fun b _ => by
    rw [h0', hδ0]
    exact hover subset_union_left b) 1 w hw hwK, e]
  refine (hloc₂ γ₂ δ₂ hγ₂ hδ₂ (fun b => by rw [h0]) (fun b hb => ?_) 1 w hw hwK).symm
  rw [h0, hδ₂0]
  refine hloc₁ ⟨b, hs b hb⟩ γ₁ δ₁ hγ₁ hδ₁ (fun b => subset_rfl) (fun b' _ => ?_) 1
  rw [hδ₁0]
  exact hover ((subset_iUnion L₁ _).trans subset_union_right) b'

end BVTheory
