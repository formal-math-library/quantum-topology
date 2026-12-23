/-
Tests of the pairing of two states of a closed manifold.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.BoundaryPairing.OneFieldValue
import Canon.Lemmas.QuantisationTheory.BVBFV.BoundaryPairing.TwoFieldValue
import Canon.Lemmas.FieldTheoryResults.BVBFV.SeamLink
import Canon.Lemmas.FieldTheoryResults.BVBFV.StatePairing
import Canon.Lemmas.FieldTheoryResults.BVBFV.TestFunctional.Exponential
import Canon.FieldTheoryResults.BVBFV.GaussianPairing

/-!
# Tests of the Gaussian pairing
-/

noncomputable section

open scoped Manifold ContDiff
open BVBFV QuantisationTheory.BVBFV Function FieldTheoryResults.BVBFV.TestFunctional

set_option maxSynthPendingDepth 3

namespace FieldTheoryResults.BVBFV

attribute [local instance] emptyChartedSpace emptyIsManifold

variable {n k : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N] {oN : Manifold.Orientation (𝓡 n) N}

/-- **The coefficients of two forms** are factors of what Wick's rule gives for them. -/
theorem contraction_mul_coefficients (b : Fin k → Bool) (c c' : ℂ) (x x' : PointForm n N k) :
    PointForm.contraction oN b (c * x.1, x.2) (c' * x'.1, x'.2) =
      c * c' * x.contraction oN b x' := by
  simp only [PointForm.contraction, PointForm.mul]
  ring

section States

variable {ι : Type} [Fintype ι] {aPart : Set N}
  {F F' : List (boundarySpace n N ι aPart).Point → LaurentSeries ℂ}
  {G G' : List (boundarySpace n N ι aPartᶜ).Point → LaurentSeries ℂ} {z : ℕ → LaurentSeries ℂ}

/-- **Two states have exactly one pairing.** -/
theorem existsUnique_isGaussianPairing_of_states (hA : IsClopen aPart)
    (hF : F ∈ stateSpace ι aPart Empty Empty.elim oN)
    (hG : G ∈ stateSpace ι aPartᶜ Empty Empty.elim oN) : ∃! z, IsGaussianPairing oN F G z := by
  obtain ⟨z, hz⟩ := exists_isGaussianPairing hA hF hG
  exact ⟨z, hz, fun z' hz' => hz'.unique hA hz⟩

/-- It is the pairing that is computed degree by degree in the form degrees of the fields. -/
theorem isGaussianPairing_iff_isDegreePairing (hA : IsClopen aPart)
    (hF : F ∈ stateSpace ι aPart Empty Empty.elim oN)
    (hG : G ∈ stateSpace ι aPartᶜ Empty Empty.elim oN) :
    IsGaussianPairing oN F G z ↔ IsDegreePairing aPart oN F G z :=
  isGaussianPairing_iff hA hF hG

omit [Fintype ι] in
/-- The forms of a state are those that give its principal part. -/
theorem hasPrincipalForms_iff (hA : IsClopen aPart)
    {Φ : List ((Bool × ι × Empty) × ℝ) → ∀ (k : ℕ) (b : Fin k → Bool) (i : Fin k → ι),
      ℤ → FieldFunction n N aPart (singleFields b i)} (h : IsPrincipalState oN F Φ)
    (b : Fin k → Bool) (i : Fin k → ι) (e : ℤ) (κ : List (PointForm n N k)) :
    HasPrincipalForms oN F b i e κ ↔
      (∀ x ∈ κ, x.IsAdmissible aPart oN b) ∧ pointFunctional oN _ κ = Φ [] k b i e :=
  and_congr_right fun _ =>
    ⟨fun h' => h'.unique hA (h [] k b i e), fun h' => h'.symm ▸ h [] k b i e⟩

/-- **Only the principal parts matter**: states with the same principal parts have the same
pairings. -/
theorem isGaussianPairing_iff_of_isPrincipalState (hA : IsClopen aPart)
    {Φ : List ((Bool × ι × Empty) × ℝ) → ∀ (k : ℕ) (b : Fin k → Bool) (i : Fin k → ι),
      ℤ → FieldFunction n N aPart (singleFields b i)}
    {Ψ : List ((Bool × ι × Empty) × ℝ) → ∀ (k : ℕ) (b : Fin k → Bool) (i : Fin k → ι),
      ℤ → FieldFunction n N aPartᶜ (singleFields b i)}
    (hF : IsPrincipalState oN F Φ) (hF' : IsPrincipalState oN F' Φ)
    (hG : IsPrincipalState oN G Ψ) (hG' : IsPrincipalState oN G' Ψ) :
    IsGaussianPairing oN F G z ↔ IsGaussianPairing oN F' G' z := by
  simp only [IsGaussianPairing, hasPrincipalForms_iff hA hF, hasPrincipalForms_iff hA hF',
    hasPrincipalForms_iff hA.compl hG, hasPrincipalForms_iff hA.compl hG']

/-- **Only states without principal part are paired to zero with all states.** -/
theorem isPrincipalState_zero_iff (hn : 1 ≤ n) (hA : IsClopen aPart)
    (hF : F ∈ stateSpace ι aPart Empty Empty.elim oN) : IsPrincipalState oN F 0 ↔
      ∀ G ∈ stateSpace ι aPartᶜ Empty Empty.elim (-oN), ∀ z, IsGaussianPairing oN F G z →
        z = 0 := by
  refine ⟨fun h G _ z hz => ?_, isPrincipalState_zero_of_forall_isGaussianPairing hn hA hF⟩
  refine hz.unique hA fun k => ?_
  obtain ⟨m, κ, κ', hκ, -, -⟩ := hz k
  exact ⟨m, fun _ _ _ => [], κ', fun b i e => ⟨fun he => ⟨rfl, ((hκ b i e).1 he).2⟩,
    (hasPrincipalForms_iff hA h b i e []).2 ⟨by simp, rfl⟩, (hκ b i e).2.2⟩, by simp,
    fun e => by simp⟩

/-- **The pairing is non-degenerate** on principal parts: the states without principal part are
those that are paired to zero with all states. -/
theorem hasNoPrincipalPart_iff_forall_isGaussianPairing (hn : 1 ≤ n) (hA : IsClopen aPart)
    (hF : F ∈ stateSpace ι aPart Empty Empty.elim oN) : HasNoPrincipalPart oN F ↔
      ∀ G ∈ stateSpace ι aPartᶜ Empty Empty.elim (-oN), ∀ z, IsGaussianPairing oN F G z →
        z = 0 :=
  isPrincipalState_zero_iff hn hA hF

end States

/-- **One pair of fields**: the pairing of `∫ γ 𝔹` and `∫ γ' 𝔸` for forms `γ` and `γ'` of
complementary degrees is `i ħ ∫ γ γ'` up to the sign of the degree of `γ`. -/
theorem isGaussianPairing_singleFunctional_iff {p p' : ℕ}
    {γ : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin p]→L[ℝ] ℝ} (hγ : Manifold.IsSmoothForm (𝓡 n) γ)
    {γ' : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin p']→L[ℝ] ℝ} (hγ' : Manifold.IsSmoothForm (𝓡 n) γ')
    (hp : p + p' = n) (z : ℕ → LaurentSeries ℂ) :
    IsGaussianPairing oN
        (singleFunctional oN (aPart := (∅ : Set N)) (wordWeight n false ![()]) γ)
        (singleFunctional oN (aPart := (∅ : Set N)ᶜ) (wordWeight n true ![()]) γ') z ↔
      z = Pi.single (1 : ℕ) (HahnSeries.single (1 : ℤ)
        (Complex.I * (-1) ^ (p * (n + 1)) * (formPairing oN γ γ' : ℂ))) := by
  rw [isGaussianPairing_iff isClopen_empty
    (singleFunctional_mem_stateSpace (fun inA u v a a' => wordWeight_swap _ _ inA u v a a') hγ)
    (singleFunctional_mem_stateSpace (fun inA u v a a' => wordWeight_swap _ _ inA u v a a') hγ'),
    isDegreePairing_singleFunctional_iff hγ hγ' hp, wordWeight_singleton, wordWeight_singleton,
    if_pos ⟨rfl, rfl⟩, if_pos ⟨rfl, rfl⟩, mul_one, mul_one]

/-- **Two pairs of fields** on a closed curve: the pairing of `∫ γ₀ 𝔹 ∫ γ₁ 𝔹` and
`∫ β₀ 𝔸 ∫ β₁ 𝔸`, where `β₀` and `β₁` have disjoint supports, is `(i ħ) ^ 2 ∫ γ₀ β₀ ∫ γ₁ β₁`. -/
theorem coeff_two_pairs {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) N]
    [IsManifold (𝓡 1) ∞ N] [T2Space N] [CompactSpace N] {oN : Manifold.Orientation (𝓡 1) N}
    {ι : Type} [Fintype ι] (i : Fin 2 → ι) (γ₀ : sideForms 1 N Set.univ 1)
    (γ₁ : sideForms 1 N Set.univ 0)
    (β : ∀ a, KindForms 1 N (∅ : Set N) (oneLetter false (i a) ((![0, 1] : Fin 2 → Fin 2) a)))
    (hβ : ∀ y, (β 0).1 y = 0 ∨ (β 1).1 y = 0) {z : ℕ → LaurentSeries ℂ}
    (hz : IsGaussianPairing oN (twoSinglesState oN i γ₀ γ₁) (testState oN (fun _ => false) i β) z) :
    (z 2).coeff 2 =
      Complex.I ^ 2 * ((formPairing oN γ₀.1 (β 0).1 : ℂ) * formPairing oN γ₁.1 (β 1).1) := by
  rw [Complex.I_sq, neg_one_mul]
  exact coeff_pairing_two_fields oN isClopen_empty i γ₀ γ₁ β hβ ((isGaussianPairing_iff
    isClopen_empty (twoSinglesState_mem_stateSpace oN isClopen_empty i γ₀ γ₁)
    (testState_mem_stateSpace oN le_rfl isClopen_empty _ i β)).1 hz)

/-- **The pairing along a seam.**  Two manifolds with boundary are glued along a seam, and their
states depend on the fields there as the states `F` and `F'` of the seam do.  Then the pairing of
the former along the seam is the sum of the pairing of `F` and `F'`. -/
theorem coeff_isSeamIntegral {M₁ M₂ M : PolarisedManifold n} {G : BoundaryGluing M₂ M₁ M}
    {ι ρ₁ ρ₂ : Type} [Fintype ι] {deg₁ : ρ₁ → ℕ} {deg₂ : ρ₂ → ℕ}
    {Ψ₂ : List (compositeSpace n M₂.N ι ρ₂ M₂.aPart deg₂).Point → StateRing}
    {Ψ₁ : List (compositeSpace n M₁.N ι ρ₁ M₁.aPart deg₁).Point → StateRing}
    {F : List (boundarySpace n G.S ι ∅).Point → LaurentSeries ℂ}
    {F' : List (boundarySpace n G.S ι ∅ᶜ).Point → LaurentSeries ℂ}
    (h₂ : IsSeamFunctional G G.seam₁ false F Ψ₂) (h₁ : IsSeamFunctional G G.seam₂ true F' Ψ₁)
    {w : StateRing} (hw : IsSeamIntegral G Ψ₂ Ψ₁ [] [] w) {z : ℕ → LaurentSeries ℂ}
    (hz : IsGaussianPairing G.seamOrientation F F' z) :
    ∃ m : ℕ, (∀ k, m < k → z k = 0) ∧
      ∀ e, (PowerSeries.coeff 0 w).coeff e = ∑ k ∈ Finset.range (m + 1), (z k).coeff e :=
  coeff_eq_of_isGaussianPairing h₂ h₁ hw hz

section Exponentials

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]
  [T2Space N] [CompactSpace N] in
/-- The sign of Wick's rule for the forms of the exponentials. -/
theorem negOnePow_wickExponent (q k : ℕ) :
    (((wickExponent (q + 1) (fun _ : Fin k => false) (k * 1) (k * q)).negOnePow : ℤˣ) : ℂ) =
      (-1) ^ (k + k.choose 2 * q) := by
  have hs : ∑ a : Fin k, ((Finset.Ioi a).card : ℤ) = (k.choose 2 : ℕ) := by
    rw [← Nat.cast_sum]
    simp only [Fin.card_Ioi]
    rw [Fin.sum_univ_eq_sum_range (fun a => k - 1 - a), Finset.sum_range_reflect (fun a => a) k,
      Finset.sum_range_id, Nat.choose_two_right]
  have hw : wickExponent (q + 1) (fun _ : Fin k => false) (k * 1) (k * q) =
      k * (q + 1) * (k + k * q) + k * q * (k * q) + (k.choose 2 : ℕ) * q := by
    simp only [wickExponent, compositeDegree, Bool.not_false, if_true, Bool.false_eq_true, if_false,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul, hs]
    push_cast
    ring
  rw [hw, ← Int.cast_negOnePow_natCast ℂ]
  refine congrArg (fun u : ℤˣ => ((u : ℤ) : ℂ)) ((Int.negOnePow_eq_iff _ _).2 ?_)
  obtain ⟨r, hr⟩ := Int.even_mul_pred_self (k : ℤ)
  exact ⟨k * k * (q * q + q) + r, by push_cast; linear_combination hr⟩

/-- **The Gaussian integral of two exponentials** is an exponential: the pairing of those of
`∫ γ 𝔹` and `∫ γ' 𝔸`, for a form `γ` of degree one and a form `γ'` of degree `n - 1`, is the
exponential of `i ħ ∫ γ' γ`. -/
theorem isGaussianPairing_exponential_iff {q : ℕ} (hq : q + 1 = n)
    {γ : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin 1]→L[ℝ] ℝ} (hγ : Manifold.IsSmoothForm (𝓡 n) γ)
    {γ' : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ} (hγ' : Manifold.IsSmoothForm (𝓡 n) γ')
    (z : ℕ → LaurentSeries ℂ) :
    IsGaussianPairing oN (exponential (aPart := ∅) oN false hγ)
        (exponential (aPart := ∅ᶜ) oN true hγ') z ↔
      ∀ k, z k = HahnSeries.single (k : ℤ)
        ((Complex.I * (formPairing oN γ' γ : ℂ)) ^ k / (k.factorial : ℂ)) := by
  suffices h : IsGaussianPairing oN (exponential (aPart := ∅) oN false hγ)
      (exponential (aPart := ∅ᶜ) oN true hγ') fun k => HahnSeries.single (k : ℤ)
        ((Complex.I * (formPairing oN γ' γ : ℂ)) ^ k / (k.factorial : ℂ)) from
    ⟨fun h' => congrFun (h'.unique isClopen_empty h), fun h' => funext h' ▸ h⟩
  intro k
  refine ⟨0, _, _, exponentialForms_spec oN hγ hγ', fun b i e e' x hx x' hx' =>
    isConfigurationIntegrable_exponentialForms oN hγ hγ' hx hx', fun e => ?_⟩
  rw [sum_exponentialForms γ γ' fun b x => x.1.contraction oN b x.2, HahnSeries.coeff_single]
  by_cases he : e = k
  swap
  · rw [if_neg he, if_neg he, mul_zero]
  subst hq
  have hs : ∀ j : ℕ, ((-1 : ℂ) ^ j) * (-1) ^ j = 1 := fun j => by rw [← mul_pow]; simp
  have h1 := hs (k * q)
  have h2 := hs (k.choose 2 * q)
  have h3 := hs k
  rw [if_pos he, if_pos he, PointForm.contraction, PointForm.mul,
    configurationIntegral_powerForm oN (Nat.succ_pos q) rfl hγ hγ' k,
    show (powerForm γ k).2.1 = k * 1 from rfl, show (powerForm γ' k).2.1 = k * q from rfl,
    negOnePow_wickExponent, show (powerForm γ k).1 = 1 from rfl,
    show (powerForm γ' k).1 = 1 from rfl, mul_pow, mul_pow, ← pow_mul, add_one_mul, mul_comm q k,
    mul_one q, pow_add, pow_add, pow_add]
  generalize (-1 : ℂ) ^ (k * q) = u at *
  generalize (-1 : ℂ) ^ (k.choose 2 * q) = v at *
  generalize (-1 : ℂ) ^ k = w at *
  linear_combination (-(Complex.I ^ k * (formPairing oN γ' γ : ℂ) ^ k / (k.factorial : ℂ))) *
    (h1 + u * u * h2 + u * u * v * v * h3)

end Exponentials

end FieldTheoryResults.BVBFV

end
