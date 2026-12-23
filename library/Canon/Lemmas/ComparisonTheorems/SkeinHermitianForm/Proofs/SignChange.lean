/-
The Hermitian form by gluing for the two global dimensions.
-/
import Canon.Lemmas.ComparisonTheorems.SkeinHermitianForm.MeridianLink
import Canon.Lemmas.ComparisonTheorems.SkeinHermitianForm.Proofs.MeridianSurgery
import Canon.Lemmas.ComparisonTheorems.SkeinHermitianForm.Proofs.MeridianSystem
import Canon.Lemmas.ComparisonTheorems.SkeinHermitianForm.Proofs.PairSurgery
import Canon.Lemmas.ComparisonTheorems.SkeinHermitianForm.Proofs.SurgeryValue
import Canon.WRT.SkeinHermitianForm.GluingForm

/-!
# The form by gluing for the constant of Blanchet, Habegger, Masbaum and Vogel

The `SO(3)` invariants of the double of a handlebody of genus `g`, with a link in it, for the global
dimensions `D = √p / |A² - A⁻²|` and `η⁻¹` differ by the sign `(sign η) ^ (g + 1)`.  So do the
Hermitian forms by gluing.

## Main results

* `ComparisonTheorems.SkeinHermitianForm.isGluingForm_iff_smul`: the two forms.
-/

open scoped Manifold ContDiff
open Metric Skein WRT

noncomputable section

namespace ComparisonTheorems.SkeinHermitianForm

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {G₀ : Type*} [TopologicalSpace G₀] {J : ModelWithCorners ℝ E₀ G₀}
  {F : Type*} [TopologicalSpace F] [ChartedSpace G₀ F] [IsManifold J ∞ F]
  {oF : Manifold.Orientation J F} {g : ℕ} {s : HeegaardSplitting oF g} {p : ℕ} {A : ℂˣ}

/-- The first Betti number of the double of a handlebody of genus `g` has the parity of `g`: the
double is surgery on `g` meridians, whose linking matrix is zero. -/
theorem IsHandlebodyDouble.even_add_finrank {N : BordismB.ClosedOrientedManifold 3}
    {i₁ i₂ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → N.carrier}
    (h : IsHandlebodyDouble s N i₁ i₂) (x : N.carrier) :
    Even (g + Module.finrank ℝ (Additive (FundamentalGroup N.carrier x) →+ ℝ)) := by
  have := s.t2Space
  obtain ⟨γ, hγ⟩ := exists_isMeridianSystem s
  obtain ⟨L, hL, -⟩ := exists_isMeridianLink s hγ
  obtain ⟨T, φ, ν, hT, hS, -⟩ :=
    exists_isFramedSurgery_double (fun x t => s.coe_collar (x, t)) hL h isCompact_empty
  obtain ⟨Θ, f, -, ⟨e, he⟩, -, hsig⟩ :=
    exists_isSurgeryAlong_mapDiffeo hL.linkingMatrix_eq_zero hT hS
  have key := FurtherTheorems.IntegralForm.even_signature_add_of_isSurgery
    (L := ⟨L.toLink.mapDiffeo Θ, fun i => ((T.mapDiffeo Θ).corePair i).sphereLinkingNumber 0 1⟩)
    ⟨inferInstance, T.mapDiffeo Θ, fun _ => rfl, e, f, he⟩ x
  rw [← Knot.IntFramedLink.surgerySignature, hsig, zero_add] at key
  exact_mod_cast key

/-- **The invariants of the double of a handlebody** of genus `g` for the global dimensions `D` and
`η⁻¹` differ by the sign `(D η) ^ (g + 1)`. -/
theorem IsHandlebodyDouble.isSurgeryValue_iff {N : BordismB.ClosedOrientedManifold 3}
    {i₁ i₂ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → N.carrier}
    (h : IsHandlebodyDouble s N i₁ i₂) {D : ℂ} (hD : IsGlobalDimension p A D)
    {K : FramedLink (𝓡 3) N.carrier} {z : ℂ} :
    IsSurgeryValue p A D N.carrier N.orientation K z ↔
      IsSurgeryValue p A (eta p A)⁻¹ N.carrier N.orientation K ((D * eta p A) ^ (g + 1) * z) := by
  have hη := isGlobalDimension_iff.2 ⟨(isGlobalDimension_iff.1 hD).1, .inl rfl⟩
  have h0 := hD.eta_ne_zero
  have : ConnectedSpace N.carrier := connectedSpace_iff_univ.2 h.isConnected_univ
  obtain ⟨x⟩ : Nonempty N.carrier := inferInstance
  have hsq := hD.mul_eta_sq
  have hb : (D * eta p A) ^
      (1 + Module.finrank ℝ (Additive (FundamentalGroup N.carrier x) →+ ℝ)) =
        (D * eta p A) ^ (g + 1) := by
    have h1 := Nat.even_add.1 (h.even_add_finrank x)
    rcases hD.mul_eta with h2 | h2
    · rw [h2, one_pow, one_pow]
    · rw [h2]
      exact neg_one_pow_congr (by rw [add_comm, Nat.even_add_one, Nat.even_add_one, h1])
  rw [hD.isSurgeryValue_iff x, hη.isSurgeryValue_iff x, inv_mul_cancel₀ h0, one_pow, hb]
  have hone : (D * eta p A) ^ (g + 1) * (D * eta p A) ^ (g + 1) = 1 := by
    rw [← mul_pow, ← pow_two, hsq, one_pow]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, by rw [← mul_assoc, hone]⟩
  · rintro ⟨y, hy, e⟩
    exact ⟨y, hy, by rw [← one_mul y, ← e, ← mul_assoc, hone, one_mul]⟩

/-- For `D > 0` the number `D η` is the sign of `η`, which is a real number. -/
theorem IsGlobalDimension.mul_eta_eq {D : ℝ} (hD : IsGlobalDimension p A D) (h0 : 0 < D) :
    (D : ℂ) * eta p A = (Real.sign (eta p A).re : ℝ) := by
  have key : ∀ c : ℝ, (D : ℂ) * eta p A = c → (eta p A).re = c / D := fun c hc => by
    rw [eq_div_iff h0.ne', mul_comm, ← Complex.re_ofReal_mul, hc, Complex.ofReal_re]
  rcases hD.mul_eta with h | h
  · rw [h, key 1 (by simpa using h), Real.sign_of_pos (by positivity), Complex.ofReal_one]
  · rw [h, key (-1) (by simpa using h), Real.sign_of_neg (div_neg_of_neg_of_pos (by norm_num) h0)]
    simp

/-- **The forms by gluing for the two global dimensions**: with the constant `η` of Blanchet,
Habegger, Masbaum and Vogel in the place of `1 / D` the form is multiplied by
`(sign η) ^ (g + 1)`. -/
theorem isGluingForm_iff_smul {D : ℝ} (hD : IsGlobalDimension p A D) (h0 : 0 < D)
    (B : BHMVSpace s ℂ A →ₗ[ℂ] BHMVSpace s ℂ A →ₛₗ[starRingEnd ℂ] ℂ) :
    IsGluingForm s p A D B ↔
      IsGluingForm s p A (eta p A)⁻¹ (((Real.sign (eta p A).re ^ (g + 1) : ℝ) : ℂ) • B) := by
  have hη := isGlobalDimension_iff.2 ⟨(isGlobalDimension_iff.1 hD).1, .inl rfl⟩
  have hone : ((Real.sign (eta p A).re ^ (g + 1) : ℝ) : ℂ) *
      ((Real.sign (eta p A).re ^ (g + 1) : ℝ) : ℂ) = 1 := by
    rw [Complex.ofReal_pow, ← hD.mul_eta_eq h0, ← mul_pow, ← pow_two, hD.mul_eta_sq, one_pow]
  have hval {N i₁ i₂} (hN : IsHandlebodyDouble s N i₁ i₂) {K : FramedLink (𝓡 3) N.carrier}
      {z : ℂ} : IsSurgeryValue p A D N.carrier N.orientation K z ↔ IsSurgeryValue p A (eta p A)⁻¹
        N.carrier N.orientation K (((Real.sign (eta p A).re ^ (g + 1) : ℝ) : ℂ) * z) := by
    rw [hN.isSurgeryValue_iff hD, hD.mul_eta_eq h0, Complex.ofReal_pow]
  constructor
  · rintro ⟨-, h⟩
    refine ⟨hη, fun N i₁ i₂ hN L₁ L₂ K z hK hz => ?_⟩
    rw [LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul,
      h N i₁ i₂ hN L₁ L₂ K _ hK ((hval hN).2 (by rwa [← mul_assoc, hone, one_mul])), ← mul_assoc,
      hone, one_mul]
  · rintro ⟨-, h⟩
    refine ⟨hD, fun N i₁ i₂ hN L₁ L₂ K z hK hz => ?_⟩
    have h1 := h N i₁ i₂ hN L₁ L₂ K _ hK ((hval hN).1 hz)
    rw [LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul] at h1
    rw [← one_mul z, ← hone, mul_assoc, ← h1, ← mul_assoc, hone, one_mul]

end ComparisonTheorems.SkeinHermitianForm

end
