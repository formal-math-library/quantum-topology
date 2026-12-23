/-
BV pushforwards of one of two pieces that are paired along a seam.
-/
import Canon.Lemmas.FieldTheoryResults.BVBFV.GivenFields.Bounds
import Canon.Lemmas.FieldTheoryResults.BVBFV.GivenFields.Spectators
import Canon.Lemmas.FieldTheoryResults.BVBFV.SeamPairing.LinePairing
import Canon.Lemmas.FieldTheoryResults.BVBFV.SeriesPushforward
import Canon.Lemmas.FieldTheoryResults.BVBFV.State

/-!
# Pairing along a seam and BV pushforward of the first piece

The residual fields of the first of two pieces are integrated out, with those of the second one as
spectators.  This may be done before or after the two functionals are paired along the seam.

## Main definitions

* `FieldTheoryResults.BVBFV.HasFewLines`: few lines count next to the quadratic exponent.

## Main results

* `FieldTheoryResults.BVBFV.isSeriesPushforward_seamPairing_left`: **the BV pushforward of the pairing is the
  pairing of the BV pushforward.**
* `FieldTheoryResults.BVBFV.ResidualSpace.IsState.isSeriesPushforward_seamPairing`: the same for states.

This file contains lemmas and auxiliary definitions only.
-/

open Set
open scoped Manifold ContDiff
open QuantisationTheory.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV

variable {n : ℕ} {ι ρ₁ ρ₂ ρ : Type} [Fintype ι] [Fintype ρ₁] [Fintype ρ₂] [Fintype ρ]
  {deg₁ : ρ₁ → ℕ} {deg₂ : ρ₂ → ℕ} {deg : ρ → ℕ}

/-- On the lines of every frame, next to the quadratic exponent, few lines count in the functional
`Ψ` of larger residual coordinates, at each order in the vertex variable. -/
def HasFewLines (P : PolarisedManifold n) (deg₂ : ρ₂ → ℕ) (deg : ρ → ℕ)
    (A : Bool × ι × ρ → Bool × ι × ρ₂ → ℝ)
    (Ψ : List (compositeSpace n P.N ι ρ₂ P.aPart deg₂).Point → StateRing) : Prop :=
  ∀ (m : ℕ) (de : Fin m → ℤ) (e : Fin m → Bool × ι × ρ₂ → ℝ) (q : Matrix (Fin m) (Fin m) ℝ)
    (g : List ((compositeSpace n P.N ι ρ P.aPart deg).prod (lineSpace de)).Point → StateRing),
    (∀ r y, coordinateDegree deg₂ y ≠ de r → e r y = 0) →
    (∀ r s, de r + de s ≠ 0 → q r s = 0) →
    (∀ r s, PowerSeries.coeff 0 (g [⟨Sum.inr r, (1 : ℝ)⟩, ⟨Sum.inr s, (1 : ℝ)⟩]) = 0) →
    comap (fibreMap n P.aPart deg₂ deg de e A) Ψ = mul (exp (seriesQuadratic de q _)) g →
      HasLeafBound lineWeight (fun x => ∃ r, x = unitLine de _ r) g

variable {M₁ M₂ M : PolarisedManifold n} {G : BoundaryGluing M₂ M₁ M}
  {A : Bool × ι × ρ → Bool × ι × ρ₂ → ℝ} {L : Submodule ℝ (Bool × ι × ρ₂ → ℝ)}
  {Ψ₂ : List (compositeSpace n M₂.N ι ρ₂ M₂.aPart deg₂).Point → StateRing}
  {Φ₂ : List (compositeSpace n M₂.N ι ρ M₂.aPart deg).Point → StateRing}
  {Ψ₁ : List (compositeSpace n M₁.N ι ρ₁ M₁.aPart deg₁).Point → StateRing}
  {F : List (compositeSpace n M.N ι (ρ₂ ⊕ ρ₁) M.aPart (Sum.elim deg₂ deg₁)).Point → StateRing}
  {F' : List (compositeSpace n M.N ι (ρ ⊕ ρ₁) M.aPart (Sum.elim deg deg₁)).Point → StateRing}

omit [Fintype ι] [Fintype ρ₁] [Fintype ρ₂] [Fintype ρ] in
/-- The constant of a BV pushforward is not zero. -/
theorem constant_ne_zero {m : ℕ} {de : Fin m → ℤ} {q : Matrix (Fin m) (Fin m) ℝ}
    (hq : ∀ r s, q r s = koszulSign ℝ (de r) (de s) * q s r ∧ (de r + de s ≠ 0 → q r s = 0))
    (hdet : q.det ≠ 0) {B : ℝ} (hB : 0 < B) {z : ℂ} {d : ℤ} {p : ℕ}
    (hz : ∀ ħ : ℝ, 0 < ħ → gaussianIntegral de q ħ * Real.sqrt B =
      z * (ħ : ℂ) ^ d * (Real.sqrt ħ : ℂ) ^ p) : z ≠ 0 := by
  have h := ((gaussianIntegral_mul_eq_iff hq hdet hB).1 hz).2
  have h0 := mul_ne_zero (gaussianNormalisation_ne_zero (fun r s => (hq r s).2) hdet)
    (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hB).ne')
  rw [gaussianFactor, single_eq_single_iff h0] at h
  exact h.2 ▸ h0

omit [Fintype ι] [Fintype ρ₁] [Fintype ρ₂] [Fintype ρ] in
/-- The exponential of the exponent undoes that of the negative exponent. -/
theorem mul_exp_mul_exp_neg {W : GradedSpace.{0}} {m : ℕ} {de : Fin m → ℤ}
    {q : Matrix (Fin m) (Fin m) ℝ} (hq : ∀ r s, de r + de s ≠ 0 → q r s = 0)
    (g : List (W.prod (lineSpace de)).Point → StateRing) :
    mul (exp (seriesQuadratic de q W)) (mul (exp (-seriesQuadratic de q W)) g) = g := by
  rw [← mul_assoc', ← exp_add (twist_seriesQuadratic de _ _ hq) (twist_neg_seriesQuadratic hq),
    add_neg_cancel, exp_zero', one_mul']

omit [Fintype ρ₁] [Fintype ρ₂] in
/-- Constant factors come out of the pairing along a seam. -/
theorem _root_.BVBFV.IsSeriesSeamPairing.smul_left (h : IsSeriesSeamPairing G Ψ₂ Ψ₁ F)
    (x : LaurentPolynomial ℂ) :
    IsSeriesSeamPairing G ((PowerSeries.C x : StateRing) • Ψ₂) Ψ₁
      ((PowerSeries.C x : StateRing) • F) := by
  obtain ⟨hF, h⟩ := isSeriesSeamPairing_iff_outer.1 h
  refine isSeriesSeamPairing_iff_outer.2 ⟨Submodule.smul_mem _ _ hF, fun a c ha hc =>
    isSeamIntegral_iff.2 ?_⟩
  have h' := isSeamIntegral_iff.1 (h a c ha hc)
  simpa using IsFieldIntegral.sum_left (Finset.univ : Finset Unit) (fun _ => x) (fun _ _ => h')
    (by simp) h'.hasKernelsRight (v₂ := fieldSeries false ((PowerSeries.C x : StateRing) • Ψ₂) a)
    fun k i p β _ => by simp [fieldSeries]

/-- **BV pushforward and pairing along a seam**: the residual fields of the first piece may be
integrated out before or after the pairing. -/
theorem isSeriesPushforward_seamPairing_left {p : ℕ}
    (h : IsSeriesPushforward n M₂.aPart deg₂ deg A L Ψ₂ Φ₂ p)
    (hF : IsSeriesSeamPairing G Ψ₂ Ψ₁ F) (hF' : IsSeriesSeamPairing G Φ₂ Ψ₁ F')
    (hb : HasFewLines M₂ deg₂ deg A Ψ₂) (h₁ : HasFewSeamFields G Ψ₁)
    (h₀ : ∀ k, 0 < k → ∀ (i : Fin k → ι) (p : Fin k → Fin (n + 1)) β,
      PowerSeries.coeff 0 (Ψ₁ (sideVariables deg₁ true i (p := p) β)) = 0) :
    IsSeriesPushforward n M.aPart (Sum.elim deg₂ deg₁) (Sum.elim deg deg₁)
      (extendMatrix (Equiv.refl _) (Equiv.refl _) A) (L.map (extendVector (Equiv.refl _))) F F'
        p := by
  obtain ⟨hΨ, hA, m, de, e, f, σ, q, g, z, d, Φ, hfr, hσ, hq, hg, hg₂, hgeq, hz, hΦ, rfl⟩ := h
  have hd := fun r s => (hq r s).2
  have hz0 : z ≠ 0 := constant_ne_zero hq q.det_ne_zero
    (frameBerezinian_pos hA.1 hfr.2.1 hfr.2.2.2.2 hσ) hz
  rw [comap_frameMap A de e hΨ, exponential_quadraticExponent] at hgeq
  let X := comap (pairFibreMap M deg₁ deg₂ deg de e A) F
  have hX : X ∈ formalFunctionals _ StateRing := comap_mem _ hF.1
  have hline : IsLinePairing G (comap (fibreMap n M₂.aPart deg₂ deg de e A) Ψ₂) Ψ₁ X :=
    fun l c hl hc => isFieldIntegral_comap hF hl hc
  replace hline := hline.mul_exp hd
  have hg' : mul (exp (-seriesQuadratic de q _)) X ∈ formalFunctionals _ StateRing :=
    mul_mem (exp_mem (neg_mem (seriesQuadratic_mem fun r s => (hq r s).1))) hX
  rw [hgeq, mul_exp_neg_mul_exp hd] at hline
  have hone : (PowerSeries.C (hbarMonomial z d) * PowerSeries.C (hbarMonomial z⁻¹ (-d)) :
      StateRing) = 1 := by
    rw [← map_mul, hbarMonomial_mul, mul_inv_cancel₀ hz0, add_neg_cancel]
    simp [hbarMonomial]
  have hF₀ := hF'.smul_left (hbarMonomial z⁻¹ (-d))
  rw [smul_smul, mul_comm, hone, one_smul] at hF₀
  have hav := hline.isSeriesExpectation hg hg' q.det_ne_zero hd
    (hb m de e q g (fun r y => (hfr.2.1 r y).1) hd hg₂ hgeq) h₁ (isSeriesExpectation_iff.1 hΦ) hF₀
  rw [← one_smul StateRing F', ← hone, ← smul_smul]
  refine isSeriesPushforward_extendMatrix (κ := Equiv.refl (ρ₂ ⊕ ρ₁)) (κ' := Equiv.refl (ρ ⊕ ρ₁))
    (A := A) (deg := Sum.elim deg₂ deg₁) (deg' := Sum.elim deg deg₁) (fun _ => rfl)
    hF.1 hA hfr hσ hq hg' (fun r s => ?_) ?_ hz (isSeriesExpectation_iff.2 hav)
  · have hrs := hline [unitLine de _ r, unitLine de _ s] [] (List.forall_mem_cons.2 ⟨trivial,
      List.forall_mem_cons.2 ⟨trivial, by simp⟩⟩) (by simp)
    refine hrs.coeff_eq_left (m := 0) (isFieldIntegral_zero hrs.hasKernelsRight
      (GradedSpace.listDegree _ [unitLine de _ r, unitLine de _ s]))
      (by rw [sub_self]; exact Even.zero) (fun k hk i p β _ K' hK' => ?_)
      fun k hk i p β _ K' hK' => ?_
    · obtain rfl := Nat.le_zero.1 hK'
      rw [fieldSeries, List.append_nil]
      exact h₀ k hk i p β
    · obtain rfl := Nat.le_zero.1 hK'
      obtain rfl := Nat.le_zero.1 hk
      exact hg₂ r s
  · rw [comap_frameMap _ de _ hF.1, exponential_quadraticExponent, mul_exp_mul_exp_neg hd]

/-- **Few lines count in a state**, on any space of residual fields. -/
theorem ResidualSpace.IsState.hasFewLines [DecidableEq ι] {P : PolarisedManifold n}
    {W W' : ResidualSpace P} {V : BFLikeTheory n P.M (1 : ι → ℤ)}
    {Ψ : List (W.fields ι).Point → StateRing} (h : W.IsState V Ψ)
    (M : Bool → W'.Res → W.Res → ℝ) : HasFewLines P W.deg W'.deg (componentMatrix ι M) Ψ := by
  obtain ⟨z, d, -, rfl⟩ := isState_iff.1 h
  intro m de e q g he hq hg₂ hg
  set g₀ := mul (exp (-seriesQuadratic de q _)) (comap (fibreMap n P.aPart W.deg W'.deg de e
    (componentMatrix ι M)) (W.state V.toInteraction))
  have hg₀ : comap (fibreMap n P.aPart W.deg W'.deg de e (componentMatrix ι M))
      (W.state V.toInteraction) = mul (exp (seriesQuadratic de q _)) g₀ :=
    (mul_exp_mul_exp_neg hq _).symm
  have hgg₀ : g = (PowerSeries.C (hbarMonomial z d) : StateRing) • g₀ := by
    rw [← mul_exp_neg_mul_exp hq g, ← hg, comap_smul, mul_smul']
  by_cases hκ : hbarMonomial z d = 0
  · rw [hgg₀, hκ, map_zero, zero_smul]
    exact hasLeafBound_zero
  · rw [hgg₀]
    refine (hasLeafBound_weighted V.toInteraction he hq (fun r s => ?_) hg₀
      (hasLeafBound_feynmanState V.toInteraction W).1).smul _
    have h := hg₂ r s
    rw [hgg₀, Pi.smul_apply, smul_eq_mul, PowerSeries.coeff_C_mul] at h
    exact (mul_eq_zero.1 h).resolve_left hκ

/-- **States on given residual fields**: those of the first piece may be integrated out before or
after the state is paired along the seam with a functional of the second piece. -/
theorem ResidualSpace.IsState.isSeriesPushforward_seamPairing [DecidableEq ι]
    {W₂ W : ResidualSpace M₂} {W₁ : ResidualSpace M₁} {V : BFLikeTheory n M₂.M (1 : ι → ℤ)}
    {Ψ₂ : List (W₂.fields ι).Point → StateRing} {Φ₂ : List (W.fields ι).Point → StateRing}
    {Ψ₁ : List (W₁.fields ι).Point → StateRing} {R : Bool → W.Res → W₂.Res → ℝ}
    {L : Submodule ℝ (Bool × ι × W₂.Res → ℝ)} {B : ℕ}
    {F : List (compositeSpace n M.N ι (W₂.Res ⊕ W₁.Res) M.aPart
      (Sum.elim W₂.deg W₁.deg)).Point → StateRing}
    {F' : List (compositeSpace n M.N ι (W.Res ⊕ W₁.Res) M.aPart
      (Sum.elim W.deg W₁.deg)).Point → StateRing}
    (hΨ₂ : W₂.IsState V Ψ₂) (h : W₂.IsPushforward W R L Ψ₂ Φ₂)
    (hΨ₁ : HasLetterBound (W := W₁) B Ψ₁) (hF : IsSeriesSeamPairing G Ψ₂ Ψ₁ F)
    (hF' : IsSeriesSeamPairing G Φ₂ Ψ₁ F') :
    IsSeriesPushforward n M.aPart (Sum.elim W₂.deg W₁.deg) (Sum.elim W.deg W₁.deg)
      (extendMatrix (Equiv.refl _) (Equiv.refl _) (componentMatrix ι R))
      (L.map (extendVector (Equiv.refl _))) F F' :=
  isSeriesPushforward_seamPairing_left h.2 hF hF' (hΨ₂.hasFewLines R)
    (fun c _ K => (hΨ₁.exists_forall_sideVariables true c K).imp fun _ hm k hk i p β _ =>
      hm k hk i p β) fun _ hk i _ β => hΨ₁.coeff_zero_sideVariables hk i β

end FieldTheoryResults.BVBFV
