/-
States and their pushforwards vanish on many letters of one representation.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.KindTensor
import Canon.Lemmas.FieldTheoryResults.BVBFV.SeamPairing.Linear
import Canon.Lemmas.FieldTheoryResults.BVBFV.State

/-!
# Bounds for states and their pushforwards

At each order in the vertices a state on any space of residual fields vanishes on many boundary
fields of one representation, in front of given variables.  So does its pushforward along a
Lagrangian subspace that is a sum of a part in the coordinates of `A` and one in those of `B`.  The
pushforward is at each order one finite sum of contractions, for all lists with boundedly many
letters of one representation.

## Main results

* `FieldTheoryResults.BVBFV.hasLetterBound_of_isState`
* `FieldTheoryResults.BVBFV.exists_contraction_of_isPushforward`
* `QuantisationTheory.BVBFV.HasLetterBound.exists_forall_sideVariables`
* `QuantisationTheory.BVBFV.HasLetterBound.coeff_zero_sideVariables`
-/

open scoped Manifold ContDiff
open Module

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV QuantisationTheory.BVBFV ResidualSpace Supplements.ResidualTorsion

variable {n : ℕ} {P : PolarisedManifold n} {W W' : ResidualSpace P} {ι : Type}

section Letters

variable {A : ℕ} {X : List (W.fields ι).Point → StateRing}

/-- Boundary fields of one representation, more than a bound that only counts vertices and other
variables, give zero. -/
theorem _root_.QuantisationTheory.BVBFV.HasLetterBound.coeff_sideVariables_eq_zero
    (hX : HasLetterBound (W := W) A X) {inA : Bool} {a : List (W.fields ι).Point} {K k : ℕ}
    (hk : K * A + 2 * (a.map (sideWeight (G := W.gaugeData) !inA)).sum +
      a.countP (isResidualVariable (G := W.gaugeData)) < k) (i : Fin k → ι)
    {p : Fin k → Fin (n + 1)}
    (β : ∀ r, sideForms n P.N (bif inA then P.aPart else P.aPartᶜ) (p r)) :
    PowerSeries.coeff K (X (sideVariables W.deg inA i β ++ a)) = 0 := by
  by_contra hne
  have h := hX K _ hne inA
  have h1 : ∀ b, ((sideVariables W.deg inA i β).map
      (sideWeight (G := W.gaugeData) b)).sum = if inA = b then k else 0 := fun b => by
    rw [sideVariables, List.map_ofFn, List.sum_ofFn]
    simp [sideWeight, CompositeIndex.block?]
  have h2 : (sideVariables W.deg inA i β).countP (isResidualVariable (G := W.gaugeData)) = 0 :=
    List.countP_eq_zero.2 fun y hy => by
      obtain ⟨r, rfl⟩ := List.mem_ofFn.1 hy
      exact Bool.false_ne_true
  rw [List.map_append, List.sum_append, List.map_append, List.sum_append, List.countP_append, h1,
    h1, h2, if_pos rfl, if_neg (by cases inA <;> simp)] at h
  omega

/-- **Many boundary fields of one representation** in front of given variables give zero at each
order. -/
theorem _root_.QuantisationTheory.BVBFV.HasLetterBound.exists_forall_sideVariables
    (hX : HasLetterBound (W := W) A X) (inA : Bool) (a : List (W.fields ι).Point) (K : ℕ) :
    ∃ m, ∀ k, m < k → ∀ (i : Fin k → ι) (p : Fin k → Fin (n + 1)) β, ∀ K' ≤ K,
      PowerSeries.coeff K' (X (sideVariables W.deg inA i (p := p) β ++ a)) = 0 :=
  ⟨K * A + 2 * (a.map (sideWeight (G := W.gaugeData) !inA)).sum +
    a.countP (isResidualVariable (G := W.gaugeData)), fun _ hk i _ β _ hK' =>
      hX.coeff_sideVariables_eq_zero (lt_of_le_of_lt (by gcongr) hk) i β⟩

/-- **Without vertices and other variables any boundary fields of one representation give zero.** -/
theorem _root_.QuantisationTheory.BVBFV.HasLetterBound.coeff_zero_sideVariables
    (hX : HasLetterBound (W := W) A X) {inA : Bool} {k : ℕ} (hk : 0 < k) (i : Fin k → ι)
    {p : Fin k → Fin (n + 1)}
    (β : ∀ r, sideForms n P.N (bif inA then P.aPart else P.aPartᶜ) (p r)) :
    PowerSeries.coeff 0 (X (sideVariables W.deg inA i β)) = 0 := by
  have h := hX.coeff_sideVariables_eq_zero (K := 0) (a := []) (by simpa using hk) i β
  rwa [List.append_nil] at h

end Letters

variable [Fintype ι] [DecidableEq ι] {V : BFLikeTheory n P.M (1 : ι → ℤ)}
  {Ψ : List (W.fields ι).Point → StateRing} {M : Bool → W'.Res → W.Res → ℝ}
  {K : Bool → Submodule ℝ (W.Res → ℝ)} {Φ : List (W'.fields ι).Point → StateRing}

/-- **A state vanishes on many letters of one representation.** -/
theorem hasLetterBound_of_isState (hΨ : W.IsState V Ψ) :
    HasLetterBound (W := W) (maxArity V.toInteraction) Ψ := by
  obtain ⟨z, e, -, rfl⟩ := isState_iff.1 hΨ
  exact ((hasKindBound_feynmanState V.toInteraction W).hasLetterBound.mul
    (isResidualOnly_exp_residualAction W)).smul _

/-- **The pushforward of a state over a sum of parts of the two kinds** is at each order one finite
sum of contractions of the two kinds, for all lists with boundedly many letters of one
representation, and it vanishes on many letters of one representation. -/
theorem exists_contraction_of_isPushforward (hΨ : W.IsState V Ψ)
    (h : W.IsPushforward W' M (componentSubspace ι K) Ψ Φ) :
    (∃ (c : _) (T : LaurentPolynomial ℂ), IsHomotopyTensor W W' M c ∧
      (∀ y z, y.1 = z.1 → c y z = 0) ∧
      ∀ b, EventuallyAgree (sideWeight (G := W'.gaugeData) b) (fun _ => Φ) fun N =>
        (PowerSeries.C T : StateRing) • mul (exp W'.residualAction)
          (comap (substitutionMap (componentMatrix ι M)) (contractionExp c N
            (feynmanState V.toInteraction W.gaugeData P.orientation P.boundaryOrientation)))) ∧
      HasLetterBound (W := W') (2 * maxArity V.toInteraction) Φ := by
  obtain ⟨z, e, hz, rfl⟩ := isState_iff.1 hΨ
  have hz0 := ne_zero_of_isTorsionFactor hz
  obtain ⟨hM, h⟩ := h
  obtain ⟨-, -, Ψ₀, z₀, d₀, hL, rfl⟩ := isSeriesPushforward_iff.1 h
  have hL' := hL.smul (hbarMonomial z⁻¹ (-e))
  rw [monomial_smul_cancel hz0] at hL'
  obtain ⟨⟨c, hc, hk, hag⟩, hlet⟩ := exists_contraction_of_isFibreIntegral hM hL'
  have hΦ : (PowerSeries.C (hbarMonomial z₀ d₀) : StateRing) • Ψ₀ =
      (PowerSeries.C (hbarMonomial z₀ d₀ * hbarMonomial z e) : StateRing) •
        (PowerSeries.C (hbarMonomial z⁻¹ (-e)) : StateRing) • Ψ₀ := by
    rw [map_mul, mul_smul, smul_comm (PowerSeries.C (hbarMonomial z e)), monomial_smul_cancel hz0]
  rw [hΦ]
  exact ⟨⟨c, _, hc, hk, fun b => (hag b).smul fun _ => _⟩, hlet.smul _⟩

end FieldTheoryResults.BVBFV
