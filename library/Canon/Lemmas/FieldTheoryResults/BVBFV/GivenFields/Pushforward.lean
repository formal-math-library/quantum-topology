/-
States can be pushed forward where the free action can.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedState.Frame
import Canon.Lemmas.FieldTheoryResults.BVBFV.State

/-!
# Existence of BV pushforwards of states

A state has a BV pushforward over a Lagrangian subspace exactly if the exponential of the free
action has one, that is if the free action is nondegenerate there.

## Main results

* `FieldTheoryResults.BVBFV.exists_isPushforward_of_isLagrangianFrame`: pushforwards from frames.
* `FieldTheoryResults.BVBFV.exists_isPushforward_iff`: **states can be pushed forward where the free action
  can.**
-/

open scoped Manifold ContDiff
open Module QuantisationTheory.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV

/-- A symplectic embedding is injective. -/
theorem linearIndependent_of_isSymplecticEmbedding {n : ℕ} {ι ρ ρ' : Type} [Fintype ι] [Fintype ρ]
    [Fintype ρ'] {deg : ρ → ℕ} {deg' : ρ' → ℕ} {M : Bool × ι × ρ' → Bool × ι × ρ → ℝ}
    (hM : IsSymplecticEmbedding n deg deg' M) : LinearIndependent ℝ M := by
  refine Fintype.linearIndependent_iff.2 fun v hv x => ?_
  refine congrFun (eq_zero_of_coordinatePairing_eq_zero (n := n) deg' fun w => ?_) x
  rw [← hM.2, hv]
  exact LinearMap.map_zero₂ (pairingForm deg n) _

variable {n : ℕ} {P : PolarisedManifold n} {W W' : ResidualSpace P} {R : Bool → W'.Res → W.Res → ℝ}
  {ι : Type} [Fintype ι] [hd : DecidableEq ι] {L : Submodule ℝ (Bool × ι × W.Res → ℝ)}
  {X : List (W.fields ι).Point → StateRing}

/-- The free action is nondegenerate on a Lagrangian subspace over which its exponential can be
pushed forward, or the product with a factor that is one at order zero on residual variables. -/
theorem exists_isLagrangianFrame_of_isPushforward {z : ℂ} {d : ℤ} (hz : z ≠ 0)
    (hX : ∀ res : List (W.gaugeData.variables ι).Point,
      (∀ x ∈ res, CompositeIndex.block? x.1 = none) →
        PowerSeries.coeff 0 (X res) = if res = [] then 1 else 0)
    {Φ : List (W'.fields ι).Point → StateRing}
    (h : W.IsPushforward W' R L
      ((PowerSeries.C (hbarMonomial z d) : StateRing) • mul (exp W.residualAction) X) Φ) :
    ∃ (m : ℕ) (de : Fin m → ℤ) (e f : Fin m → Bool × ι × W.Res → ℝ),
      IsLagrangianFrame n W.deg (componentMatrix ι R) L de e f ∧
      Even (Fintype.card {r // Even (de r)}) ∧
      (Matrix.of fun r s => actionValue W (e r) (e s)).det ≠ 0 := by
  obtain ⟨-, -, Ψ₀, z₀, d₀, h, -⟩ := isPushforward_iff.1 h
  have h' := h.smul (hbarMonomial z⁻¹ (-d))
  rw [monomial_smul_cancel hz] at h'
  obtain ⟨m, de, e, f, σ, q, g, hL, hdeg, horth, hdual, hspan, -, heven, hq, hdet, -, hg2, hgeq, -,
    -⟩ := h'
  refine ⟨m, de, e, f, ⟨hL, hdeg, horth, hdual, hspan⟩, heven, ?_⟩
  rwa [show (Matrix.of fun r s => actionValue W (e r) (e s)) = q from Matrix.ext fun r s =>
    actionValue_eq_exponent_of_factor (fun r y => (hdeg r y).1) (fun r s => (hq r s).2) hg2 hX hgeq
      r s]

omit [Fintype ι] in
/-- The exponential of the free action as a product with the factor one. -/
theorem exponential_freeAction_eq : exponential _ (W.freeAction_nil ι) =
    (PowerSeries.C (hbarMonomial 1 0) : StateRing) • mul (exp W.residualAction) one := by
  rw [exponential_freeAction, mul_one', show hbarMonomial 1 0 = 1 by simp [hbarMonomial], map_one,
    one_smul]

/-- The free action is nondegenerate where its exponential can be integrated. -/
theorem exists_isLagrangianFrame_of_freeAction {E : List (W'.fields ι).Point → StateRing}
    (h : W.IsPushforward W' R L (exponential _ (W.freeAction_nil ι)) E) :
    ∃ (m : ℕ) (de : Fin m → ℤ) (e f : Fin m → Bool × ι × W.Res → ℝ),
      IsLagrangianFrame n W.deg (componentMatrix ι R) L de e f ∧
      Even (Fintype.card {r // Even (de r)}) ∧
      (Matrix.of fun r s => actionValue W (e r) (e s)).det ≠ 0 := by
  rw [exponential_freeAction_eq] at h
  exact exists_isLagrangianFrame_of_isPushforward one_ne_zero
    (fun res _ => by cases res <;> simp [one]) h

/-- The exponential of the free action times a factor can be pushed forward over a Lagrangian
subspace on which the free action is nondegenerate. -/
theorem exists_isPushforward_of_isLagrangianFrame (hR : IsResidualReduction W W' R) {m : ℕ}
    {de : Fin m → ℤ} {e f : Fin m → Bool × ι × W.Res → ℝ}
    (hL : IsLagrangianFrame n W.deg (componentMatrix ι R) L de e f)
    (heven : Even (Fintype.card {r // Even (de r)}))
    (hdet : (Matrix.of fun r s => actionValue W (e r) (e s)).det ≠ 0)
    (hX : X ∈ formalFunctions (W.fields ι) StateRing)
    (hX₂ : ∀ y y' : (Bool × ι × W.Res) × ℝ, PowerSeries.coeff 0
      (X [(⟨Sum.inl y.1, y.2⟩ : (W.gaugeData.variables ι).Point), ⟨Sum.inl y'.1, y'.2⟩]) = 0)
    (hXb : ∀ (K : ℕ) (l : List (W.gaugeData.variables ι).Point), ∃ B : ℕ,
      ∀ res : List ((Bool × ι × W.Res) × ℝ), B < res.length →
        PowerSeries.coeff K (X (res.map
          (fun y => (⟨Sum.inl y.1, y.2⟩ : (W.gaugeData.variables ι).Point)) ++ l)) = 0)
    (z : ℂ) (d : ℤ) :
    ∃ Φ, W.IsPushforward W' R L
      ((PowerSeries.C (hbarMonomial z d) : StateRing) • mul (exp W.residualAction) X) Φ := by
  obtain rfl : hd = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  classical
  obtain ⟨rfl, hdeg, horth, hdual, hspan⟩ := hL
  have hS := isSymplecticEmbedding_componentMatrix (ι := ι) hR
  obtain ⟨σ, hσ⟩ := GluedState.exists_matching_frame (linearIndependent_of_isSymplecticEmbedding hS)
    hS.1 hdeg horth hdual hspan
  obtain ⟨Ψ₀, h, -⟩ := exists_isFibreIntegral_of_frame hR σ hdeg horth hdual hspan
    (fun x => by rw [hσ]) heven hdet (fun r x => actionValue_image_eq_zero hR
      (fun r y => (hdeg r y).1) (fun r x => (horth r x).1) r x) hX hX₂ hXb
  exact ⟨_, isPushforward_iff.2 ⟨hR, Submodule.smul_mem _ _ (mul_mem
    (exp_mem (residualAction_mem W)) hX), _, _, _, h.smul (hbarMonomial z d), rfl⟩⟩

variable {V : BFLikeTheory n P.M (1 : ι → ℤ)} {Ψ : List (W.fields ι).Point → StateRing}

/-- **A state can be pushed forward over a Lagrangian subspace on which the free action is
nondegenerate.** -/
theorem ResidualSpace.IsState.exists_isPushforward (hΨ : W.IsState V Ψ)
    (hR : IsResidualReduction W W' R) {m : ℕ} {de : Fin m → ℤ}
    {e f : Fin m → Bool × ι × W.Res → ℝ}
    (hL : IsLagrangianFrame n W.deg (componentMatrix ι R) L de e f)
    (heven : Even (Fintype.card {r // Even (de r)}))
    (hdet : (Matrix.of fun r s => actionValue W (e r) (e s)).det ≠ 0) :
    ∃ Φ, W.IsPushforward W' R L Ψ Φ := by
  obtain ⟨z, d, -, rfl⟩ := isState_iff.1 hΨ
  obtain ⟨A, hA⟩ := exists_forall_coeff_feynmanState_eq_zero V.toInteraction W.gaugeData
    P.orientation P.boundaryOrientation
  exact exists_isPushforward_of_isLagrangianFrame hR hL heven hdet
    (feynmanState_mem_formalFunctionals W.deg_le (feynmanStateConverges W V.toInteraction))
    (fun y y' => hA 0 [y, y'] [] (by simp)) (fun K l => ⟨_, fun res hres => hA K res l hres⟩) z d

/-- **A state can be pushed forward exactly where the exponential of the free action can.** -/
theorem exists_isPushforward_iff (hΨ : W.IsState V Ψ) :
    (∃ Φ, W.IsPushforward W' R L Ψ Φ) ↔
      ∃ E, W.IsPushforward W' R L (exponential _ (W.freeAction_nil ι)) E := by
  constructor
  · rintro ⟨Φ, h⟩
    obtain ⟨z, d, hz, rfl⟩ := isState_iff.1 hΨ
    obtain ⟨m, de, e, f, hL, heven, hdet⟩ := exists_isLagrangianFrame_of_isPushforward
      (Supplements.ResidualTorsion.ne_zero_of_isTorsionFactor hz)
      (coeff_zero_feynmanState_residual V.toInteraction) h
    rw [exponential_freeAction_eq]
    exact exists_isPushforward_of_isLagrangianFrame h.1 hL heven hdet one_mem
      (fun y y' => by simp [one]) (fun K l => ⟨0, fun res hres => by
        rw [one, if_neg (by rw [List.length_append, List.length_map]; omega), map_zero]⟩) 1 0
  · rintro ⟨E, h⟩
    obtain ⟨m, de, e, f, hL, heven, hdet⟩ := exists_isLagrangianFrame_of_freeAction h
    exact hΨ.exists_isPushforward h.1 hL heven hdet

end FieldTheoryResults.BVBFV
