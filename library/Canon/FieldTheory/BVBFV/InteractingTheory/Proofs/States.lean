/-
States on cohomological residual fields as sums over graphs.
-/
import Canon.FieldTheory.BVBFV.InteractingTheory.Proofs.Coordinates
import Canon.FieldTheory.BVBFV.InteractingTheory.Proofs.SeamGluing
import Canon.FieldTheory.BVBFV.Proofs.AdaptedTriangulation
import Canon.Lemmas.FieldTheoryResults.BVBFV.SeriesPushforward
import Canon.Lemmas.FieldTheoryResults.BVBFV.State

/-!
# States on cohomological residual fields

On cohomological residual fields the state of a gauge fixing is the torsion factor times the sum
over graphs.  The pushforward to the classes in other coordinates is a change of coordinates.

## Main results

* `StatementNotions.BVBFV.isState_ofBases_iff`, `StatementNotions.BVBFV.exists_isState_ofBases`
* `StatementNotions.BVBFV.exists_isPushforward_ofBases`
-/

open scoped Manifold ContDiff
open BVBFV FieldTheoryResults.BVBFV QuantisationTheory.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {g g' : GaugeFixing P} {ι : Type} [Fintype ι]
  [DecidableEq ι] {V : BFLikeTheory n P.M (1 : ι → ℤ)} {c : ResidualBases g}
  {c' : ResidualBases g'}

/-- On cohomological residual fields a state is a torsion factor times the sum over graphs. -/
theorem isState_ofBases_iff {Ψ : List ((ResidualSpace.ofBases c).fields ι).Point → StateRing} :
    (ResidualSpace.ofBases c).IsState V Ψ ↔ ∃ z e,
      FieldTheoryResults.BVBFV.IsTorsionFactor c (Fintype.card ι) (HahnSeries.single e z) ∧
        Ψ = constantCoefficient z e • sumOverGraphs V.toInteraction c g := by
  have h : (ResidualSpace.ofBases c).state V.toInteraction = sumOverGraphs V.toInteraction c g := by
    exact MasterEquationFree.state_eq_feynmanState V.toInteraction _ fun _ _ => rfl
  rw [isState_iff, h]
  exact exists_congr fun z => exists_congr fun e => and_congr_left fun _ =>
    isTorsionFactor_ofBases_iff ι

/-- **The state of a gauge fixing exists.** -/
theorem exists_isState_ofBases (V : BFLikeTheory n P.M (1 : ι → ℤ)) (c : ResidualBases g) :
    ∃ Ψ : List ((ResidualSpace.ofBases c).fields ι).Point → StateRing,
      (ResidualSpace.ofBases c).IsState V Ψ := by
  obtain ⟨_, k, h, t, hk, ht, rfl⟩ := exists_isTorsionFactor_ofBases
    (fun _ b => exists_isRelativeTorsion_of_bases b) c (Fintype.card ι)
  exact ⟨_, isState_ofBases_iff.2 ⟨_, _, ⟨k, h, t, hk, ht, rfl⟩, rfl⟩⟩

omit [DecidableEq ι] in
/-- A fibre integral between cohomological residual fields is over the zero subspace. -/
theorem eq_bot_of_isFibreIntegral_ofBases
    {M : Bool → (ResidualSpace.ofBases c').Res → (ResidualSpace.ofBases c).Res → ℝ} {L F Ψ κ}
    (h : IsFibreIntegral n P.aPart c.gaugeData.deg c'.gaugeData.deg (componentMatrix ι M) L F Ψ κ) :
    L = ⊥ := by
  obtain ⟨m, de, e, f, σ, q, g, rfl, -⟩ := h
  obtain rfl : m = 0 := by
    have h := Fintype.card_congr σ
    have hres := Fintype.card_congr (resEquiv c c')
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at h
    rw [hres] at h
    omega
  rw [Set.range_eq_empty, Submodule.span_empty]

omit [DecidableEq ι] in
/-- **The state of a gauge fixing in other coordinates** is its pushforward: it is multiplied by the
torsion factor there. -/
theorem exists_isPushforward_ofBases {z z' : ℂ} {e e' : ℤ}
    (h : FieldTheoryResults.BVBFV.IsTorsionFactor c (Fintype.card ι) (HahnSeries.single e z))
    (h' : FieldTheoryResults.BVBFV.IsTorsionFactor c' (Fintype.card ι) (HahnSeries.single e' z')) :
    ∃ R, (ResidualSpace.ofBases c).IsPushforward (ResidualSpace.ofBases c') R ⊥
      (constantCoefficient z e • sumOverGraphs V.toInteraction c g)
      (constantCoefficient z' e' • sumOverGraphs V.toInteraction c' g) := by
  classical
  have hS : (ResidualSpace.ofBases c).state V.toInteraction = sumOverGraphs V.toInteraction c g :=
    MasterEquationFree.state_eq_feynmanState V.toInteraction _ fun _ _ => rfl
  have hmem := (isSymmetricFunctional_sumOverGraphs (V := V.toInteraction) c g).1
  obtain ⟨R, hR⟩ := exists_isResidualReduction_ofBases (ResidualSpace.ofBases c) c'
  obtain ⟨Ψ₀, κ, hF⟩ := exists_isFibreIntegral_state (ι := ι) V.toInteraction hR
    (feynmanState_mem_formalFunctionals (ResidualSpace.ofBases c).deg_le
      (feynmanStateConverges (ResidualSpace.ofBases c) V.toInteraction))
  rw [hS] at hF
  obtain rfl := fibreConstant_change hR hF
  obtain rfl : Ψ₀ = sumOverGraphs V.toInteraction c' g :=
    (GluedState.isFibreIntegral_ofBases hR hmem hF).trans
      (comap_transition_feynmanState_transported c' c V.toInteraction)
  obtain ⟨L, hL⟩ := GluedState.isFibreIntegral_smul hF (hbarMonomial z e)
  obtain rfl := eq_bot_of_isFibreIntegral_ofBases hL
  refine ⟨R, isPushforward_iff.2 ⟨hR, Submodule.smul_mem _ _ hmem, _, _, 0, hL, ?_⟩⟩
  have ht := torsionFactor_change c c' h h'
  rw [HahnSeries.single_mul_single, add_comm, mul_comm] at ht
  rw [constantCoefficient_eq_of_single_eq ht]
  exact (monomial_smul_smul _ _ _ _ _).symm

end StatementNotions.BVBFV
