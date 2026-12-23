/-
Changes of gauge fixing free of anomalies.
-/
import Canon.FieldTheory.BVBFV.ModifiedMasterEquation.Proofs.Solution
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.RepresentativeFlow.Proofs.Admissible
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.SpaceDifference.GaugeFixings
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.SpaceDifference.SymmetricPrimitive
import Canon.Lemmas.QuantisationTheory.BVBFV.SymmetricSum
import Canon.Lemmas.QuantisationTheory.BVBFV.WeakHypotheses.GraphFaces
import Canon.Lemmas.StatementNotions.BVBFV.SymmetricLimit
import Canon.Lemmas.FieldTheoryResults.BVBFV.BulkFace.Total

/-!
# Changes of gauge fixing

The propagators `η` and `η'` of two gauge fixings differ by a smooth form and an exact form `dθ`,
singular at the diagonal.  For every function `f` of the first point `η + d (f θ)` is the propagator
of a gauge fixing.  In split Chern–Simons theory it has no hidden faces if both are symmetric
up to smooth forms.

## Main definitions

* `StatementNotions.BVBFV.primitiveFixing`: the gauge fixing with an exact form added to its
  propagator.
* `StatementNotions.BVBFV.IsFreeChange`: changes of gauge fixing free of anomalies.

## Main results

* `StatementNotions.BVBFV.hiddenFacesVanishBeyondTwo_of_edgeLimit`: symmetric limits leave no graph
  with a face on three or more points.
* `StatementNotions.BVBFV.hiddenFacesVanish_iff_sum_bulkFace`: hidden faces vanish in total in a
  unimodular theory if those of more than two vertices do.
* `StatementNotions.BVBFV.isFreeChange_refl`, `StatementNotions.BVBFV.isFreeChange_of_forall`,
  `StatementNotions.BVBFV.isFreeChange_of_isSymmetricUpToSmooth`: **changes free of anomalies.**

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function Manifold
open scoped Manifold ContDiff Topology
open BVBFV FieldTheoryResults.BV FieldTheoryResults.BVBFV QuantisationTheory.BVBFV QuantisationTheory.BVBFV.Union

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions.BVBFV

/-- **Symmetric limits leave no graph with a face** on three or more points, for constant
coefficients in odd dimension. -/
theorem hiddenFacesVanishBeyondTwo_of_edgeLimit {n : ℕ} {P : PolarisedManifold n} {ι : Type}
    [DecidableEq ι] {V : Interaction n P.M ι} {G : GaugeData n P.M P.N} (hn : Even n) (hn0 : n ≠ 0)
    (hη : IsSmoothOnTwoPoints P G.eta) {c : V.Monomial → ℝ}
    (hc : ∀ t x, V.coeffAt t x =
      ⟨0, ContinuousAlternatingMap.constOfIsEmpty ℝ (EuclideanSpace ℝ (Fin (n + 1))) (Fin 0) (c t)⟩)
    (h : ∀ x : P.M, (𝓡∂ (n + 1)).IsInteriorPoint x →
      ∃ α δ, IsSymmetricEdgeForm α δ ∧ IsClusterEdgeLimit G.eta x α) :
    HiddenFacesVanishBeyondTwo V G :=
  hiddenFacesVanishBeyondTwo_of_integral fun j x hx τ Q hQ q v => by
    obtain ⟨α, δ, hα, hlim⟩ := h x hx
    rw [hiddenFaceIntegral_eq_edgesValue hc hlim hQ v]
    exact mul_eq_zero_of_right _ (integral_interiorFaceValue_symmetric_eq_zero hα hn hn0
      (Nat.le_add_left 1 j) (joinEdges_loopless hQ) v fun ε _ =>
        integrableOn_interiorFaceValue_of_limit hη hx hlim (joinEdges_loopless hQ) ε v)

/-- **Hidden faces vanish in total** in a unimodular theory if and only if those of more than two
vertices do, for each number of edges and all external fields. -/
theorem hiddenFacesVanish_iff_sum_bulkFace {m : ℕ} {P : PolarisedManifold (m + 1)}
    {g : GaugeFixing P} (c : ResidualBases g) {ι : Type} [Fintype ι] [DecidableEq ι]
    (V : BFLikeTheory (m + 1) P.M (1 : ι → ℤ)) (hU : V.toInteraction.IsUnimodular) :
    HiddenFacesVanish V.toInteraction c.gaugeData ↔ ∀ (j e : ℕ) w x q (v : Fin q → _), 0 < j →
      ∑ E ∈ Finset.piAntidiag (Finset.univ : Finset (Fin (j + 2) × Fin (j + 2))) e, ∑ place,
        (ResidualSpace.ofBases c).bulkFace V (fun a b => E (a, b)) w place x v = 0 := by
  refine Iff.trans ⟨fun h j => h (j + 1), fun h j => ?_⟩
    (((ResidualSpace.ofBases c).hiddenFaceTotal_eq_zero_iff_bulkFace V).trans
      ⟨fun h j e w x q v hj => ?_, fun h j e w x q v => h (j + 1) e w x q v j.succ_pos⟩)
  · cases j with
    | zero =>
      exact (twoVertexFacesVanish_iff g.isPropagator.1 V.satisfiesCME_toInteraction).1
        (twoVertexFacesVanish_of_special c V.satisfiesCME_toInteraction fun h =>
          (h.elim m.succ_ne_zero fun h => h.2 hU).elim)
    | succ j => exact h j
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one.2 hj
    exact h j e w x q v

/-- **The gauge fixing with `dλ` added to the propagator.** -/
@[reducible]
def primitiveFixing {m : ℕ} {P : PolarisedManifold (m + 1)} (g : GaugeFixing P)
    {lam : P.PairForm m} (hlam : IsSmoothOnTwoPoints P lam)
    (hparts : VanishesOnParts P univ lam) : GaugeFixing P :=
  { g with
    propagator := g.propagator +
      extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) lam
    isPropagator := by
      obtain ⟨c⟩ := nonempty_residualBases g
      let U := primitiveShift (ResidualSpace.ofBases c) hlam hparts 1
      obtain ⟨-, -, -, ⟨r, eA, eB, he, hd⟩, -⟩ := g.isPropagator
      have hη : U.propagator = g.propagator +
          extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) lam :=
        congrArg (g.propagator + ·) (one_smul ℝ _)
      rw [← hη]
      exact ⟨U.smooth_propagator, U.propagator_aPart, U.propagator_bPart,
        ⟨r, eA, eB, he, fun x hx w => (U.extDeriv_propagator x hx w).trans
          (((ResidualSpace.ofBases c).extDeriv_propagator x hx w).symm.trans (hd x hx w))⟩,
        U.propagator_sphere⟩ }

/-- **A change of gauge fixing free of anomalies**: up to a smooth form the propagator changes by
`dθ`, and the changes by `d (f θ)`, for all functions `f` of the first point, give gauge fixings
whose hidden faces vanish in total. -/
def IsFreeChange {m : ℕ} {P : PolarisedManifold (m + 1)} {ι : Type} [Fintype ι] [DecidableEq ι]
    (V : Interaction (m + 1) P.M ι) (g g' : GaugeFixing P) : Prop :=
  ∃ θ : P.PairForm m, IsSmoothOnTwoPoints P θ ∧
    (∃ γ : P.PairForm (m + 1), IsSmoothForm ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) γ ∧
      ∀ x : P.M × P.M, x.1 ≠ x.2 → g'.propagator x = (g.propagator +
        extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) θ) x + γ x) ∧
    ∀ f : P.M → ℝ, ContMDiff (𝓡∂ (m + 1 + 1)) 𝓘(ℝ) ∞ f → ∃ U : GaugeFixing P,
      (U.propagator = g.propagator +
        extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) fun x => f x.1 • θ x) ∧
        ∀ c : ResidualBases U, HiddenFacesVanish V c.gaugeData

/-- A gauge fixing without hidden faces need not be changed. -/
theorem isFreeChange_refl {m : ℕ} {P : PolarisedManifold (m + 1)} {ι : Type} [Fintype ι]
    [DecidableEq ι] {V : Interaction (m + 1) P.M ι} {g : GaugeFixing P}
    (h : ∀ c : ResidualBases g, HiddenFacesVanish V c.gaugeData) : IsFreeChange V g g := by
  have h0 : extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) (0 : P.PairForm m) = 0 :=
    map_zero (extDerivLinear ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) (P.M × P.M) m)
  refine ⟨0, isSmoothOnTwoPoints_of_isSmoothForm isSmoothForm_zero, ⟨0, isSmoothForm_zero,
    fun x _ => ?_⟩, fun f _ => ⟨g, ?_, h⟩⟩
  · rw [h0, add_zero, Pi.zero_apply, add_zero]
  · refine (add_zero g.propagator).symm.trans (congrArg (g.propagator + ·) (h0.symm.trans ?_))
    exact congrArg _ (funext fun x => (smul_zero (f x.1)).symm)

section

variable {m : ℕ} {P : PolarisedManifold (m + 1)} {W W' : ResidualSpace P} {e : W.Res ≃ W'.Res}

/-- Up to a smooth form the propagators differ by the differential of the primitive. -/
private theorem exists_isSmoothForm (D : SpaceChange W W' e) :
    ∃ γ : P.PairForm (m + 1), IsSmoothForm ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) γ ∧
      ∀ x : P.M × P.M, x.1 ≠ x.2 → W'.propagator x = (W.propagator +
        extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) D.exactPrimitive) x + γ x :=
  ⟨firstSum W D.a W.chiDual + secondSum W (fun r => W.chi r + changeFormA D.a r) D.b,
    (isSmoothForm_productSum _ _ _ _).add (isSmoothForm_productSum _ _ _ _), fun x hx =>
      (sub_eq_iff_eq_add'.1 (D.propagator_sub_eq hx)).trans
        ((congrArg (W.propagator x + ·) (add_comm _ _)).trans (add_assoc _ _ _).symm)⟩

end

/-- **Where no gauge fixing has hidden faces, every change is free of anomalies.** -/
theorem isFreeChange_of_forall {m : ℕ} {P : PolarisedManifold (m + 1)} {ι : Type} [Fintype ι]
    [DecidableEq ι] {V : Interaction (m + 1) P.M ι}
    (h : ∀ (U : GaugeFixing P) (c : ResidualBases U), HiddenFacesVanish V c.gaugeData)
    (g g' : GaugeFixing P) : IsFreeChange V g g' := by
  obtain ⟨c⟩ := nonempty_residualBases g
  obtain ⟨D⟩ := nonempty_spaceChange (isSameComplex_transportedBases c g')
  obtain ⟨γ, hγ, he⟩ := exists_isSmoothForm D
  have hθ := isSmoothOnTwoPointsIn_univ_iff.1 D.isAdmissible_exactPrimitive.smooth
  exact ⟨D.exactPrimitive, hθ, ⟨γ, hγ, he⟩, fun f hf => ⟨primitiveFixing g
    (isSmoothOnTwoPointsIn_univ_iff.1 ((isSmoothOnTwoPointsIn_univ_iff.2 hθ).fun_smul
      (hf.comp contMDiff_fst))) (D.isAdmissible_exactPrimitive.vanishes.fun_smul fun x => f x.1),
    rfl, fun d => h _ d⟩⟩

variable {ι : Type} [Fintype ι] [DecidableEq ι] {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]

/-- **Propagators symmetric up to smooth forms** have no hidden faces in split Chern–Simons
theory. -/
theorem hiddenFacesVanishBeyondTwo_of_isSymmetricUpToSmooth {P : PolarisedManifold 2}
    {g : GaugeFixing P} (B : LinearMap.BilinForm ℝ 𝔤) (e : Module.Basis (ι ⊕ ι) ℝ 𝔤)
    (hg : IsSymmetricUpToSmooth g.propagator) (c : ResidualBases g) :
    HiddenFacesVanishBeyondTwo (Interaction.splitChernSimons P.M B e) c.gaugeData :=
  hiddenFacesVanishBeyondTwo_of_edgeLimit even_two two_ne_zero g.isPropagator.1 (fun _ _ => rfl)
    fun _ hx => exists_symmetricEdgeLimit even_two g.isPropagator.1 hg hx

/-- **Changes between gauge fixings symmetric up to smooth forms** are free of anomalies in split
Chern–Simons theory. -/
theorem isFreeChange_of_isSymmetricUpToSmooth {P : PolarisedManifold 2} {g g' : GaugeFixing P}
    (B : LinearMap.BilinForm ℝ 𝔤) (e : Module.Basis (ι ⊕ ι) ℝ 𝔤)
    (hcme : (Interaction.splitChernSimons P.M B e).SatisfiesCME)
    (hU : (Interaction.splitChernSimons P.M B e).IsUnimodular)
    (hg : IsSymmetricUpToSmooth g.propagator) (hg' : IsSymmetricUpToSmooth g'.propagator) :
    IsFreeChange (Interaction.splitChernSimons P.M B e) g g' := by
  obtain ⟨c⟩ := nonempty_residualBases g
  obtain ⟨D, hsymm⟩ :=
    exists_spaceChange_symmetricPrimitive (m := 1) (isSameComplex_transportedBases c g')
  obtain ⟨Q, hQ, hQe⟩ := hsymm rfl hg hg'
  obtain ⟨γ, hγ, he⟩ := exists_isSmoothForm D
  have hθ := isSmoothOnTwoPointsIn_univ_iff.1 D.isAdmissible_exactPrimitive.smooth
  refine ⟨D.exactPrimitive, hθ, ⟨γ, hγ, he⟩, fun f hf => ?_⟩
  let U := primitiveFixing g (isSmoothOnTwoPointsIn_univ_iff.1
    ((isSmoothOnTwoPointsIn_univ_iff.2 hθ).fun_smul (hf.comp contMDiff_fst)))
      (D.isAdmissible_exactPrimitive.vanishes.fun_smul fun x => f x.1)
  exact ⟨U, rfl, fun d => hiddenFacesVanish_of_beyondTwo d hcme
    (hiddenFacesVanishBeyondTwo_of_edgeLimit even_two two_ne_zero
      U.isPropagator.1 (fun _ _ => rfl) fun x hx =>
        exists_symmetricEdgeLimit_localised even_two g.isPropagator.1 hg hθ
          (isSymmetricUpToSmooth_congr (isSymmetricUpToSmooth_add hg' hγ.neg) fun x hx =>
            eq_add_neg_of_add_eq (he x hx).symm) hQ hQe hf hx)
    fun h => (h.elim two_ne_zero fun h => h.2 hU).elim⟩

end StatementNotions.BVBFV
