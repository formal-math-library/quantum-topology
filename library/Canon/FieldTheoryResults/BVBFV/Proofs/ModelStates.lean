/-
The boundary operator and the states of the two models on spaces of residual fields.
-/
import Canon.FieldTheory.BVBFV.InteractingTheory.Proofs.SymmetricPropagator
import Canon.Lemmas.QuantisationTheory.BVBFV.BoundaryClauses
import Canon.Lemmas.QuantisationTheory.BVBFV.StateRegular.Proofs.ModelClauses
import Canon.Lemmas.FieldTheoryResults.BVBFV.Collapse.Operator
import Canon.Lemmas.FieldTheoryResults.BVBFV.State
import Canon.FieldTheoryResults.BVBFV.ClosedState

/-!
# The boundary operator and the states of the two models

The boundary operator of non-abelian BF and split Chern–Simons theory is a coboundary operator, and
on products of states of complementary parts it is the differential of a tensor product.  The
states of the two models exist and are closed.

## Main results

* `FieldTheoryResults.BVBFV.boundaryOperator_and_summedState_model`: the first two clauses of the theory.
* `FieldTheoryResults.BVBFV.exists_isSymmetricUpToSmooth_propagator`: data with a symmetric propagator.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV QuantisationTheory.BVBFV

variable {n : ℕ}

section Images

variable {P : PolarisedManifold n} {ι : Type} [Fintype ι] {W : ResidualSpace P}
  {V : BFLikeTheory n P.M (1 : ι → ℤ)}

/-- The images under the boundary operator are those under the operator of the faces. -/
theorem isFormalImage_boundaryOperator_iff_omega
    {F F' : List (compositeSpace n P.N ι Empty P.aPart Empty.elim).Point → LaurentSeries ℂ}
    (hF : F ∈ formalFunctionals _ (LaurentSeries ℂ)) :
    IsFormalImage (W.boundaryOperator V) F F' ↔ IsFormalImage (W.omega V.toInteraction) F F' := by
  have h := fun p => W.boundaryOperator_eq (V := V) (deg := Empty.elim) (chi := fun r => r.elim)
    (chiDual := fun r => r.elim) (F := orderPart F p) (ResidualStates.orderPart_mem hF p).2.1
  refine forall₂_congr fun l e => ?_
  simp only [h]
  rfl

/-- The images under the master operator are those under the operator of the faces. -/
theorem isFormalImage_masterOperator_iff_master
    {F F' : List (compositeSpace n P.N ι W.Res P.aPart W.deg).Point → LaurentSeries ℂ}
    (hF : F ∈ formalFunctionals _ (LaurentSeries ℂ)) :
    IsFormalImage (W.masterOperator V) F F' ↔ IsFormalImage (W.master V.toInteraction) F F' := by
  have h := fun p => W.masterOperator_eq (V := V) (chi := fun r => (W.chi r).1)
    (chiDual := fun r => (W.chiDual r).1) (F := orderPart F p)
    (ResidualStates.orderPart_mem hF p).2.1
  refine forall₂_congr fun l e => ?_
  simp only [h]
  rfl

end Images

/-- **The boundary operator and the states of the two models**: the first two clauses of their
theory. -/
theorem boundaryOperator_and_summedState_model {ι : Type} [Fintype ι] [DecidableEq ι]
    {V : ∀ P : PolarisedManifold n, BFLikeTheory n P.M (1 : ι → ℤ)}
    {S : ∀ P : PolarisedManifold n, Set (ResidualSpace P)} {Z : Set (LaurentSeries ℂ)}
    (h : IsBFOrSplitChernSimons (fun P => (V P).toInteraction) S Z) {P : PolarisedManifold n}
    (W : ResidualSpace P) (hW : HiddenFacesVanish (V P).toInteraction W.gaugeData) :
    let H := supportedStates ι Empty P.aPart Empty.elim P.boundaryOrientation
    IsCoboundaryOperator (W.boundaryOperator (V P)) (H Set.univ) ∧
      (∀ s, IsClopen s → ∃ (Ω₁ : Module.End _ (H s)) (Ω₂ : Module.End _ (H sᶜ)),
        IsTensorProductDifferential (W.boundaryOperator (V P)) Ω₁ Ω₂) ∧
      Exists (W.IsSummedState (V P)) ∧
      ∀ ψ, W.IsSummedState (V P) ψ → W.IsClosedState (V P) ψ := by
  intro H
  obtain ⟨-, ⟨L, hL, h2, hdeg⟩, hT, -, ⟨ψ, hψ⟩, hc⟩ := omega_and_state_model W h hW
  refine ⟨?_, fun s hs => ?_, ⟨ψ, isSummedState_iff.2 hψ⟩, fun ψ hψ => ?_⟩
  · rw [show H Set.univ = _ from supportedStates_univ _]
    exact ⟨L, fun F => (isFormalImage_boundaryOperator_iff_omega F.2.1).2 (hL F), h2, hdeg⟩
  · obtain ⟨T₁, T₂, hm⟩ := hT s hs
    exact ⟨T₁, T₂, hm.congr (H := formalFunctionals _ (LaurentSeries ℂ))
      (fun f hf g hg => BVBFV.mul_mem hf.1.1 hg.1.1)
      fun F hF F' => (isFormalImage_boundaryOperator_iff_omega hF).2⟩
  · obtain ⟨hS, hM⟩ := hc ψ (isSummedState_iff.1 hψ)
    exact ⟨hS, (isFormalImage_masterOperator_iff_master hS.1).2 hM⟩

/-- **Every polarised manifold has data with a symmetric propagator.** -/
theorem exists_isSymmetricUpToSmooth_propagator (P : PolarisedManifold n) :
    ∃ W : ResidualSpace P, IsSymmetricUpToSmooth W.propagator := by
  obtain ⟨g, hg⟩ := exists_gaugeFixing_isSymmetricUpToSmooth P
  obtain ⟨c⟩ := nonempty_residualBases g
  exact ⟨ResidualSpace.ofBases c, hg⟩

end FieldTheoryResults.BVBFV
