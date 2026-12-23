/-
The quantum BFV operator of BF-like theories without hidden faces.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.BFHiddenFaces
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.Unimodular
import Canon.Lemmas.QuantisationTheory.BVBFV.CollapseDegree
import Canon.Lemmas.QuantisationTheory.BVBFV.ResidualFormalPreservation
import Canon.Lemmas.FieldTheoryResults.BVBFV.ChangeOfData
import Canon.Lemmas.QuantisationTheory.BVBFV.FormalImageClosure

/-!
# The quantum BFV operator

The boundary operator of a BF-like theory is linear and has degree one.  For a unimodular theory
whose hidden faces contribute zero it is the quantum BFV operator.  This is so in BF theory of a
unimodular Lie algebra.

## Main results

* `FieldTheoryResults.BVBFV.ResidualSpace.hasDegree_boundaryOperator`
* `FieldTheoryResults.BVBFV.ResidualSpace.isBFVOperator_boundaryOperator`
* `FieldTheoryResults.BVBFV.ResidualSpace.IsBFVOperator.boundaryOperator_boundaryOperator`: the boundary
  operator squares to zero on functionals that also depend on residual fields.
* `FieldTheoryResults.BVBFV.ResidualSpace.IsBFVOperator.coordinateMaster_coordinateMaster`: then the operator
  of the master equation squares to zero.
* `FieldTheoryResults.BVBFV.ResidualSpace.IsChangeOfData.coordinateMaster_eq_zero`: and changes of data carry
  solutions of the master equation to solutions.
* `FieldTheoryResults.BVBFV.ResidualSpace.isBFVOperator_bf`
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV.ResidualSpace

open _root_.BVBFV StatementNotions.BVBFV QuantisationTheory.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} {V : BFLikeTheory n P.M (1 : ι → ℤ)}
  (W : ResidualSpace P)

variable [Fintype ι]

/-- **The boundary operator has degree one.** -/
theorem hasDegree_boundaryOperator (hn : n ≠ 0) {ρ : Type} [Fintype ρ] {deg : ρ → ℕ}
    {F : List (compositeSpace n P.N ι ρ P.aPart deg).Point → StateRing}
    (hF : F ∈ formalFunctions (compositeSpace n P.N ι ρ P.aPart deg) StateRing) {m : ℤ}
    (hm : HasDegree m F) : HasDegree (m + 1) (W.boundaryOperator V F) := fun l hl =>
  PowerSeries.ext fun j => by
    have h₁ := hasDegree_derivation (boundaryMap (ι := ι) (coordinateData P deg W.propagator)
      P.isClopen_aPart) hm l fun hc => hl (hc.trans (sub_neg_eq_add m 1))
    have h₂ := hasDegree_collapseField (isOddKernel_operatorKernel V.toInteraction
      (coordinateData P deg W.propagator) hn P.boundaryOrientation j hF) hm l hl
    rw [W.boundaryOperator_eq_of_mem V hF 0 0, map_zero]
    refine (agreeUpTo_boundaryOperator (coordinateData P deg W.propagator) P.isClopen_aPart
      V.toInteraction hn P.boundaryOrientation j F l j le_rfl).trans ?_
    rw [h₁, h₂]
    simp

variable [DecidableEq ι]

/-- **The boundary operator is the quantum BFV operator** of a unimodular theory whose hidden faces
contribute zero. -/
theorem isBFVOperator_boundaryOperator (hn : n ≠ 0) (hV : V.toInteraction.IsUnimodular)
    (h : HiddenFacesVanish V.toInteraction W.gaugeData) :
    W.IsBFVOperator V (W.boundaryOperator V) := by
  have hcme := V.satisfiesCME_toInteraction
  have e : ∀ F ∈ boundaryFunctionals n P.N ι Empty P.aPart Empty.elim StateRing,
      W.boundaryOperator V F = _root_.BVBFV.boundaryOperator V.toInteraction (boundaryFieldData W)
        P.boundaryOrientation F := fun F hF => W.boundaryOperator_eq_of_mem V (ρ := Empty) hF.1 _ _
  have hmem : ∀ F ∈ boundaryFunctionals n P.N ι Empty P.aPart Empty.elim StateRing,
      W.boundaryOperator V F ∈ boundaryFunctionals n P.N ι Empty P.aPart Empty.elim StateRing :=
    fun F hF => by
      have h₁ := isSymmetricFunctional_boundaryOperator W hn hcme hV h ⟨hF.1, hF.2⟩
      rw [e F hF]
      exact ⟨h₁.1, h₁.2⟩
  refine ⟨fun F _ => rfl, fun F hF F' hF' z => boundaryOperator_smul_add hn z hF.1 hF'.1,
    fun F hF => ⟨hmem F hF, ?_⟩, fun F hF m hm => W.hasDegree_boundaryOperator hn hF.1 hm⟩
  rw [e _ (hmem F hF), e F hF]
  exact boundaryOperator_boundaryOperator_residualSpace_eq_zero W hn hcme hV h hF.1 hF.2

omit [DecidableEq ι] in
/-- **The Laplacian of the residual fields anticommutes with the boundary operator.** -/
theorem boundaryOperator_residualLaplacian (hn : n ≠ 0) (V : Interaction n P.M ι)
    {G : GaugeData n P.M P.N} (hA : IsClopen G.aPart)
    {F : List (G.variables ι).Point → StateRing}
    (hF : F ∈ formalFunctionals (G.variables ι) StateRing) :
    _root_.BVBFV.boundaryOperator V G P.boundaryOrientation (residualLaplacian G F) +
      residualLaplacian G (_root_.BVBFV.boundaryOperator V G P.boundaryOrientation F) = 0 :=
  funext fun l => PowerSeries.ext fun K => by
    have h₁ := fun f m => agreeUpTo_boundaryOperator G hA V hn P.boundaryOrientation K f m
    have h₂ := congrArg (PowerSeries.coeff K)
      (truncatedOperator_residualLaplacian V hA P.boundaryOrientation K hn hF l)
    rw [map_add] at h₂
    rw [Pi.add_apply, map_add, h₁ _ l K le_rfl, agreeUpTo_residualLaplacian (h₁ F) l K le_rfl]
    exact h₂

section Square

variable {W} {ρ : Type} [Fintype ρ] {deg : ρ → ℕ}
  {Ω : (List (compositeSpace n P.N ι Empty P.aPart Empty.elim).Point → StateRing) →
    List (compositeSpace n P.N ι Empty P.aPart Empty.elim).Point → StateRing}
  {F : List (compositeSpace n P.N ι ρ P.aPart deg).Point → StateRing}

omit [DecidableEq ι] in
/-- **The boundary operator squares to zero on functionals of residual and boundary fields** if
there is a quantum BFV operator. -/
theorem IsBFVOperator.boundaryOperator_boundaryOperator (hn : n ≠ 0) (h : W.IsBFVOperator V Ω)
    (hF : F ∈ boundaryFunctionals n P.N ι ρ P.aPart deg StateRing) :
    W.boundaryOperator V F ∈ boundaryFunctionals n P.N ι ρ P.aPart deg StateRing ∧
      W.boundaryOperator V (W.boundaryOperator V F) = 0 := by
  set G := coordinateData P deg W.propagator
  set oN := P.boundaryOrientation
  have hA := P.isClopen_aPart
  have e : ∀ {f}, IsSymmetricFunctional (G := G.boundaryData G.eta) f →
      _root_.BVBFV.boundaryOperator V.toInteraction (G.boundaryData G.eta) oN f = Ω f := fun hf =>
    (W.boundaryOperator_eq_of_mem V (ρ := Empty) hf.1 _ _).symm.trans
      (h.1 _ ⟨hf.1, hf.2⟩).symm
  have hΩ : ∀ {f}, IsSymmetricFunctional (G := G.boundaryData G.eta) f →
      IsSymmetricFunctional (G := G.boundaryData G.eta)
        (_root_.BVBFV.boundaryOperator V.toInteraction (G.boundaryData G.eta) oN f) := fun hf => by
    have h₁ := (h.2.2.1 _ ⟨hf.1, hf.2⟩).1
    rw [e hf]
    exact ⟨h₁.1, h₁.2⟩
  have hG : IsSymmetricFunctional (G := G) F := ⟨hF.1, hF.2⟩
  have hB := isSymmetricFunctional_boundaryOperator_of_boundaryData hΩ hn hA hG
  have e' := fun {f} (hf : f ∈ formalFunctions (G.variables ι) StateRing) =>
    (funext fun l => boundaryOperator_eq_extend_eta G hA V.toInteraction oN G.eta hn hf l :
      _root_.BVBFV.boundaryOperator V.toInteraction G oN f = extendToResidual G G.eta
        (_root_.BVBFV.boundaryOperator V.toInteraction (G.boundaryData G.eta) oN) f)
  rw [W.boundaryOperator_eq_of_mem V hF.1 0 0]
  refine ⟨⟨hB.1, hB.2⟩, ?_⟩
  rw [W.boundaryOperator_eq_of_mem V hB.1 0 0, e' hB.1, e' hF.1, extendToResidual_extendToResidual]
  refine funext fun l => mul_eq_zero_of_right _ ?_
  have hf := isSymmetricFunctional_comp_withResidualTail hG l
  exact congrFun ((e (hΩ hf)).trans ((congrArg Ω (e hf)).trans (h.2.2.1 _ ⟨hf.1, hf.2⟩).2)) _

end Square

omit [DecidableEq ι] in
/-- **The operator of the master equation squares to zero** if there is a quantum BFV operator. -/
theorem IsBFVOperator.coordinateMaster_coordinateMaster (hn : n ≠ 0)
    {Ω : (List (compositeSpace n P.N ι Empty P.aPart Empty.elim).Point → StateRing) →
      List (compositeSpace n P.N ι Empty P.aPart Empty.elim).Point → StateRing}
    (h : W.IsBFVOperator V Ω) {ρ : Type} [Fintype ρ] {deg : ρ → ℕ}
    {F : List (compositeSpace n P.N ι ρ P.aPart deg).Point → StateRing}
    (hF : F ∈ boundaryFunctionals n P.N ι ρ P.aPart deg StateRing) :
    W.coordinateMaster V (W.coordinateMaster V F) = 0 := by
  set G := coordinateData P deg W.propagator
  have hA := P.isClopen_aPart
  obtain ⟨hB, hsq⟩ := h.boundaryOperator_boundaryOperator hn hF
  have hM := coordinateMaster_mem hn (fun F hF => h.1 F hF ▸ (h.2.2.1 F hF).1) hF
  rw [W.coordinateMaster_eq_of_mem V hM.1, W.coordinateMaster_eq_of_mem V hF.1]
  rw [W.boundaryOperator_eq_of_mem V hB.1 0 0, W.boundaryOperator_eq_of_mem V hF.1 0 0] at hsq
  have hΔ := residualLaplacian_residualLaplacian (G := G) hF.1
  have hanti := boundaryOperator_residualLaplacian hn V.toInteraction hA (G := G) hF.1
  set a := constantCoefficient 1 2
  set B := _root_.BVBFV.boundaryOperator V.toInteraction G P.boundaryOrientation
  have e₁ : _root_.BVBFV.masterOperator V.toInteraction G P.boundaryOrientation
      (residualLaplacian G F) = B (residualLaplacian G F) := by
    refine (congrArg (· + _) (funext fun l => ?_)).trans (zero_add _)
    exact mul_eq_zero_of_right _ (congrFun hΔ l)
  have e₂ : _root_.BVBFV.masterOperator V.toInteraction G P.boundaryOrientation (B F) =
      a • residualLaplacian G (B F) := (congrArg (_ + ·) hsq).trans (add_zero _)
  refine (StatementNotions.BVBFV.masterOperator_add (G := G) hn hA (a • residualLaplacian G F)
    (B F)).trans ?_
  rw [StateScaling.masterOperator_smul, e₁, e₂, ← smul_add]
  exact (congrArg (a • ·) hanti).trans (smul_zero a)

omit [DecidableEq ι] in
variable {W} in
/-- **A change of data carries solutions of the master equation to solutions**, if there is a
quantum BFV operator for the new gauge fixing. -/
theorem IsChangeOfData.coordinateMaster_eq_zero (hn : n ≠ 0) {W' : ResidualSpace P}
    {u Ω : (List (compositeSpace n P.N ι Empty P.aPart Empty.elim).Point → StateRing) →
      List (compositeSpace n P.N ι Empty P.aPart Empty.elim).Point → StateRing}
    {ρ : Type} [Fintype ρ] {deg : ρ → ℕ}
    {Ψ Ψ' : List (compositeSpace n P.N ι ρ P.aPart deg).Point → StateRing}
    (h : W.IsChangeOfData V W' u Ψ Ψ') (hΩ : W'.IsBFVOperator V Ω) {m : ℤ} (hm : HasDegree m Ψ)
    (h₀ : W.coordinateMaster V Ψ = 0) : W'.coordinateMaster V Ψ' = 0 := by
  obtain ⟨hΨ, ξ, hξ, -, e⟩ := h.2.2.2.2.2
  have hM : W'.coordinateMaster V ξ ∈ boundaryFunctionals n P.N ι ρ P.aPart deg StateRing :=
    coordinateMaster_mem hn (fun F hF => hΩ.1 F hF ▸ (hΩ.2.2.1 F hF).1) hξ
  have h₁ := h.onBoundaryFields_coordinateMaster hn hΨ hm (h₀ ▸ zero_mem _)
  have h₂ := h.onBoundaryFields_add (deg' := deg) (zero_mem _) (zero_mem _)
  rw [add_zero, left_eq_add] at h₂
  rw [h₀, h₂] at h₁
  refine (congrArg (W'.coordinateMaster V) e).trans
    ((coordinateMaster_add hn (h.onBoundaryFields_mem hΨ).1 hM.1).trans ?_)
  rw [← h₁, hΩ.coordinateMaster_coordinateMaster W' hn hξ, add_zero]

/-- **The boundary operator of BF theory** of a unimodular Lie algebra is its quantum BFV
operator. -/
theorem isBFVOperator_bf {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] (b : Module.Basis ι ℝ 𝔤)
    (htr : ∀ x : 𝔤, LinearMap.trace ℝ 𝔤 (LieAlgebra.ad ℝ 𝔤 x) = 0) (hn : n ≠ 0) :
    W.IsBFVOperator (BFLikeTheory.bf n P.M b) (W.boundaryOperator (BFLikeTheory.bf n P.M b)) :=
  W.isBFVOperator_boundaryOperator hn (isUnimodular_bf b htr)
    (hiddenFacesVanish_bf W.smooth_propagator b)

end FieldTheoryResults.BVBFV.ResidualSpace
