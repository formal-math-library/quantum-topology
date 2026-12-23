/-
Laws of changes of data for states of BF-like theories.
-/
import Canon.FieldTheory.BVBFV.LieTheory
import Canon.Lemmas.FieldTheory.BVBFV.Equivalence.Degree
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.ConjugationExtension
import Canon.Lemmas.FurtherNotions.BVBFVTests.ConjugationEquiv
import Canon.Lemmas.FieldTheoryResults.BVBFV.Collapse.Operator
import Canon.FieldTheoryResults.BVBFV.ChangeOfData

/-!
# Laws of changes of data

An operator `u` on functionals of boundary fields that relates the states of two gauge fixings acts
as `u ⊗ 1` on the functionals of all fields, where it intertwines the operators `ħ² Δ + Ω` of the
master equation.  So changes of data compose, and they have inverses.

## Main results

* `FieldTheoryResults.BVBFV.onBoundaryFields_id`, `FieldTheoryResults.BVBFV.onBoundaryFields_onBoundaryFields`:
  `u ↦ u ⊗ 1` respects the identity and composition.
* `FieldTheoryResults.BVBFV.ResidualSpace.coordinateMaster`: the operator `ħ² Δ + Ω` on functionals of residual
  fields with any coordinates.
* `FieldTheoryResults.BVBFV.ResidualSpace.IsChangeOfData.onBoundaryFields_coordinateMaster`: `u ⊗ 1` carries
  the one operator of the master equation to the other.
* `FieldTheoryResults.BVBFV.ResidualSpace.IsChangeOfData.refl`,
  `FieldTheoryResults.BVBFV.ResidualSpace.IsChangeOfData.trans`,
  `FieldTheoryResults.BVBFV.ResidualSpace.IsChangeOfData.exists_symm`
* `FieldTheoryResults.BVBFV.ResidualSpace.isChangeOfData_of_isBoundaryConjugation`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV StatementNotions.BVBFV QuantisationTheory.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {ι ρ : Type} [Fintype ρ] {deg : ρ → ℕ}

/-- Gauge-fixing data with the residual coordinates `ρ` and the propagator `η`, without forms for
the residual fields. -/
abbrev coordinateData (P : PolarisedManifold n) (deg : ρ → ℕ) (η : P.PairForm n) :
    GaugeData n P.M P.N where
  incl := P.incl
  aPart := P.aPart
  Res := ρ
  deg := deg
  chi := 0
  chiDual := 0
  eta := η

/-- The functionals on which boundary operators act are the symmetric ones. -/
theorem mem_boundaryFunctionals_iff (η : P.PairForm n)
    {F : List (compositeSpace n P.N ι ρ P.aPart deg).Point → StateRing} :
    F ∈ boundaryFunctionals n P.N ι ρ P.aPart deg StateRing ↔
      IsSymmetricFunctional (G := coordinateData P deg η) F :=
  ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

-- the matchers of the two definitions agree only by unfolding
set_option smartUnfolding false in
/-- The two extensions `u ⊗ 1` agree. -/
theorem onBoundaryFields_eq (η η' : P.PairForm n)
    (u : (List (compositeSpace n P.N ι Empty P.aPart Empty.elim).Point → StateRing) →
      List (compositeSpace n P.N ι Empty P.aPart Empty.elim).Point → StateRing)
    (F : List (compositeSpace n P.N ι ρ P.aPart deg).Point → StateRing) :
    onBoundaryFields u F = extendToResidual (coordinateData P deg η) η' u F :=
  rfl

/-- The operator `1 ⊗ 1` is the identity. -/
theorem onBoundaryFields_id {F : List (compositeSpace n P.N ι ρ P.aPart deg).Point → StateRing}
    (hF : F ∈ formalFunctions (compositeSpace n P.N ι ρ P.aPart deg) StateRing) :
    onBoundaryFields id F = F := by
  funext l
  rw [onBoundaryFields_eq (P := P) 0 0]
  refine Eq.trans ?_ (apply_eq_sortingSign_mul_filter hF
    (fun x => (boundaryPart? (coordinateData P deg 0) 0 x).isSome) l).symm
  show _ * F (_ ++ _) = _
  rw [map_boundaryInclusion_filterMap]
  simp

/-- Extensions of operators compose. -/
theorem onBoundaryFields_onBoundaryFields
    (u u' : (List (compositeSpace n P.N ι Empty P.aPart Empty.elim).Point → StateRing) →
      List (compositeSpace n P.N ι Empty P.aPart Empty.elim).Point → StateRing)
    (F : List (compositeSpace n P.N ι ρ P.aPart deg).Point → StateRing) :
    onBoundaryFields u' (onBoundaryFields u F) = onBoundaryFields (u' ∘ u) F := by
  rw [onBoundaryFields_eq (P := P) 0 0, onBoundaryFields_eq (P := P) 0 0,
    onBoundaryFields_eq (P := P) 0 0]
  exact extendToResidual_extendToResidual (G := coordinateData P deg 0) u u' F

/-- The extension of an operator only depends on its values on the functionals of boundary fields
on which boundary operators act. -/
theorem onBoundaryFields_congr
    {u u' : (List (compositeSpace n P.N ι Empty P.aPart Empty.elim).Point → StateRing) →
      List (compositeSpace n P.N ι Empty P.aPart Empty.elim).Point → StateRing}
    (h : ∀ F ∈ boundaryFunctionals n P.N ι Empty P.aPart Empty.elim StateRing, u F = u' F)
    {F : List (compositeSpace n P.N ι ρ P.aPart deg).Point → StateRing}
    (hF : F ∈ boundaryFunctionals n P.N ι ρ P.aPart deg StateRing) :
    onBoundaryFields u F = onBoundaryFields u' F := by
  rw [onBoundaryFields_eq (P := P) 0 0, onBoundaryFields_eq (P := P) 0 0]
  exact funext fun l => congrArg (_ * ·) (congrFun (h _ (isSymmetricFunctional_comp_withResidualTail
    (G := coordinateData P deg 0) ⟨hF.1, hF.2⟩ l)) _)

namespace ResidualSpace

variable {V : BFLikeTheory n P.M (1 : ι → ℤ)} {W W' W'' : ResidualSpace P}

variable [Fintype ι]

/-- The boundary operator of a formal function in terms of the faces of configuration spaces. -/
theorem boundaryOperator_eq_of_mem (W : ResidualSpace P) (V : BFLikeTheory n P.M (1 : ι → ℤ))
    {F : List (compositeSpace n P.N ι ρ P.aPart deg).Point → StateRing}
    (hF : F ∈ formalFunctions (compositeSpace n P.N ι ρ P.aPart deg) StateRing) (chi chiDual) :
    W.boundaryOperator V F = _root_.BVBFV.boundaryOperator V.toInteraction
      (W.dataWith chi chiDual) P.boundaryOrientation F :=
  boundaryOperator_eq hF.2.1

/-- The boundary operator is linear. -/
theorem boundaryOperator_smul_add (hn : n ≠ 0) (z : StateRing)
    {F F' : List (compositeSpace n P.N ι ρ P.aPart deg).Point → StateRing}
    (hF : F ∈ formalFunctions (compositeSpace n P.N ι ρ P.aPart deg) StateRing)
    (hF' : F' ∈ formalFunctions (compositeSpace n P.N ι ρ P.aPart deg) StateRing) :
    W.boundaryOperator V (z • F + F') = z • W.boundaryOperator V F + W.boundaryOperator V F' := by
  have hz := Submodule.smul_mem _ z hF
  rw [W.boundaryOperator_eq_of_mem V (add_mem hz hF') 0 0, W.boundaryOperator_eq_of_mem V hF 0 0,
    W.boundaryOperator_eq_of_mem V hF' 0 0]
  have h := StatementNotions.BVBFV.boundaryOperator_add (V := V.toInteraction)
    (oN := P.boundaryOrientation) (G := coordinateData P deg W.propagator) hn P.isClopen_aPart
    (z • F) F'
  rwa [StateScaling.boundaryOperator_smul] at h

/-- The operator `ħ² Δ + Ω` for the propagator of `W` on functionals of residual fields with any
coordinates.  In those of `W` it is `W.masterOperator V`. -/
abbrev coordinateMaster (W : ResidualSpace P) (V : BFLikeTheory n P.M (1 : ι → ℤ))
    (F : List (compositeSpace n P.N ι ρ P.aPart deg).Point → StateRing) :
    List (compositeSpace n P.N ι ρ P.aPart deg).Point → StateRing :=
  (fun l => hbarPower 1 2 * coordinateLaplacian F l) + W.boundaryOperator V F

/-- The operator of the master equation in terms of the faces. -/
theorem coordinateMaster_eq_of_mem (W : ResidualSpace P) (V : BFLikeTheory n P.M (1 : ι → ℤ))
    {F : List (compositeSpace n P.N ι ρ P.aPart deg).Point → StateRing}
    (hF : F ∈ formalFunctions (compositeSpace n P.N ι ρ P.aPart deg) StateRing) :
    W.coordinateMaster V F = _root_.BVBFV.masterOperator V.toInteraction
      (coordinateData P deg W.propagator) P.boundaryOrientation F :=
  congrArg (_ + ·) (W.boundaryOperator_eq_of_mem V hF 0 0)

/-- The operator `ħ² Δ + Ω` is additive. -/
theorem coordinateMaster_add (hn : n ≠ 0)
    {F F' : List (compositeSpace n P.N ι ρ P.aPart deg).Point → StateRing}
    (hF : F ∈ formalFunctions (compositeSpace n P.N ι ρ P.aPart deg) StateRing)
    (hF' : F' ∈ formalFunctions (compositeSpace n P.N ι ρ P.aPart deg) StateRing) :
    W.coordinateMaster V (F + F') = W.coordinateMaster V F + W.coordinateMaster V F' := by
  rw [W.coordinateMaster_eq_of_mem V (add_mem hF hF'), W.coordinateMaster_eq_of_mem V hF,
    W.coordinateMaster_eq_of_mem V hF']
  exact StatementNotions.BVBFV.masterOperator_add (G := coordinateData P deg W.propagator) hn
    P.isClopen_aPart F F'

/-- The operator `ħ² Δ + Ω` commutes with constants. -/
theorem coordinateMaster_smul (z : StateRing)
    {F : List (compositeSpace n P.N ι ρ P.aPart deg).Point → StateRing}
    (hF : F ∈ formalFunctions (compositeSpace n P.N ι ρ P.aPart deg) StateRing) :
    W.coordinateMaster V (z • F) = z • W.coordinateMaster V F := by
  rw [W.coordinateMaster_eq_of_mem V (Submodule.smul_mem _ z hF), W.coordinateMaster_eq_of_mem V hF]
  exact StateScaling.masterOperator_smul (G := coordinateData P deg W.propagator) z F

/-- The operator `ħ² Δ + Ω` takes zero to zero. -/
theorem coordinateMaster_zero :
    W.coordinateMaster V (0 : List (compositeSpace n P.N ι ρ P.aPart deg).Point → StateRing) = 0 := by
  have h := coordinateMaster_smul (W := W) (V := V) (0 : StateRing)
    (zero_mem (formalFunctions (compositeSpace n P.N ι ρ P.aPart deg) StateRing))
  rwa [zero_smul, zero_smul] at h

/-- The operator `ħ² Δ + Ω` keeps the functionals of all fields if `Ω` keeps those of boundary
fields. -/
theorem coordinateMaster_mem (hn : n ≠ 0)
    (hΩ : ∀ F ∈ boundaryFunctionals n P.N ι Empty P.aPart Empty.elim StateRing,
      W.boundaryOperator V F ∈ boundaryFunctionals n P.N ι Empty P.aPart Empty.elim StateRing)
    {F : List (compositeSpace n P.N ι ρ P.aPart deg).Point → StateRing}
    (hF : F ∈ boundaryFunctionals n P.N ι ρ P.aPart deg StateRing) :
    W.coordinateMaster V F ∈ boundaryFunctionals n P.N ι ρ P.aPart deg StateRing := by
  rw [W.coordinateMaster_eq_of_mem V hF.1]
  have := isSymmetricFunctional_masterOperator_of_boundaryData (G := coordinateData P deg 0)
    (η := W.propagator) (V := V.toInteraction) (oN := P.boundaryOrientation) (fun {f} hf => by
      have h₁ := hΩ f ⟨hf.1, hf.2⟩
      rw [W.boundaryOperator_eq_of_mem V (ρ := Empty) (deg := Empty.elim) (F := f) hf.1
        (fun r => r.elim) (fun r => r.elim)] at h₁
      exact ⟨h₁.1, h₁.2⟩) hn P.isClopen_aPart ⟨hF.1, hF.2⟩
  exact ⟨this.1, this.2⟩

namespace IsChangeOfData

/-- **The identity is a change of data.** -/
theorem refl (W : ResidualSpace P) (V : BFLikeTheory n P.M (1 : ι → ℤ))
    {Ψ : List (compositeSpace n P.N ι ρ P.aPart deg).Point → StateRing}
    (hΨ : Ψ ∈ boundaryFunctionals n P.N ι ρ P.aPart deg StateRing) :
    W.IsChangeOfData V W id Ψ Ψ :=
  ⟨Set.bijOn_id _, fun _ _ _ _ _ => rfl, fun _ _ _ => Iff.rfl, fun _ _ _ => rfl,
    fun _ _ => rfl, hΨ, 0, zero_mem _, fun _ _ => rfl, by
    rw [onBoundaryFields_id hΨ.1]
    exact ((congrArg (Ψ + ·) coordinateMaster_zero).trans (add_zero Ψ)).symm⟩

variable {u : (List (compositeSpace n P.N ι Empty P.aPart Empty.elim).Point → StateRing) →
    List (compositeSpace n P.N ι Empty P.aPart Empty.elim).Point → StateRing}
  {Ψ Ψ' : List (compositeSpace n P.N ι ρ P.aPart deg).Point → StateRing}
  (h : W.IsChangeOfData V W' u Ψ Ψ')
  {σ : Type} [Fintype σ] {deg' : σ → ℕ}
  {F F' : List (compositeSpace n P.N ι σ P.aPart deg').Point → StateRing}

include h

/-- The operator is additive. -/
theorem map_add {F F' : List (compositeSpace n P.N ι Empty P.aPart Empty.elim).Point → StateRing}
    (hF : F ∈ boundaryFunctionals n P.N ι Empty P.aPart Empty.elim StateRing)
    (hF' : F' ∈ boundaryFunctionals n P.N ι Empty P.aPart Empty.elim StateRing) :
    u (F + F') = u F + u F' := by
  have h₁ := h.2.1 F hF F' hF' 1
  rwa [one_smul, one_smul] at h₁

/-- The operator commutes with constants. -/
theorem map_smul (z : StateRing)
    {F : List (compositeSpace n P.N ι Empty P.aPart Empty.elim).Point → StateRing}
    (hF : F ∈ boundaryFunctionals n P.N ι Empty P.aPart Empty.elim StateRing) :
    u (z • F) = z • u F := by
  have h₀ := h.map_add (zero_mem _) (zero_mem _)
  have h₁ := h.2.1 F hF 0 (zero_mem _) z
  rw [add_zero, left_eq_add] at h₀
  rwa [add_zero, h₀, add_zero] at h₁

/-- The operator is a linear operator on the symmetric functionals. -/
theorem isFunctionalOperator (η : P.PairForm n) :
    IsFunctionalOperator (coordinateData P deg' η) u where
  map_symmetric hF := h.1.mapsTo ⟨hF.1, hF.2⟩
  map_add hF hF' := h.map_add ⟨hF.1, hF.2⟩ ⟨hF'.1, hF'.2⟩
  map_smul z _ hF := h.map_smul z ⟨hF.1, hF.2⟩

/-- The operator `u ⊗ 1` keeps the functionals of all fields on which boundary operators act. -/
theorem onBoundaryFields_mem (hF : F ∈ boundaryFunctionals n P.N ι σ P.aPart deg' StateRing) :
    onBoundaryFields u F ∈ boundaryFunctionals n P.N ι σ P.aPart deg' StateRing := by
  rw [onBoundaryFields_eq (P := P) 0 0]
  exact (h.isFunctionalOperator 0).isSymmetricFunctional ⟨hF.1, hF.2⟩

/-- The operator `u ⊗ 1` is additive. -/
theorem onBoundaryFields_add (hF : F ∈ boundaryFunctionals n P.N ι σ P.aPart deg' StateRing)
    (hF' : F' ∈ boundaryFunctionals n P.N ι σ P.aPart deg' StateRing) :
    onBoundaryFields u (F + F') = onBoundaryFields u F + onBoundaryFields u F' := by
  rw [onBoundaryFields_eq (P := P) 0 0, onBoundaryFields_eq (P := P) 0 0,
    onBoundaryFields_eq (P := P) 0 0]
  exact (h.isFunctionalOperator 0).extendToResidual_add (G := coordinateData P deg' 0)
    ⟨hF.1, hF.2⟩ ⟨hF'.1, hF'.2⟩

/-- The operator `u ⊗ 1` keeps degrees. -/
theorem hasDegree_onBoundaryFields
    (hF : F ∈ boundaryFunctionals n P.N ι σ P.aPart deg' StateRing) {m : ℤ} (hm : HasDegree m F) :
    HasDegree m (onBoundaryFields u F) := by
  rw [onBoundaryFields_eq (P := P) 0 0]
  exact IsFunctionalOperator.hasDegree (G := coordinateData P deg' 0)
    (fun hF m => (h.2.2.1 _ ⟨hF.1, hF.2⟩ m).2) ⟨hF.1, hF.2⟩ hm

/-- **The operator `u ⊗ 1` carries the one operator of the master equation to the other.** -/
theorem onBoundaryFields_coordinateMaster (hn : n ≠ 0)
    (hF : F ∈ boundaryFunctionals n P.N ι σ P.aPart deg' StateRing) {m : ℤ} (hm : HasDegree m F)
    (hM : W.coordinateMaster V F ∈ boundaryFunctionals n P.N ι σ P.aPart deg' StateRing) :
    onBoundaryFields u (W.coordinateMaster V F) = W'.coordinateMaster V (onBoundaryFields u F) := by
  rw [W'.coordinateMaster_eq_of_mem V (h.onBoundaryFields_mem hF).1]
  rw [W.coordinateMaster_eq_of_mem V hF.1] at hM ⊢
  rw [onBoundaryFields_eq (P := P) 0 0, onBoundaryFields_eq (P := P) 0 0]
  exact (h.isFunctionalOperator 0).extendToResidual_masterOperator
    (G := coordinateData P deg' 0) (η := W.propagator) (η' := W'.propagator)
    (fun hF m => (h.2.2.1 _ ⟨hF.1, hF.2⟩ m).2)
    (fun {f} hf => (congrArg u (W.boundaryOperator_eq_of_mem V (ρ := Empty) hf.1 _ _).symm).trans
      ((h.2.2.2.2.1 f ⟨hf.1, hf.2⟩).trans
        (W'.boundaryOperator_eq_of_mem V (ρ := Empty) (h.1.mapsTo ⟨hf.1, hf.2⟩).1 _ _)))
    hn P.isClopen_aPart ⟨hF.1, hF.2⟩ hm ⟨hM.1, hM.2⟩

/-- The boundary operator of the new gauge fixing keeps its functionals if the old one does. -/
theorem boundaryOperator_mem
    (hΩ : ∀ F ∈ boundaryFunctionals n P.N ι Empty P.aPart Empty.elim StateRing,
      W.boundaryOperator V F ∈ boundaryFunctionals n P.N ι Empty P.aPart Empty.elim StateRing)
    {F : List (compositeSpace n P.N ι Empty P.aPart Empty.elim).Point → StateRing}
    (hF : F ∈ boundaryFunctionals n P.N ι Empty P.aPart Empty.elim StateRing) :
    W'.boundaryOperator V F ∈ boundaryFunctionals n P.N ι Empty P.aPart Empty.elim StateRing := by
  obtain ⟨F', hF', rfl⟩ := h.1.surjOn hF
  rw [← h.2.2.2.2.1 F' hF']
  exact h.1.mapsTo (hΩ F' hF')

/-- The new state is a functional on which boundary operators act if the exact term is. -/
theorem mem_iff {ξ : List (compositeSpace n P.N ι ρ P.aPart deg).Point → StateRing}
    (hξ : Ψ' = onBoundaryFields u Ψ + W'.coordinateMaster V ξ) :
    Ψ' ∈ boundaryFunctionals n P.N ι ρ P.aPart deg StateRing ↔
      W'.coordinateMaster V ξ ∈ boundaryFunctionals n P.N ι ρ P.aPart deg StateRing := by
  have hu := h.onBoundaryFields_mem h.2.2.2.2.2.1
  rw [hξ]
  exact ⟨fun hm => by simpa using sub_mem hm hu, add_mem hu⟩

/-- **Changes of data compose.** -/
theorem trans (hn : n ≠ 0)
    {u' : (List (compositeSpace n P.N ι Empty P.aPart Empty.elim).Point → StateRing) →
      List (compositeSpace n P.N ι Empty P.aPart Empty.elim).Point → StateRing}
    {Ψ'' : List (compositeSpace n P.N ι ρ P.aPart deg).Point → StateRing}
    (h' : W'.IsChangeOfData V W'' u' Ψ' Ψ'') : W.IsChangeOfData V W'' (u' ∘ u) Ψ Ψ'' := by
  obtain ⟨hΨ, ξ, hξ, hm, e⟩ := h.2.2.2.2.2
  obtain ⟨hΨ', ξ', hξ', hm', e'⟩ := h'.2.2.2.2.2
  have hM := (h.mem_iff e).1 hΨ'
  have hu' := h'.onBoundaryFields_mem hξ
  refine ⟨h'.1.comp h.1, fun F hF F' hF' z => ?_, fun F hF m => ?_, fun F hF l => ?_,
    fun F hF => ?_, hΨ, onBoundaryFields u' ξ + ξ', add_mem hu' hξ',
    (h'.hasDegree_onBoundaryFields hξ hm).add hm', ?_⟩
  · exact (congrArg u' (h.2.1 F hF F' hF' z)).trans
      (h'.2.1 _ (h.1.mapsTo hF) _ (h.1.mapsTo hF') z)
  · exact (h'.2.2.1 _ (h.1.mapsTo hF) m).trans (h.2.2.1 F hF m)
  · exact (h'.2.2.2.1 _ (h.1.mapsTo hF) l).trans (h.2.2.2.1 F hF l)
  · exact (congrArg u' (h.2.2.2.2.1 F hF)).trans (h'.2.2.2.2.1 _ (h.1.mapsTo hF))
  · refine e'.trans (Eq.trans ?_
      (congrArg (_ + ·) (coordinateMaster_add hn hu'.1 hξ'.1)).symm)
    rw [e, h'.onBoundaryFields_add (h.onBoundaryFields_mem hΨ) hM,
      h'.onBoundaryFields_coordinateMaster hn hξ hm hM, onBoundaryFields_onBoundaryFields,
      add_assoc]

open Classical in
/-- **Changes of data have inverses**, if the boundary operator keeps its functionals. -/
theorem exists_symm (hn : n ≠ 0)
    (hΩ : ∀ F ∈ boundaryFunctionals n P.N ι Empty P.aPart Empty.elim StateRing,
      W.boundaryOperator V F ∈ boundaryFunctionals n P.N ι Empty P.aPart Empty.elim StateRing) :
    ∃ v, (∀ F ∈ boundaryFunctionals n P.N ι Empty P.aPart Empty.elim StateRing, v (u F) = F) ∧
      (∀ F ∉ boundaryFunctionals n P.N ι Empty P.aPart Empty.elim StateRing, v F = F) ∧
      W'.IsChangeOfData V W v Ψ' Ψ := by
  set H := boundaryFunctionals n P.N ι Empty P.aPart Empty.elim StateRing
  let v := fun F => if F ∈ H then Function.invFunOn u H F else F
  have hinv : Set.InvOn v u H H := by
    have h₁ := h.1.invOn_invFunOn
    exact ⟨fun F hF => (if_pos (h.1.mapsTo hF)).trans (h₁.1 hF),
      fun F hF => (congrArg u (if_pos hF)).trans (h₁.2 hF)⟩
  have hv := h.1.symm hinv.symm
  have hlin : ∀ F ∈ H, ∀ F' ∈ H, ∀ z : StateRing, v (z • F + F') = z • v F + v F' :=
    fun F hF F' hF' z => h.1.injOn (hv.mapsTo (add_mem (H.smul_mem z hF) hF'))
      (add_mem (H.smul_mem z (hv.mapsTo hF)) (hv.mapsTo hF')) (by
        rw [h.2.1 _ (hv.mapsTo hF) _ (hv.mapsTo hF'), hinv.2 hF, hinv.2 hF',
          hinv.2 (add_mem (H.smul_mem z hF) hF')])
  have hdeg : ∀ F ∈ H, ∀ m, HasDegree m (v F) ↔ HasDegree m F := fun F hF m => by
    rw [← h.2.2.1 _ (hv.mapsTo hF), hinv.2 hF]
  have hcoeff : ∀ F ∈ H, ∀ l, (v F l).constantCoeff = (F l).constantCoeff := fun F hF l => by
    rw [← h.2.2.2.1 _ (hv.mapsTo hF), hinv.2 hF]
  have hΩv : ∀ F ∈ H, v (W'.boundaryOperator V F) = W.boundaryOperator V (v F) := fun F hF => by
    have h₁ := h.2.2.2.2.1 _ (hv.mapsTo hF)
    rw [hinv.2 hF] at h₁
    rw [← h₁, hinv.1 (hΩ _ (hv.mapsTo hF))]
  obtain ⟨hΨ, ξ, hξ, hm, e⟩ := h.2.2.2.2.2
  have hu := h.onBoundaryFields_mem hΨ
  have hM : W'.coordinateMaster V ξ ∈ boundaryFunctionals n P.N ι ρ P.aPart deg StateRing :=
    coordinateMaster_mem hn (fun F hF => h.boundaryOperator_mem hΩ hF) hξ
  have h₀ : W'.IsChangeOfData V W v Ψ (onBoundaryFields v Ψ + W.coordinateMaster V 0) :=
    ⟨hv, hlin, hdeg, hcoeff, hΩv, hΨ, 0, zero_mem _, fun _ _ => rfl, rfl⟩
  have hvξ := h₀.onBoundaryFields_mem hξ
  refine ⟨v, fun F hF => hinv.1 hF, fun F hF => if_neg hF, hv, hlin, hdeg, hcoeff, hΩv,
    (h.mem_iff e).2 hM, (-1 : StateRing) • onBoundaryFields v ξ, Submodule.smul_mem _ _ hvξ,
    (h₀.hasDegree_onBoundaryFields hξ hm).smul _, ?_⟩
  refine Eq.trans ?_ (congrArg (_ + ·) (coordinateMaster_smul (-1) hvξ.1)).symm
  rw [e, h₀.onBoundaryFields_add hu hM, h₀.onBoundaryFields_coordinateMaster hn hξ hm hM,
    onBoundaryFields_onBoundaryFields,
    onBoundaryFields_congr (u := v ∘ u) (u' := id) (fun F hF => hinv.1 hF) hΨ,
    onBoundaryFields_id hΨ.1, neg_one_smul, add_neg_cancel_right]

/-- Only the values of the operator on its functionals matter. -/
theorem congr
    (hΩ : ∀ F ∈ boundaryFunctionals n P.N ι Empty P.aPart Empty.elim StateRing,
      W.boundaryOperator V F ∈ boundaryFunctionals n P.N ι Empty P.aPart Empty.elim StateRing)
    {u' : (List (compositeSpace n P.N ι Empty P.aPart Empty.elim).Point → StateRing) →
      List (compositeSpace n P.N ι Empty P.aPart Empty.elim).Point → StateRing}
    (hu : ∀ F ∈ boundaryFunctionals n P.N ι Empty P.aPart Empty.elim StateRing, u F = u' F) :
    W.IsChangeOfData V W' u' Ψ Ψ' := by
  refine ⟨h.1.congr hu, fun F hF F' hF' z => ?_, fun F hF m => ?_, fun F hF l => ?_,
    fun F hF => ?_, ?_⟩
  · rw [← hu _ (add_mem (Submodule.smul_mem _ z hF) hF'), ← hu F hF, ← hu F' hF', h.2.1 F hF F' hF']
  · rw [← hu F hF, h.2.2.1 F hF]
  · rw [← hu F hF, h.2.2.2.1 F hF]
  · rw [← hu _ (hΩ F hF), ← hu F hF, h.2.2.2.2.1 F hF]
  · rw [← onBoundaryFields_congr hu h.2.2.2.2.2.1]
    exact h.2.2.2.2.2

/-- A change of data is a conjugation of the boundary operators. -/
theorem isBoundaryConjugation :
    IsBoundaryConjugation W.gaugeData W'.propagator V.toInteraction P.boundaryOrientation u :=
  fun F hF hw => by
    have hu := h.1.mapsTo ⟨hF, hw⟩
    refine ⟨hu.1, hu.2, fun F' hF' hw' => h.map_add ⟨hF, hw⟩ ⟨hF', hw'⟩,
      fun z => h.map_smul z ⟨hF, hw⟩, fun m => (h.2.2.1 F ⟨hF, hw⟩ m).2, fun l => ?_, ?_⟩
    · simpa using h.2.2.2.1 F ⟨hF, hw⟩ l
    · exact (congrArg u (W.boundaryOperator_eq_of_mem V (ρ := Empty) hF _ _).symm).trans
        ((h.2.2.2.2.1 F ⟨hF, hw⟩).trans (W'.boundaryOperator_eq_of_mem V (ρ := Empty) hu.1 _ _))

end IsChangeOfData

/-- **A conjugation of the boundary operators is a change of data.** -/
theorem isChangeOfData_of_isBoundaryConjugation
    {u : (List (compositeSpace n P.N ι Empty P.aPart Empty.elim).Point → StateRing) →
      List (compositeSpace n P.N ι Empty P.aPart Empty.elim).Point → StateRing}
    (hu : IsBoundaryConjugation W.gaugeData W'.propagator V.toInteraction P.boundaryOrientation u)
    {Ψ Ψ' ξ : List (compositeSpace n P.N ι ρ P.aPart deg).Point → StateRing}
    (hΨ : Ψ ∈ boundaryFunctionals n P.N ι ρ P.aPart deg StateRing)
    (hξ : ξ ∈ boundaryFunctionals n P.N ι ρ P.aPart deg StateRing) (hm : HasDegree (-1) ξ)
    (h : Ψ' = onBoundaryFields u Ψ + W'.coordinateMaster V ξ) : W.IsChangeOfData V W' u Ψ Ψ' := by
  have hb := FurtherNotions.BVBFVTests.bijOn_of_isBoundaryConjugation hu
  refine ⟨⟨fun F hF => ⟨(hu F hF.1 hF.2).1, (hu F hF.1 hF.2).2.1⟩,
    fun F hF F' hF' => hb.injOn ⟨hF.1, hF.2⟩ ⟨hF'.1, hF'.2⟩, fun F hF => ?_⟩,
    fun F hF F' hF' z => ?_, fun F hF m => ⟨fun h => ?_, (hu F hF.1 hF.2).2.2.2.2.1 m⟩,
    fun F hF l => ?_, fun F hF => ?_, hΨ, ξ, hξ, hm, h⟩
  · obtain ⟨F', hF', e⟩ := hb.surjOn ⟨hF.1, hF.2⟩
    exact ⟨F', ⟨hF'.1, hF'.2⟩, e⟩
  · have hz := Submodule.smul_mem _ z hF
    have hadd : u (z • F + F') = u (z • F) + u F' := (hu _ hz.1 hz.2).2.2.1 F' hF'.1 hF'.2
    have hsmul : u (z • F) = z • u F := (hu F hF.1 hF.2).2.2.2.1 z
    rw [hadd, hsmul]
  · exact FurtherNotions.BVBFVTests.hasDegree_of_isBoundaryConjugation hu ⟨hF.1, hF.2⟩ h
  · simpa using (hu F hF.1 hF.2).2.2.2.2.2.1 l
  · exact (congrArg u (W.boundaryOperator_eq_of_mem V (ρ := Empty) hF.1 _ _)).trans
      ((hu F hF.1 hF.2).2.2.2.2.2.2.trans
        (W'.boundaryOperator_eq_of_mem V (ρ := Empty) (hu F hF.1 hF.2).1 _ _).symm)

end ResidualSpace

end FieldTheoryResults.BVBFV
