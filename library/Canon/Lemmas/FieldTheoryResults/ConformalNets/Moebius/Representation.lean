/-
Existence, uniqueness and naturality of the Möbius representation.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Moebius.Continuity

/-!
# The Möbius representation

On the vacuum circle of a standard form the Möbius representation is the action of the Möbius
transformations by implementers, so it exists, is unique and is natural.

## Main results

* `FieldTheoryResults.ConformalNets.isMoebiusRepresentation_of_apply`: for a conformal net strong continuity
  is automatic.
* `FieldTheoryResults.ConformalNets.exists_isMoebiusRepresentation`: existence.
* `FieldTheoryResults.ConformalNets.IsMoebiusRepresentation.unique`: uniqueness.
* `FieldTheoryResults.ConformalNets.IsMoebiusRepresentation.natural`: naturality.
-/

open Set VonNeumannAlgebra ConformalNet
open scoped Topology

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

variable {A B : Net} {C : Net.CircleRep A} {S : StandardForm (A.alg upperHalf).alg}
  {R : S.space ≃ₗᵢ[ℂ] C.space} {Φ : ℝ → ℝ}

/-- **A representation is the Möbius representation if it implements on the vacuum circle.** -/
theorem isMoebiusRepresentation_iff (hA : A.IsConformal) (hR : IsVacuumCircle C S R)
    {U : moebiusCover →* (S.space ≃ₗᵢ[ℂ] S.space)} :
    IsMoebiusRepresentation S U ↔ ∀ σ, C.Implements (onCircle R (U σ)) σ.1 := by
  refine (and_iff_right_of_imp fun h v => ?_).trans (forall_isArcAction_iff hA hR)
  let t : TopologicalSpace moebiusCover := .induced (fun g t => g.1 t) inferInstance
  refine continuous_iff_continuousAt.2 fun g => tendsto_apply_of_implements hA hR
    ((forall_isArcAction_iff hA hR).1 h) (fun t => ?_) v
  exact ((continuous_apply t).comp continuous_induced_dom).tendsto g

/-- **For a conformal net strong continuity is automatic.** -/
theorem isMoebiusRepresentation_of_apply (hA : A.IsConformal)
    {U : moebiusCover →* (S.space ≃ₗᵢ[ℂ] S.space)}
    (h : ∀ (σ : moebiusCover) {K : Interval} (x : (A.alg K).Elements) (a b : S.space →L[ℂ] S.space),
      IsArcAction S id x a → IsArcAction S σ.1 x b → ∀ v, U σ (a v) = b (U σ v)) :
    IsMoebiusRepresentation S U := by
  obtain ⟨C, R, hR⟩ := exists_isVacuumCircle hA S
  exact (isMoebiusRepresentation_iff hA hR).2 ((forall_isArcAction_iff hA hR).1 h)

/-- **The Möbius representation exists.** -/
theorem exists_isMoebiusRepresentation (hA : A.IsConformal)
    (S : StandardForm (A.alg upperHalf).alg) : ∃ U, IsMoebiusRepresentation S U := by
  obtain ⟨C, R, hR⟩ := exists_isVacuumCircle hA S
  obtain ⟨V, hV, -⟩ := exists_moebiusAction hA hR
  refine ⟨(onCircleEquiv R).symm.toMonoidHom.comp V,
    (isMoebiusRepresentation_iff hA hR).2 fun σ => ?_⟩
  show C.Implements (onCircle R ((onCircleEquiv R).symm (V σ))) σ.1
  rw [show onCircle R ((onCircleEquiv R).symm (V σ)) = V σ from
    (onCircleEquiv R).apply_symm_apply _]
  exact hV σ

/-- **The Möbius representation is unique.** -/
theorem IsMoebiusRepresentation.unique (hA : A.IsConformal)
    {U U' : moebiusCover →* (S.space ≃ₗᵢ[ℂ] S.space)} (h : IsMoebiusRepresentation S U)
    (h' : IsMoebiusRepresentation S U') : U = U' := by
  obtain ⟨C, R, hR⟩ := exists_isVacuumCircle hA S
  have e := moebiusAction_unique hA hR (U := (onCircleEquiv R).toMonoidHom.comp U)
    (U' := (onCircleEquiv R).toMonoidHom.comp U') ((isMoebiusRepresentation_iff hA hR).1 h)
    ((isMoebiusRepresentation_iff hA hR).1 h')
  exact MonoidHom.ext fun σ => (onCircleEquiv R).injective (DFunLike.congr_fun e σ)

/-- **The Möbius representation acts by canonical unitaries on what keeps the upper half.** -/
theorem IsMoebiusRepresentation.isSqueezeUnitary
    (hA : A.IsConformal) {U : moebiusCover →* (S.space ≃ₗᵢ[ℂ] S.space)}
    (h : IsMoebiusRepresentation S U) {σ : moebiusCover} (hσ : IsSqueeze σ.1) :
    IsSqueezeUnitary S σ.1 (U σ) := by
  obtain ⟨C, R, hR⟩ := exists_isVacuumCircle hA S
  exact isSqueezeUnitary_of_implements hA hR ((isMoebiusRepresentation_iff hA hR).1 h) hσ

/-- The Möbius transformations that keep the upper half keep the cone. -/
theorem IsMoebiusRepresentation.mem_cone_iff (hA : A.IsConformal)
    {U : moebiusCover →* (S.space ≃ₗᵢ[ℂ] S.space)} (h : IsMoebiusRepresentation S U)
    {σ : moebiusCover} (h₁ : σ.1 (-1) = -1) (h₂ : σ.1 1 = 1) (v : S.space) :
    v ∈ S.cone ↔ U σ v ∈ S.cone := by
  obtain ⟨s, -, hl⟩ := exists_isMoebiusLift_of_apply_eq h₁ h₂
  obtain ⟨-, _, -, -, hG⟩ := h.isSqueezeUnitary hA (hl.isSqueeze h₁)
  exact hG.2 v

/-- An isomorphism of nets carries the action of an interval to the action of the interval. -/
theorem isArcAction_conj {α : NetIso A B} {S' : StandardForm (B.alg upperHalf).alg}
    {W : S.space ≃ₗᵢ[ℂ] S'.space} (hW : IsCanonicalUnitary S S' (α.hom upperHalf) W) {K : Interval}
    {x : (A.alg K).Elements} {a : S.space →L[ℂ] S.space} (h : IsArcAction S Φ x a) :
    IsArcAction S' Φ (α.hom K x) (W.conjStarAlgEquiv a) := by
  obtain ⟨k, n, ⟨hk, rfl⟩ | ⟨hk, rfl⟩⟩ := h
  · refine ⟨k, n, .inl ⟨hk, ContinuousLinearMap.ext fun v => ?_⟩⟩
    obtain ⟨u, rfl⟩ := W.surjective v
    show W (S.rep _ (W.symm (W u))) = _
    rw [W.symm_apply_apply, hW.1, α.natural]
  · refine ⟨k, n, .inr ⟨hk, ContinuousLinearMap.ext fun v => ?_⟩⟩
    obtain ⟨u, rfl⟩ := W.surjective v
    show W ((S.right _).unop (W.symm (W u))) = _
    rw [W.symm_apply_apply, hW.right, α.natural]

/-- **The Möbius representation is natural.** -/
theorem IsMoebiusRepresentation.natural (hA : A.IsConformal)
    {U : moebiusCover →* (S.space ≃ₗᵢ[ℂ] S.space)} (h : IsMoebiusRepresentation S U)
    {S' : StandardForm (B.alg upperHalf).alg} {U' : moebiusCover →* (S'.space ≃ₗᵢ[ℂ] S'.space)}
    (h' : IsMoebiusRepresentation S' U') {α : NetIso A B} {W : S.space ≃ₗᵢ[ℂ] S'.space}
    (hW : IsCanonicalUnitary S S' (α.hom upperHalf) W) (σ : moebiusCover) (v : S.space) :
    W (U σ v) = U' σ (W v) := by
  let U₀ : moebiusCover →* (S.space ≃ₗᵢ[ℂ] S.space) :=
    MonoidHom.mk' (fun σ => W.trans ((U' σ).trans W.symm)) fun σ τ =>
      LinearIsometryEquiv.ext fun v => by
        show W.symm (U' (σ * τ) (W v)) = W.symm (U' σ (W (W.symm (U' τ (W v)))))
        rw [W.apply_symm_apply, map_mul]
        rfl
  have h₀ : IsMoebiusRepresentation S U₀ :=
    isMoebiusRepresentation_of_apply hA fun σ K x a b ha hb v => W.injective ?_
  · rw [h.unique hA h₀]
    exact W.apply_symm_apply _
  · have q := h'.2 σ _ _ _ (isArcAction_conj hW ha) (isArcAction_conj hW hb) (W v)
    show W (W.symm (U' σ (W (a v)))) = W (b (W.symm (U' σ (W v))))
    rw [W.apply_symm_apply]
    change U' σ (W (a (W.symm (W v)))) = W (b (W.symm (U' σ (W v)))) at q
    rwa [W.symm_apply_apply] at q

end FieldTheoryResults.ConformalNets
