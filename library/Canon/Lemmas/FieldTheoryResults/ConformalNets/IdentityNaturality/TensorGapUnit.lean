/-
Natural gap units over tensor products of nets.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.CircleImplementer.Tensor
import Canon.Lemmas.FieldTheoryResults.ConformalNets.IdentityNaturality.NaturalGapUnit
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorTensorLaws.TensorStandard

/-!
# The natural gap unit of a tensor product

Read the standard forms of a tensor product of nets as tensor products of those of the factors.
The gap unit made with a product of commutators is then the tensor product of the gap units made
with it for the factors.

## Main results

* `FieldTheoryResults.ConformalNets.IsTensorStandard.tensorCircle`: tensor products of vacuum circles.
* `FieldTheoryResults.ConformalNets.IsWordGapUnit.tensor`: tensor products of gap units.
-/

open Set VonNeumannAlgebra VonNeumannAlgebra.HilbertTensor ConformalNet ConformalNet.BiInterval

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

variable {A B T : Net} {τ : Net.TensorProduct A B T}
  {S₁ : StandardForm (A.alg upperHalf).alg} {S₂ : StandardForm (B.alg upperHalf).alg}
  {S : StandardForm (T.alg upperHalf).alg} {w : S.space ≃ₗᵢ[ℂ] HilbertTensor S₁.space S₂.space}

/-- **A vacuum circle of a tensor product is the tensor product of vacuum circles.** -/
theorem IsTensorStandard.tensorCircle (hA : A.IsConformal) (hB : B.IsConformal)
    (hw : IsTensorStandard (τ.iso upperHalf) w) {C₁ : Net.CircleRep A}
    {R₁ : S₁.space ≃ₗᵢ[ℂ] C₁.space} (h₁ : IsVacuumCircle C₁ S₁ R₁) {C₂ : Net.CircleRep B}
    {R₂ : S₂.space ≃ₗᵢ[ℂ] C₂.space} (h₂ : IsVacuumCircle C₂ S₂ R₂) {C : Net.CircleRep T}
    {R : S.space ≃ₗᵢ[ℂ] C.space} (h : IsVacuumCircle C S R)
    {Q : C.space ≃ₗᵢ[ℂ] HilbertTensor C₁.space C₂.space}
    (hQ : ∀ s, Q (R s) = map (R₁.toContinuousLinearEquiv : S₁.space →L[ℂ] C₁.space)
      (R₂.toContinuousLinearEquiv : S₂.space →L[ℂ] C₂.space) (w s)) :
    IsTensorCircle τ C₁ C₂ C Q := by
  let r : Interval.Emb Net.lowerHalf upperHalf := Interval.Emb.reflect 2
    (by norm_num [upperHalf, Net.lowerHalf]) (by norm_num [upperHalf, Net.lowerHalf])
  have hr : ∀ (N : Net) (y : (N.alg Net.lowerHalf).Elements),
      N.map Net.toLowerHalf (N.map r y) = y := fun N y => by
    rw [← N.map_comp, N.map_congr (g := Interval.Emb.id _) (fun t => sub_sub_cancel _ _), N.map_id]
  refine isTensorCircle_of_halves hA hB (fun x v => ?_) (fun y v => ?_) (fun x v => ?_)
    fun y v => ?_
  · obtain ⟨s, rfl⟩ := R.surjective v
    refine (congrArg Q (h.1 _ s).symm).trans ((hQ _).trans ?_)
    refine (congrArg _ ((hw.1 _ x (τ.iso_first _ x)).1 s)).trans ?_
    refine (DFunLike.congr_fun (map_comp_leftAmp (ContinuousLinearMap.ext (h₁.1 x))) (w s)).trans ?_
    exact congrArg (leftAmp (C₁.act upperHalf Net.upperHalf_length x)) (hQ s).symm
  · obtain ⟨s, rfl⟩ := R.surjective v
    refine (congrArg Q (h.1 _ s).symm).trans ((hQ _).trans ?_)
    refine (congrArg _ ((hw.2.1 _ y (τ.iso_second _ y)).1 s)).trans ?_
    refine (DFunLike.congr_fun (map_comp_rightAmp (ContinuousLinearMap.ext (h₂.1 y)))
      (w s)).trans ?_
    exact congrArg (rightAmp (C₂.act upperHalf Net.upperHalf_length y)) (hQ s).symm
  · obtain ⟨s, rfl⟩ := R.surjective v
    rw [← hr A x, ← τ.map_first]
    refine (congrArg Q (h.2 _ s).symm).trans ((hQ _).trans ?_)
    refine (congrArg _ ((hw.1 _ _ (τ.iso_first _ (A.map r x))).2 s)).trans ?_
    refine (DFunLike.congr_fun (map_comp_leftAmp (ContinuousLinearMap.ext (h₁.2 (A.map r x))))
      (w s)).trans ?_
    exact congrArg (leftAmp (C₁.act Net.lowerHalf Net.lowerHalf_length _)) (hQ s).symm
  · obtain ⟨s, rfl⟩ := R.surjective v
    rw [← hr B y, ← τ.map_second]
    refine (congrArg Q (h.2 _ s).symm).trans ((hQ _).trans ?_)
    refine (congrArg _ ((hw.2.1 _ _ (τ.iso_second _ (B.map r y))).2 s)).trans ?_
    refine (DFunLike.congr_fun (map_comp_rightAmp (ContinuousLinearMap.ext (h₂.2 (B.map r y))))
      (w s)).trans ?_
    exact congrArg (rightAmp (C₂.act Net.lowerHalf Net.lowerHalf_length _)) (hQ s).symm

variable {M₁ : StandardForm (A.alg gluingInterval).alg}
  {M₂ : StandardForm (B.alg gluingInterval).alg} {M : StandardForm (T.alg gluingInterval).alg}
  {wM : M.space ≃ₗᵢ[ℂ] HilbertTensor M₁.space M₂.space} {X X₁ X₂ : Type}
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [NormedAddCommGroup X₁] [InnerProductSpace ℂ X₁]
  [NormedAddCommGroup X₂] [InnerProductSpace ℂ X₂]
  {l : List ((ℝ → ℝ) × (ℝ → ℝ))}

/-- **The gap units of a tensor product are the tensor products of gap units.** -/
theorem IsWordGapUnit.tensor (hA : A.IsConformal) (hB : B.IsConformal) (h : IsCircleWord l)
    (hM : IsTensorStandard (τ.iso gluingInterval) wM) (hw : IsTensorStandard (τ.iso upperHalf) w)
    {u₁ : S₁.space ≃ₗᵢ[ℂ] X₁} {U₁ : M₁.space ≃ₗᵢ[ℂ] X₁} (hU₁ : IsWordGapUnit l M₁ S₁ u₁ U₁)
    {u₂ : S₂.space ≃ₗᵢ[ℂ] X₂} {U₂ : M₂.space ≃ₗᵢ[ℂ] X₂} (hU₂ : IsWordGapUnit l M₂ S₂ u₂ U₂)
    {u : S.space ≃ₗᵢ[ℂ] X} {U : M.space ≃ₗᵢ[ℂ] X} (hU : IsWordGapUnit l M S u U)
    {e : X → HilbertTensor X₁ X₂}
    (he : ∀ s, e (u s) = map (u₁.toContinuousLinearEquiv : S₁.space →L[ℂ] X₁)
      (u₂.toContinuousLinearEquiv : S₂.space →L[ℂ] X₂) (w s)) (v : M.space) :
    e (U v) = map (U₁.toContinuousLinearEquiv : M₁.space →L[ℂ] X₁)
      (U₂.toContinuousLinearEquiv : M₂.space →L[ℂ] X₂) (wM v) := by
  obtain ⟨C₁, R₁, V₁, σ₁, Z₁, hR₁, hV₁, hσ₁, hZ₁, hUv₁⟩ := hU₁
  obtain ⟨C₂, R₂, V₂, σ₂, Z₂, hR₂, hV₂, hσ₂, hZ₂, hUv₂⟩ := hU₂
  obtain ⟨C, R, V, σ, Z, hR, hV, hσ, hZ, hUv⟩ := hU
  obtain ⟨q, hq⟩ := exists_unitary_eq_map R₁ R₂
  let Q : C.space ≃ₗᵢ[ℂ] HilbertTensor C₁.space C₂.space := R.symm.trans (w.trans q)
  have hQ : ∀ s, Q (R s) = map (R₁.toContinuousLinearEquiv : S₁.space →L[ℂ] C₁.space)
      (R₂.toContinuousLinearEquiv : S₂.space →L[ℂ] C₂.space) (w s) := fun s =>
    (congrArg (fun a => q (w a)) (R.symm_apply_apply s)).trans (hq _)
  have hZv : w (Z v) = map (Z₁.toContinuousLinearEquiv : M₁.space →L[ℂ] S₁.space)
      (Z₂.toContinuousLinearEquiv : M₂.space →L[ℂ] S₂.space) (wM v) := by
    refine hM.canonicalUnitary_apply (τ.bijective _) hw
      ⟨fun z x hz => ?_, fun z y hz => ?_, τ.bijective _, τ.bijective _⟩ hZ₁ hZ₂ hZ v
    · exact (congrArg _ (hσ z)).trans ((τ.map_left _ z x hz).trans
        (congrArg (leftFactor _) (hσ₁ x).symm))
    · exact (congrArg _ (hσ z)).trans ((τ.map_right _ z y hz).trans
        (congrArg (rightFactor _) (hσ₂ y).symm))
  have hVv := IsWordImplementer.tensor (hw.tensorCircle hA hB hR₁ hR₂ hR hQ) h hV₁ hV₂ hV (R (Z v))
  obtain ⟨s, hs⟩ := R.surjective ((V : C.space →L[ℂ] C.space) (R (Z v)))
  rw [← hs, hQ, hQ, hZv] at hVv
  rw [hUv, ← hs, R.symm_apply_apply, he]
  have hfac : ∀ {H K L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [NormedAddCommGroup K] [InnerProductSpace ℂ K] [NormedAddCommGroup L]
      [InnerProductSpace ℂ L] (R : K ≃ₗᵢ[ℂ] H) (u : K ≃ₗᵢ[ℂ] L),
      (u.toContinuousLinearEquiv : K →L[ℂ] L) =
        ((R.symm.trans u).toContinuousLinearEquiv : H →L[ℂ] L) ∘L
          (R.toContinuousLinearEquiv : K →L[ℂ] H) := fun R u =>
    ContinuousLinearMap.ext fun a => (congrArg u (R.symm_apply_apply a)).symm
  rw [hfac R₁ u₁, hfac R₂ u₂, HilbertTensor.map_comp, ContinuousLinearMap.comp_apply, hVv,
    ← ContinuousLinearMap.comp_apply (map (R₁.toContinuousLinearEquiv : S₁.space →L[ℂ] C₁.space) _),
    ← HilbertTensor.map_comp, ← ContinuousLinearMap.comp_apply, ← HilbertTensor.map_comp,
    ← ContinuousLinearMap.comp_apply, ← HilbertTensor.map_comp]
  exact congrArg₂ (fun a b => map a b (wM v)) (ContinuousLinearMap.ext fun a => (hUv₁ a).symm)
    (ContinuousLinearMap.ext fun a => (hUv₂ a).symm)

end FieldTheoryResults.ConformalNets
