/-
Splittings of middle standard forms through gap units respect the cones.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Moebius.Tensor
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalWhiskers.GapPositive
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorTensorLaws.Over

/-!
# Splittings through gap units respect the cones

The left gap unit of a net is the quarter turn of its vacuum circle, followed by a canonical
unitary. Quarter turns and canonical unitaries of tensor products of nets are tensor products of
those of the factors for the splittings that respect the cones. A splitting for which the gap units
are multiplicative differs from such a splitting by a unitary of the centre. The quarter turn
carries this unitary to one that keeps the cone of the vacuum, so it is the identity.

## Main results

* `FieldTheoryResults.ConformalNets.IsTensorSplit.isTensorStandard`: splittings for which turned canonical
  unitaries are multiplicative.
* `FieldTheoryResults.ConformalNets.Choices.isTensorStandard_middleSplitting`: the splittings through the left
  gap units.
-/

open VonNeumannAlgebra VonNeumannAlgebra.HilbertTensor ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

/-- Two splittings of a standard form differ by a unitary that commutes with both actions. -/
theorem IsTensorSplit.commutes {N N₁ N₂ : VonNeumannAlgCat.{0}}
    {e : NormalStarAlgHom N.alg (spatialTensor N₁.alg N₂.alg)}
    (he : Function.Bijective e.toStarAlgHom) {S₁ : StandardForm N₁.alg} {S₂ : StandardForm N₂.alg}
    {S : StandardForm N.alg} {w w' : S.space ≃ₗᵢ[ℂ] HilbertTensor S₁.space S₂.space}
    (hw : IsTensorSplit e w) (hw' : IsTensorSplit e w') {u : S.space ≃ₗᵢ[ℂ] S.space}
    (hu : ∀ v, w' (u v) = w v) :
    (∀ x v, u (S.rep x v) = S.rep x (u v)) ∧
      ∀ x v, u ((S.right x).unop v) = (S.right x).unop (u v) := by
  obtain ⟨ι, hι, hι'⟩ := e.exists_inverse he
  have hforth : ∀ z, e (ι z) = z := fun z => congrArg (fun f => f z) hι'
  have hback : ∀ z, ι (e z) = z := fun z => congrArg (fun f => f z) hι
  obtain ⟨hl, hr⟩ := (S.toBimodule.restrict ι ι).intertwines_of_factors
    (S.toBimodule.restrict ι ι) u
    (fun x v => w'.injective ((hu _).trans (((hw.1 _ x (hforth _)).1 v).trans
      ((congrArg _ (hu v).symm).trans ((hw'.1 _ x (hforth _)).1 _).symm))))
    (fun y v => w'.injective ((hu _).trans (((hw.2 _ y (hforth _)).1 v).trans
      ((congrArg _ (hu v).symm).trans ((hw'.2 _ y (hforth _)).1 _).symm))))
    (fun x v => w'.injective ((hu _).trans (((hw.1 _ x (hforth _)).2 v).trans
      ((congrArg _ (hu v).symm).trans ((hw'.1 _ x (hforth _)).2 _).symm))))
    (fun y v => w'.injective ((hu _).trans (((hw.2 _ y (hforth _)).2 v).trans
      ((congrArg _ (hu v).symm).trans ((hw'.2 _ y (hforth _)).2 _).symm))))
  refine ⟨fun x v => ?_, fun x v => ?_⟩
  · have h := hl (e x) v
    change u (S.rep (ι (e x)) v) = S.rep (ι (e x)) (u v) at h
    rwa [hback] at h
  · have h := hr (e x) v
    change u ((S.right (ι (e x))).unop v) = (S.right (ι (e x))).unop (u v) at h
    rwa [hback] at h

variable {A B T : Net} {τ : Net.TensorProduct A B T}
  {S₁ : StandardForm (A.alg upperHalf).alg} {S₂ : StandardForm (B.alg upperHalf).alg}
  {S : StandardForm (T.alg upperHalf).alg} {w : S.space ≃ₗᵢ[ℂ] HilbertTensor S₁.space S₂.space}
  {M₁ : StandardForm (A.alg gluingInterval).alg} {M₂ : StandardForm (B.alg gluingInterval).alg}
  {M : StandardForm (T.alg gluingInterval).alg}

/-- **A splitting for which turned canonical unitaries are multiplicative respects the cones**: here
the quarter turn of each of the three nets is followed by a canonical unitary. -/
theorem IsTensorSplit.isTensorStandard (hA : A.IsConformal) (hB : B.IsConformal)
    (hT : T.IsConformal) {s : M.space ≃ₗᵢ[ℂ] HilbertTensor M₁.space M₂.space}
    (hs : IsTensorSplit (τ.iso gluingInterval) s) (hw : IsTensorStandard (τ.iso upperHalf) w)
    {W₁ : M₁.space ≃ₗᵢ[ℂ] S₁.space} (h₁ : IsQuarterRotation (B := A) M₁ S₁ W₁)
    {W₂ : M₂.space ≃ₗᵢ[ℂ] S₂.space} (h₂ : IsQuarterRotation (B := B) M₂ S₂ W₂)
    {W : M.space ≃ₗᵢ[ℂ] S.space} (h : IsQuarterRotation (B := T) M S W)
    {σ₁ : NormalStarAlgHom (A.alg upperHalf).alg (A.alg upperHalf).alg}
    (hσ₁ : Function.Bijective σ₁.toStarAlgHom) {G₁ : S₁.space ≃ₗᵢ[ℂ] S₁.space}
    (hG₁ : IsCanonicalUnitary S₁ S₁ σ₁ G₁)
    {σ₂ : NormalStarAlgHom (B.alg upperHalf).alg (B.alg upperHalf).alg}
    (hσ₂ : Function.Bijective σ₂.toStarAlgHom) {G₂ : S₂.space ≃ₗᵢ[ℂ] S₂.space}
    (hG₂ : IsCanonicalUnitary S₂ S₂ σ₂ G₂)
    {σ : NormalStarAlgHom (T.alg upperHalf).alg (T.alg upperHalf).alg} {G : S.space ≃ₗᵢ[ℂ] S.space}
    (hG : IsCanonicalUnitary S S σ G)
    (hGW : ∀ v, w (G (W v)) =
      map ((W₁.trans G₁).toContinuousLinearEquiv : M₁.space →L[ℂ] S₁.space)
        ((W₂.trans G₂).toContinuousLinearEquiv : M₂.space →L[ℂ] S₂.space) (s v)) :
    IsTensorStandard (τ.iso gluingInterval) s := by
  have := hA.separable gluingInterval
  have := hB.separable gluingInterval
  obtain ⟨wM, hM⟩ := exists_isTensorStandard_on (τ.bijective gluingInterval) M₁ M₂ M
  obtain ⟨Φ, hΦb, hΦ⟩ := exists_isTensorMap (τ.bijective upperHalf) (τ.bijective upperHalf)
    σ₁ hσ₁ σ₂ hσ₂
  obtain ⟨H, hH⟩ := exists_isCanonicalUnitary S S Φ hΦb
  -- the unitary of the centre by which the two splittings differ
  let u : M.space ≃ₗᵢ[ℂ] M.space := s.trans wM.symm
  have hu : ∀ v, wM (u v) = s v := fun v => wM.apply_symm_apply _
  obtain ⟨hl, hr⟩ := hs.commutes (τ.bijective gluingInterval) hM.isTensorSplit hu
  have key : ∀ v, G (W v) = H (W (u v)) := fun v => w.injective <| by
    rw [hGW, hw.canonicalUnitary_apply (τ.bijective _) hw hΦ hG₁ hG₂ hH,
      h₁.tensor hA hB hT hM hw h₂ h, hu, ← ContinuousLinearMap.comp_apply,
      ← HilbertTensor.map_comp]
    rfl
  -- turned, it is a quotient of canonical unitaries
  let k : S.space ≃ₗᵢ[ℂ] S.space := G.trans H.symm
  have hHk : ∀ v, H (k v) = G v := fun v => H.apply_symm_apply _
  have hk : IsCanonicalUnitary S S (NormalStarAlgHom.id _) k :=
    ⟨h.apply_rep hT hl hr fun v => H.injective ((hHk _).trans (key v)), fun v => by
      rw [hH.2 (k v), hHk]
      exact hG.2 v⟩
  have hk₁ := hk.unique Function.bijective_id (isCanonicalUnitary_id S)
  have hsw : s = wM := LinearIsometryEquiv.ext fun v => (hu v).symm.trans <| congrArg wM <|
    W.injective <| H.injective <| (key v).symm.trans <| (hHk _).symm.trans <|
      congrArg H (DFunLike.congr_fun hk₁ (W v))
  exact hsw ▸ hM

/-- **The splittings through the left gap units respect the cones**: they read the middle standard
form of a tensor product of nets as the tensor product of the middle standard forms. -/
theorem Choices.isTensorStandard_middleSplitting (C : Choices) (B B' : FiniteNet) :
    IsTensorStandard ((B.tensorProduct B').iso gluingInterval) (C.middleSplitting.iso B B') := by
  obtain ⟨w, hw, hM⟩ := C.op.exists_isTensorStandard_gapSplitting C.leftGapUnit B B'
  obtain ⟨W₁, σ₁, G₁, h₁, hσ₁, hG₁, e₁⟩ := C.leftGapUnit_turn B
  obtain ⟨W₂, σ₂, G₂, h₂, hσ₂, hG₂, e₂⟩ := C.leftGapUnit_turn B'
  obtain ⟨W, σ, G, h, -, hG, e⟩ := C.leftGapUnit_turn (B.tensor B')
  refine (C.middleSplitting.isTensorSplit B B').isTensorStandard B.isConformal B'.isConformal
    (B.tensor B').isConformal hw h₁ h₂ h hσ₁ hG₁ hσ₂ hG₂ hG fun v =>
      (congrArg w (e v)).symm.trans ((hM v).trans ?_)
  exact congrArg₂ (fun a b => map a b (C.middleSplitting.iso B B' v))
    (ContinuousLinearMap.ext e₁) (ContinuousLinearMap.ext e₂)

end FieldTheoryResults.ConformalNets
