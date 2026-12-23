/-
Vacuum sectors and tensor products.
-/
import Canon.Lemmas.ConformalNet.Intertwiners
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorTensorLaws.TensorStandard
import Canon.FieldTheoryResults.ConformalNets.Operations

/-!
# The vacuum sector of a tensor product of defects

The vacuum sector of a tensor product of two defects is the tensor product of their vacuum
sectors, by the unitary intertwiner that reads the standard form as a tensor product of standard
forms. It commutes with the maps that isomorphisms of defects induce on vacuum sectors. This is
what makes the vertical identity a monoidal functor.

## Main results

* `FieldTheoryResults.ConformalNets.exists_vacuum_tensor`: the unitary intertwiner.
* `FieldTheoryResults.ConformalNets.vacuum_tensor_natural`: naturality.
-/

open VonNeumannAlgebra VonNeumannAlgebra.HilbertTensor ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

open BiInterval (standard)

variable {A A' B B' P Q : Net} {τ : Net.TensorProduct A A' P} {σ : Net.TensorProduct B B' Q}
  {D₁ : BicolouredNet A B} {D₂ : BicolouredNet A' B'} {D : BicolouredNet P Q}
  {χ : BicolouredNet.TensorProduct τ σ D₁ D₂ D}

/-- **The vacuum sector of a tensor product is the tensor product of the vacuum sectors.** -/
theorem exists_vacuum_tensor (hP : P.IsConformal) (hQ : Q.IsConformal) (hD : D.IsDefect)
    {S₁ : StandardForm (D₁.alg standard).alg} {S₂ : StandardForm (D₂.alg standard).alg}
    {S : StandardForm (D.alg standard).alg}
    {w : S.space ≃ₗᵢ[ℂ] HilbertTensor S₁.space S₂.space}
    (hw : IsTensorStandard (χ.iso standard) w) {V₁ : ConformalNet.Sector D₁ D₁}
    {V₂ : ConformalNet.Sector D₂ D₂} {V V' : ConformalNet.Sector D D}
    {u₁ : S₁.space ≃ₗᵢ[ℂ] V₁.space}
    (h₁ : IsBimoduleUnitary S₁.toBimodule V₁.toBimodule u₁) {u₂ : S₂.space ≃ₗᵢ[ℂ] V₂.space}
    (h₂ : IsBimoduleUnitary S₂.toBimodule V₂.toBimodule u₂) {u : S.space ≃ₗᵢ[ℂ] V.space}
    (h : IsBimoduleUnitary S.toBimodule V.toBimodule u)
    {O : V'.space ≃ₗᵢ[ℂ] HilbertTensor V₁.space V₂.space}
    (hO : Sector.IsTensor χ χ V₁ V₂ V' O) :
    ∃ (Θ : Sector.Hom V V') (W : V.space ≃ₗᵢ[ℂ] V'.space), (∀ v, Θ.toCLM v = W v) ∧
      ∀ v, O (Θ.toCLM (u v)) = map (u₁.toContinuousLinearEquiv : S₁.space →L[ℂ] V₁.space)
        (u₂.toContinuousLinearEquiv : S₂.space →L[ℂ] V₂.space) (w v) := by
  obtain ⟨ι, hι, hι'⟩ := (χ.iso standard).exists_inverse (χ.bijective standard)
  have hforth : ∀ z, χ.iso standard (ι z) = z := fun z => congrArg (fun f => f z) hι'
  have hback : ∀ z, ι (χ.iso standard z) = z := fun z => congrArg (fun f => f z) hι
  obtain ⟨m, hm⟩ := exists_unitary_eq_map u₁ u₂
  let x : S.toBimodule.space ≃ₗᵢ[ℂ] V'.toBimodule.space := (w.trans m).trans O.symm
  have hx : ∀ v, O (x v) = map (u₁.toContinuousLinearEquiv : S₁.space →L[ℂ] V₁.space)
      (u₂.toContinuousLinearEquiv : S₂.space →L[ℂ] V₂.space) (w v) :=
    fun v => (O.apply_symm_apply _).trans (hm _)
  obtain ⟨hl, hr⟩ := (S.toBimodule.restrict ι ι).intertwines_of_factors
    (V'.toBimodule.restrict ι ι) x
    (fun z v => O.injective <| (hx _).trans <| (congrArg _ ((hw.1 _ z (hforth _)).1 v)).trans <|
      (DFunLike.congr_fun (map_comp_leftAmp (ContinuousLinearMap.ext (h₁.1 z))) (w v)).trans <|
        (congrArg _ (hx v).symm).trans (hO.left_leftFactor (hforth _) (x v)).symm)
    (fun z v => O.injective <| (hx _).trans <| (congrArg _ ((hw.2.1 _ z (hforth _)).1 v)).trans <|
      (DFunLike.congr_fun (map_comp_rightAmp (ContinuousLinearMap.ext (h₂.1 z))) (w v)).trans <|
        (congrArg _ (hx v).symm).trans (hO.left_rightFactor (hforth _) (x v)).symm)
    (fun z v => O.injective <| (hx _).trans <| (congrArg _ ((hw.1 _ z (hforth _)).2 v)).trans <|
      (DFunLike.congr_fun (map_comp_leftAmp (ContinuousLinearMap.ext (h₁.2 z))) (w v)).trans <|
        (congrArg _ (hx v).symm).trans (hO.right_leftFactor (hforth _) (x v)).symm)
    (fun z v => O.injective <| (hx _).trans <| (congrArg _ ((hw.2.1 _ z (hforth _)).2 v)).trans <|
      (DFunLike.congr_fun (map_comp_rightAmp (ContinuousLinearMap.ext (h₂.2 z))) (w v)).trans <|
        (congrArg _ (hx v).symm).trans (hO.right_rightFactor (hforth _) (x v)).symm)
  let W : V.toBimodule.space ≃ₗᵢ[ℂ] V'.toBimodule.space := u.symm.trans x
  have hW : ∀ v, W (u v) = x v := fun v => congrArg x (u.symm_apply_apply v)
  have hWl : ∀ z v, W (V.toBimodule.left z v) = V'.toBimodule.left z (W v) := fun z v => by
    obtain ⟨s, rfl⟩ := u.surjective v
    refine (congrArg W (h.1 z s)).symm.trans ((hW _).trans ?_)
    refine Eq.trans ?_ (congrArg (V'.toBimodule.left z) (hW s)).symm
    have h' := hl (χ.iso standard z) s
    change x (S.toBimodule.left (ι (χ.iso standard z)) s) =
      V'.toBimodule.left (ι (χ.iso standard z)) (x s) at h'
    rwa [hback] at h'
  have hWr : ∀ z v, W ((V.toBimodule.right z).unop v) = (V'.toBimodule.right z).unop (W v) :=
    fun z v => by
      obtain ⟨s, rfl⟩ := u.surjective v
      refine (congrArg W (h.2 z s)).symm.trans ((hW _).trans ?_)
      refine Eq.trans ?_ (congrArg (V'.toBimodule.right z).unop (hW s)).symm
      have h' := hr (χ.iso standard z) s
      change x ((S.toBimodule.right (ι (χ.iso standard z))).unop s) =
        (V'.toBimodule.right (ι (χ.iso standard z))).unop (x s) at h'
      rwa [hback] at h'
  obtain ⟨Θ, hΘ⟩ := Sector.exists_hom hP hQ hD hD (Bimodule.isoOfUnitary W hWl hWr).hom
  exact ⟨Θ, W, fun v => by rw [hΘ]; rfl, fun v => by
    rw [hΘ]
    exact (congrArg O (hW v)).trans (hx v)⟩

section Natural

variable {M₁ M₂ M N₁ N₂ N : VonNeumannAlgCat.{0}}
  {e : NormalStarAlgHom M.alg (spatialTensor M₁.alg M₂.alg)}
  {e' : NormalStarAlgHom N.alg (spatialTensor N₁.alg N₂.alg)}
  {S₁ : StandardForm M₁.alg} {S₂ : StandardForm M₂.alg} {S : StandardForm M.alg}
  {T₁ : StandardForm N₁.alg} {T₂ : StandardForm N₂.alg} {T : StandardForm N.alg}
  {w : S.space ≃ₗᵢ[ℂ] HilbertTensor S₁.space S₂.space}
  {w' : T.space ≃ₗᵢ[ℂ] HilbertTensor T₁.space T₂.space}
  {X₁ : Bimodule M₁.alg M₁.alg} {X₂ : Bimodule M₂.alg M₂.alg} {X X' : Bimodule M.alg M.alg}
  {Y₁ : Bimodule N₁.alg N₁.alg} {Y₂ : Bimodule N₂.alg N₂.alg} {Y Y' : Bimodule N.alg N.alg}
  {u₁ : S₁.space ≃ₗᵢ[ℂ] X₁.space} {u₂ : S₂.space ≃ₗᵢ[ℂ] X₂.space}
  {u : S.space ≃ₗᵢ[ℂ] X.space} {v₁ : T₁.space ≃ₗᵢ[ℂ] Y₁.space}
  {v₂ : T₂.space ≃ₗᵢ[ℂ] Y₂.space} {v : T.space ≃ₗᵢ[ℂ] Y.space}
  {O : X'.space ≃ₗᵢ[ℂ] HilbertTensor X₁.space X₂.space}
  {O' : Y'.space ≃ₗᵢ[ℂ] HilbertTensor Y₁.space Y₂.space}

/-- **The comparison of vacuum sectors commutes with their maps** over a tensor product of
isomorphisms. -/
theorem vacuum_tensor_natural (he : Function.Bijective e.toStarAlgHom)
    (hw : IsTensorStandard e w) (hw' : IsTensorStandard e' w')
    {σ₁ : NormalStarAlgHom M₁.alg N₁.alg} {σ₂ : NormalStarAlgHom M₂.alg N₂.alg}
    {σ : NormalStarAlgHom M.alg N.alg} (hm : IsTensorMap e e' σ₁ σ₂ σ)
    {f₁ : X₁.space →L[ℂ] Y₁.space} (hf₁ : IsVacuumMap σ₁ u₁ v₁ f₁)
    {f₂ : X₂.space →L[ℂ] Y₂.space} (hf₂ : IsVacuumMap σ₂ u₂ v₂ f₂)
    {f : X.space →L[ℂ] Y.space} (hf : IsVacuumMap σ u v f) {f' : X'.space →L[ℂ] Y'.space}
    (hf' : IsTensorOperator O O' f₁ f₂ f') {Θ : X.space →L[ℂ] X'.space}
    (hΘ : ∀ s, O (Θ (u s)) = map (u₁.toContinuousLinearEquiv : S₁.space →L[ℂ] X₁.space)
      (u₂.toContinuousLinearEquiv : S₂.space →L[ℂ] X₂.space) (w s))
    {Θ' : Y.space →L[ℂ] Y'.space}
    (hΘ' : ∀ s, O' (Θ' (v s)) = map (v₁.toContinuousLinearEquiv : T₁.space →L[ℂ] Y₁.space)
      (v₂.toContinuousLinearEquiv : T₂.space →L[ℂ] Y₂.space) (w' s)) : Θ' ∘L f = f' ∘L Θ := by
  obtain ⟨W₁, hW₁, h₁⟩ := hf₁.exists_isCanonicalUnitary
  obtain ⟨W₂, hW₂, h₂⟩ := hf₂.exists_isCanonicalUnitary
  obtain ⟨W, hW, h⟩ := hf.exists_isCanonicalUnitary
  refine ContinuousLinearMap.ext fun x => O'.injective ?_
  obtain ⟨s, rfl⟩ := u.surjective x
  show O' (Θ' (f (u s))) = O' (f' (Θ (u s)))
  rw [h, hΘ', hw.canonicalUnitary_apply he hw' hm hW₁ hW₂ hW, isTensorOperator_iff.1 hf',
    apply_tensorConj, hΘ, ← ContinuousLinearMap.comp_apply (map _ _) (map _ _),
    ← HilbertTensor.map_comp, ← ContinuousLinearMap.comp_apply (map f₁ f₂) (map _ _),
    ← HilbertTensor.map_comp]
  exact congrArg₂ (fun a b => map a b (w s)) (ContinuousLinearMap.ext fun t => (h₁ t).symm)
    (ContinuousLinearMap.ext fun t => (h₂ t).symm)

end Natural

end FieldTheoryResults.ConformalNets
