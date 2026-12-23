/-
Tensor products of completely positive maps between standard forms.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorTensorLaws.TensorStandard
import Canon.Lemmas.FieldTheoryResults.ConformalNets.VacuumFusion.ConeMap

/-!
# Tensor products of completely positive maps

A tensor product of standard forms carries the natural cone of the tensor product of cyclic
separating vectors of the two cones. So tensor products of cone maps are cone maps.

## Main results

* `FieldTheoryResults.ConformalNets.IsPositiveMap.tensor`: tensor products between natural cones.
* `FieldTheoryResults.ConformalNets.isConeMap_iff_natural`: cone maps seen on vectors of the cones.
* `FieldTheoryResults.ConformalNets.IsTensorStandard.natural_model`: the natural cone on a tensor product
  of standard forms.
* `FieldTheoryResults.ConformalNets.IsConeMap.tensor`: tensor products of cone maps.
-/

open Set TomitaTakesaki VonNeumannAlgebra TopologicalSpace
open HilbertTensor (map_tensorVector)
open scoped InnerProductSpace ComplexOrder

noncomputable section

namespace FieldTheoryResults.ConformalNets

section Natural

variable {H₁ H₂ K₁ K₂ : Type} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
  [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
  [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
  {M₁ : VonNeumannAlgebra H₁} {M₂ : VonNeumannAlgebra H₂} {R₁ : VonNeumannAlgebra K₁}
  {R₂ : VonNeumannAlgebra K₂} {t₁ : H₁} {t₂ : H₂} {s₁ : K₁} {s₂ : K₂}

/-- **A tensor product of completely positive maps is completely positive.** -/
theorem IsPositiveMap.tensor {h₁ : IsCyclicSeparating M₁ t₁} {h₂ : IsCyclicSeparating M₂ t₂}
    {k₁ : IsCyclicSeparating R₁ s₁} {k₂ : IsCyclicSeparating R₂ s₂} {f : H₁ →L[ℂ] H₂}
    {g : K₁ →L[ℂ] K₂} (hf : IsPositiveMap h₁ h₂ f) (hg : IsPositiveMap k₁ k₂ g) :
    IsPositiveMap (isCyclicSeparating_tensorVector h₁ k₁) (isCyclicSeparating_tensorVector h₂ k₂)
      (HilbertTensor.map f g) :=
  fun a b ha hb => tensor_nonneg h₁ h₂ k₁ k₂ _ _ f @hf g @hg a b ha hb

variable {M : VonNeumannAlgebra H₁} {N : VonNeumannAlgebra H₂}

/-- Cone maps seen on cyclic separating vectors of the two cones. -/
theorem isConeMap_iff_natural {S : StandardForm M} {T : StandardForm N} {ξ : S.space}
    {η : T.space} (hξ : ξ ∈ S.cone) (hξs : IsCyclicSeparating S.algebra ξ) (hη : η ∈ T.cone)
    (hηs : IsCyclicSeparating T.algebra η) (f : S.space →L[ℂ] T.space) :
    IsConeMap S T f ↔ IsPositiveMap hξs hηs f := by
  have hS := isConeConjugation_cone S hξ
  have hT := isConeConjugation_cone T hη
  exact isConeMap_iff (LinearIsometryEquiv.refl ℂ _) (LinearIsometryEquiv.refl ℂ _) hξs hηs
    (fun x => ⟨S.rep x, S.rep_mem_algebra x, fun _ => rfl⟩)
    (fun a ha => by
      obtain ⟨x, rfl⟩ := IsNormalMap.mem_range.1 ha
      exact ⟨x, fun _ => rfl⟩)
    (fun x => ⟨T.rep x, T.rep_mem_algebra x, fun _ => rfl⟩)
    (fun a ha => by
      obtain ⟨x, rfl⟩ := IsNormalMap.mem_range.1 ha
      exact ⟨x, fun _ => rfl⟩)
    (fun v => (hS.eq_J hξs v).symm) (fun v => (hT.eq_J hηs v).symm)
    (fun v => hS.eq_naturalCone hξs ▸ Iff.rfl) (fun v => hT.eq_naturalCone hηs ▸ Iff.rfl) f

end Natural

variable {N N' N₁ N₁' N₂ N₂' : VonNeumannAlgCat.{0}}
  {e : NormalStarAlgHom N.alg (spatialTensor N₁.alg N₂.alg)}
  {e' : NormalStarAlgHom N'.alg (spatialTensor N₁'.alg N₂'.alg)}
  {S₁ : StandardForm N₁.alg} {S₂ : StandardForm N₂.alg} {S : StandardForm N.alg}
  {S₁' : StandardForm N₁'.alg} {S₂' : StandardForm N₂'.alg} {S' : StandardForm N'.alg}
  {w : S.space ≃ₗᵢ[ℂ] HilbertTensor S₁.space S₂.space}
  {w' : S'.space ≃ₗᵢ[ℂ] HilbertTensor S₁'.space S₂'.space}

/-- **A tensor product of standard forms is the natural cone of a tensor product of vectors of
the two cones.** -/
theorem IsTensorStandard.natural_model (he : Function.Bijective e.toStarAlgHom)
    (hw : IsTensorStandard e w) {ξ : S₁.space} (hξ : ξ ∈ S₁.cone)
    (hξs : IsCyclicSeparating S₁.algebra ξ) {η : S₂.space} (hη : η ∈ S₂.cone)
    (hηs : IsCyclicSeparating S₂.algebra η) :
    (∀ x, ∃ a ∈ spatialTensor S₁.algebra S₂.algebra, ∀ v, w (S.rep x v) = a (w v)) ∧
    (∀ a ∈ spatialTensor S₁.algebra S₂.algebra, ∃ x, ∀ v, w (S.rep x v) = a (w v)) ∧
    (∀ v, (isCyclicSeparating_tensorVector hξs hηs).subspace.J (w v) = w (S.J v)) ∧
      ∀ v, v ∈ S.cone ↔ w v ∈ (isCyclicSeparating_tensorVector hξs hηs).naturalCone := by
  let hΩ := isCyclicSeparating_tensorVector hξs hηs
  obtain ⟨Φ, hb, hl, hr⟩ := S₁.exists_bijective_tensor S₂
  obtain ⟨J, hJJ, hJ⟩ := exists_conjugation_tensor S₁.J S₂.J S₁.J_J S₂.J_J
  have hbe : Function.Bijective (Φ.comp e).toStarAlgHom := hb.comp he
  let T : StandardForm N.alg := hΩ.standardForm.pullback (Φ.comp e) hbe
  have hrep : ∀ z v, T.rep z v = (Φ (e z) :
      HilbertTensor S₁.space S₂.space →L[ℂ] HilbertTensor S₁.space S₂.space) v :=
    fun _ _ => rfl
  have hTJ : ∀ v, T.J v = J v := S₁.J_tensor_eq S₂ J hJJ hJ hξ hη hΩ
  have hswap : ∀ (a : S₁.space →L[ℂ] S₁.space) (b : S₂.space →L[ℂ] S₂.space) v,
      J (HilbertTensor.map a b (J v)) =
        HilbertTensor.map (antiConj S₁.J a) (antiConj S₂.J b) v := fun a b v => by
    have h : antiConj J (HilbertTensor.map a b) =
        HilbertTensor.map (antiConj S₁.J a) (antiConj S₂.J b) :=
      HilbertTensor.ext fun v w => by simp [antiConj_apply, hJ]
    rw [← h, antiConj_apply]
  have hright : ∀ z (a : S₁.space →L[ℂ] S₁.space) (b : S₂.space →L[ℂ] S₂.space),
      (Φ (e (star z)) : HilbertTensor S₁.space S₂.space →L[ℂ] HilbertTensor S₁.space S₂.space) =
        HilbertTensor.map a b → ∀ v : HilbertTensor S₁.space S₂.space,
      (T.right z).unop v = HilbertTensor.map (antiConj S₁.J a) (antiConj S₂.J b) v :=
    fun z a b h v => (T.right_apply z v).trans ((hTJ _).trans
      ((congrArg J ((hrep _ _).trans
        ((congrArg (fun c : HilbertTensor S₁.space S₂.space →L[ℂ] HilbertTensor S₁.space S₂.space =>
          c (T.J v)) h).trans (congrArg (HilbertTensor.map a b) (hTJ v))))).trans (hswap a b v)))
  have hT : IsTensorStandard (S := T) (S₁ := S₁) (S₂ := S₂) e
      (LinearIsometryEquiv.refl ℂ _) := by
    refine ⟨fun z x hz => ⟨fun v => ?_, fun v => ?_⟩, fun z y hz => ⟨fun v => ?_, fun v => ?_⟩,
      fun v hv u hu => tensorVector_mem_naturalCone S₁ S₂ hξ hξs hη hηs hΩ hv hu⟩
    · exact (hrep z v).trans (by rw [hz, hl]; rfl)
    · show (T.right z).unop v = leftAmp (S₁.right x).unop v
      have hz' : e (star z) = leftFactor _ (star x) := by
        rw [StarHomClass.map_star e.toStarAlgHom, hz]
        exact Subtype.ext ((congrArg star (HilbertTensor.leftAmp_eq_map _)).trans
          ((HilbertTensor.star_map _ _).trans
            ((congrArg _ (star_one (N₂.space →L[ℂ] N₂.space))).trans
              (HilbertTensor.leftAmp_eq_map _).symm)))
      rw [hright z (S₁.rep (star x)) 1 (by rw [hz', hl, HilbertTensor.leftAmp_eq_map]) v,
        HilbertTensor.leftAmp_eq_map]
      refine DFunLike.congr_fun (congrArg₂ HilbertTensor.map ?_ ?_) v
      · exact ContinuousLinearMap.ext fun u => by rw [antiConj_apply, S₁.right_apply]
      · exact ContinuousLinearMap.ext fun u => by simp [antiConj_apply, S₂.J_J]
    · exact (hrep z v).trans (by rw [hz, hr]; rfl)
    · show (T.right z).unop v = rightAmp (S₂.right y).unop v
      have hz' : e (star z) = rightFactor _ (star y) := by
        rw [StarHomClass.map_star e.toStarAlgHom, hz]
        exact Subtype.ext ((congrArg star (HilbertTensor.rightAmp_eq_map _)).trans
          ((HilbertTensor.star_map _ _).trans
            ((congrArg (fun a : N₁.space →L[ℂ] N₁.space => HilbertTensor.map a _)
              (star_one (N₁.space →L[ℂ] N₁.space))).trans (HilbertTensor.rightAmp_eq_map _).symm)))
      rw [hright z 1 (S₂.rep (star y)) (by rw [hz', hr, HilbertTensor.rightAmp_eq_map]) v,
        HilbertTensor.rightAmp_eq_map]
      refine DFunLike.congr_fun (congrArg₂ HilbertTensor.map ?_ ?_) v
      · exact ContinuousLinearMap.ext fun u => by simp [antiConj_apply, S₁.J_J]
      · exact ContinuousLinearMap.ext fun u => by rw [antiConj_apply, S₂.right_apply]
  obtain ⟨W, hW⟩ := exists_isCanonicalUnitary S T (NormalStarAlgHom.id N.alg) Function.bijective_id
  have hWw : ∀ v, W v = w v := fun v => by
    refine (hw.canonicalUnitary_apply he hT (σ₁ := .id _) (σ₂ := .id _)
      ⟨fun _ _ h => h, fun _ _ h => h, he, he⟩ (isCanonicalUnitary_id S₁) (isCanonicalUnitary_id S₂) hW
      v).trans ?_
    exact congrArg (fun a => a (w v)) HilbertTensor.map_one
  have hrw : ∀ x v, w (S.rep x v) = T.rep x (w v) := fun x v => by
    rw [← hWw, ← hWw]
    exact hW.1 x v
  refine ⟨fun x => ⟨_, (Φ (e x)).2, hrw x⟩, fun a ha => ?_, fun v => ?_, fun v => ?_⟩
  · obtain ⟨x, hx⟩ := hbe.2 ⟨a, ha⟩
    refine ⟨x, fun v => (hrw x v).trans ?_⟩
    exact congrArg (fun b : (spatialTensor S₁.algebra S₂.algebra).toStarSubalgebra =>
      (b : HilbertTensor S₁.space S₂.space →L[ℂ] HilbertTensor S₁.space S₂.space) (w v)) hx
  · rw [← hWw, ← hWw]
    exact (hW.map_J v).symm
  · rw [← hWw]
    exact hW.2 v

/-- **A tensor product of cone maps is a cone map.** -/
theorem IsConeMap.tensor [SeparableSpace N₁.space] [SeparableSpace N₂.space]
    [SeparableSpace N₁'.space] [SeparableSpace N₂'.space]
    (he : Function.Bijective e.toStarAlgHom) (he' : Function.Bijective e'.toStarAlgHom)
    (hw : IsTensorStandard e w) (hw' : IsTensorStandard e' w')
    {f₁ : S₁.space →L[ℂ] S₁'.space} (h₁ : IsConeMap S₁ S₁' f₁)
    {f₂ : S₂.space →L[ℂ] S₂'.space} (h₂ : IsConeMap S₂ S₂' f₂)
    {f : S.space →L[ℂ] S'.space} (hf : ∀ v, w' (f v) = HilbertTensor.map f₁ f₂ (w v)) :
    IsConeMap S S' f := by
  obtain ⟨ξ, hξ, hξs⟩ := S₁.exists_isCyclicSeparating
  obtain ⟨η, hη, hηs⟩ := S₂.exists_isCyclicSeparating
  obtain ⟨ξ', hξ', hξs'⟩ := S₁'.exists_isCyclicSeparating
  obtain ⟨η', hη', hηs'⟩ := S₂'.exists_isCyclicSeparating
  obtain ⟨hm, hm', hJ, hC⟩ := hw.natural_model he hξ hξs hη hηs
  obtain ⟨hn, hn', hJ', hC'⟩ := hw'.natural_model he' hξ' hξs' hη' hηs'
  rw [isConeMap_iff w w' _ _ hm hm' hn hn' hJ hJ' hC hC' f]
  have e₀ : (w'.toContinuousLinearEquiv : S'.space →L[ℂ] HilbertTensor S₁'.space S₂'.space) ∘L f ∘L
      (w.symm.toContinuousLinearEquiv : HilbertTensor S₁.space S₂.space →L[ℂ] S.space) =
      HilbertTensor.map f₁ f₂ :=
    ContinuousLinearMap.ext fun v => (hf _).trans
      (congrArg (HilbertTensor.map f₁ f₂) (w.apply_symm_apply v))
  rw [e₀]
  have hg₁ : IsPositiveMap hξs hξs' f₁ := (isConeMap_iff_natural hξ hξs hξ' hξs' f₁).1 @h₁
  have hg₂ : IsPositiveMap hηs hηs' f₂ := (isConeMap_iff_natural hη hηs hη' hηs' f₂).1 @h₂
  intro P _ y z hy hz
  exact IsPositiveMap.tensor @hg₁ @hg₂ y z hy hz

end FieldTheoryResults.ConformalNets
