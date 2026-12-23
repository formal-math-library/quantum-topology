/-
Vertical fusion of intertwiners and tensor products.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorTensorLaws.Reassociation
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorTensorLaws.TensorStandard
import Canon.Lemmas.ConformalNet.Intertwiners
import Canon.FieldTheoryResults.ConformalNets.Fused

/-!
# Vertical fusion is compatible with tensor products

For sectors `L₁ = H₁ ⊗ K₁` and `L₂ = H₂ ⊗ K₂` the vertical fusion of `L₁` and `L₂` is the tensor
product of the two vertical fusions by the unitary intertwiner that carries
`(ξ₁ ⊗ ξ₂) ⊠ (η₁ ⊗ η₂)` to `(ξ₁ ⊠ η₁) ⊗ (ξ₂ ⊠ η₂)`. It is natural: it carries the fusion of
tensor products of intertwiners to the tensor product of their fusions.

## Main results

* `FieldTheoryResults.ConformalNets.exists_isVerticalInterchange`: the unitary intertwiner.
* `FieldTheoryResults.ConformalNets.IsVerticalInterchange.natural`: naturality.
-/

open VonNeumannAlgebra VonNeumannAlgebra.HilbertTensor VonNeumannAlgebra.StandardForm ConformalNet
  CategoryTheory

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

open BiInterval (standard)

variable {A A' B B' P Q : Net} {τ : Net.TensorProduct A A' P} {σ : Net.TensorProduct B B' Q}
  {D E G : BicolouredNet A B} {D' E' G' : BicolouredNet A' B'} {F₁ F₂ F₃ : BicolouredNet P Q}
  {φ₁ : BicolouredNet.TensorProduct τ σ D D' F₁} {φ₂ : BicolouredNet.TensorProduct τ σ E E' F₂}
  {φ₃ : BicolouredNet.TensorProduct τ σ G G' F₃}
  {S₁ : StandardForm (E.alg standard).alg} {S₂ : StandardForm (E'.alg standard).alg}
  {S : StandardForm (F₂.alg standard).alg}
  {H₁ : ConformalNet.Sector D E} {H₂ : ConformalNet.Sector E G} {H : ConformalNet.Sector D G}
  {K₁ : ConformalNet.Sector D' E'} {K₂ : ConformalNet.Sector E' G'}
  {K : ConformalNet.Sector D' G'} {L₁ : ConformalNet.Sector F₁ F₂}
  {L₂ : ConformalNet.Sector F₂ F₃} {L L' : ConformalNet.Sector F₁ F₃}

/-- `Θ` carries `(ξ₁ ⊗ ξ₂) ⊠ (η₁ ⊗ η₂)` to `(ξ₁ ⊠ η₁) ⊗ (ξ₂ ⊠ η₂)`. -/
def IsVerticalInterchange (c₁ : VerticalFusion S₁ H₁ H₂ H) (c₂ : VerticalFusion S₂ K₁ K₂ K)
    (c : VerticalFusion S L₁ L₂ L) (w : S.space ≃ₗᵢ[ℂ] HilbertTensor S₁.space S₂.space)
    (U₁ : L₁.space ≃ₗᵢ[ℂ] HilbertTensor H₁.space K₁.space)
    (U₂ : L₂.space ≃ₗᵢ[ℂ] HilbertTensor H₂.space K₂.space)
    (U : L'.space ≃ₗᵢ[ℂ] HilbertTensor H.space K.space) (Θ : L.space →L[ℂ] L'.space) : Prop :=
  ∀ (ξ₁ : S₁.boundedVectors H₁.toBimodule) (ξ₂ : S₂.boundedVectors K₁.toBimodule)
    (ξ : S.boundedVectors L₁.toBimodule) η₁ η₂,
    (∀ v, U₁ (ξ.1 v) = map ξ₁.1 ξ₂.1 (w v)) →
    U (Θ (c.iso (c.product.tmul ξ (U₂.symm (tensorVector η₁ η₂))))) =
      tensorVector (c₁.iso (c₁.product.tmul ξ₁ η₁)) (c₂.iso (c₂.product.tmul ξ₂ η₂))

variable {U₁ : L₁.space ≃ₗᵢ[ℂ] HilbertTensor H₁.space K₁.space}
  {U₂ : L₂.space ≃ₗᵢ[ℂ] HilbertTensor H₂.space K₂.space}
  {U : L'.space ≃ₗᵢ[ℂ] HilbertTensor H.space K.space}
  {w : S.space ≃ₗᵢ[ℂ] HilbertTensor S₁.space S₂.space}

/-- Two operators out of a vertical fusion of tensor products are equal when they agree on the
vectors `(ξ₁ ⊗ ξ₂) ⊠ (η₁ ⊗ η₂)`. -/
theorem ext_verticalFusion_tensor {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (h₁ : Sector.IsTensor φ₁ φ₂ H₁ K₁ L₁ U₁) (hw : IsTensorStandard (φ₂.iso standard) w)
    (c : VerticalFusion S L₁ L₂ L) {T T' : L.space →L[ℂ] X}
    (h : ∀ (ξ₁ : S₁.boundedVectors H₁.toBimodule) (ξ₂ : S₂.boundedVectors K₁.toBimodule)
      (ξ : S.boundedVectors L₁.toBimodule) η₁ η₂, (∀ v, U₁ (ξ.1 v) = map ξ₁.1 ξ₂.1 (w v)) →
        T (c.iso (c.product.tmul ξ (U₂.symm (tensorVector η₁ η₂)))) =
          T' (c.iso (c.product.tmul ξ (U₂.symm (tensorVector η₁ η₂))))) : T = T' := by
  have he : T ∘L c.iso.toLinearIsometry.toContinuousLinearMap =
      T' ∘L c.iso.toLinearIsometry.toContinuousLinearMap :=
    ext_tmul_tensor (X₁ := H₁.toBimodule) (X₂ := K₁.toBimodule) (X := L₁.toBimodule) (U := U₁)
      (Y₁ := H₂.toBimodule) (Y₂ := K₂.toBimodule) (Y := L₂.toBimodule) (V := U₂)
      (φ₂.bijective standard) hw.isTensorSplit (fun _ _ hz v => h₁.right_leftFactor hz v)
      (fun _ _ hz v => h₁.right_rightFactor hz v) c.product fun _ _ _ _ _ => h _ _ _ _ _
  refine ContinuousLinearMap.ext fun v => ?_
  obtain ⟨t, rfl⟩ := c.iso.surjective v
  exact DFunLike.congr_fun he t

/-- The interchange is unique. -/
theorem IsVerticalInterchange.eq {c₁ : VerticalFusion S₁ H₁ H₂ H}
    {c₂ : VerticalFusion S₂ K₁ K₂ K} {c : VerticalFusion S L₁ L₂ L}
    {Θ Θ' : L.space →L[ℂ] L'.space} (h₁ : Sector.IsTensor φ₁ φ₂ H₁ K₁ L₁ U₁)
    (hw : IsTensorStandard (φ₂.iso standard) w) (hΘ : IsVerticalInterchange c₁ c₂ c w U₁ U₂ U Θ)
    (hΘ' : IsVerticalInterchange c₁ c₂ c w U₁ U₂ U Θ') : Θ = Θ' :=
  ext_verticalFusion_tensor h₁ hw c fun ξ₁ ξ₂ ξ η₁ η₂ hξ =>
    U.injective ((hΘ ξ₁ ξ₂ ξ η₁ η₂ hξ).trans (hΘ' ξ₁ ξ₂ ξ η₁ η₂ hξ).symm)

/-- **Vertical fusion of tensor products is the tensor product of the vertical fusions**, by a
unitary intertwiner. -/
theorem exists_isVerticalInterchange (hP : P.IsConformal) (hQ : Q.IsConformal)
    (hF₁ : F₁.IsDefect) (hF₃ : F₃.IsDefect)
    (h₁ : Sector.IsTensor φ₁ φ₂ H₁ K₁ L₁ U₁) (h₂ : Sector.IsTensor φ₂ φ₃ H₂ K₂ L₂ U₂)
    (h : Sector.IsTensor φ₁ φ₃ H K L' U) (hw : IsTensorStandard (φ₂.iso standard) w)
    (c₁ : VerticalFusion S₁ H₁ H₂ H) (c₂ : VerticalFusion S₂ K₁ K₂ K)
    (c : VerticalFusion S L₁ L₂ L) :
    ∃ (Θ : Sector.Hom L L') (W : L.space ≃ₗᵢ[ℂ] L'.space),
      (∀ v, Θ.toCLM v = W v) ∧ IsVerticalInterchange c₁ c₂ c w U₁ U₂ U Θ.toCLM := by
  obtain ⟨ιM, hιM, hιM'⟩ := (φ₁.iso standard).exists_inverse (φ₁.bijective standard)
  obtain ⟨ι, hι, hι'⟩ := (φ₂.iso standard).exists_inverse (φ₂.bijective standard)
  obtain ⟨ιP, hιP, hιP'⟩ := (φ₃.iso standard).exists_inverse (φ₃.bijective standard)
  have hM : ∀ z, φ₁.iso standard (ιM z) = z := fun z => congrArg (fun f => f z) hιM'
  have hN : ∀ z, φ₂.iso standard (ι z) = z := fun z => congrArg (fun f => f z) hι'
  have hO : ∀ z, φ₃.iso standard (ιP z) = z := fun z => congrArg (fun f => f z) hιP'
  have hιb : Function.Bijective ι.toStarAlgHom := Function.bijective_iff_has_inverse.2
    ⟨φ₂.iso standard, hN, fun z => congrArg (fun f => f z) hι⟩
  let X₀ := L₁.toBimodule.restrict (NormalStarAlgHom.id _) ι
  let Y₀ := L₂.toBimodule.restrict ι (NormalStarAlgHom.id _)
  let F := c.product.pullMiddle (X' := X₀) (Y' := Y₀) ι hιb (LinearIsometryEquiv.refl ℂ _)
    (fun _ _ => rfl) (fun _ _ => rfl) (LinearIsometryEquiv.refl ℂ _) (fun _ _ => rfl)
    (fun _ _ => rfl)
  obtain ⟨e, he, hel, her⟩ := F.exists_tensorEquiv c₁.product c₂.product w
    (fun x v => (hw.1 _ x (hN _)).1 v) (fun y v => (hw.2.1 _ y (hN _)).1 v)
    (fun x v => (hw.1 _ x (hN _)).2 v) (fun y v => (hw.2.1 _ y (hN _)).2 v)
    U₁ (fun y v => h₁.right_leftFactor (hN _) v) (fun y v => h₁.right_rightFactor (hN _) v)
    U₂ (fun x v => h₂.left_leftFactor (hN _) v) (fun y v => h₂.left_rightFactor (hN _) v)
  obtain ⟨m, hm⟩ := exists_tensorUnitary c₁.iso c₂.iso
  let e' : c.product.toBimodule.space ≃ₗᵢ[ℂ]
      HilbertTensor c₁.product.toBimodule.space c₂.product.toBimodule.space := e
  let W : L.toBimodule.space ≃ₗᵢ[ℂ] L'.toBimodule.space :=
    ((c.iso.symm.trans e').trans m).trans U.symm
  have hW : ∀ v, U (W v) = m (e' (c.iso.symm v)) := fun v => U.apply_symm_apply _
  have hml : ∀ {a : c₁.product.toBimodule.space →L[ℂ] c₁.product.toBimodule.space}
      {b : H.space →L[ℂ] H.space}, (∀ x, c₁.iso (a x) = b (c₁.iso x)) →
      ∀ t, m (leftAmp a t) = leftAmp b (m t) := fun {a b} hab t => by
    refine DFunLike.congr_fun (HilbertTensor.ext
      (f := m.toLinearIsometry.toContinuousLinearMap ∘L leftAmp a)
      (g := leftAmp b ∘L m.toLinearIsometry.toContinuousLinearMap) fun x y => ?_) t
    show m (leftAmp a (tensorVector x y)) = leftAmp b (m (tensorVector x y))
    rw [leftAmp_tensorVector, hm, hm, leftAmp_tensorVector, hab]
  have hmr : ∀ {a : c₂.product.toBimodule.space →L[ℂ] c₂.product.toBimodule.space}
      {b : K.space →L[ℂ] K.space}, (∀ y, c₂.iso (a y) = b (c₂.iso y)) →
      ∀ t, m (rightAmp a t) = rightAmp b (m t) := fun {a b} hab t => by
    refine DFunLike.congr_fun (HilbertTensor.ext
      (f := m.toLinearIsometry.toContinuousLinearMap ∘L rightAmp a)
      (g := rightAmp b ∘L m.toLinearIsometry.toContinuousLinearMap) fun x y => ?_) t
    show m (rightAmp a (tensorVector x y)) = rightAmp b (m (tensorVector x y))
    rw [rightAmp_tensorVector, hm, hm, rightAmp_tensorVector, hab]
  have hL : ∀ z v, c.iso.symm (L.toBimodule.left z v) =
      c.product.toBimodule.left z (c.iso.symm v) := fun z v => by
    refine c.iso.injective ?_
    refine (c.iso.apply_symm_apply _).trans ?_
    exact ((c.isBimoduleUnitary.1 z (c.iso.symm v)).trans
      (congrArg (L.toBimodule.left z) (c.iso.apply_symm_apply v))).symm
  have hR : ∀ z v, c.iso.symm ((L.toBimodule.right z).unop v) =
      (c.product.toBimodule.right z).unop (c.iso.symm v) := fun z v => by
    refine c.iso.injective ?_
    refine (c.iso.apply_symm_apply _).trans ?_
    exact ((c.isBimoduleUnitary.2 z (c.iso.symm v)).trans
      (congrArg (L.toBimodule.right z).unop (c.iso.apply_symm_apply v))).symm
  have hlone : ∀ {E₁ E₂ : Type} [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
      [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] (a : E₁ →L[ℂ] E₁) (b : E₂ →L[ℂ] E₂),
      b = 1 → map a b = leftAmp a := fun a b hb => by rw [hb, leftAmp_eq_map]
  have hrone : ∀ {E₁ E₂ : Type} [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
      [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] (a : E₁ →L[ℂ] E₁) (b : E₂ →L[ℂ] E₂),
      a = 1 → map a b = rightAmp b := fun a b ha => by rw [ha, rightAmp_eq_map]
  have key : ∀ {a : c.product.toBimodule.space →L[ℂ] c.product.toBimodule.space}
      {f : HilbertTensor c₁.product.toBimodule.space c₂.product.toBimodule.space →L[ℂ]
        HilbertTensor c₁.product.toBimodule.space c₂.product.toBimodule.space}
      {g : HilbertTensor H.space K.space →L[ℂ] HilbertTensor H.space K.space}
      {l : L.toBimodule.space →L[ℂ] L.toBimodule.space}
      {l' : L'.toBimodule.space →L[ℂ] L'.toBimodule.space},
      (∀ v, c.iso.symm (l v) = a (c.iso.symm v)) → (∀ u, e' (a u) = f (e' u)) →
      (∀ t, m (f t) = g (m t)) → (∀ u, U (l' u) = g (U u)) → ∀ v, W (l v) = l' (W v) :=
    fun h₀ h₁ h₂ h₃ v => U.injective <| by rw [hW, h₀, h₁, h₂, h₃, hW]
  have hl₁ : ∀ z x, φ₁.iso standard z = leftFactor _ x →
      ∀ v, W (L.toBimodule.left z v) = L'.toBimodule.left z (W v) := fun z x hz =>
    key (hL z) (fun u => (hel z x 1 (fun v => (h₁.left_leftFactor hz v).trans
        (congrArg (fun T => T (U₁ v)) (hlone (H₁.toBimodule.left x) _
          (map_one K₁.toBimodule.left)).symm)) u).trans
      (congrArg (fun T => T (e' u)) (hlone _ _ (map_one c₂.product.toBimodule.left))))
      (hml (c₁.isBimoduleUnitary.1 x)) (fun u => h.left_leftFactor hz u)
  have hl₂ : ∀ z y, φ₁.iso standard z = rightFactor _ y →
      ∀ v, W (L.toBimodule.left z v) = L'.toBimodule.left z (W v) := fun z y hz =>
    key (hL z) (fun u => (hel z 1 y (fun v => (h₁.left_rightFactor hz v).trans
        (congrArg (fun T => T (U₁ v)) (hrone _ (K₁.toBimodule.left y)
          (map_one H₁.toBimodule.left)).symm)) u).trans
      (congrArg (fun T => T (e' u)) (hrone _ _ (map_one c₁.product.toBimodule.left))))
      (hmr (c₂.isBimoduleUnitary.1 y)) (fun u => h.left_rightFactor hz u)
  have hr₁ : ∀ z x, φ₃.iso standard z = leftFactor _ x →
      ∀ v, W ((L.toBimodule.right z).unop v) = (L'.toBimodule.right z).unop (W v) := fun z x hz =>
    key (hR z) (fun u => (her z x 1 (fun v => (h₂.right_leftFactor hz v).trans
        (congrArg (fun T => T (U₂ v)) (hlone (H₂.toBimodule.right x).unop _
          (congrArg MulOpposite.unop (map_one K₂.toBimodule.right))).symm)) u).trans
      (congrArg (fun T => T (e' u))
        (hlone _ _ (congrArg MulOpposite.unop (map_one c₂.product.toBimodule.right)))))
      (hml (c₁.isBimoduleUnitary.2 x)) (fun u => h.right_leftFactor hz u)
  have hr₂ : ∀ z y, φ₃.iso standard z = rightFactor _ y →
      ∀ v, W ((L.toBimodule.right z).unop v) = (L'.toBimodule.right z).unop (W v) := fun z y hz =>
    key (hR z) (fun u => (her z 1 y (fun v => (h₂.right_rightFactor hz v).trans
        (congrArg (fun T => T (U₂ v)) (hrone _ (K₂.toBimodule.right y).unop
          (congrArg MulOpposite.unop (map_one H₂.toBimodule.right))).symm)) u).trans
      (congrArg (fun T => T (e' u))
        (hrone _ _ (congrArg MulOpposite.unop (map_one c₁.product.toBimodule.right)))))
      (hmr (c₂.isBimoduleUnitary.2 y)) (fun u => h.right_rightFactor hz u)
  obtain ⟨hl, hr⟩ := (L.toBimodule.restrict ιM ιP).intertwines_of_factors
    (L'.toBimodule.restrict ιM ιP) W (fun x => hl₁ _ x (hM _)) (fun y => hl₂ _ y (hM _))
    (fun x => hr₁ _ x (hO _)) (fun y => hr₂ _ y (hO _))
  have hback₁ : ∀ z, ιM (φ₁.iso standard z) = z := fun z => congrArg (fun f => f z) hιM
  have hback₃ : ∀ z, ιP (φ₃.iso standard z) = z := fun z => congrArg (fun f => f z) hιP
  have hl' : ∀ z v, W (L.toBimodule.left z v) = L'.toBimodule.left z (W v) := fun z v => by
    have h' := hl (φ₁.iso standard z) v
    change W (L.toBimodule.left (ιM (φ₁.iso standard z)) v) =
      L'.toBimodule.left (ιM (φ₁.iso standard z)) (W v) at h'
    rwa [hback₁] at h'
  have hr' : ∀ z v, W ((L.toBimodule.right z).unop v) = (L'.toBimodule.right z).unop (W v) :=
    fun z v => by
      have h' := hr (φ₃.iso standard z) v
      change W ((L.toBimodule.right (ιP (φ₃.iso standard z))).unop v) =
        (L'.toBimodule.right (ιP (φ₃.iso standard z))).unop (W v) at h'
      rwa [hback₃] at h'
  obtain ⟨Θ, hΘ⟩ := Sector.exists_hom hP hQ hF₁ hF₃ (Bimodule.isoOfUnitary W hl' hr').hom
  refine ⟨Θ, W, fun v => by rw [hΘ]; rfl, fun ξ₁ ξ₂ ξ η₁ η₂ hξ => ?_⟩
  rw [hΘ]
  show U (W (c.iso (c.product.tmul ξ (U₂.symm (tensorVector η₁ η₂))))) = _
  refine ((hW _).trans (congrArg (fun u => m (e' u)) (c.iso.symm_apply_apply _))).trans ?_
  let ξ₀ : (S.pullback ι hιb).boundedVectors X₀ :=
    ⟨ξ.1, mem_boundedVectors.2 fun y => mem_boundedVectors.1 ξ.2 (ι y)⟩
  exact (congrArg m (he ξ₁ ξ₂ ξ₀ η₁ η₂ hξ)).trans (hm _ _)

/-- **The interchange is natural** in both factors and both fusions. -/
theorem IsVerticalInterchange.natural {H₁' : ConformalNet.Sector D E}
    {H₂' : ConformalNet.Sector E G} {H' : ConformalNet.Sector D G}
    {K₁' : ConformalNet.Sector D' E'} {K₂' : ConformalNet.Sector E' G'}
    {K' : ConformalNet.Sector D' G'} {M₁ : ConformalNet.Sector F₁ F₂}
    {M₂ : ConformalNet.Sector F₂ F₃} {M M' : ConformalNet.Sector F₁ F₃}
    {U₁' : M₁.space ≃ₗᵢ[ℂ] HilbertTensor H₁'.space K₁'.space}
    {U₂' : M₂.space ≃ₗᵢ[ℂ] HilbertTensor H₂'.space K₂'.space}
    {U' : M'.space ≃ₗᵢ[ℂ] HilbertTensor H'.space K'.space}
    {c₁ : VerticalFusion S₁ H₁ H₂ H} {c₂ : VerticalFusion S₂ K₁ K₂ K}
    {c : VerticalFusion S L₁ L₂ L} {c₁' : VerticalFusion S₁ H₁' H₂' H'}
    {c₂' : VerticalFusion S₂ K₁' K₂' K'} {c' : VerticalFusion S M₁ M₂ M}
    (h₁ : Sector.IsTensor φ₁ φ₂ H₁ K₁ L₁ U₁) (hw : IsTensorStandard (φ₂.iso standard) w)
    {Θ : L.space →L[ℂ] L'.space} (hΘ : IsVerticalInterchange c₁ c₂ c w U₁ U₂ U Θ)
    {Θ' : M.space →L[ℂ] M'.space} (hΘ' : IsVerticalInterchange c₁' c₂' c' w U₁' U₂' U' Θ')
    {a₁ : Sector.Hom H₁ H₁'} {a₂ : Sector.Hom H₂ H₂'} {a : Sector.Hom H H'}
    {b₁ : Sector.Hom K₁ K₁'} {b₂ : Sector.Hom K₂ K₂'} {b : Sector.Hom K K'}
    {t₁ : Sector.Hom L₁ M₁} {t₂ : Sector.Hom L₂ M₂} {t : Sector.Hom L M}
    {t' : Sector.Hom L' M'}
    (ha : c₁.IsFused c₁' a₁ a₂ a) (hb : c₂.IsFused c₂' b₁ b₂ b) (ht : c.IsFused c' t₁ t₂ t)
    (ht₁ : Sector.IsTensorHom U₁ U₁' a₁ b₁ t₁) (ht₂ : Sector.IsTensorHom U₂ U₂' a₂ b₂ t₂)
    (ht' : Sector.IsTensorHom U U' a b t') : Θ' ∘L t.toCLM = t'.toCLM ∘L Θ := by
  refine ext_verticalFusion_tensor (U₂ := U₂) h₁ hw c fun ξ₁ ξ₂ ξ η₁ η₂ hξ => U'.injective ?_
  let ξ₁' : S₁.boundedVectors H₁'.toBimodule := ⟨a₁.toCLM ∘L ξ₁.1, mem_boundedVectors.2 fun y =>
    ContinuousLinearMap.ext fun v => (congrArg a₁.toCLM
      (DFunLike.congr_fun (mem_boundedVectors.1 ξ₁.2 y) v)).trans
        (DFunLike.congr_fun (a₁.comm_lower _ _ _) (ξ₁.1 v))⟩
  let ξ₂' : S₂.boundedVectors K₁'.toBimodule := ⟨b₁.toCLM ∘L ξ₂.1, mem_boundedVectors.2 fun y =>
    ContinuousLinearMap.ext fun v => (congrArg b₁.toCLM
      (DFunLike.congr_fun (mem_boundedVectors.1 ξ₂.2 y) v)).trans
        (DFunLike.congr_fun (b₁.comm_lower _ _ _) (ξ₂.1 v))⟩
  let ξ' : S.boundedVectors M₁.toBimodule := ⟨t₁.toCLM ∘L ξ.1, mem_boundedVectors.2 fun y =>
    ContinuousLinearMap.ext fun v => (congrArg t₁.toCLM
      (DFunLike.congr_fun (mem_boundedVectors.1 ξ.2 y) v)).trans
        (DFunLike.congr_fun (t₁.comm_lower _ _ _) (ξ.1 v))⟩
  have hξ' : ∀ v, U₁' (ξ'.1 v) = map ξ₁'.1 ξ₂'.1 (w v) := fun v => by
    show U₁' (t₁.toCLM (ξ.1 v)) = _
    rw [isTensorHom_iff.1 ht₁]
    refine ((apply_tensorConj U₁ U₁' a₁.toCLM b₁.toCLM _).trans
      (congrArg (map a₁.toCLM b₁.toCLM) (hξ v))).trans ?_
    exact (DFunLike.congr_fun (HilbertTensor.map_comp a₁.toCLM ξ₁.1 b₁.toCLM ξ₂.1) (w v)).symm
  have hη : t₂.toCLM (U₂.symm (tensorVector η₁ η₂)) =
      U₂'.symm (tensorVector (a₂.toCLM η₁) (b₂.toCLM η₂)) :=
    U₂'.injective ((ht₂ η₁ η₂).trans (U₂'.apply_symm_apply _).symm)
  have htx : t.toCLM (c.iso (c.product.tmul ξ (U₂.symm (tensorVector η₁ η₂)))) =
      c'.iso (c'.product.tmul ξ' (U₂'.symm (tensorVector (a₂.toCLM η₁) (b₂.toCLM η₂)))) := by
    exact c'.iso.symm.injective (((ht.map_tmul ξ ξ' _ fun v => rfl).trans
      (congrArg (c'.product.tmul ξ') hη)).trans (c'.iso.symm_apply_apply _).symm)
  have hax : a.toCLM (c₁.iso (c₁.product.tmul ξ₁ η₁)) =
      c₁'.iso (c₁'.product.tmul ξ₁' (a₂.toCLM η₁)) :=
    c₁'.iso.symm.injective
      ((ha.map_tmul ξ₁ ξ₁' _ fun v => rfl).trans (c₁'.iso.symm_apply_apply _).symm)
  have hbx : b.toCLM (c₂.iso (c₂.product.tmul ξ₂ η₂)) =
      c₂'.iso (c₂'.product.tmul ξ₂' (b₂.toCLM η₂)) :=
    c₂'.iso.symm.injective
      ((hb.map_tmul ξ₂ ξ₂' _ fun v => rfl).trans (c₂'.iso.symm_apply_apply _).symm)
  show U' (Θ' (t.toCLM _)) = U' (t'.toCLM (Θ _))
  rw [htx, hΘ' _ _ _ _ _ hξ', ← hax, ← hbx, isTensorHom_iff.1 ht', apply_tensorConj,
    hΘ _ _ _ _ _ hξ, map_tensorVector]

end FieldTheoryResults.ConformalNets
