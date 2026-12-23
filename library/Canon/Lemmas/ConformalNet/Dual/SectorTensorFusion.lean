/-
Vertical fusion of tensor products of sectors.
-/
import Canon.Lemmas.ConformalNet.Dual.SectorTensor
import Canon.Lemmas.VonNeumann.ConnesFusion.Coherence

/-!
# Vertical fusion of tensor products of sectors

Connes fusion commutes with tensor products, so vertical fusion commutes with tensor products of
sectors and the tensor product of two invertible sectors is invertible.

## Main results

* `VonNeumannAlgebra.RelativeTensorProduct.pullbackMiddle`: a fusion read over an isomorphic
  algebra.
* `VonNeumannAlgebra.Bimodule.IsTensorBimodule.exists_fusion`: fusion of tensor products of
  bimodules over algebras identified with tensor products.
* `ConformalNet.Sector.IsTensor.isVerticalFusion`: fusion of tensor products of sectors.
* `ConformalNet.Sector.IsTensor.isInvertible`: tensor products of invertible sectors.
-/

universe u

open VonNeumannAlgebra
open scoped InnerProductSpace

noncomputable section

namespace VonNeumannAlgebra

open StandardForm HilbertTensor

variable {H H₁ H₂ K K₁ K₂ L L₁ L₂ : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
  [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  [NormedAddCommGroup L₁] [InnerProductSpace ℂ L₁] [CompleteSpace L₁]
  [NormedAddCommGroup L₂] [InnerProductSpace ℂ L₂] [CompleteSpace L₂]
  {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K} {P : VonNeumannAlgebra L}
  {M₁ : VonNeumannAlgebra H₁} {N₁ : VonNeumannAlgebra K₁} {P₁ : VonNeumannAlgebra L₁}
  {M₂ : VonNeumannAlgebra H₂} {N₂ : VonNeumannAlgebra K₂} {P₂ : VonNeumannAlgebra L₂}

/-- A fusion over `N` is one over an algebra `N'` isomorphic to it, for the pulled back standard
form. -/
def RelativeTensorProduct.pullbackMiddle {K' : Type u} [NormedAddCommGroup K']
    [InnerProductSpace ℂ K'] [CompleteSpace K'] {N' : VonNeumannAlgebra K'}
    {S : StandardForm N} {X : Bimodule M N'} {Y : Bimodule N' P} (e : NormalStarAlgHom N' N)
    (he : Function.Bijective e) (ι : NormalStarAlgHom N N') (h : ∀ y, e (ι y) = y)
    (F : RelativeTensorProduct S (X.restrict (.id M) ι) (Y.restrict ι (.id P))) :
    RelativeTensorProduct (S.pullback e he) X Y where
  toBimodule := F.toBimodule
  tmul ξ η := F.tmul ⟨ξ.1, mem_boundedVectors.2 fun y =>
    (congrArg (fun t => ξ.1 ∘L (S.right t).unop) (h y).symm).trans
      (mem_boundedVectors.1 ξ.2 (ι y))⟩ η
  inner_tmul ξ ξ' η η' := by
    refine (F.inner_tmul _ _ η η').trans (congrArg (fun n => ⟪η, Y.left n η'⟫_ℂ) (he.1 ?_))
    refine (h _).trans (S.rep_injective ?_)
    exact (rep_innerN _ _).trans (rep_innerN (S := S.pullback e he) ξ ξ').symm
  dense_span := F.dense_span.mono (Submodule.span_mono (by
    rintro _ ⟨⟨ξ, η⟩, rfl⟩
    refine ⟨(⟨ξ.1, mem_boundedVectors.2 fun y => ?_⟩, η), rfl⟩
    show ξ.1 ∘L (S.right (e y)).unop = (X.right y).unop ∘L ξ.1
    exact (mem_boundedVectors.1 ξ.2 (e y)).trans
      (congrArg (fun t => (X.right t).unop ∘L ξ.1) (he.1 (h (e y))))))
  left_tmul x ξ ξ' η hx := F.left_tmul x _ _ η hx
  tmul_right z ξ η := F.tmul_right z _ η

/-- Three operators intertwined by three unitaries are intertwined by their composite. -/
theorem conj_amp {A B C E : Type u} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [NormedAddCommGroup C] [InnerProductSpace ℂ C]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (c : A ≃ₗᵢ[ℂ] B) (m : B ≃ₗᵢ[ℂ] C)
    (W : E ≃ₗᵢ[ℂ] C) {T : A →L[ℂ] A} {f : B →L[ℂ] B} {g : C →L[ℂ] C} {T' : E →L[ℂ] E}
    (h₁ : ∀ v, c (T v) = f (c v)) (h₂ : ∀ v, m (f v) = g (m v)) (h₃ : ∀ v, W (T' v) = g (W v))
    (v : A) : ((c.trans m).trans W.symm) (T v) = T' (((c.trans m).trans W.symm) v) := by
  refine W.injective ?_
  rw [h₃]
  simp [h₁, h₂]

namespace Bimodule

/-- `X` is the tensor product of `X₁` and `X₂` by the unitary `U`, the algebras being read as
tensor products through `eM` and `eN`. -/
structure IsTensorBimodule (eM : NormalStarAlgHom M (spatialTensor M₁ M₂))
    (eN : NormalStarAlgHom N (spatialTensor N₁ N₂)) (X : Bimodule M N) (X₁ : Bimodule M₁ N₁)
    (X₂ : Bimodule M₂ N₂) (U : X.space ≃ₗᵢ[ℂ] HilbertTensor X₁.space X₂.space) : Prop where
  /-- The left action of the first factor. -/
  left₁ : ∀ z x, eM z = leftFactor M₂ x → ∀ v, U (X.left z v) = leftAmp (X₁.left x) (U v)
  /-- The left action of the second factor. -/
  left₂ : ∀ z y, eM z = rightFactor M₁ y → ∀ v, U (X.left z v) = rightAmp (X₂.left y) (U v)
  /-- The right action of the first factor. -/
  right₁ : ∀ z x, eN z = leftFactor N₂ x →
    ∀ v, U ((X.right z).unop v) = leftAmp (X₁.right x).unop (U v)
  /-- The right action of the second factor. -/
  right₂ : ∀ z y, eN z = rightFactor N₁ y →
    ∀ v, U ((X.right z).unop v) = rightAmp (X₂.right y).unop (U v)

/-- **Fusion commutes with tensor products**, up to a unitary that respects both actions. -/
theorem IsTensorBimodule.exists_fusion [TopologicalSpace.SeparableSpace K₁]
    [TopologicalSpace.SeparableSpace K₂] {eM : NormalStarAlgHom M (spatialTensor M₁ M₂)}
    {eN : NormalStarAlgHom N (spatialTensor N₁ N₂)} {eP : NormalStarAlgHom P (spatialTensor P₁ P₂)}
    (hM : Function.Bijective eM) (hN : Function.Bijective eN) (hP : Function.Bijective eP)
    {X : Bimodule M N} {X₁ : Bimodule M₁ N₁} {X₂ : Bimodule M₂ N₂}
    {U : X.space ≃ₗᵢ[ℂ] HilbertTensor X₁.space X₂.space}
    (hX : IsTensorBimodule eM eN X X₁ X₂ U) {Y : Bimodule N P} {Y₁ : Bimodule N₁ P₁}
    {Y₂ : Bimodule N₂ P₂} {V : Y.space ≃ₗᵢ[ℂ] HilbertTensor Y₁.space Y₂.space}
    (hY : IsTensorBimodule eN eP Y Y₁ Y₂ V) {Z : Bimodule M P} {Z₁ : Bimodule M₁ P₁}
    {Z₂ : Bimodule M₂ P₂} {W : Z.space ≃ₗᵢ[ℂ] HilbertTensor Z₁.space Z₂.space}
    (hZ : IsTensorBimodule eM eP Z Z₁ Z₂ W) {S₁ : StandardForm N₁} {S₂ : StandardForm N₂}
    (R₁ : RelativeTensorProduct S₁ X₁ Y₁) (u₁ : R₁.toBimodule.space ≃ₗᵢ[ℂ] Z₁.space)
    (hu₁ : ∀ x v, u₁ (R₁.toBimodule.left x v) = Z₁.left x (u₁ v))
    (hu₁' : ∀ y v, u₁ ((R₁.toBimodule.right y).unop v) = (Z₁.right y).unop (u₁ v))
    (R₂ : RelativeTensorProduct S₂ X₂ Y₂) (u₂ : R₂.toBimodule.space ≃ₗᵢ[ℂ] Z₂.space)
    (hu₂ : ∀ x v, u₂ (R₂.toBimodule.left x v) = Z₂.left x (u₂ v))
    (hu₂' : ∀ y v, u₂ ((R₂.toBimodule.right y).unop v) = (Z₂.right y).unop (u₂ v)) :
    ∃ (S : StandardForm N) (R : RelativeTensorProduct S X Y)
      (u : R.toBimodule.space ≃ₗᵢ[ℂ] Z.space),
      (∀ x v, u (R.toBimodule.left x v) = Z.left x (u v)) ∧
        ∀ y v, u ((R.toBimodule.right y).unop v) = (Z.right y).unop (u v) := by
  obtain ⟨T, q, hql, hqr, hql', hqr', -⟩ := S₁.exists_tensor S₂
  obtain ⟨ιM, hιM, hιM'⟩ := eM.exists_inverse hM
  obtain ⟨ιN, -, hιN⟩ := eN.exists_inverse hN
  obtain ⟨ιP, hιP, hιP'⟩ := eP.exists_inverse hP
  have hM' : ∀ z, eM (ιM z) = z := fun z => congrArg (fun f => f z) hιM'
  have hN' : ∀ z, eN (ιN z) = z := fun z => congrArg (fun f => f z) hιN
  have hP' : ∀ z, eP (ιP z) = z := fun z => congrArg (fun f => f z) hιP'
  obtain ⟨F⟩ := T.nonempty_relativeTensorProduct (X.restrict (.id M) ιN) (Y.restrict ιN (.id P))
  obtain ⟨c, -, hcl, hcr⟩ := F.exists_tensorEquiv R₁ R₂ q hql hqr hql' hqr' U
    (fun y v => hX.right₁ _ _ (hN' _) v) (fun y v => hX.right₂ _ _ (hN' _) v)
    V (fun x v => hY.left₁ _ _ (hN' _) v) (fun x v => hY.left₂ _ _ (hN' _) v)
  obtain ⟨m, hml, hmr⟩ := exists_tensorCongr u₁ u₂
  have hlone : ∀ {E₁ E₂ : Type u} [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
      [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] (a : E₁ →L[ℂ] E₁) (b : E₂ →L[ℂ] E₂),
      b = 1 → map a b = leftAmp a := fun a b h => by rw [h, leftAmp_eq_map]
  have hrone : ∀ {E₁ E₂ : Type u} [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
      [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] (a : E₁ →L[ℂ] E₁) (b : E₂ →L[ℂ] E₂),
      a = 1 → map a b = rightAmp b := fun a b h => by rw [h, rightAmp_eq_map]
  obtain ⟨hl, hr⟩ := (F.toBimodule.restrict ιM ιP).intertwines_of_factors (Z.restrict ιM ιP)
    ((c.trans m).trans W.symm)
    (fun x v => conj_amp c m W
      (fun v => (hcl (ιM (leftFactor M₂ x)) x 1
        (fun v => (hX.left₁ _ _ (hM' _) v).trans
          (congrArg (fun T => T (U v)) (hlone (X₁.left x) _ (map_one X₂.left)).symm)) v).trans
        (congrArg (fun T => T (c v)) (hlone _ _ (map_one R₂.toBimodule.left))))
      (hml _ _ (hu₁ x)) (hZ.left₁ _ _ (hM' _)) v)
    (fun y v => conj_amp c m W
      (fun v => (hcl (ιM (rightFactor M₁ y)) 1 y
        (fun v => (hX.left₂ _ _ (hM' _) v).trans
          (congrArg (fun T => T (U v)) (hrone _ (X₂.left y) (map_one X₁.left)).symm)) v).trans
        (congrArg (fun T => T (c v)) (hrone _ _ (map_one R₁.toBimodule.left))))
      (hmr _ _ (hu₂ y)) (hZ.left₂ _ _ (hM' _)) v)
    (fun x v => conj_amp c m W
      (fun v => (hcr (ιP (leftFactor P₂ x)) x 1
        (fun v => (hY.right₁ _ _ (hP' _) v).trans
          (congrArg (fun T => T (V v))
            (hlone (Y₁.right x).unop _ (congrArg MulOpposite.unop (map_one Y₂.right))).symm))
        v).trans
        (congrArg (fun T => T (c v))
          (hlone _ _ (congrArg MulOpposite.unop (map_one R₂.toBimodule.right)))))
      (hml _ _ (hu₁' x)) (hZ.right₁ _ _ (hP' _)) v)
    (fun y v => conj_amp c m W
      (fun v => (hcr (ιP (rightFactor P₁ y)) 1 y
        (fun v => (hY.right₂ _ _ (hP' _) v).trans
          (congrArg (fun T => T (V v))
            (hrone _ (Y₂.right y).unop (congrArg MulOpposite.unop (map_one Y₁.right))).symm))
        v).trans
        (congrArg (fun T => T (c v))
          (hrone _ _ (congrArg MulOpposite.unop (map_one R₁.toBimodule.right)))))
      (hmr _ _ (hu₂' y)) (hZ.right₂ _ _ (hP' _)) v)
  refine ⟨T.pullback eN hN, F.pullbackMiddle eN hN ιN hN',
    (c.trans m).trans W.symm, fun z v => ?_, fun z v => ?_⟩
  · have hz : ιM (eM z) = z := congrArg (fun f => f z) hιM
    exact (congrArg (fun t => ((c.trans m).trans W.symm) (F.toBimodule.left t v)) hz.symm).trans
      ((hl (eM z) v).trans (congrArg (fun t => Z.left t (((c.trans m).trans W.symm) v)) hz))
  · have hz : ιP (eP z) = z := congrArg (fun f => f z) hιP
    exact (congrArg (fun t => ((c.trans m).trans W.symm) ((F.toBimodule.right t).unop v))
      hz.symm).trans ((hr (eP z) v).trans
        (congrArg (fun t => (Z.right t).unop (((c.trans m).trans W.symm) v)) hz))

end Bimodule

end VonNeumannAlgebra

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

open TopologicalSpace

variable {A A' B B' P Q : Net} {τ : Net.TensorProduct A A' P} {σ : Net.TensorProduct B B' Q}
  {D E G : BicolouredNet A B} {D' E' G' : BicolouredNet A' B'} {F₁ F₂ F₃ : BicolouredNet P Q}
  {φ₁ : BicolouredNet.TensorProduct τ σ D D' F₁} {φ₂ : BicolouredNet.TensorProduct τ σ E E' F₂}
  {φ₃ : BicolouredNet.TensorProduct τ σ G G' F₃}
  {H₁ : Sector D E} {H₂ : Sector E G} {H : Sector D G}
  {K₁ : Sector D' E'} {K₂ : Sector E' G'} {K : Sector D' G'}
  {L₁ : Sector F₁ F₂} {L₂ : Sector F₂ F₃} {L : Sector F₁ F₃}
  {U₁ : L₁.space ≃ₗᵢ[ℂ] HilbertTensor H₁.space K₁.space}
  {U₂ : L₂.space ≃ₗᵢ[ℂ] HilbertTensor H₂.space K₂.space}
  {U : L.space ≃ₗᵢ[ℂ] HilbertTensor H.space K.space}

namespace Sector

/-- The bimodule of a tensor product of sectors is the tensor product of their bimodules. -/
theorem IsTensor.isTensorBimodule (h : IsTensor φ₁ φ₂ H₁ K₁ L₁ U₁) :
    L₁.toBimodule.IsTensorBimodule (φ₁.iso BiInterval.standard) (φ₂.iso BiInterval.standard)
      H₁.toBimodule K₁.toBimodule U₁ :=
  ⟨fun _ _ hz v => h.left_leftFactor hz v, fun _ _ hz v => h.left_rightFactor hz v,
    fun _ _ hz v => h.right_leftFactor hz v, fun _ _ hz v => h.right_rightFactor hz v⟩

/-- **Vertical fusion commutes with tensor products of sectors.** -/
theorem IsTensor.isVerticalFusion [SeparableSpace (E.alg BiInterval.standard).space]
    [SeparableSpace (E'.alg BiInterval.standard).space]
    (h₁ : IsTensor φ₁ φ₂ H₁ K₁ L₁ U₁) (h₂ : IsTensor φ₂ φ₃ H₂ K₂ L₂ U₂)
    (h : IsTensor φ₁ φ₃ H K L U) (hH : IsVerticalFusion H₁ H₂ H) (hK : IsVerticalFusion K₁ K₂ K) :
    IsVerticalFusion L₁ L₂ L := by
  obtain ⟨S, R, u, hul, hur⟩ := hH
  obtain ⟨T, R', w, hwl, hwr⟩ := hK
  obtain ⟨Z, F, c, hcl, hcr⟩ := h₁.isTensorBimodule.exists_fusion (φ₁.bijective _)
    (φ₂.bijective _) (φ₃.bijective _) h₂.isTensorBimodule h.isTensorBimodule R u hul hur R' w
    hwl hwr
  exact ⟨Z, F, c, hcl, hcr⟩

/-- **The tensor product of two invertible sectors is invertible.** -/
theorem IsTensor.isInvertible [SeparableSpace (D.alg BiInterval.standard).space]
    [SeparableSpace (D'.alg BiInterval.standard).space]
    [SeparableSpace (E.alg BiInterval.standard).space]
    [SeparableSpace (E'.alg BiInterval.standard).space]
    (h₁ : IsTensor φ₁ φ₂ H₁ K₁ L₁ U₁) (hH : H₁.IsInvertible) (hK : K₁.IsInvertible) :
    L₁.IsInvertible := by
  obtain ⟨H', V, W, ⟨hV, hVv⟩, hW, hWv⟩ := hH
  obtain ⟨K', V', W', ⟨hV', hVv'⟩, hW', hWv'⟩ := hK
  obtain ⟨L', U', h'⟩ := exists_tensorProduct φ₂ φ₁ H' K'
  obtain ⟨LV, UV, hLV⟩ := exists_tensorProduct φ₁ φ₁ V V'
  obtain ⟨LW, UW, hLW⟩ := exists_tensorProduct φ₂ φ₂ W W'
  exact ⟨L', LV, LW, ⟨h₁.isVerticalFusion h' hLV hV hV',
      hLV.isVacuum hVv hVv' (.id _) Function.bijective_id (.id _) Function.bijective_id⟩,
    h'.isVerticalFusion h₁ hLW hW hW',
      hLW.isVacuum hWv hWv' (.id _) Function.bijective_id (.id _) Function.bijective_id⟩

end Sector

end ConformalNet
