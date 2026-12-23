/-
The inverse of a reembedding on its image is smooth.
-/
import Canon.Lemmas.Bordism.Higher.ClassifyingSpace.Image

/-!
# The inverse of a reembedding

A reembedding of a family of bordisms is an isomorphism onto its image: the points and the vertical
vectors of the family depend continuously on their images, and smooth functions on the family are
smooth functions on the image.

## Main definitions

* `HigherBord.IsReembedding.point`, `HigherBord.IsReembedding.pullEquiv`: the point of the family
  under a point of the image, and the derivative of the inverse.
* `HigherBord.IsReembedding.preimage`: the vertical vector of the family under one of the image.

## Main results

* `HigherBord.IsReembedding.continuous_preimage`: it depends continuously on the image.
* `HigherBord.IsReembedding.isSmoothAlong_image`: smooth functions on the image.
-/

open Filter Topology Set
open scoped ContDiff

namespace HigherBord

variable {r n d l : ℕ} {k : Fin d → ℕ}

namespace IsReembedding

variable {σ : PBordSimplex r n d k l} {φ : Total r d l → PointInf d}
  {φ' : Total r d l → (Fin r → ℝ) × (Fin d → ℝ) → PointInf d} {N R : ℕ}

/-- A reembedding is injective on the family, also after restriction to enough coordinates. -/
theorem injOn_imageMap (h : IsReembedding σ φ φ') (hR : ∀ i, R ≤ i → ∀ x ∈ σ.M, (φ x).1 i = 0) :
    InjOn (imageMap R φ) σ.M := fun x hx y hy hxy => by
  refine h.injective x hx y hy (congrArg (fun z => z.2.2) hxy)
    (Prod.ext (funext fun i => ?_) (congrArg (fun z => z.2.1) hxy))
  by_cases hi : i < R
  · exact congrFun (congrArg Prod.fst hxy) ⟨i, hi⟩
  · rw [hR i (not_lt.1 hi) x hx, hR i (not_lt.1 hi) y hy]

/-- Near the image of a point, the inverse of a reembedding is the restriction of a smooth map. -/
theorem exists_inverse (h : IsReembedding σ φ φ')
    (hN : ∀ i, N ≤ i → ∀ x ∈ σ.M, (φ x).1 i = 0 ∧ ∀ v ∈ verticalSpace σ.M x, (φ' x v).1 i = 0)
    (hR : R = N + (r + d + 1 - n)) {x : Total r d l} (hx : x ∈ σ.M) :
    ∃ Ψ : Ambient R d l → Ambient r d l, ContDiff ℝ ∞ Ψ ∧
      ∀ᶠ e in 𝓝 (imageMap R φ x).toAmbient, ∀ y ∈ σ.M, (imageMap R φ y).toAmbient = e →
        Ψ e = y.toAmbient ∧ ∀ v ∈ verticalSpace σ.M y,
          fderiv ℝ Ψ e (((φ' y v).truncate R).1, (φ' y v).2, 0) = (v.1, v.2, 0) := by
  obtain ⟨Φ, hΦ, hinj, hs, hev, h₁, h₂⟩ := h.exists_immersion hN hR hx
  obtain ⟨ρl, hρl⟩ := (fderiv ℝ Φ x.toAmbient : Ambient r d l →ₗ[ℝ]
    Ambient R d l).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hinj)
  let ρ : Ambient R d l →L[ℝ] Ambient r d l := LinearMap.toContinuousLinearMap ρl
  have hq : ContDiff ℝ ∞ fun z => ρ (Φ z) := ρ.contDiff.comp hΦ
  have hdq : ∀ v, fderiv ℝ (fun z => ρ (Φ z)) x.toAmbient v = v := fun v => by
    rw [show (fun z => ρ (Φ z)) = ρ ∘ Φ from rfl,
      fderiv_comp _ ρ.differentiableAt (hΦ.differentiable (by simp) _), ρ.fderiv]
    exact LinearMap.congr_fun hρl v
  obtain ⟨τ, hτ, hτq, -⟩ := exists_smooth_localInverse hq hdq
  have hΨ : ContDiff ℝ ∞ fun e => τ (ρ e) := hτ.comp ρ.contDiff
  refine ⟨fun e => τ (ρ e), hΨ, ?_⟩
  have hgood : ∀ᶠ e in 𝓝 x.toAmbient, (∀ᶠ z in 𝓝 e, τ (ρ (Φ z)) = z) ∧
      ∀ y ∈ σ.M, y.toAmbient = e → Φ e = (imageMap R φ y).toAmbient ∧
        ∀ v ∈ verticalSpace σ.M y,
          fderiv ℝ Φ e (v.1, v.2, 0) = (((φ' y v).truncate R).1, (φ' y v).2, 0) :=
    hτq.eventually_nhds.and hev
  have hR' : ∀ i, R ≤ i → ∀ x ∈ σ.M, (φ x).1 i = 0 := fun i hi y hy => (hN i (by omega) y hy).1
  have := h₂ _ hgood
  rw [(hev.self_of_nhds x hx rfl).1] at this
  filter_upwards [this] with e he y hy hye
  obtain ⟨_, ⟨⟨y', hy', rfl⟩, hloc, hval⟩, hy'e⟩ := he ⟨_, ⟨y, hy, rfl⟩, hye⟩
  obtain ⟨hval₁, hval₂⟩ := hval y' hy' rfl
  obtain rfl : y = y' := h.injOn_imageMap hR' hy hy'
    (Total.toAmbient_injective (hye.trans (hy'e.symm.trans hval₁)))
  refine ⟨by rw [← hy'e]; exact hloc.self_of_nhds, fun v hv => ?_⟩
  have hcomp : HasFDerivAt ((fun e => τ (ρ e)) ∘ Φ)
      ((fderiv ℝ (fun e => τ (ρ e)) (Φ y.toAmbient)).comp (fderiv ℝ Φ y.toAmbient)) y.toAmbient :=
    (hΨ.differentiable (by simp) _).hasFDerivAt.comp _ (hΦ.differentiable (by simp) _).hasFDerivAt
  have := hcomp.unique ((hasFDerivAt_id y.toAmbient).congr_of_eventuallyEq hloc)
  rw [← hval₂ v hv, ← hy'e]
  exact DFunLike.congr_fun this _

/-- Smooth functions on a family, carried to the image of the family. -/
theorem isSmoothAlong_image (h : IsReembedding σ φ φ')
    (hN : ∀ i, N ≤ i → ∀ x ∈ σ.M, (φ x).1 i = 0 ∧ ∀ v ∈ verticalSpace σ.M x, (φ' x v).1 i = 0)
    (hR : R = N + (r + d + 1 - n)) {g : Total r d l → ℝ}
    {g' : Total r d l → (Fin r → ℝ) × (Fin d → ℝ) → ℝ} (hg : IsSmoothAlong σ.M g g')
    {f : Total R d l → ℝ} {f' : Total R d l → (Fin R → ℝ) × (Fin d → ℝ) → ℝ}
    (hf : ∀ x ∈ σ.M, f (imageMap R φ x) = g x)
    (hf' : ∀ x ∈ σ.M, ∀ v ∈ verticalSpace σ.M x,
      f' (imageMap R φ x) ((φ' x v).truncate R) = g' x v) :
    IsSmoothAlong (h.image hN hR).M f f' := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨Ψ, hΨ, hΨx⟩ := h.exists_inverse hN hR hx
  obtain ⟨G, hG, hGx⟩ := hg x hx
  refine ⟨G ∘ Ψ, hG.comp hΨ, ?_⟩
  rw [← (hΨx.self_of_nhds x hx rfl).1] at hGx
  filter_upwards [hΨx, hΨ.continuous.continuousAt.eventually hGx] with e he he'
  rintro _ ⟨y, hy, rfl⟩ hye
  obtain ⟨h₀, h₁⟩ := he y hy hye
  obtain ⟨h₂, h₃⟩ := he' y hy h₀.symm
  refine ⟨(hf y hy).trans h₂, fun w hw => ?_⟩
  obtain ⟨v, hv, rfl⟩ := (h.mem_verticalSpace_image hN hR hy w).1 hw
  rw [hf' y hy v hv, h₃ v hv, fderiv_comp _ (hG.differentiable (by simp) _)
    (hΨ.differentiable (by simp) _), ContinuousLinearMap.comp_apply]
  exact congrArg _ (h₁ v hv).symm

/-- The derivative of a reembedding is injective, also after restriction to enough coordinates. -/
theorem injOn_truncate (h : IsReembedding σ φ φ')
    (hN : ∀ i, N ≤ i → ∀ x ∈ σ.M, (φ x).1 i = 0 ∧ ∀ v ∈ verticalSpace σ.M x, (φ' x v).1 i = 0)
    (hR : R = N + (r + d + 1 - n)) {x : Total r d l} (hx : x ∈ σ.M) :
    InjOn (fun v => (φ' x v).truncate R) (verticalSpace σ.M x) := fun v hv w hw hvw => by
  obtain ⟨Ψ, -, hΨ⟩ := h.exists_inverse hN hR hx
  obtain ⟨-, h₁⟩ := hΨ.self_of_nhds x hx rfl
  have h₂ := (h₁ v hv).symm.trans ((congrArg (fun z : (Fin R → ℝ) × (Fin d → ℝ) =>
    fderiv ℝ Ψ (imageMap R φ x).toAmbient (z.1, z.2, 0)) hvw).trans (h₁ w hw))
  exact Prod.ext (congrArg Prod.fst h₂ :) (congrArg (fun z => z.2.1) h₂ :)

/-- The derivative of a reembedding is linear along the fibres. -/
theorem exists_linear (h : IsReembedding σ φ φ')
    (hN : ∀ i, N ≤ i → ∀ x ∈ σ.M, (φ x).1 i = 0 ∧ ∀ v ∈ verticalSpace σ.M x, (φ' x v).1 i = 0)
    (hR : R = N + (r + d + 1 - n)) {x : Total r d l} (hx : x ∈ σ.M) :
    ∃ D : (Fin r → ℝ) × (Fin d → ℝ) →ₗ[ℝ] (Fin R → ℝ) × (Fin d → ℝ),
      ∀ v ∈ verticalSpace σ.M x, D v = (φ' x v).truncate R := by
  obtain ⟨Φ, -, -, -, hΦ⟩ := h.exists_extension hN hR hx
  let D : Ambient r d l →ₗ[ℝ] Ambient R d l := fderiv ℝ Φ x.toAmbient
  refine ⟨(LinearMap.prodMap LinearMap.id (LinearMap.fst ℝ _ _)) ∘ₗ D ∘ₗ
    (LinearMap.prodMap LinearMap.id (LinearMap.inl ℝ _ _)), fun v hv => ?_⟩
  exact congrArg (fun e : Ambient R d l => (e.1, e.2.1)) ((hΦ.self_of_nhds x hx rfl).2 v hv)

/-- The derivative of a reembedding, from a vertical tangent space of a family to one of the
image. -/
def verticalMap (h : IsReembedding σ φ φ')
    (hN : ∀ i, N ≤ i → ∀ x ∈ σ.M, (φ x).1 i = 0 ∧ ∀ v ∈ verticalSpace σ.M x, (φ' x v).1 i = 0)
    (hR : R = N + (r + d + 1 - n)) {x : Total r d l} (hx : x ∈ σ.M) :
    verticalSpace σ.M x →ₗ[ℝ] verticalSpace (h.image hN hR).M (imageMap R φ x) where
  toFun v := ⟨(φ' x v).truncate R, (h.mem_verticalSpace_image hN hR hx _).2 ⟨v, v.2, rfl⟩⟩
  map_add' v w := Subtype.ext <| by
    obtain ⟨D, hD⟩ := h.exists_linear hN hR hx
    exact (hD _ (v + w).2).symm.trans ((map_add D v.1 w.1).trans
      (congrArg₂ _ (hD _ v.2) (hD _ w.2)))
  map_smul' c v := Subtype.ext <| by
    obtain ⟨D, hD⟩ := h.exists_linear hN hR hx
    exact (hD _ (c • v).2).symm.trans ((map_smul D c v.1).trans (congrArg _ (hD _ v.2)))

/-- The derivative of a reembedding, onto the vertical tangent spaces of the image. -/
noncomputable def verticalEquiv (h : IsReembedding σ φ φ')
    (hN : ∀ i, N ≤ i → ∀ x ∈ σ.M, (φ x).1 i = 0 ∧ ∀ v ∈ verticalSpace σ.M x, (φ' x v).1 i = 0)
    (hR : R = N + (r + d + 1 - n)) {x : Total r d l} (hx : x ∈ σ.M) :
    verticalSpace σ.M x ≃ₗ[ℝ] verticalSpace (h.image hN hR).M (imageMap R φ x) :=
  LinearEquiv.ofBijective (h.verticalMap hN hR hx)
    ⟨fun v w hvw => Subtype.ext (h.injOn_truncate hN hR hx v.2 w.2 (congrArg Subtype.val hvw)),
      fun w =>
        have hv := (h.mem_verticalSpace_image hN hR hx w.1).1 w.2
        ⟨⟨hv.choose, hv.choose_spec.1⟩, Subtype.ext hv.choose_spec.2⟩⟩

/-- The point of a family under a point of its image. -/
noncomputable def point (h : IsReembedding σ φ φ')
    (hN : ∀ i, N ≤ i → ∀ x ∈ σ.M, (φ x).1 i = 0 ∧ ∀ v ∈ verticalSpace σ.M x, (φ' x v).1 i = 0)
    (hR : R = N + (r + d + 1 - n)) (z : (h.image hN hR).M) : σ.M :=
  ⟨z.2.choose, z.2.choose_spec.1⟩

theorem imageMap_point (h : IsReembedding σ φ φ')
    (hN : ∀ i, N ≤ i → ∀ x ∈ σ.M, (φ x).1 i = 0 ∧ ∀ v ∈ verticalSpace σ.M x, (φ' x v).1 i = 0)
    (hR : R = N + (r + d + 1 - n)) (z : (h.image hN hR).M) :
    imageMap R φ (h.point hN hR z).1 = z.1 :=
  z.2.choose_spec.2

/-- The derivative of the inverse of a reembedding, on a vertical tangent space of the image. -/
noncomputable def pullEquiv (h : IsReembedding σ φ φ')
    (hN : ∀ i, N ≤ i → ∀ x ∈ σ.M, (φ x).1 i = 0 ∧ ∀ v ∈ verticalSpace σ.M x, (φ' x v).1 i = 0)
    (hR : R = N + (r + d + 1 - n)) (z : (h.image hN hR).M) :
    verticalSpace (h.image hN hR).M z.1 ≃ₗ[ℝ] verticalSpace σ.M (h.point hN hR z).1 :=
  (LinearEquiv.ofEq _ _ (congrArg (verticalSpace (h.image hN hR).M)
    (h.imageMap_point hN hR z).symm)).trans (h.verticalEquiv hN hR (h.point hN hR z).2).symm

theorem truncate_pullEquiv (h : IsReembedding σ φ φ')
    (hN : ∀ i, N ≤ i → ∀ x ∈ σ.M, (φ x).1 i = 0 ∧ ∀ v ∈ verticalSpace σ.M x, (φ' x v).1 i = 0)
    (hR : R = N + (r + d + 1 - n)) (z : (h.image hN hR).M)
    (w : verticalSpace (h.image hN hR).M z.1) :
    (φ' (h.point hN hR z).1 (h.pullEquiv hN hR z w).1).truncate R = w.1 :=
  congrArg Subtype.val ((h.verticalEquiv hN hR (h.point hN hR z).2).apply_symm_apply
    (LinearEquiv.ofEq _ _ (congrArg (verticalSpace (h.image hN hR).M)
      (h.imageMap_point hN hR z).symm) w))

/-- The points and the vertical vectors of a family are smooth functions of their images. -/
theorem exists_pullEquiv_eq (h : IsReembedding σ φ φ')
    (hN : ∀ i, N ≤ i → ∀ x ∈ σ.M, (φ x).1 i = 0 ∧ ∀ v ∈ verticalSpace σ.M x, (φ' x v).1 i = 0)
    (hR : R = N + (r + d + 1 - n)) (z₀ : (h.image hN hR).M) :
    ∃ Ψ : Ambient R d l → Ambient r d l, ContDiff ℝ ∞ Ψ ∧ ∀ᶠ z : (h.image hN hR).M in 𝓝 z₀,
      Ψ z.1.toAmbient = (h.point hN hR z).1.toAmbient ∧
        ∀ w : verticalSpace (h.image hN hR).M z.1, fderiv ℝ Ψ z.1.toAmbient (w.1.1, w.1.2, 0) =
          ((h.pullEquiv hN hR z w).1.1, (h.pullEquiv hN hR z w).1.2, 0) := by
  obtain ⟨Ψ, hΨ, hΨx⟩ := h.exists_inverse hN hR (h.point hN hR z₀).2
  rw [h.imageMap_point hN hR z₀] at hΨx
  refine ⟨Ψ, hΨ, ?_⟩
  have hc : Continuous fun z : (h.image hN hR).M => z.1.toAmbient :=
    Total.continuous_toAmbient.comp continuous_subtype_val
  filter_upwards [hc.continuousAt.eventually hΨx] with z hz
  obtain ⟨h₀, h₁⟩ := hz _ (h.point hN hR z).2 (congrArg Total.toAmbient (h.imageMap_point hN hR z))
  refine ⟨h₀, fun w => (congrArg (fun a : (Fin R → ℝ) × (Fin d → ℝ) =>
    fderiv ℝ Ψ z.1.toAmbient (a.1, a.2, 0)) (h.truncate_pullEquiv hN hR z w).symm).trans
      (h₁ _ (h.pullEquiv hN hR z w).2)⟩

/-- The points of a family depend continuously on their images. -/
theorem continuous_point (h : IsReembedding σ φ φ')
    (hN : ∀ i, N ≤ i → ∀ x ∈ σ.M, (φ x).1 i = 0 ∧ ∀ v ∈ verticalSpace σ.M x, (φ' x v).1 i = 0)
    (hR : R = N + (r + d + 1 - n)) : Continuous (h.point hN hR) := by
  refine continuous_iff_continuousAt.2 fun z₀ => ?_
  obtain ⟨Ψ, hΨ, hval⟩ := h.exists_pullEquiv_eq hN hR z₀
  refine (Total.isInducing_toAmbient.comp IsInducing.subtypeVal).continuousAt_iff.2 ?_
  exact ((hΨ.continuous.comp (Total.continuous_toAmbient.comp continuous_subtype_val)).continuousAt
    (x := z₀)).congr (hval.mono fun z hz => hz.1)

/-- The vertical vector of a family under one of the image. -/
noncomputable def preimage (h : IsReembedding σ φ φ')
    (hN : ∀ i, N ≤ i → ∀ x ∈ σ.M, (φ x).1 i = 0 ∧ ∀ v ∈ verticalSpace σ.M x, (φ' x v).1 i = 0)
    (hR : R = N + (r + d + 1 - n)) (q : verticalBundle (h.image hN hR).M) : verticalBundle σ.M :=
  ⟨((h.point hN hR ⟨q.1.1, q.2.1⟩).1, (h.pullEquiv hN hR ⟨q.1.1, q.2.1⟩ ⟨q.1.2, q.2.2⟩).1),
    (h.point hN hR ⟨q.1.1, q.2.1⟩).2, (h.pullEquiv hN hR ⟨q.1.1, q.2.1⟩ ⟨q.1.2, q.2.2⟩).2⟩

/-- The vertical vectors of a family depend continuously on their images. -/
theorem continuous_preimage (h : IsReembedding σ φ φ')
    (hN : ∀ i, N ≤ i → ∀ x ∈ σ.M, (φ x).1 i = 0 ∧ ∀ v ∈ verticalSpace σ.M x, (φ' x v).1 i = 0)
    (hR : R = N + (r + d + 1 - n)) : Continuous (h.preimage hN hR) := by
  have hpt : Continuous fun q : verticalBundle (h.image hN hR).M =>
      (⟨q.1.1, q.2.1⟩ : (h.image hN hR).M) :=
    (continuous_fst.comp continuous_subtype_val).subtype_mk _
  refine continuous_iff_continuousAt.2 fun q₀ => ?_
  obtain ⟨Ψ, hΨ, hval⟩ := h.exists_pullEquiv_eq hN hR ⟨q₀.1.1, q₀.2.1⟩
  have hc : Continuous fun q : verticalBundle (h.image hN hR).M => q.1.1.toAmbient :=
    Total.continuous_toAmbient.comp (continuous_fst.comp continuous_subtype_val)
  have hw : Continuous fun q : verticalBundle (h.image hN hR).M =>
      ((q.1.2.1, q.1.2.2, 0) : Ambient R d l) := by
    have : Continuous fun q : verticalBundle (h.image hN hR).M => q.1.2 :=
      continuous_snd.comp continuous_subtype_val
    exact this.fst.prodMk (this.snd.prodMk continuous_const)
  have hd : Continuous fun q : verticalBundle (h.image hN hR).M =>
      fderiv ℝ Ψ q.1.1.toAmbient (q.1.2.1, q.1.2.2, 0) :=
    ((hΨ.continuous_fderiv (by simp)).comp hc).clm_apply hw
  have h₁ : ContinuousAt (fun q => (h.preimage hN hR q).1.1) q₀ :=
    (continuous_subtype_val.comp ((h.continuous_point hN hR).comp hpt)).continuousAt
  have h₂ : ContinuousAt (fun q => (h.preimage hN hR q).1.2) q₀ := by
    have h₃ := (hd.continuousAt (x := q₀)).congr
      ((hpt.continuousAt.eventually hval).mono fun q hq => hq.2 ⟨q.1.2, q.2.2⟩)
    exact h₃.fst.prodMk h₃.snd.fst
  exact IsInducing.subtypeVal.continuousAt_iff.2 (h₁.prodMk h₂)

end IsReembedding

end HigherBord
