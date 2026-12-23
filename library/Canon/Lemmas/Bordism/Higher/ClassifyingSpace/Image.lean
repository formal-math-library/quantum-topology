/-
The image of a family of bordisms under a reembedding is a family of bordisms.
-/
import Canon.Lemmas.Bordism.Higher.ClassifyingSpace.ImageCompact

/-!
# The image of a family of bordisms

The image of a family of embedded bordisms under a reembedding is a family of embedded bordisms with
the same intervals, and its vertical tangent spaces are the images of those of the family.

## Main definitions

* `HigherBord.IsReembedding.image`: the image, embedded in `ℝ^R × ℝ^d` for a large `R`.

## Main results

* `HigherBord.IsReembedding.mem_verticalSpace_image`: its vertical tangent spaces.
-/

open Filter Topology Set
open scoped ContDiff

namespace HigherBord

variable {r n d l : ℕ} {k : Fin d → ℕ}

namespace IsReembedding

variable {σ : PBordSimplex r n d k l} {φ : Total r d l → PointInf d}
  {φ' : Total r d l → (Fin r → ℝ) × (Fin d → ℝ) → PointInf d} {N R : ℕ}

/-- Near a point of the family a reembedding is the restriction of an immersion of the ambient
spaces that takes the family to its image. -/
theorem exists_immersion (h : IsReembedding σ φ φ')
    (hN : ∀ i, N ≤ i → ∀ x ∈ σ.M, (φ x).1 i = 0 ∧ ∀ v ∈ verticalSpace σ.M x, (φ' x v).1 i = 0)
    (hR : R = N + (r + d + 1 - n)) {x : Total r d l} (hx : x ∈ σ.M) :
    ∃ Φ : Ambient r d l → Ambient R d l, ContDiff ℝ ∞ Φ ∧
      Function.Injective (fderiv ℝ Φ x.toAmbient) ∧ (∀ e w, (fderiv ℝ Φ e w).2.2 = w.2.2) ∧
      (∀ᶠ e in 𝓝 x.toAmbient, ∀ y ∈ σ.M, y.toAmbient = e →
        Φ e = (imageMap R φ y).toAmbient ∧ ∀ v ∈ verticalSpace σ.M y,
          fderiv ℝ Φ e (v.1, v.2, 0) = (((φ' y v).truncate R).1, (φ' y v).2, 0)) ∧
      (∀ᶠ e in 𝓝 x.toAmbient, e ∈ Total.toAmbient '' σ.M →
        Φ e ∈ Total.toAmbient '' (imageMap R φ '' σ.M)) ∧
      ∀ W ∈ 𝓝 x.toAmbient, ∀ᶠ e in 𝓝 (Φ x.toAmbient),
        e ∈ Total.toAmbient '' (imageMap R φ '' σ.M) → e ∈ Φ '' (Total.toAmbient '' σ.M ∩ W) := by
  obtain ⟨Φ, hΦ, hinj, hs, hev⟩ := h.exists_extension hN hR hx
  refine ⟨Φ, hΦ, hinj, hs, hev, ?_, fun W hW => ?_⟩
  · filter_upwards [hev] with e he
    rintro ⟨y, hy, hye⟩
    exact ⟨_, ⟨y, hy, rfl⟩, (he y hy hye).1.symm⟩
  · have hW' : {y : Total r d l | y.toAmbient ∈ W ∧ (y ∈ σ.M →
        Φ y.toAmbient = (imageMap R φ y).toAmbient)} ∈ 𝓝 x := by
      have h₁ := Total.continuous_toAmbient.continuousAt.preimage_mem_nhds hW
      filter_upwards [h₁, Total.continuous_toAmbient.continuousAt.eventually hev] with y hy hy'
      exact ⟨hy, fun hyM => (hy' y hyM rfl).1⟩
    have h₂ := h.eventually_mem_image (R := R)
      (fun i hi y hy => (hN i (by omega) y hy).1) hx hW'
    rw [Total.isInducing_toAmbient.nhds_eq_comap, eventually_comap] at h₂
    rw [(hev.self_of_nhds x hx rfl).1]
    filter_upwards [h₂] with e he
    rintro ⟨z, hz, hze⟩
    obtain ⟨y, ⟨hy, hyW, hyΦ⟩, hyz⟩ := he z hze hz
    exact ⟨y.toAmbient, ⟨⟨y, hy, rfl⟩, hyW⟩, (hyΦ hy).trans (by rw [hyz, hze])⟩

/-- A linear map is submersive on the image when its composite with the derivative of an immersion
that extends the reembedding is so on the family. -/
theorem isSubmersiveOnAt_image (h : IsReembedding σ φ φ')
    (hN : ∀ i, N ≤ i → ∀ x ∈ σ.M, (φ x).1 i = 0 ∧ ∀ v ∈ verticalSpace σ.M x, (φ' x v).1 i = 0)
    (hR : R = N + (r + d + 1 - n)) {x : Total r d l} (hx : x ∈ σ.M) {G : Type*} [AddCommGroup G]
    [Module ℝ G] (p : Ambient R d l →ₗ[ℝ] G) (T : Submodule ℝ G)
    (hp : ∀ D : Ambient r d l →L[ℝ] Ambient R d l, (∀ w, (D w).2.2 = w.2.2) →
      (∀ v ∈ verticalSpace σ.M x, D (v.1, v.2, 0) = (((φ' x v).truncate R).1, (φ' x v).2, 0)) →
      IsSubmersiveOnAt (n + l) (Total.toAmbient '' σ.M) (p ∘ₗ (D : Ambient r d l →ₗ[ℝ] _)) T
        x.toAmbient) :
    IsSubmersiveOnAt (n + l) (Total.toAmbient '' (imageMap R φ '' σ.M)) p T
      (imageMap R φ x).toAmbient := by
  obtain ⟨Φ, hΦ, hinj, hs, hev, h₁, h₂⟩ := h.exists_immersion hN hR hx
  obtain ⟨hx', hv⟩ := hev.self_of_nhds x hx rfl
  rw [← hx']
  exact (hp _ (hs _) hv).image hΦ hinj h₁ h₂ fun e => rfl

/-- The image of a family of bordisms under a reembedding. -/
def image (h : IsReembedding σ φ φ')
    (hN : ∀ i, N ≤ i → ∀ x ∈ σ.M, (φ x).1 i = 0 ∧ ∀ v ∈ verticalSpace σ.M x, (φ' x v).1 i = 0)
    (hR : R = N + (r + d + 1 - n)) : PBordSimplex R n d k l where
  I := σ.I
  M := imageMap R φ '' σ.M
  subset_box := by
    rintro _ ⟨x, hx, rfl⟩
    exact h.mem_boxFamily hx
  isBounded := by
    obtain ⟨C, hC⟩ := h.bounded
    refine (Metric.isBounded_closedBall (x := (0 : Fin R → ℝ)) (r := max C 0)).subset ?_
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (le_max_right _ _)]
    exact fun i => (hC x hx i).trans (le_max_left _ _)
  isClosed x hx hxI := by
    have : LocallyCompactSpace (ExtSimplex l) :=
      (ExtendedSimplex.chart l).isClosedEmbedding.locallyCompactSpace
    refine mem_of_mem_closure_of_isCompact_inter_preimage (isOpen_boxFamily σ.I)
      (fun K hKI hK => ?_) hx hxI
    have := (h.isCompact_inter hKI hK).image_of_continuousOn
      ((h.continuousOn_imageMap R).mono inter_subset_left)
    exact (image_inter_preimage (imageMap R φ) σ.M (Prod.snd ⁻¹' K)) ▸ this
  proper K hKI hK := by
    have := (h.isCompact_inter hKI hK).image_of_continuousOn
      ((h.continuousOn_imageMap R).mono inter_subset_left)
    exact (image_inter_preimage (imageMap R φ) σ.M (Prod.snd ⁻¹' K)) ▸ this
  submersion := by
    rintro _ ⟨x, hx, rfl⟩
    refine h.isSubmersiveOnAt_image hN hR hx _ _ fun D hD _ => ?_
    convert σ.submersion x hx using 1
    exact LinearMap.ext fun w => hD w
  cut_submersive := by
    rintro a j _ ⟨x, hx, rfl⟩ h₁ h₂
    have h₁' : (σ.I a).a j x.2.2 ≤ x.2.1 a := not_lt.1 fun h' => not_lt.2 h₁ (h.below a j x hx h')
    have h₂' : x.2.1 a ≤ (σ.I a).b j x.2.2 := not_lt.1 fun h' => not_lt.2 h₂ (h.above a j x hx h')
    have hcut := h.cut a j x hx h₁' h₂'
    refine h.isSubmersiveOnAt_image hN hR hx _ _ fun D hD hDv => ?_
    obtain ⟨hxM, c, F, hc, hF, hmap, hsur⟩ := σ.cut_submersive a j x hx h₁' h₂'
    refine ⟨hxM, c, F, hc, hF, fun e he => ⟨trivial, ?_⟩, fun w hw => ?_⟩
    · exact (hD e) ▸ (hmap e he).2
    · obtain ⟨e₀, he₀, he₀'⟩ := hsur (0, w.2) ⟨trivial, hw.2⟩
      obtain ⟨e₁, he₁, he₁'⟩ := hsur (fun b => w.1 b - (D e₀).2.1 b, 0) ⟨trivial, zero_mem _⟩
      have hs₀ : e₀.2.2 = w.2 := congrArg Prod.snd he₀'
      have hs₁ : e₁.2.2 = 0 := congrArg Prod.snd he₁'
      have hv : (e₁.1, e₁.2.1) ∈ verticalSpace σ.M x := by
        unfold verticalSpace
        rw [Submodule.mem_comap, tangentSpace_eq_ker hF hxM]
        exact (congrArg (fun t => fderiv ℝ F x.toAmbient (e₁.1, e₁.2.1, t)) hs₁.symm).trans he₁
      have he₁v : e₁ = (e₁.1, e₁.2.1, 0) := Prod.ext rfl (Prod.ext rfl hs₁)
      refine ⟨e₀ + e₁, by rw [map_add, he₀, he₁, add_zero], Prod.ext (funext fun b => ?_) ?_⟩
      · have h₃ : (D e₁).2.1 b = e₁.2.1 b := by
          rw [he₁v, hDv _ hv]
          exact (hcut b b.2).2 _ hv
        have h₄ : e₁.2.1 b = w.1 b - (D e₀).2.1 b := congrFun (congrArg Prod.fst he₁') b
        change (D (e₀ + e₁)).2.1 b = _
        rw [map_add]
        change (D e₀).2.1 b + (D e₁).2.1 b = _
        rw [h₃, h₄, add_sub_cancel]
      · change (D (e₀ + e₁)).2.2 = _
        rw [hD, Prod.snd_add, Prod.snd_add, hs₀, hs₁, add_zero]

/-- The vertical tangent spaces of the image of a family are the images of those of the family. -/
theorem mem_verticalSpace_image (h : IsReembedding σ φ φ')
    (hN : ∀ i, N ≤ i → ∀ x ∈ σ.M, (φ x).1 i = 0 ∧ ∀ v ∈ verticalSpace σ.M x, (φ' x v).1 i = 0)
    (hR : R = N + (r + d + 1 - n)) {x : Total r d l} (hx : x ∈ σ.M)
    (w : (Fin R → ℝ) × (Fin d → ℝ)) : w ∈ verticalSpace (h.image hN hR).M (imageMap R φ x) ↔
      ∃ v ∈ verticalSpace σ.M x, (φ' x v).truncate R = w := by
  obtain ⟨Φ, hΦ, hinj, hs, hev, h₁, h₂⟩ := h.exists_immersion hN hR hx
  obtain ⟨hx', hv⟩ := hev.self_of_nhds x hx rfl
  obtain ⟨-, c, F, -, hF, -⟩ := σ.submersion x hx
  have ht := tangentSpace_image hF ⟨x, hx, rfl⟩ hΦ hinj h₁ h₂
  rw [hx'] at ht
  unfold verticalSpace
  rw [Submodule.mem_comap]
  change _ ∈ tangentSpace (Total.toAmbient '' (imageMap R φ '' σ.M)) _ ↔ _
  rw [ht]
  constructor
  · rintro ⟨e, he, he'⟩
    have hs' : e.2.2 = 0 := (hs _ e).symm.trans (congrArg (fun z => z.2.2) he')
    have hev' : e = (e.1, e.2.1, 0) := Prod.ext rfl (Prod.ext rfl hs')
    refine ⟨(e.1, e.2.1), hev' ▸ he, ?_⟩
    have := (hv (e.1, e.2.1) (hev' ▸ he)).symm.trans ((congrArg _ hev'.symm).trans he')
    exact Prod.ext (congrArg Prod.fst this :) (congrArg (fun z => z.2.1) this :)
  · rintro ⟨v, hv', rfl⟩
    exact ⟨(v.1, v.2, 0), hv', hv v hv'⟩

end IsReembedding

end HigherBord
