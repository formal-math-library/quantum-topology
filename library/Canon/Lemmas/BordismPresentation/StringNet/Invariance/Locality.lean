import Canon.Lemmas.BordismPresentation.StringNet.Invariance.Radial
import Canon.Lemmas.BordismPresentation.StringNet.Invariance.Collar

/-!
# The value of a disc is decided locally

Two graphs that agree outside a parallelogram in a disc and have a common value in it have the
same values in the disc.

## Main results

* `BordismPresentation.StringNets.hasValue_of_agreeOutside_parallelogram`: locality.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Topology
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U : Set S} {h : ℂ → S}

/-- The values in a disc do not change under small moves of a disc inside it. -/
theorem isMoveInvariant_hasValue_sub (hC : IsUnitCentral C) (hd : IsEmbeddedDisc σ univ h)
    {P : Set S} (hP : P.Finite) {g : ℂ → S} (hsub : g '' unitSquare ⊆ h '' unitSquare)
    (hopen : g '' openUnitSquare ⊆ h '' openUnitSquare) :
    IsMoveInvariant σ P g (fun G : ColouredGraph C σ Pᶜ =>
      {x : Σ L : List (Leg C), (𝟙_ C ⟶ legsObj L) |
        HasValue G.toGraphData h unitSquare x.1 x.2}) := by
  intro z hz O hO
  obtain ⟨w, hw, hwz⟩ := hsub (mem_image_of_mem g hz)
  rw [← hwz] at hO ⊢
  obtain ⟨K, hK, V, hV, hKV, hVO, hVP, hs⟩ := isMoveInvariant_hasValue hC hd hP w hw O hO
  exact ⟨K, hK, V, hV, hKV, hVO, hVP, fun φ hφ hfix hfixd => hs φ hφ hfix fun x hx =>
    hfixd x fun hxg => hx (hopen hxg)⟩

/-- **Locality**: graphs that agree outside a parallelogram in a disc and have a common value in
it have the same values in the disc. -/
theorem hasValue_of_agreeOutside_parallelogram (hC : IsUnitCentral C) (G G' : ColouredGraph C σ U)
    (hd : IsEmbeddedDisc σ univ h) {A : ℂ →ᵃ[ℝ] ℂ} (hA : 0 < LinearMap.det A.linear)
    (hsub : A '' unitSquare ⊆ openUnitSquare)
    (ha : G.AgreeOutside G'.toGraphData (h '' (A '' unitSquare))) {L : List (Leg C)}
    {y : 𝟙_ C ⟶ legsObj L} (hy : HasValue G.toGraphData (h ∘ A) unitSquare L y)
    (hy' : HasValue G'.toGraphData (h ∘ A) unitSquare L y) :
    ∀ L₁ c, HasValue G.toGraphData h unitSquare L₁ c →
      HasValue G'.toGraphData h unitSquare L₁ c := by
  intro L₁ c hc
  obtain ⟨B, rfl, hB⟩ := exists_affineEquiv A hA
  simp only [AffineEquiv.coe_toAffineMap] at hsub ha hy hy'
  have hk : IsEmbeddedDisc σ univ (h ∘ B) := isEmbeddedDisc_comp_affineEquiv hd B hB hsub
  have hU : U ⊆ (∅ : Set S)ᶜ := fun x _ hx => hx
  have hinv := isMoveInvariant_hasValue_sub (C := C) hC hd finite_empty (g := h ∘ B)
    (by rw [image_comp]; exact image_mono (hsub.trans openUnitSquare_subset))
    (by rw [image_comp]; exact image_mono ((image_mono openUnitSquare_subset).trans hsub))
  have hrim : ∀ z ∈ unitSquare, (h ∘ B) z ∈ (∅ : Set S) → z ∈ openUnitSquare :=
    fun z _ hz => hz.elim
  -- radial copies in the parallelogram with the same values in the disc
  obtain ⟨Γ, hag, hv, hf, η, hη, hrad⟩ :=
    exists_radial hC hk finite_empty hrim hinv (G.ofSubset hU) hy
  obtain ⟨Γ', hag', hv', hf', η', hη', hrad'⟩ :=
    exists_radial hC hk finite_empty hrim hinv (G'.ofSubset hU) hy'
  refine (Set.ext_iff.1 hf' ⟨L₁, c⟩).2 ?_
  have hcΓ : HasValue Γ.toGraphData h unitSquare L₁ c := (Set.ext_iff.1 hf ⟨L₁, c⟩).1 hc
  obtain ⟨ζ, hζ, hζη, hζη', hζhalf⟩ : ∃ ζ > (0 : ℝ), ζ ≤ η ∧ ζ ≤ η' ∧ ζ ≤ 1 / 2 :=
    ⟨min η (min η' (1 / 2)), lt_min hη (lt_min hη' one_half_pos), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have hUk : MapsTo (h ∘ B) unitSquare (∅ : Set S)ᶜ := fun _ _ hx => hx
  obtain ⟨F, hF, hcollar⟩ := exists_hasValue_inset hC Γ hk hUk hv (hrad.mono hζη)
  obtain ⟨F', hF', hcollar'⟩ := exists_hasValue_inset hC Γ' hk hUk hv' (hrad'.mono hζη')
  obtain ⟨E, hE, hgen⟩ := exists_generic_parallelogram (U₂ := (∅ : Set S)ᶜ) hC Γ hd
    (hasLegs_of_hasValue Γ hd hcΓ isPiece_unitSquare) B
  obtain ⟨η₁, hη₁, η₂, hη₂, hη₁F, hη₂F, hcor⟩ := exists_inset_margins L
    ((hF.union hF').union (hE.union (hE.image fun b => 1 - b))) hζ hζhalf
  simp only [mem_union, mem_image, not_or, not_exists, not_and] at hη₁F hη₂F
  have H := hasLegs_of_hasValue Γ hk hv isPiece_unitSquare
  have hcor' := fun x hx => hcor x hx (H.mem_frontier x hx)
  have h₁ : η₁ ∈ Ioo (0 : ℝ) (1 / 2) := ⟨hη₁.1, hη₁.2.trans_le hζhalf⟩
  have h₂ : η₂ ∈ Ioo (0 : ℝ) (1 / 2) := ⟨hη₂.1, hη₂.2.trans_le hζhalf⟩
  have hR : insetSquare η₁ η₂ ⊆ unitSquare := fun z ⟨⟨a, b⟩, c, d⟩ =>
    ⟨⟨by linarith [h₁.1], by linarith [h₁.1]⟩, by linarith [h₂.1], by linarith [h₂.1]⟩
  have hin : innerSquare ζ ⊆ Ioo η₁ (1 - η₁) ×ℂ Ioo η₂ (1 - η₂) := fun z ⟨⟨a, b⟩, c, d⟩ =>
    ⟨⟨by linarith [hη₁.2], by linarith [hη₁.2]⟩, by linarith [hη₂.2], by linarith [hη₂.2]⟩
  -- the common value in the rectangle
  have hBR : IsPiece (B '' insetSquare η₁ η₂) :=
    ⟨((isCompact_Icc.reProdIm isCompact_Icc).image
      (B : ℂ →ᵃ[ℝ] ℂ).continuous_of_finiteDimensional).isClosed,
      ((convex_Icc _ _).linear_preimage Complex.reLm |>.inter
        ((convex_Icc _ _).linear_preimage Complex.imLm)).affine_image (B : ℂ →ᵃ[ℝ] ℂ),
      (image_mono hR).trans (hsub.trans openUnitSquare_subset)⟩
  have hw := hasValue_image_affine B hB
    (hcollar η₁ η₂ h₁ h₂ hη₁.2 hη₂.2 hη₁F.1.1 hη₂F.1.1 hcor')
  have hw' := hasValue_image_affine B hB
    (hcollar' η₁ η₂ h₁ h₂ hη₁.2 hη₂.2 hη₁F.1.2 hη₂F.1.2 hcor')
  refine (hgen η₁ (1 - η₁) η₂ (1 - η₂) hη₁F.2.1 (fun hm => hη₁F.2.2 _ hm (by ring)) hη₂F.2.1
    (fun hm => hη₂F.2.2 _ hm (by ring)) (by linarith [h₁.2]) (by linarith [h₂.2])
    ((image_mono hR).trans hsub) ((hrad.mono hζη).corner_notMem h₁ h₂ hη₁.2 hcor')).2 Γ'
    (innerSquare ζ) (isCompact_innerSquare ζ) hin ?_
    (fun L₂ c₂ h₂' => hasValue_transfer hC Γ hd hBR hw hw' h₂') L₁ c hcΓ
  rw [← image_comp h B] at ha ⊢
  exact agreeOutside_innerSquare Γ Γ' hk H (hasLegs_of_hasValue Γ' hk hv' isPiece_unitSquare) hζ
    (hrad.mono hζη) (hrad'.mono hζη')
    (AgreeOutside.trans (AgreeOutside.trans ⟨hag.2, hag.1⟩ ha) hag')

end BordismPresentation.StringNets
