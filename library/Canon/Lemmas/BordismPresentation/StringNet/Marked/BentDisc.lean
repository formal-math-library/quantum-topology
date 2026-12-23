import Canon.Lemmas.BordismPresentation.StringNet.Closed.WindowPieces
import Canon.Lemmas.BordismPresentation.StringNet.Surgery.Twist

/-!
# Discs bent round the centre

In the coordinates of a disc in which the lines that fall on both sides of the middle are level, the
rectangles above the centre are discs that hold points on its left and on its right.

## Main definitions and results

* `BordismPresentation.StringNets.bentDisc`: a disc in these coordinates.
* `BordismPresentation.StringNets.exists_bentChart`: the rectangles are discs.
* `BordismPresentation.StringNets.mem_bentDisc_iff`: their points.
-/

namespace BordismPresentation.StringNets

open Set
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe s

variable {S : Type s} {g : ℂ → S}

/-- The disc `g` in coordinates in which the lines that fall with the slope one on both sides of the
middle are level. -/
noncomputable def bentDisc (g : ℂ → S) (w : ℂ) : S :=
  g ⟨w.re, w.im - |w.re - 1 / 2|⟩

variable {a₁ a₂ b₁ b₂ : ℝ}

/-- The points of a rectangle above the centre are in the square. -/
theorem bend_mem_unitSquare (ha₁ : 0 ≤ a₁) (ha₂ : a₂ ≤ 1) (hb₁ : 1 / 2 ≤ b₁) (hb₂ : b₂ ≤ 1) {w : ℂ}
    (hw : w ∈ Icc a₁ a₂ ×ℂ Icc b₁ b₂) : (⟨w.re, w.im - |w.re - 1 / 2|⟩ : ℂ) ∈ unitSquare := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hw
  have h5 : |w.re - 1 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
  exact ⟨⟨ha₁.trans h1, h2.trans ha₂⟩, by simp only; linarith,
    by simp only; linarith [abs_nonneg (w.re - 1 / 2)]⟩

variable [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S}

/-- **The points of a bent rectangle.** -/
theorem mem_bentDisc_iff (hd : IsEmbeddedDisc σ univ g) (ha₁ : 0 ≤ a₁) (ha₂ : a₂ ≤ 1)
    (hb₁ : 1 / 2 ≤ b₁) (hb₂ : b₂ ≤ 1) {w : ℂ} (hw : w ∈ unitSquare) :
    g w ∈ bentDisc g '' (Icc a₁ a₂ ×ℂ Icc b₁ b₂) ↔
      w.re ∈ Icc a₁ a₂ ∧ w.im + |w.re - 1 / 2| ∈ Icc b₁ b₂ := by
  constructor
  · rintro ⟨z, hz, hzw⟩
    obtain rfl := hd.injOn (bend_mem_unitSquare ha₁ ha₂ hb₁ hb₂ hz) hw hzw
    rw [sub_add_cancel]
    exact hz
  · exact fun h => ⟨⟨w.re, w.im + |w.re - 1 / 2|⟩, h, by simp [bentDisc]⟩

/-- **A rectangle above the centre, bent down on both sides, is a disc** that misses the points met
in the centre alone. -/
theorem exists_bentChart (hd : IsEmbeddedDisc σ univ g) {P : Set S}
    (hP : g '' unitSquare ∩ P ⊆ {g squareCentre}) (ha : a₁ < a₂) (hb : b₁ < b₂) (ha₁ : 0 ≤ a₁)
    (ha₂ : a₂ ≤ 1) (hb₁ : 1 / 2 < b₁) (hb₂ : b₂ ≤ 1) :
    ∃ E : ℂ ≃ᵃ[ℝ] ℂ, 0 < LinearMap.det (E.linear : ℂ →ₗ[ℝ] ℂ) ∧
      (∀ z, E z = ⟨a₁ + (a₂ - a₁) * z.re, b₁ + (b₂ - b₁) * z.im⟩) ∧
      E '' unitSquare = Icc a₁ a₂ ×ℂ Icc b₁ b₂ ∧ IsEmbeddedDisc σ Pᶜ (bentDisc g ∘ E) := by
  have ha' := sub_pos.2 ha
  have hb' := sub_pos.2 hb
  have hdet : 0 < LinearMap.det (boxMap a₁ a₂ b₁ b₂).linear := by
    rw [det_boxMap]
    exact mul_pos ha' hb'
  obtain ⟨E, hE, hE'⟩ := exists_affineEquiv (boxMap a₁ a₂ b₁ b₂) hdet
  have happ : ∀ z, E z = boxMap a₁ a₂ b₁ b₂ z := fun z => by
    rw [← hE, AffineEquiv.coe_toAffineMap]
  have himg : E '' unitSquare = Icc a₁ a₂ ×ℂ Icc b₁ b₂ := by
    rw [← image_boxMap ha hb]
    exact image_congr fun z _ => happ z
  refine ⟨E, hE', fun z => by rw [happ, boxMap_apply], himg, ?_⟩
  have hF : IsPositiveConeMap (bendDown 1 ∘ (boxMap a₁ a₂ b₁ b₂).linear) :=
    (isPositiveConeMap_bendDown 1).comp (.of_linearMap _ hdet)
  set B : ℂ → ℂ := fun z => ⟨(E z).re, (E z).im - |(E z).re - 1 / 2|⟩ with hB
  set c : ℂ := ⟨(1 / 2 - a₁) / (a₂ - a₁), 0⟩
  have heq : B = fun y =>
      (⟨1 / 2, b₁⟩ : ℂ) + (1 : ℝ) • (bendDown 1 ∘ (boxMap a₁ a₂ b₁ b₂).linear) (y - c) := by
    funext y
    rw [Function.comp_apply, ← vsub_eq_sub y c, AffineMap.linearMap_vsub, vsub_eq_sub, one_smul,
      boxMap_apply, boxMap_apply]
    apply Complex.ext
    · simp [hB, happ, boxMap_apply, bendDown, c, mul_div_cancel₀ _ ha'.ne']
    · simp only [hB, happ, boxMap_apply, bendDown, c, mul_div_cancel₀ _ ha'.ne', Complex.add_im,
        Complex.sub_im, Complex.sub_re, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring_nf
  have hmem : ∀ {z}, z ∈ unitSquare → E z ∈ Icc a₁ a₂ ×ℂ Icc b₁ b₂ := fun hz =>
    himg ▸ mem_image_of_mem E hz
  have hmaps : MapsTo B unitSquare unitSquare := fun z hz =>
    bend_mem_unitSquare ha₁ ha₂ hb₁.le hb₂ (hmem hz)
  have hd' : IsEmbeddedDisc σ univ (g ∘ B) := by
    refine isEmbeddedDisc_comp hd ?_ ?_ hmaps (fun z hz => ?_) fun w => ?_
    · rw [heq]
      exact continuous_const.add ((hF.continuous.comp (continuous_id.sub
        continuous_const)).const_smul (1 : ℝ))
    · rw [heq]
      intro x y h
      simp only [one_smul, add_right_inj] at h
      exact sub_left_injective (hF.injective h)
    · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
      have h5 : (E z).re ∈ Ioo a₁ a₂ := by
        rw [happ, boxMap_apply]
        exact ⟨by simp only; nlinarith, by simp only; nlinarith⟩
      have h6 : (E z).im ∈ Ioo b₁ b₂ := by
        rw [happ, boxMap_apply]
        exact ⟨by simp only; nlinarith, by simp only; nlinarith⟩
      have h7 : |(E z).re - 1 / 2| ≤ 1 / 2 :=
        abs_le.2 ⟨by linarith [h5.1], by linarith [h5.2]⟩
      exact ⟨⟨ha₁.trans_lt h5.1, h5.2.trans_le ha₂⟩, by simp only [hB]; linarith [h6.1],
        by simp only [hB]; linarith [h6.2, abs_nonneg ((E z).re - 1 / 2)]⟩
    · rw [heq]
      exact isSignedAffineSelectionAt_coneMap hF one_pos _ _ w
  refine ⟨hd'.isPLMap, hd'.injOn, fun z hz hzP => ?_, hd'.positive⟩
  have h1 : b₁ ≤ (E z).im := (hmem hz).2.1
  have h2 := hd.injOn (hmaps hz) (interior_subset squareCentre_mem_interior)
    (hP ⟨mem_image_of_mem g (hmaps hz), hzP⟩)
  have h3 := congrArg Complex.re h2
  have h4 := congrArg Complex.im h2
  simp only [hB] at h3 h4
  rw [h3, sub_self, abs_zero, sub_zero] at h4
  linarith

end BordismPresentation.StringNets
