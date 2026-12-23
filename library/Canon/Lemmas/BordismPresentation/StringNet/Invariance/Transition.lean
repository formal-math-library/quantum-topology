import Canon.Lemmas.BordismPresentation.StringNet.Local.DiscInverse
import Canon.Lemmas.BordismPresentation.StringNet.Local.Selection
import Canon.Lemmas.BordismPresentation.StringNet.Setting.Map
import Canon.Lemmas.BordismPresentation.StringNet.Value.Pieces

/-!
# Two discs at a common point

Near a common inner point two discs differ by a selection of positive affine maps, so on some open
set by one of them.

## Main results

* `BordismPresentation.StringNets.exists_affine_transition`: the two discs.
* `BordismPresentation.StringNets.exists_affine_chart`: a disc and a plane chart.
-/

namespace BordismPresentation.StringNets

open Set Filter Topology Function
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe s

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U U' : Set S} {h g : ℂ → S}

/-- **Two discs at a common inner point differ by one affine map on some open set.** -/
theorem exists_affine_transition (hd : IsEmbeddedDisc σ U h) (hg : IsEmbeddedDisc σ U' g)
    {m m' : ℂ} (hm : m ∈ openUnitSquare) (hm' : m' ∈ openUnitSquare) (heq : h m = g m')
    {V : Set ℂ} (hV : V ∈ 𝓝 m) :
    ∃ T : ℂ →ᵃ[ℝ] ℂ, 0 < LinearMap.det T.linear ∧ ∃ W ⊆ V ∩ openUnitSquare, IsOpen W ∧
      W.Nonempty ∧ ∀ w ∈ W, T w ∈ openUnitSquare ∧ h w = g (T w) := by
  classical
  obtain ⟨e, he, hme⟩ := σ.exists_chart (h m)
  obtain ⟨u, hu, A, hdetA, hA⟩ := hd.positive m hm e he hme
  obtain ⟨u', hu', B, hdetB, hB⟩ :=
    isSignedAffineSelectionAt_invFunOn hg hm' he (heq ▸ hme)
  rw [← heq] at hu'
  have hcont : ContinuousAt h m := (continuousOn_disc hd).continuousAt
    (mem_of_superset (isOpen_openUnitSquare.mem_nhds hm) openUnitSquare_subset)
  have hgo : g '' openUnitSquare ∈ 𝓝 (h m) :=
    (isOpen_image_disc hg isOpen_openUnitSquare Subset.rfl).mem_nhds (heq ▸ mem_image_of_mem g hm')
  have hev : ∀ᶠ w in 𝓝 m, (w ∈ V ∧ w ∈ openUnitSquare) ∧ w ∈ u ∧
      h w ∈ g '' openUnitSquare ∧ h w ∈ e.source ∧ e (h w) ∈ u' :=
    Filter.Eventually.and (Filter.inter_mem hV (isOpen_openUnitSquare.mem_nhds hm)) <|
      Filter.Eventually.and hu <|
      (hcont.eventually hgo).and <| (hcont.eventually (e.open_source.mem_nhds hme)).and <|
        ((e.continuousAt hme).comp hcont).eventually hu'
  obtain ⟨W₀, hW₀, hW₀o, hmW₀⟩ := mem_nhds_iff.1 hev
  let κ : ℂ → ℂ := fun w => invFunOn g unitSquare (h w)
  have hκ : ∀ w ∈ W₀, ∃ T ∈ Finset.image₂ AffineMap.comp B A, κ w = T w := fun w hw => by
    obtain ⟨-, hwu, -, hwe, hwu'⟩ := hW₀ hw
    obtain ⟨a, ha, ea⟩ := hA w hwu
    obtain ⟨b, hb, eb⟩ := hB _ hwu'
    refine ⟨b.comp a, Finset.mem_image₂_of_mem hb ha, ?_⟩
    simp only [comp_apply, id_eq, e.left_inv hwe] at ea eb
    show invFunOn g unitSquare (h w) = b (a w)
    rw [← ea]
    exact eb
  have hκc : ContinuousOn κ W₀ := (continuousOn_invFunOn_disc hg).comp
    ((continuousOn_disc hd).mono fun w hw => openUnitSquare_subset (hW₀ hw).1.2)
    fun w hw => (hW₀ hw).2.2.1
  obtain ⟨T, hT, W, hW, hWo, hne, hWeq⟩ := exists_open_eqOn
    (Finset.image₂ AffineMap.comp B A) hW₀o ⟨m, hmW₀⟩ hκc hκ
  obtain ⟨b, hb, a, ha, rfl⟩ := Finset.mem_image₂.1 hT
  refine ⟨b.comp a, ?_, W, fun w hw => (hW₀ (hW hw)).1, hWo, hne, fun w hw => ?_⟩
  · rw [AffineMap.comp_linear, LinearMap.det_comp]
    exact mul_pos (by simpa using hdetB b hb) (by simpa using hdetA a ha)
  · obtain ⟨z, hz, hzw⟩ := (hW₀ (hW hw)).2.2.1
    rw [← hWeq w hw]
    simp only [κ, ← hzw, invFunOn_disc_eq hg (openUnitSquare_subset hz)]
    exact ⟨hz, trivial⟩

/-- **A disc and a plane chart at a common point differ by one affine map on some open set.** -/
theorem exists_affine_chart (hd : IsEmbeddedDisc σ U h) {Ψ : ℂ → S} {O : Set ℂ}
    (hΨ : IsPlaneChart σ Ψ O) {m : ℂ} (hm : m ∈ openUnitSquare) (hmO : h m ∈ Ψ '' O)
    {V : Set ℂ} (hV : V ∈ 𝓝 m) :
    ∃ T : ℂ →ᵃ[ℝ] ℂ, 0 < LinearMap.det T.linear ∧ ∃ W ⊆ V ∩ openUnitSquare, IsOpen W ∧
      W.Nonempty ∧ ∀ w ∈ W, T w ∈ O ∧ h w = Ψ (T w) := by
  obtain ⟨p, hp, hpm⟩ := hmO
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hΨ.isOpen p hp
  let A₀ : ℂ →ᵃ[ℝ] ℂ := AffineMap.const ℝ ℂ p +
    (r / 2) • (AffineMap.id ℝ ℂ - AffineMap.const ℝ ℂ (⟨1 / 2, 1 / 2⟩ : ℂ))
  have hA₀ : ∀ z, A₀ z = p + (r / 2) • (z - ⟨1 / 2, 1 / 2⟩) := fun z => rfl
  have hdet : 0 < LinearMap.det A₀.linear := by
    have : A₀.linear = (r / 2) • LinearMap.id := LinearMap.ext fun z => by simp [A₀]
    rw [this, LinearMap.det_smul, LinearMap.det_id, mul_one]
    exact pow_pos (half_pos hr) _
  have hsub : A₀ '' unitSquare ⊆ O := by
    rintro _ ⟨z, ⟨⟨a, b⟩, c, d⟩, rfl⟩
    refine hball (Metric.mem_ball.2 ?_)
    have hn : ‖z - ⟨1 / 2, 1 / 2⟩‖ ≤ 1 := (Complex.norm_le_abs_re_add_abs_im _).trans (by
      simp only [Complex.sub_re, Complex.sub_im]
      linarith [abs_le.2 (⟨by linarith, by linarith⟩ :
        -(1 / 2) ≤ z.re - 1 / 2 ∧ z.re - 1 / 2 ≤ 1 / 2), abs_le.2 (⟨by linarith, by linarith⟩ :
        -(1 / 2) ≤ z.im - 1 / 2 ∧ z.im - 1 / 2 ≤ 1 / 2)])
    rw [hA₀, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (half_pos hr).le]
    nlinarith
  obtain ⟨T, hT, W, hW, hWo, hne, hWeq⟩ := exists_affine_transition hd
    (hΨ.disc A₀ hdet hsub) hm (m' := ⟨1 / 2, 1 / 2⟩)
    ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩ (by simp [hA₀, hpm]) hV
  refine ⟨A₀.comp T, ?_, W, hW, hWo, hne, fun w hw =>
    ⟨hsub ⟨T w, openUnitSquare_subset (hWeq w hw).1, rfl⟩, (hWeq w hw).2⟩⟩
  rw [AffineMap.comp_linear, LinearMap.det_comp]
  exact mul_pos hdet hT

end BordismPresentation.StringNets
