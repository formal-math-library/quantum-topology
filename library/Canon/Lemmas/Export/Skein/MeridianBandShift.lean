/-
Meridian bands of a tube at every position along the knot.
-/
import Canon.Lemmas.Skein.MeridianOperator.BandPath
import Canon.Skein.LocalizedSkein

/-!
# Meridian bands at every position along the knot

An endomorphism that adds the meridian band of a tube at the position `0` of the knot adds the
meridian band at every other position of it as well.

## Main results

* `Export.Skein.apply_mk_of_meridianBand`
-/

open Set Function Metric
open scoped Manifold ContDiff Real

noncomputable section

namespace Export.Skein

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- Sliding along the circle coordinate by an amount that grows with the squared distance to the
core is a core family. -/
theorem isCoreFamily_slide (θ : ℝ) :
    Knot.IsCoreFamily fun (u : ℝ) (p : ℝ × ℂ) => (p.1 + u * θ * ‖p.2‖ ^ 2, p.2) where
  contDiff := by
    have hn : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℂ => ‖x.2.2‖ ^ 2 :=
      (contDiff_snd.comp contDiff_snd).norm_sq ℝ
    exact ((contDiff_fst.comp contDiff_snd).add ((contDiff_fst.mul contDiff_const).mul hn)).prodMk
      (contDiff_snd.comp contDiff_snd)
  map_add u t w := by simp only [Prod.mk.injEq, and_true]; ring
  core u t := by simp
  inj u p q h := by
    simp only at h
    rintro ⟨k, hk⟩
    simp only [h] at hk
    exact ⟨h, k, by linarith⟩
  fderiv_inj u p := by
    set f : ℝ × ℂ → ℝ × ℂ := fun p => (p.1 + u * θ * ‖p.2‖ ^ 2, p.2)
    set g : ℝ × ℂ → ℝ × ℂ := fun p => (p.1 - u * θ * ‖p.2‖ ^ 2, p.2)
    have hn : Differentiable ℝ fun x : ℝ × ℂ => ‖x.2‖ ^ 2 :=
      (contDiff_snd.norm_sq ℝ (n := 1)).differentiable one_ne_zero
    have hf : DifferentiableAt ℝ f p :=
      ((differentiable_fst.add (hn.const_mul (u * θ))).prodMk differentiable_snd) p
    have hg : DifferentiableAt ℝ g (f p) :=
      ((differentiable_fst.sub (hn.const_mul (u * θ))).prodMk differentiable_snd) (f p)
    have h := fderiv_comp p hg hf
    have hgf : g ∘ f = id := funext fun x => Prod.ext (by simp [f, g]) rfl
    rw [hgf, fderiv_id] at h
    intro a b hab
    have := congrArg (fderiv ℝ g (f p)) hab
    have ha := congrArg (fun L => L a) h
    have hb := congrArg (fun L => L b) h
    simp only [ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply] at ha hb
    rw [ha, hb]
    exact this

/-- An endomorphism that adds meridians sends the class of a link outside a closed tube to the
class of its union with the meridian band at any position `θ` of the boundary torus. -/
theorem apply_mk_of_meridianBand {o : Manifold.Orientation (𝓡 3) K.complement} {R : Type*}
    [CommRing R] {A : Rˣ} {μ : Module.End R (_root_.Skein.SkeinModule o R A)}
    (hμ : _root_.Skein.IsMeridianOperator K o A μ) (T : Knot.Tube K) (θ δ : ℝ)
    (L L' : _root_.Skein.FramedLink (𝓡 3) K.complement) (hδ : 0 < δ) (hδπ : δ < π)
    (hL : Disjoint (Subtype.val '' (L : Set K.complement)) T.closedTube)
    (hL' : Subtype.val '' (L' : Set K.complement) =
      Subtype.val '' (L : Set K.complement) ∪
        T 0 '' (Icc (θ - δ) (θ + δ) ×ˢ sphere (0 : ℂ) 1)) :
    μ (_root_.Skein.SkeinModule.mk o R A L) = _root_.Skein.SkeinModule.mk o R A L' := by
  set Γ : ℝ → ℝ × ℂ → ℝ × ℂ := fun u p => (p.1 + u * θ * ‖p.2‖ ^ 2, p.2)
  have himg : ∀ u : ℝ, Γ u '' (Icc (-δ) δ ×ˢ sphere (0 : ℂ) 1) =
      Icc (u * θ - δ) (u * θ + δ) ×ˢ sphere (0 : ℂ) 1 := by
    intro u
    ext ⟨t, w⟩
    constructor
    · rintro ⟨⟨s, z⟩, ⟨hs, hz⟩, e⟩
      simp only [Γ, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      rw [mem_sphere_zero_iff_norm.1 hz]
      exact ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, hz⟩
    · rintro ⟨ht, hw⟩
      refine ⟨(t - u * θ, w), ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, hw⟩, ?_⟩
      simp [Γ, mem_sphere_zero_iff_norm.1 hw]
  have hoff : ∀ u, Disjoint (Subtype.val '' (L : Set K.complement))
      (T 0 '' (Γ u '' (Icc (-δ) δ ×ˢ sphere (0 : ℂ) 1))) := fun u =>
    hL.mono_right (by
      rw [himg]
      exact subset_iUnion_of_subset 0
        (image_mono (prod_mono (subset_univ _) sphere_subset_closedBall)))
  obtain ⟨L₀, hL₀⟩ := _root_.Skein.FramedLink.exists_union_coreBand T (isCoreFamily_slide θ) 0
    hδ hδπ one_pos L (hoff 0)
  have h := _root_.Skein.mk_eq_of_coreBand_path T (isCoreFamily_slide θ) (δ := fun _ => δ)
    (ρ := fun _ => 1) contDiff_const contDiff_const (fun _ _ => ⟨hδ, hδπ⟩) (fun _ => one_pos)
    o R A (fun u _ => hoff u) hL₀ (by rw [hL', himg 1, one_mul])
  rw [← h]
  refine hμ T δ L L₀ hδ hδπ hL ?_
  rw [hL₀, himg 0, zero_mul, zero_sub, zero_add]

end Export.Skein
