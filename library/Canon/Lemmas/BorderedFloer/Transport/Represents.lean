/-
Diagrams carried along homeomorphisms that are diffeomorphisms of the interiors.
-/
import Canon.BorderedFloer.AnalyticDiagram
import Canon.Lemmas.Manifold.OrientationPreserves

/-!
# Diagrams along homeomorphisms

A homeomorphism of bordered manifolds that is an orientation preserving local diffeomorphism at
every interior point and commutes with the parametrisations carries a representation by a diagram
to one of the second manifold.

## Main results

* `BorderedFloer.AnalyticBorderedDiagram.Represents.comp_homeomorph`: the statement.
-/

open scoped Manifold ContDiff
open Set Function Module

noncomputable section

namespace BorderedFloer.AnalyticBorderedDiagram

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanHalfSpace 3) Y]
  [IsManifold (𝓡∂ 3) ∞ Y] {Y' : Type*} [TopologicalSpace Y'] [T2Space Y']
  [ChartedSpace (EuclideanHalfSpace 3) Y'] [IsManifold (𝓡∂ 3) ∞ Y']
  {o : Manifold.Orientation (𝓡∂ 3) Y} {φ : Z.Surface → Y}
  {o' : Manifold.Orientation (𝓡∂ 3) Y'} {φ' : Z.Surface → Y'}

/-- **A representation carried along a homeomorphism.** -/
theorem Represents.comp_homeomorph (hrep : H.Represents o φ) (G : Y ≃ₜ Y')
    (hint : ∀ y, (𝓡∂ 3).IsInteriorPoint y → (𝓡∂ 3).IsInteriorPoint (G y))
    (hloc : ∀ y, (𝓡∂ 3).IsInteriorPoint y → IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡∂ 3) ∞ G y)
    (hor : ∀ y, (𝓡∂ 3).IsInteriorPoint y → o.PreservesAt o' G y)
    (hφ : ∀ x, G (φ x) = φ' x) (hY' : IsBorderedManifold Z o' φ') : H.Represents o' φ' := by
  obtain ⟨-, e, Hα, Hβ, turn, he, hemb, hturn, hcont, hU, hI, ⟨hα, hβ⟩, ⟨fβ, hfβ⟩, ⟨fα, hfα⟩,
    hdβ, hdα, hdarc, hco⟩ := hrep
  have hcomp : ∀ s, φ' '' s = G '' (φ '' s) := fun s => by
    rw [image_image]
    exact image_congr fun x _ => (hφ x).symm
  have hran : range φ' = G '' range φ := by
    rw [← image_univ, hcomp, image_univ]
  have hmc : (range fun t => φ' (PointedMatchedCircle.Surface.markedCircle Z t)) =
      G '' range fun t => φ (PointedMatchedCircle.Surface.markedCircle Z t) := by
    rw [← range_comp]
    exact congrArg range (funext fun t => (hφ _).symm)
  refine ⟨hY', G ∘ e, G '' Hα, G '' Hβ, turn, fun x hx => ?_, ?_, hturn, ?_, ?_⟩
  · obtain ⟨h1, h2, h3⟩ := he x hx
    have hl := hloc _ h1
    refine ⟨hint _ h1, hl.contMDiffAt.comp x h2, ?_⟩
    rw [mfderiv_comp x (hl.mdifferentiableAt (by simp)) (h2.mdifferentiableAt (by simp))]
    exact (hl.mfderivToContinuousLinearEquiv (by simp)).injective.comp h3
  · rw [show ({H.puncture}ᶜ : Set H.Surface).domRestrict (G ∘ e) =
      G ∘ ({H.puncture}ᶜ : Set H.Surface).domRestrict e from rfl]
    exact G.isEmbedding.comp hemb
  · refine (G.continuous.comp_continuousOn hcont).congr fun v hv => ?_
    simp only [comp_apply]
    split_ifs with h
    · exact (hφ _).symm
    · rfl
  · simp only [hcomp, hran, hmc, image_comp G e, ← image_union, ← image_inter G.injective]
    refine ⟨by rw [hU, image_univ, G.surjective.range_eq], by rw [hI], ⟨by rw [hα], by rw [hβ]⟩,
      ⟨(G.image Hβ).symm.trans fβ, fun y => ?_⟩, ⟨(G.image Hα).symm.trans fα, fun y => ?_⟩,
      fun j => ?_, fun i => ?_, fun i => ?_, fun x hx => ?_⟩
    · obtain ⟨y', rfl⟩ := (G.image Hβ).surjective y
      simp only [Homeomorph.trans_apply, Homeomorph.symm_apply_apply, ← hfβ y']
      exact G.injective.mem_set_image
    · obtain ⟨y', rfl⟩ := (G.image Hα).surjective y
      simp only [Homeomorph.trans_apply, Homeomorph.symm_apply_apply, ← hfα y']
      exact G.injective.mem_set_image
    · obtain ⟨F, hF, hFr, hFb, hFc⟩ := hdβ j
      refine ⟨G ∘ F, G.isEmbedding.comp hF, by rw [range_comp]; exact image_mono hFr,
        fun z => ?_, by rw [image_comp, hFc]⟩
      rw [comp_apply, G.injective.mem_set_image, hFb]
    · obtain ⟨F, hF, hFr, hFb, hFc⟩ := hdα i
      refine ⟨G ∘ F, G.isEmbedding.comp hF, by rw [range_comp]; exact image_mono hFr,
        fun z => ?_, by rw [image_comp, hFc]⟩
      rw [comp_apply, G.injective.mem_set_image, hFb]
    · obtain ⟨F, hF, hFr, hFb, hFc⟩ := hdarc i
      refine ⟨G ∘ F, G.isEmbedding.comp hF, by rw [range_comp]; exact image_mono hFr,
        fun z => ?_, by rw [image_comp, hFc, image_union]⟩
      rw [comp_apply, G.injective.mem_set_image, hFb]
    · obtain ⟨γ, b, hγ0, hγ, hγd, h2, h0, h1, hb⟩ := hco x hx
      obtain ⟨hi, hd, -⟩ := he x hx
      obtain ⟨A, hA, hAo⟩ := hor _ hi
      have hG : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3) G (e x) := (hloc _ hi).mdifferentiableAt (by simp)
      refine ⟨G ∘ γ, b.map A, by rw [comp_apply, hγ0]; rfl,
        hγ.mono fun t ht => mem_image_of_mem G ht,
        (hγ0.symm ▸ hG : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3) G (γ 0)).comp 0 hγd, ?_, ?_, ?_, ?_⟩
      · simp only [Basis.map_apply]
        rw [hA, mfderiv_comp (0 : ℝ) (hγ0.symm ▸ hG) hγd, hγ0]
        exact congrArg (mfderiv (𝓡∂ 3) (𝓡∂ 3) G (e x)) h2
      · simp only [Basis.map_apply]
        rw [hA, mfderiv_comp x hG (hd.mdifferentiableAt (by simp))]
        exact congrArg (mfderiv (𝓡∂ 3) (𝓡∂ 3) G (e x)) h0
      · simp only [Basis.map_apply]
        rw [hA, mfderiv_comp x hG (hd.mdifferentiableAt (by simp))]
        exact congrArg (mfderiv (𝓡∂ 3) (𝓡∂ 3) G (e x)) h1
      · rw [Basis.orientation_map, hb]
        exact (Manifold.Orientation.reindex_finCongr_self _ _).symm.trans hAo

end BorderedFloer.AnalyticBorderedDiagram
