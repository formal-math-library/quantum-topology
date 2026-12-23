/-
Seifert surfaces under injective local diffeomorphisms.
-/
import Canon.Lemmas.Manifold.ConnectedSum.Interior
import Canon.Lemmas.Manifold.HalfSpaceImmersion
import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Topology.Knot.Seifert.ArfOfLink

/-!
# Seifert surfaces under injective local diffeomorphisms

A surface in a 3-manifold is a Seifert surface of a link exactly when its image under an injective
local diffeomorphism is one of the image of the link.

## Main result

* `Checks.ArfLink.isOrientedSeifertSurface_comp_iff`
-/

open Set Module
open scoped Manifold ContDiff

noncomputable section

namespace Checks.ArfLink

open SeifertArf

variable {M N S : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {j : N → M}

/-- A compact surface is smoothly embedded exactly when its image under an injective local
diffeomorphism is. -/
theorem isSmoothEmbedding_comp_iff [T2Space M] [T2Space N] [CompactSpace S]
    (hj : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ j) (hinj : Function.Injective j) {f : S → N} :
    Manifold.IsSmoothEmbedding (𝓡∂ 2) (𝓡 3) ∞ (fun x => j (f x)) ↔
      Manifold.IsSmoothEmbedding (𝓡∂ 2) (𝓡 3) ∞ f := by
  have hd : ∀ x, MDifferentiableAt (𝓡∂ 2) (𝓡 3) f x → mfderiv (𝓡∂ 2) (𝓡 3) (fun y => j (f y)) x =
      (mfderiv (𝓡 3) (𝓡 3) j (f x)).comp (mfderiv (𝓡∂ 2) (𝓡 3) f x) := fun x hx =>
    mfderiv_comp x ((hj _).mdifferentiableAt (by simp)) hx
  constructor <;> intro h
  · have hc : Continuous f := (hj.isLocalHomeomorph.isOpenEmbedding_of_injective
      hinj).isInducing.continuous_iff.2 h.contMDiff.continuous
    have hf : ContMDiff (𝓡∂ 2) (𝓡 3) ∞ f := (hj.contMDiff_comp_iff_left hc).1 h.contMDiff
    refine Manifold.HalfSpace.isSmoothEmbedding_of_injective_mfderiv (by simp) hf
      (Function.Injective.of_comp h.isEmbedding.injective) fun x => ?_
    have h1 := (h.isImmersion.isImmersionAt x).mfderiv_injective (by simp)
    rw [hd x ((hf x).mdifferentiableAt (by simp))] at h1
    exact Function.Injective.of_comp h1
  · refine Manifold.HalfSpace.isSmoothEmbedding_of_injective_mfderiv (by simp)
      (hj.contMDiff.comp h.contMDiff) (hinj.comp h.isEmbedding.injective) fun x => ?_
    rw [hd x ((h.contMDiff x).mdifferentiableAt (by simp))]
    exact ((hj (f x)).mfderivToContinuousLinearEquiv (by simp)).injective.comp
      ((h.isImmersion.isImmersionAt x).mfderiv_injective (by simp))

/-- **Seifert surfaces under injective local diffeomorphisms.**  A surface is a Seifert surface of a
link exactly when its image is one of the image of the link. -/
theorem isOrientedSeifertSurface_comp_iff (hj : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ j)
    (hinj : Function.Injective j) {n : ℕ} {L : Knot.Link (𝓡 3) N n} {L' : Knot.Link (𝓡 3) M n}
    (hL : ∀ i t, L' i t = j (L i t)) {o : Manifold.Orientation (𝓡∂ 2) S} {f : S → N} :
    IsOrientedSeifertSurface L' o (fun x => j (f x)) ↔ IsOrientedSeifertSurface L o f := by
  have := L.t2Space
  have := L'.t2Space
  refine and_congr_right fun _ => and_congr_right fun _ =>
    (and_congr_left' (isSmoothEmbedding_comp_iff hj hinj)).trans (and_congr_right fun hf =>
      and_congr ?_ (forall_congr' fun x => forall_congr' fun i => forall_congr' fun t =>
        forall_congr' fun b => ?_))
  · have h1 : L'.carrier = j '' L.carrier := by
      rw [Knot.Link.carrier, Knot.Link.carrier, image_iUnion]
      exact iUnion_congr fun i => by rw [← range_comp]; exact congrArg range (funext (hL i))
    rw [h1, ← image_image j f]
    exact hinj.image_injective.eq_iff
  · rw [hL, hinj.eq_iff]
    refine imp_congr_right fun h => imp_congr_right fun _ => imp_congr_left ?_
    let A (y : N) : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv (𝓡 3) (𝓡 3) j y
    have h1 : (mfderiv (𝓡∂ 2) (𝓡 3) (fun y => j (f y)) x (b 1) : EuclideanSpace ℝ (Fin 3)) =
        A (f x) (mfderiv (𝓡∂ 2) (𝓡 3) f x (b 1)) :=
      congrArg (· (b 1)) (mfderiv_comp x ((hj _).mdifferentiableAt (by simp))
        ((hf.contMDiff x).mdifferentiableAt (by simp)))
    have h2 : (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L' i) t (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) =
        A (f x) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L i) t (1 : ℝ)) := by
      rw [show L' i = j ∘ L i from funext (hL i), h]
      exact congrArg (· (1 : ℝ)) (mfderiv_comp t ((hj _).mdifferentiableAt (by simp))
        ((L.contMDiff i t).mdifferentiableAt (by simp)))
    exact (Iff.of_eq (congrArg₂ Eq h1 h2)).trans
      ((hj (f x)).mfderivToContinuousLinearEquiv (by simp)).injective.eq_iff

end Checks.ArfLink
