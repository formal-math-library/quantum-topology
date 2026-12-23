/-
Maps of a surface that cross a set transversely in exactly one point.
-/
import Canon.Clasper.RelativeHomotopy
import Canon.Lemmas.Clasper.MapCrossing

/-!
# Maps of a surface that cross a set once

## Main results

* `ComplementaryLemmas.Clasper.CrossesOnceAt.image_inter`: the image of the surface meets the set in
  exactly one point.
* `ComplementaryLemmas.Clasper.CrossesOnceAt.congr`: the condition depends only on the values of the map
  on the surface.
* `ComplementaryLemmas.Clasper.CrossesOnceAt.of_leftInvOn`: a map of the surface that a smooth map undoes
  crosses the set once as soon as the image of the surface does.
* `ComplementaryLemmas.Clasper.CrossesOnceAt.comp`: the condition is preserved when the surface is
  replaced by a diffeomorphic one.
* `ComplementaryLemmas.Clasper.CrossesOnceAt.exists_coordinates`: local coordinates on the surface and on
  the manifold in which the map is the inclusion of a plane that a line crosses.
-/

namespace ComplementaryLemmas.Clasper

open Set _root_.Clasper
open scoped Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S γ : Set M} {f : M → M} {x : M}

namespace CrossesOnceAt

/-- The crossing point is mapped into `γ`. -/
theorem apply_mem (h : CrossesOnceAt (I := I) f S γ x) (hx : x ∈ S) : f x ∈ γ :=
  (h.1 x hx).2 rfl

/-- The image of the surface meets `γ` in exactly one point, the image of the crossing point. -/
theorem image_inter (h : CrossesOnceAt (I := I) f S γ x) (hx : x ∈ S) : f '' S ∩ γ = {f x} := by
  refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨mem_image_of_mem f hx, h.apply_mem hx⟩)
  rintro _ ⟨⟨y, hy, rfl⟩, hyγ⟩
  rw [(h.1 y hy).1 hyγ]
  exact mem_singleton _

/-- The condition depends only on the values of the map on the surface. -/
theorem congr {f' : M → M} (h : CrossesOnceAt (I := I) f S γ x) (hx : x ∈ S)
    (hf : ∀ y ∈ S, f' y = f y) : CrossesOnceAt (I := I) f' S γ x := by
  obtain ⟨h1, U, hU, hc, g, hg, hgf⟩ := h
  have e : f' '' (S ∩ U) = f '' (S ∩ U) := image_congr fun y hy => hf y hy.1
  refine ⟨fun y hy => by rw [hf y hy]; exact h1 y hy, U, hU, ?_, g, ?_, fun y hy => ?_⟩
  · rwa [e, hf x hx]
  · rwa [e]
  · rw [hf y hy.1]
    exact hgf y hy

/-- A map of the surface that a smooth map undoes crosses `γ` once as soon as the image of the
surface meets `γ` in one point only and crosses it transversely there. -/
theorem of_leftInvOn {g : M → M} (hx : x ∈ S) (h : f '' S ∩ γ = {f x})
    (hc : CrossesTransverselyAt (I := I) (f '' S) γ (f x)) (hg : ContMDiffOn I I ∞ g (f '' S))
    (hgf : ∀ y ∈ S, g (f y) = y) : CrossesOnceAt (I := I) f S γ x :=
  meetsOnce_of_leftInvOn (T := fun s => CrossesTransverselyAt (I := I) s γ (f x)) hx h hc hg hgf

/-- If the map `φ` maps the surface `S` diffeomorphically onto the surface `S'`, the map `ψ`
undoing it, and `f` crosses `γ` once as a map of `S'`, at the point `x'`, then `f ∘ φ` crosses `γ`
once as a map of `S`, at the point `ψ x'`. -/
theorem comp {S' : Set M} {φ ψ : M → M} {x' : M} (h : CrossesOnceAt (I := I) f S' γ x')
    (hx' : x' ∈ S') (hφ : ContinuousOn φ S) (hS : φ '' S = S') (hψ : ContMDiffOn I I ∞ ψ S')
    (hψφ : ∀ y ∈ S, ψ (φ y) = y) : CrossesOnceAt (I := I) (f ∘ φ) S γ (ψ x') := by
  obtain ⟨h1, U', hU', hc, g, hg, hgf⟩ := h
  have hback : ∀ y ∈ S', ψ y ∈ S ∧ φ (ψ y) = y := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := hS ▸ hy
    rw [hψφ z hz]
    exact ⟨hz, rfl⟩
  have hmap : ∀ y ∈ S, φ y ∈ S' := fun y hy => hS ▸ mem_image_of_mem φ hy
  obtain ⟨hxS, hφx⟩ := hback x' hx'
  have hV : {y | y ∈ S → φ y ∈ U'} ∈ 𝓝 (ψ x') :=
    eventually_nhdsWithin_iff.1 ((hφ _ hxS).eventually (by rwa [hφx]))
  have e : (f ∘ φ) '' (S ∩ {y | y ∈ S → φ y ∈ U'}) = f '' (S' ∩ U') := by
    rw [image_comp]
    congr 1
    refine Subset.antisymm ?_ fun z hz => ?_
    · rintro _ ⟨y, ⟨hy, hyU⟩, rfl⟩
      exact ⟨hmap y hy, hyU hy⟩
    · obtain ⟨hzS, hz'⟩ := hback z hz.1
      exact ⟨ψ z, ⟨hzS, fun _ => by rw [hz']; exact hz.2⟩, hz'⟩
  refine ⟨fun y hy => ?_, _, hV, ?_, ψ ∘ g, ?_, fun y hy => ?_⟩
  · rw [Function.comp_apply, h1 _ (hmap y hy)]
    constructor
    · rintro rfl
      exact (hψφ y hy).symm
    · rintro rfl
      exact hφx
  · rw [e, Function.comp_apply, hφx]
    exact hc
  · rw [e]
    refine hψ.comp hg ?_
    rintro _ ⟨z, hz, rfl⟩
    rw [mem_preimage, hgf z hz]
    exact hz.1
  · show ψ (g (f (φ y))) = y
    rw [hgf _ ⟨hmap y hy.1, hy.2 hy.1⟩, hψφ y hy.1]

/-- If `f` crosses `γ` once as a map of the surface `S`, at the point `x`, then there are smooth
coordinates `κ` around `f x` in which `γ` is the vertical axis, and a smooth map `φ` of the open
unit disc into `S` with `φ 0 = x`, such that `f ∘ φ` is the plane of height `0`. -/
theorem exists_coordinates (h : CrossesOnceAt (I := I) f S γ x) (hx : x ∈ S) :
    ∃ (κ : ℝ × ℂ → M) (φ : ℂ → M), ContMDiffOn 𝓘(ℝ, ℝ × ℂ) I ∞ κ (Metric.ball 0 1) ∧
      (∀ q ∈ Metric.ball (0 : ℝ × ℂ) 1, Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) I κ q)) ∧
      (∀ q ∈ Metric.ball (0 : ℝ × ℂ) 1, κ q ∈ γ ↔ q.2 = 0) ∧
      ContMDiffOn 𝓘(ℝ, ℂ) I ∞ φ (Metric.ball 0 1) ∧ φ 0 = x ∧
      ∀ ζ ∈ Metric.ball (0 : ℂ) 1, φ ζ ∈ S ∧ f (φ ζ) = κ (0, ζ) := by
  obtain ⟨-, U, hU, ⟨κ, hκ, -, hbij, h0, hκS⟩, g, hg, hgf⟩ := h
  have hball : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, ((0 : ℝ), ζ) ∈ Metric.ball (0 : ℝ × ℂ) 1 := by
    intro ζ hζ
    rw [Metric.mem_ball, dist_zero_right] at hζ ⊢
    rw [Prod.norm_def]
    simpa using hζ
  have hmem : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, κ (0, ζ) ∈ f '' (S ∩ U) := fun ζ hζ =>
    (hκS _ (hball ζ hζ)).1.2 rfl
  refine ⟨κ, fun ζ => g (κ (0, ζ)), hκ, hbij, fun q hq => (hκS q hq).2, ?_, ?_, fun ζ hζ => ?_⟩
  · have h1 : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ (fun ζ : ℂ => ((0 : ℝ), ζ)) :=
      (contDiff_const.prodMk contDiff_id).contMDiff
    exact hg.comp (hκ.comp h1.contMDiffOn hball) hmem
  · show g (κ 0) = x
    rw [h0]
    exact hgf x ⟨hx, mem_of_mem_nhds hU⟩
  · obtain ⟨y, hy, hyκ⟩ := hmem ζ hζ
    show g (κ (0, ζ)) ∈ S ∧ f (g (κ (0, ζ))) = κ (0, ζ)
    rw [← hyκ, hgf y hy]
    exact ⟨hy.1, rfl⟩

end CrossesOnceAt

end ComplementaryLemmas.Clasper
