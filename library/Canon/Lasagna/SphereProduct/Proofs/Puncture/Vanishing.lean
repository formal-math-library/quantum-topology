/-
The skein lasagna module of the punctured product of two spheres.
-/
import Canon.Lasagna.SphereProduct.Proofs.Puncture.Avoid
import Canon.Lemmas.Lasagna.SphereSquare.Puncture.Exterior

/-!
# The punctured product of two spheres

A manifold embedded as the complement of an open ball in `S² × S²` has zero skein lasagna module
without boundary link whenever `S² × S²` has: every filling of `S² × S²` moves off the ball, and
isotopies of fillings off the ball can be supported there.

## Main results

* `Lasagna.SphereSquare.subsingleton_skeinModule_puncture`: the vanishing.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Metric Module

noncomputable section

namespace Lasagna.SphereSquare

universe v w

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- The two-sphere. -/
private abbrev S2 := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The complement of a filling of `S² × S²` is connected and nonempty. -/
theorem isPreconnected_compl_support {κ : Type} [Finite κ] {L : κ → SphereLink}
    (G : Filling productOrientation (OrientedFramedLink.empty ((𝓡 2).prod (𝓡 2)) (S2 × S2)) L) :
    IsPreconnected G.supportᶜ ∧ G.supportᶜ.Nonempty := by
  have := preconnectedSpace_prod
  have : LocallyPathConnectedSpace (ModelProd (EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace ℝ (Fin 2))) :=
    inferInstanceAs
      (LocallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)))
  have : LocallyPathConnectedSpace (S2 × S2) :=
    ChartedSpace.locallyPathConnectedSpace (ModelProd (EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace ℝ (Fin 2))) _
  have : Nonempty (S2 × S2) :=
    ⟨(⟨EuclideanSpace.single 0 1, by simp⟩, ⟨EuclideanSpace.single 0 1, by simp⟩)⟩
  exact G.isPreconnected_compl_support (by simp)

variable {R : Type w} [CommRing R] {N : ℕ} {A : Theory.{v} R N} {W : Type*} [TopologicalSpace W]
  [T2Space W] [CompactSpace W] [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]

/-- **The module of the punctured `S² × S²` vanishes** if that of `S² × S²` does. -/
theorem subsingleton_skeinModule_puncture (o : Manifold.Orientation (𝓡∂ 4) W) (ι : W → S2 × S2)
    (φ : Ball productOrientation) (hι : ContMDiff (𝓡∂ 4) ((𝓡 2).prod (𝓡 2)) ∞ ι)
    (hinj : Injective ι) (hpres : ∀ x, o.PreservesAt productOrientation ι x)
    (hrange : range ι = (φ.toFun '' Metric.ball 0 1)ᶜ)
    (hX : Subsingleton (SkeinModule A productOrientation
      (OrientedFramedLink.empty ((𝓡 2).prod (𝓡 2)) (S2 × S2)))) :
    Subsingleton (SkeinModule A o (OrientedFramedLink.empty (𝓡∂ 4) W)) := by
  obtain ⟨g, hl, hr, hg, hor, hint⟩ := Exterior.exists_inverse hι hinj hpres hrange
  refine SkeinModule.subsingleton_of_lifting (g := g) (V := φ.imageᶜ)
    φ.isCompact_image.isClosed.isOpen_compl hg
    (fun a ha b hb h => (hr a ha).symm.trans ((congrArg ι h).trans (hr b hb))) hor hint
    (fun _ _ G => (isPreconnected_compl_support G).1) ?_
    (fun _ _ G => exists_isFixingIsotopy_off_ball φ G.isCompact_support
      (isPreconnected_compl_support G).2) ?_ hX
  · intro χ K hχ hK hKV hχK hc
    obtain ⟨Φ, C, h1, h2, h3, h4, h5, h6, h7⟩ := exists_isotopy_avoiding φ hχ hK hKV hχK hc
    obtain ⟨θ, hθ, hθι⟩ := Exterior.exists_isotopy hι hinj hpres hrange h1 h2 h3 h4 h5 h6
    refine ⟨θ, hθ, fun x hx => ?_⟩
    filter_upwards [h7 x hx, φ.isCompact_image.isClosed.isOpen_compl.mem_nhds (hKV hx)]
      with y hy hyV
    show θ 1 (g y) = g (χ 1 y)
    rw [← hy, ← hl (θ 1 (g y)), hθι, hr y hyV]
  · intro n L F
    have hi : ∀ {x}, x ∈ F.support → (𝓡∂ 4).IsInteriorPoint x := by
      rintro x (hx | hx)
      · by_contra h
        have hb : x ∈ F.surface.carrier ∩ (𝓡∂ 4).boundary W :=
          ⟨hx, ((𝓡∂ 4).isBoundaryPoint_iff_not_isInteriorPoint x).2 h⟩
        rw [F.inter_boundary'] at hb
        simp [OrientedFramedLink.carrier, OrientedFramedLink.empty] at hb
      · obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hx
        obtain ⟨U, -, hU, -, -, -, hUi⟩ := (F.ball i).exists_open'
        exact hUi p (hU hp)
    obtain ⟨G, ⟨g1, g2, g3, g4⟩, hball, hsupp⟩ := F.exists_image_of_subset
      (o' := productOrientation) (f := ι) ((𝓡∂ 4).isOpen_interior (M := W) (n := ∞) (by simp))
      hι.contMDiffOn
      hinj.injOn (fun x _ => hpres x) (fun x _ => BoundarylessManifold.isInteriorPoint)
      fun x hx => hi hx
    have hV : ∀ x ∈ F.support, ι x ∈ φ.imageᶜ := fun x hx =>
      (Exterior.isInteriorPoint_iff hι hinj hpres hrange x).1 (hi hx)
    have ht : ∀ v : TangentBundle (𝓡∂ 4) W, v.proj ∈ F.support →
        tangentMap ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) g
          (tangentMap (𝓡∂ 4) ((𝓡 2).prod (𝓡 2)) ι v) = v := fun v hv => by
      rw [← tangentMap_comp_at v
        ((hg.contMDiffAt (φ.isCompact_image.isClosed.isOpen_compl.mem_nhds
          (hV _ hv))).mdifferentiableAt (by simp)) (hι.mdifferentiableAt (by simp)),
        (funext hl : g ∘ ι = id), tangentMap_id]
      rfl
    refine ⟨G, hsupp.trans_subset (image_subset_iff.2 hV), fun i p hp => ?_, ?_, ?_, ?_⟩
    · rw [g1 i p hp, hl]
    · rw [← g2, image_image]
      simp [hl]
    · rw [← g3, image_image]
      refine (image_congr fun w hw => ?_).trans (image_id' _)
      have hw' := F.surface.proj_mem_carrier_of_mem_frames hw
      exact Prod.ext (ht _ (F.carrier_subset_support hw'.1))
        (ht _ (F.carrier_subset_support hw'.2))
    · rw [← g4, image_image]
      exact (image_congr fun v hv => ht v (F.carrier_subset_support
        (F.surface.proj_mem_carrier_of_mem_normal hv))).trans (image_id' _)

end Lasagna.SphereSquare

end
