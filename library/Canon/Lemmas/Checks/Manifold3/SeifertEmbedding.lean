/-
Seifert surfaces under open embeddings of 3-manifolds.
-/
import Canon.Knot.Seifert
import Canon.Lemmas.Manifold.InverseDiffeomorph
import Canon.Lemmas.Surface.DiscType

/-!
# Seifert surfaces under open embeddings

A smooth open embedding of 3-manifolds whose differentials are bijective carries the Seifert
surfaces of a knot to Seifert surfaces of its image: the flattening charts are composed with the
inverse of the embedding.

## Main results

* `Checks.SeifertEmbedding.exists_chart_image_eq`: charts of the smooth structure are carried along.
* `Checks.SeifertEmbedding.isSeifertSurface_image`: so are Seifert surfaces.
-/

open Set
open scoped Manifold ContDiff

namespace Checks.SeifertEmbedding

section Charts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {M N : Type*} [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace E N]
  {n : WithTop ℕ∞} [IsManifold 𝓘(ℝ, E) n N]

/-- Let `f` be an open embedding of class `C^n` with bijective differentials, `n ≠ 0`.  For every
chart `φ` of the domain there is a chart `χ` of the codomain with the same range, defined on the
image of the domain of `φ`, which carries the image of each set `F` to what `φ` makes of the part
of `F` in its domain. -/
theorem exists_chart_image_eq [Nonempty M] {f : M → N}
    (hf : Topology.IsOpenEmbedding f) (hn : n ≠ 0) (hs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) n f)
    (hd : ∀ x, Function.Bijective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x)) {φ : OpenPartialHomeomorph M E}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) n M) :
    ∃ χ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) n N, χ.source = f '' φ.source ∧ χ.target = φ.target ∧
      ∀ F : Set M, χ '' (χ.source ∩ f '' F) = φ '' (φ.source ∩ F) := by
  let e : OpenPartialHomeomorph M N := hf.toOpenPartialHomeomorph f
  have he : ∀ x, e.symm (f x) = x := fun x => e.left_inv (mem_univ x)
  have hsource : (e.symm.trans φ).source = f '' φ.source := by
    ext y
    constructor
    · rintro ⟨hy, hyφ⟩
      exact ⟨e.symm y, hyφ, e.right_inv hy⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨e.map_source (mem_univ x), by simpa [he] using hx⟩
  have htarget : (e.symm.trans φ).target = φ.target := by
    refine inter_eq_left.2 fun y _ => mem_univ _
  refine ⟨e.symm.trans φ, OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_, hsource,
    htarget, fun F => ?_⟩
  · rw [hsource]
    rintro _ ⟨x, hx, rfl⟩
    have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) n e.symm (f x) :=
      e.contMDiffAt_symm_of_bijective_mfderiv (e.map_source (mem_univ x)) hn (hs _) (hd _)
    have h2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) n φ (e.symm (f x)) := by
      rw [he]
      exact (contMDiffOn_of_mem_maximalAtlas hφ).contMDiffAt (φ.open_source.mem_nhds hx)
    exact (h2.comp (f x) h1).contMDiffWithinAt
  · rw [htarget]
    exact hs.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas hφ)
  · rw [hsource, ← image_inter hf.injective, image_image]
    exact image_congr fun x _ => congrArg φ (he x)

end Charts

open Knot

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {f : M → N}

/-- A smooth open embedding with bijective differentials carries a set that is a smooth surface
near `p` to a set that is a smooth surface near the image of `p`. -/
theorem isSurfaceAt_image (hf : Topology.IsOpenEmbedding f)
    (hs : ContMDiff (𝓡 3) (𝓡 3) ∞ f)
    (hd : ∀ x, Function.Bijective (mfderiv (𝓡 3) (𝓡 3) f x)) {F : Set M} {p : M}
    (h : IsSurfaceAt F p) : IsSurfaceAt (f '' F) (f p) := by
  have : Nonempty M := ⟨p⟩
  obtain ⟨φ, hφ, hp, hF⟩ := h
  obtain ⟨χ, hχ, h1, h2, h3⟩ := exists_chart_image_eq hf (by simp) hs hd hφ
  exact ⟨χ, hχ, h1 ▸ mem_image_of_mem f hp, by rw [h3, h2, hF]⟩

/-- A smooth open embedding with bijective differentials carries a set that is, near `p`, a smooth
surface with boundary curve `C` to a set that is, near the image of `p`, a smooth surface with
boundary curve the image of `C`. -/
theorem isSurfaceWithEdgeAt_image (hf : Topology.IsOpenEmbedding f)
    (hs : ContMDiff (𝓡 3) (𝓡 3) ∞ f)
    (hd : ∀ x, Function.Bijective (mfderiv (𝓡 3) (𝓡 3) f x)) {F C : Set M} {p : M}
    (h : IsSurfaceWithEdgeAt F C p) : IsSurfaceWithEdgeAt (f '' F) (f '' C) (f p) := by
  have : Nonempty M := ⟨p⟩
  obtain ⟨φ, hφ, hp, hF, hC⟩ := h
  obtain ⟨χ, hχ, h1, h2, h3⟩ := exists_chart_image_eq hf (by simp) hs hd hφ
  exact ⟨χ, hχ, h1 ▸ mem_image_of_mem f hp, by rw [h3, h2, hF], by rw [h3, h2, hC]⟩

/-- **Seifert surfaces under open embeddings.**  If a smooth open embedding `f` with bijective
differentials carries the image of the knot `K` onto the image of the knot `K'`, it carries every
Seifert surface of `K` to a Seifert surface of `K'`. -/
theorem isSeifertSurface_image (hf : Topology.IsOpenEmbedding f)
    (hs : ContMDiff (𝓡 3) (𝓡 3) ∞ f)
    (hd : ∀ x, Function.Bijective (mfderiv (𝓡 3) (𝓡 3) f x)) {K : Link (𝓡 3) M 1}
    {K' : Link (𝓡 3) N 1} (hK : K'.carrier = f '' K.carrier) {F : Set M}
    (h : IsSeifertSurface K F) : IsSeifertSurface K' (f '' F) := by
  obtain ⟨⟨g, h1⟩, h2, h3⟩ := h
  refine ⟨⟨g, h1.of_homeomorph (hf.isEmbedding.homeomorphImage F)⟩, ?_, ?_⟩
  · rintro _ ⟨⟨x, hx, rfl⟩, hx'⟩
    refine isSurfaceAt_image hf hs hd (h2 x ⟨hx, fun hxK => hx' ?_⟩)
    rw [hK]
    exact mem_image_of_mem _ hxK
  · rw [hK]
    rintro _ ⟨x, hx, rfl⟩
    exact isSurfaceWithEdgeAt_image hf hs hd (h3 x hx)

end Checks.SeifertEmbedding
