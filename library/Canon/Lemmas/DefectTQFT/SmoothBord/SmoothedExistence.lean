import Canon.Lemmas.Bordism.CollarGerm
import Canon.Lemmas.DefectTQFT.SmoothBord.SmoothedGluing
import Canon.Lemmas.DefectTQFT.SmoothBord.SmoothedTriangulation
import Canon.Lemmas.DefectTQFT.SmoothBord.Smoothing.Existence
import Canon.Lemmas.Manifold.LocalDiffeomorphCancel

/-!
# Existence of smoothed coordinates on closed manifolds and bordisms

Every ordered triangulation of a closed manifold has smoothed barycentric coordinates, and so has
every triangulated bordism, with given smoothed coordinates near its ends.

## Main results

* `DefectTQFT.OrderedTriangulation.exists_isSmoothed`,
  `DefectTQFT.OrderedTriangulation.exists_smoothedTriangulation`: closed manifolds.
* `DefectTQFT.BordismTriangulation.exists_isSmoothed`,
  `DefectTQFT.BordismTriangulation.exists_smoothedBordism`: bordisms.
-/

open Set Filter Topology Function AbstractSimplicialComplex
open Manifold (halfLineMk exists_forall_halfLineCoord_lt_mem)
open FieldTheoryResults.Orbifold (mem_simplex_iff)
open scoped Manifold ContDiff

namespace TriangulationB

section Part

variable {X X₀ : Type*} [TopologicalSpace X] [TopologicalSpace X₀] {T : TriangulationB X}
  {T₀ : TriangulationB X₀} {j : X₀ → X} {g : Fin T₀.numVertices → Fin T.numVertices}
  (hg : Injective g) (hmem : ∀ s ∈ T₀.faces, s.image g ∈ T.faces)
  (happly : ∀ (y : T₀.complex.stdRealization) (y' : T.complex.stdRealization),
    (∀ v, (y' : Fin T.numVertices → ℝ) (g v) = (y : Fin T₀.numVertices → ℝ) v) →
      T.toHomeomorph y' = j (T₀.toHomeomorph y))
include hg hmem happly

/-- The simplices of a subcomplex. -/
theorem simplex_image_of_part {s : Finset (Fin T₀.numVertices)} (hs : s ∈ T₀.faces) :
    T.simplex (s.image g) = j '' T₀.simplex s := by
  ext x
  refine ⟨fun hx => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := comp_mem_closedFace_image hg (mem_simplex_iff.1 hx)
    obtain ⟨y, hy⟩ := exists_coordinates_eq hs h1
    refine ⟨y, mem_simplex_iff.2 (by rwa [hy]), injective_coordinates (T := T) ?_⟩
    rw [coordinates_eq_extend hg hmem happly, hy, h2]
  · rintro ⟨y, hy, rfl⟩
    rw [mem_simplex_iff, coordinates_eq_extend hg hmem happly]
    exact extend_mem_closedFace hg (mem_simplex_iff.1 hy)

/-- A subcomplex is the union of its simplices. -/
theorem iUnion_simplex_image_of_part :
    ⋃ s ∈ Finset.image g '' T₀.faces, T.simplex s = range j := by
  rw [biUnion_image]
  refine subset_antisymm (iUnion₂_subset fun s hs => ?_) ?_
  · rw [simplex_image_of_part hg hmem happly hs]
    exact image_subset_range _ _
  · rintro _ ⟨x, rfl⟩
    obtain ⟨s, hs, hx⟩ := mem_iUnion₂.1 (T₀.toHomeomorph.symm x).2
    refine mem_iUnion₂.2 ⟨s, hs, ?_⟩
    rw [simplex_image_of_part hg hmem happly hs]
    exact mem_image_of_mem j (mem_simplex_iff.2 hx)

end Part

end TriangulationB

namespace DefectTQFT

variable {m : ℕ} {X Y : BordismB.ClosedOrientedManifold m} {ε : ℝ}

/-- An ordered triangulation of a closed manifold has smoothed barycentric coordinates. -/
theorem OrderedTriangulation.exists_isSmoothed (τ : OrderedTriangulation X) (hε : 0 < ε) :
    ∃ l, τ.toTriangulation.IsSmoothed (𝓡 m) ε l := by
  obtain ⟨l, hl, -⟩ := τ.isOfClass.exists_isSmoothed hε (B := ∅)
    (by simp [ModelWithCorners.Boundaryless.boundary_eq_empty]) isOpen_empty (by simp)
    (l₀ := fun _ => 0) (by simp) (by simp)
  exact ⟨l, hl⟩

/-- Smoothed coordinates of an end of a triangulated bordism, constant along the collar, smooth the
coordinates of the bordism near the end. -/
theorem eventually_isSmoothedAt_collar {W : Type*} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace (m + 1)) W] [IsManifold (𝓡∂ (m + 1)) 1 W]
    {T : TriangulationB W} (hT : T.IsOfClass (𝓡∂ (m + 1)) 1) (hε : 0 < ε)
    {c : EuclideanHalfSpace 1 × X.carrier → W}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c) {T₀ : TriangulationB X.carrier}
    {g : Fin T₀.numVertices → Fin T.numVertices} (hg : Injective g)
    (hmem : ∀ s ∈ T₀.faces, s.image g ∈ T.faces)
    (happly : ∀ (y : T₀.complex.stdRealization) (y' : T.complex.stdRealization)
      (t : EuclideanHalfSpace 1), t.1 0 = 0 →
      (∀ v, (y' : Fin T.numVertices → ℝ) (g v) = (y : Fin T₀.numVertices → ℝ) v) →
        T.toHomeomorph y' = c (t, T₀.toHomeomorph y))
    {l₁ : X.carrier → Fin T₀.numVertices → ℝ} (h₁ : T₀.IsSmoothed (𝓡 m) ε l₁)
    {l : W → Fin T.numVertices → ℝ} (hl : ∀ p, l (c p) = extend g (l₁ p.2) 0)
    {p : EuclideanHalfSpace 1 × X.carrier} (hp : p.1.1 0 = 0) :
    ∀ᶠ w in 𝓝 (c p), ContMDiffAt (𝓡∂ (m + 1)) 𝓘(ℝ, Fin T.numVertices → ℝ) ∞ l w ∧
      T.IsSmoothedAt ε l w := by
  have hs : ∀ᶠ w in 𝓝 (c p), ContMDiffAt (𝓡∂ (m + 1)) 𝓘(ℝ, Fin T.numVertices → ℝ) ∞ l w := by
    filter_upwards [hc.isOpen_range.mem_nhds (mem_range_self p)]
    rintro _ ⟨q, rfl⟩
    refine (hc q).contMDiffAt_of_comp ?_
    exact (((h₁.contMDiff.function_extend hg).comp contMDiff_snd).congr hl) q
  refine hs.and (hT.eventually_isSmoothedAt hε (hs.mono fun w hw => hw.of_le (by simp)) ?_)
  exact TriangulationB.IsSmoothedAt.of_part (j := fun y => c (p.1, y)) hg hmem
    (fun y y' h => happly y y' p.1 hp h) hε (fun y => hl _) (h₁.isSmoothedAt p.2)

variable {W : BordismB X Y} {τ₁ : OrderedTriangulation X} {τ₂ : OrderedTriangulation Y}

/-- The simplices of the ends cover the boundary of a triangulated bordism. -/
theorem BordismTriangulation.biUnion_simplex_eq_boundary
    (t : BordismTriangulation W τ₁ τ₂) :
    ⋃ s ∈ (Finset.image t.inVertex '' τ₁.toTriangulation.faces ∪
      Finset.image t.outVertex '' τ₂.toTriangulation.faces), t.toTriangulation.simplex s =
      (𝓡∂ (m + 1)).boundary W.carrier := by
  have h0 : (halfLineMk 0).1 0 = 0 := by simp [halfLineMk]
  rw [biUnion_union, W.boundary_eq, W.image_inCollar_zero, W.image_outCollar_zero,
    TriangulationB.iUnion_simplex_image_of_part (j := fun x => W.inCollar (halfLineMk 0, x))
      t.strictMono_inVertex.injective t.inVertex_mem fun y y' => t.inVertex_apply y y' _ h0,
    TriangulationB.iUnion_simplex_image_of_part (j := fun x => W.outCollar (halfLineMk 0, x))
      t.strictMono_outVertex.injective t.outVertex_mem fun y y' => t.outVertex_apply y y' _ h0]

/-- **Smoothed coordinates of bordisms.**  A triangulated bordism has smoothed barycentric
coordinates that are given ones along the collars of the ends. -/
theorem BordismTriangulation.exists_isSmoothed (t : BordismTriangulation W τ₁ τ₂) (hε : 0 < ε)
    {l₁ : X.carrier → Fin τ₁.toTriangulation.numVertices → ℝ}
    {l₂ : Y.carrier → Fin τ₂.toTriangulation.numVertices → ℝ}
    (h₁ : τ₁.toTriangulation.IsSmoothed (𝓡 m) ε l₁)
    (h₂ : τ₂.toTriangulation.IsSmoothed (𝓡 m) ε l₂) : ∃ l, t.IsSmoothed ε l₁ l₂ l := by
  classical
  let l₀ : W.carrier → Fin t.toTriangulation.numVertices → ℝ :=
    extend W.inCollar (fun p => extend t.inVertex (l₁ p.2) 0)
      (extend W.outCollar (fun p => extend t.outVertex (l₂ p.2) 0) 0)
  have hin : ∀ p, l₀ (W.inCollar p) = extend t.inVertex (l₁ p.2) 0 := fun p =>
    W.injective_inCollar.extend_apply _ _ p
  have hout : ∀ p, l₀ (W.outCollar p) = extend t.outVertex (l₂ p.2) 0 := fun p =>
    (extend_apply' _ _ _ fun ⟨q, hq⟩ => disjoint_left.1 W.disjoint_range ⟨q, hq⟩ ⟨p, rfl⟩).trans
      (W.injective_outCollar.extend_apply _ _ p)
  let U : Set W.carrier := {w | ContMDiffAt (𝓡∂ (m + 1))
    𝓘(ℝ, Fin t.toTriangulation.numVertices → ℝ) ∞ l₀ w ∧ t.toTriangulation.IsSmoothedAt ε l₀ w}
  have h1 (p : EuclideanHalfSpace 1 × X.carrier) (hp : p.1.1 0 = 0) : U ∈ 𝓝 (W.inCollar p) :=
    eventually_isSmoothedAt_collar t.isOfClass hε W.isLocalDiffeomorph_inCollar
      t.strictMono_inVertex.injective t.inVertex_mem t.inVertex_apply h₁ hin hp
  have h2 (p : EuclideanHalfSpace 1 × Y.carrier) (hp : p.1.1 0 = 0) : U ∈ 𝓝 (W.outCollar p) :=
    eventually_isSmoothedAt_collar t.isOfClass hε W.isLocalDiffeomorph_outCollar
      t.strictMono_outVertex.injective t.outVertex_mem t.outVertex_apply h₂ hout hp
  have hB := t.biUnion_simplex_eq_boundary
  obtain ⟨l, hl, hlB⟩ := t.isOfClass.exists_isSmoothed hε hB.ge (l₀ := l₀)
    (isOpen_interior (s := U)) (by
      rw [hB, W.boundary_eq]
      rintro _ (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
      exacts [mem_interior_iff_mem_nhds.2 (h1 p hp), mem_interior_iff_mem_nhds.2 (h2 p hp)])
    (fun w hw => (interior_subset hw).1) fun w hw => (interior_subset hw).2
  rw [hB, W.boundary_eq] at hlB
  obtain ⟨δ₁, hδ₁, h₁'⟩ := exists_forall_halfLineCoord_lt_mem
    (O := W.inCollar ⁻¹' interior {w | l w = l₀ w})
    (isOpen_interior.preimage W.isLocalDiffeomorph_inCollar.contMDiff.continuous)
    fun x => mem_interior_iff_mem_nhds.2 (hlB _ (.inl ⟨_, by simp [halfLineMk], rfl⟩))
  obtain ⟨δ₂, hδ₂, h₂'⟩ := exists_forall_halfLineCoord_lt_mem
    (O := W.outCollar ⁻¹' interior {w | l w = l₀ w})
    (isOpen_interior.preimage W.isLocalDiffeomorph_outCollar.contMDiff.continuous)
    fun x => mem_interior_iff_mem_nhds.2 (hlB _ (.inr ⟨_, by simp [halfLineMk], rfl⟩))
  exact ⟨l, hl, ⟨δ₁, hδ₁, fun p hp => (interior_subset (h₁' p hp)).trans (hin p)⟩,
    δ₂, hδ₂, fun p hp => (interior_subset (h₂' p hp)).trans (hout p)⟩

/-- The error of smoothed coordinates is positive. -/
theorem smoothingError_pos (m : ℕ) : 0 < smoothingError m := by
  unfold smoothingError
  positivity

/-- Every ordered triangulation of a closed manifold has smoothed coordinates. -/
theorem OrderedTriangulation.exists_smoothedTriangulation (τ : OrderedTriangulation X) :
    ∃ s : SmoothedTriangulation X, s.toOrderedTriangulation = τ :=
  have ⟨l, hl⟩ := τ.exists_isSmoothed (smoothingError_pos m)
  ⟨⟨τ, l, hl⟩, rfl⟩

/-- Every triangulated bordism between ends with smoothed coordinates has smoothed coordinates that
restrict to them. -/
theorem BordismTriangulation.exists_smoothedBordism {s₁ : SmoothedTriangulation X}
    {s₂ : SmoothedTriangulation Y}
    (t : BordismTriangulation W s₁.toOrderedTriangulation s₂.toOrderedTriangulation) :
    ∃ u : SmoothedBordism W s₁ s₂, u.toBordismTriangulation = t :=
  have ⟨l, hl⟩ := t.exists_isSmoothed (smoothingError_pos m) s₁.isSmoothed s₂.isSmoothed
  ⟨⟨t, l, hl⟩, rfl⟩

end DefectTQFT
