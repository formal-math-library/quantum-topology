/-
Compact polyhedra and piecewise-affine maps which factor through others.
-/
import Canon.Lemmas.PiecewiseLinear.Cells
import Canon.Other.Proofs.Lemmas.Manifold.PL.Glue
import Canon.Other.Proofs.Lemmas.Manifold.PL.ImageComplex
import Canon.Topology.PiecewiseLinear.Spine

/-!
# Compact polyhedra

The union of finitely many hulls of finite sets is the polyhedron of a finite complex, so unions
and piecewise-affine images of compact polyhedra are compact polyhedra; the maps need not be
injective.  A map which composed with a piecewise-affine map gives a piecewise-affine one is
piecewise affine on the image.

## Main results

* `Canon.GluingSpines.isCompactPolyhedron_iUnion`, `isCompactPolyhedron_image`: unions and images.
* `Canon.GluingSpines.isPiecewiseAffineOn_of_comp`: maps defined on an image.
* `Canon.GluingSpines.isPLEmbeddingOn_of_injOn`: injective piecewise-affine maps are PL embeddings.
-/

open Set Geometry Geometry.SimplicialComplex

namespace Canon.GluingSpines

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

section Union

variable [FiniteDimensional ℝ E]

/-- The union of finitely many hulls of finite sets is a compact polyhedron. -/
theorem isCompactPolyhedron_biUnion_convexHull {S : Set (Finset E)} (hS : S.Finite) :
    IsCompactPolyhedron (⋃ s ∈ S, convexHull ℝ (s : Set E)) := by
  obtain ⟨L, hL⟩ := exists_isSignClosed_convexHull hS
  refine ⟨signComplex L (⋃ s ∈ S, convexHull ℝ (s : Set E)), finite_faces_signComplex _ _,
    (IsSignClosed.biUnion hL).space_signComplex ?_⟩
  exact (Bornology.isBounded_biUnion hS).2 fun s _ ↦
    (s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isBounded

/-- The hull of a finite set is a compact polyhedron. -/
theorem isCompactPolyhedron_convexHull {s : Set E} (hs : s.Finite) :
    IsCompactPolyhedron (convexHull ℝ s) := by
  have := isCompactPolyhedron_biUnion_convexHull (finite_singleton hs.toFinset)
  rwa [biUnion_singleton, hs.coe_toFinset] at this

/-- A union of finitely many compact polyhedra is one. -/
theorem isCompactPolyhedron_iUnion {ι : Type*} [Finite ι] {X : ι → Set E}
    (h : ∀ i, IsCompactPolyhedron (X i)) : IsCompactPolyhedron (⋃ i, X i) := by
  choose T hT hTX using h
  have : ⋃ i, X i = ⋃ s ∈ ⋃ i, (T i).faces, convexHull ℝ (s : Set E) := by
    simp_rw [← hTX, SimplicialComplex.space, biUnion_iUnion]
  exact this ▸ isCompactPolyhedron_biUnion_convexHull (finite_iUnion hT)

/-- The union of two compact polyhedra is one. -/
theorem isCompactPolyhedron_union {X Y : Set E} (hX : IsCompactPolyhedron X)
    (hY : IsCompactPolyhedron Y) : IsCompactPolyhedron (X ∪ Y) := by
  rw [union_eq_iUnion]
  exact isCompactPolyhedron_iUnion fun b ↦ by cases b <;> assumption

omit [FiniteDimensional ℝ E] in
/-- A bounded set cut out by finitely many affine inequalities is a compact polyhedron. -/
theorem isCompactPolyhedron_halfSpaceInter (L : Finset (E →ᴬ[ℝ] ℝ))
    (h : Bornology.IsBounded (halfSpaceInter L)) : IsCompactPolyhedron (halfSpaceInter L) :=
  ⟨signComplex L (halfSpaceInter L), finite_faces_signComplex _ _,
    (isSignClosed_halfSpaceInter subset_rfl).space_signComplex h⟩

omit [FiniteDimensional ℝ E] in
/-- A compact polyhedron is compact. -/
theorem isCompact_of_isCompactPolyhedron {X : Set E} (hX : IsCompactPolyhedron X) :
    IsCompact X := by
  obtain ⟨T, hT, rfl⟩ := hX
  exact hT.isCompact_biUnion fun s _ ↦ s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)

/-- The piecewise-affine image of a compact polyhedron is one. -/
theorem isCompactPolyhedron_image [FiniteDimensional ℝ F] {X : Set E} {f : E → F}
    (hX : IsCompactPolyhedron X) (hf : IsPiecewiseAffineOn f X) :
    IsCompactPolyhedron (f '' X) := by
  classical
  obtain ⟨K, hK, rfl⟩ := hX
  obtain ⟨K', hK', hsub, haff⟩ := exists_subdivision_affineOn hK hf
  have : f '' K.space = ⋃ t ∈ (fun s : Finset E ↦ s.image f) '' K'.faces,
      convexHull ℝ (t : Set F) := by
    rw [← hsub.space_eq, SimplicialComplex.space, image_iUnion₂, biUnion_image]
    refine iUnion₂_congr fun s hs ↦ ?_
    obtain ⟨g, hg⟩ := haff s hs
    rw [hg.image_eq, Finset.coe_image, (hg.mono (subset_convexHull ℝ _)).image_eq]
    exact (g : E →ᵃ[ℝ] F).image_convexHull _
  exact this ▸ isCompactPolyhedron_biUnion_convexHull (hK'.image _)

/-- An injective piecewise-affine map on a compact polyhedron is a PL embedding of it. -/
theorem isPLEmbeddingOn_of_injOn [FiniteDimensional ℝ F] {X : Set E} {f : E → F}
    (hX : IsCompactPolyhedron X) (hf : IsPiecewiseAffineOn f X) (hinj : InjOn f X) :
    Geometry.SimplicialComplex.IsPLEmbeddingOn X f := by
  obtain ⟨K, hK, rfl⟩ := hX
  obtain ⟨K', hK', hsub, haff⟩ := exists_subdivision_affineOn hK hf
  refine ⟨hinj, K, rfl, hK, K', hK', hsub.space_eq, fun s hs ↦ ?_⟩
  obtain ⟨g, hg⟩ := haff s hs
  exact ⟨g, fun x hx ↦ hg hx⟩

end Union

/-- An affine map which is constant on the fibres of another one on a convex set factors through
it there. -/
theorem exists_affine_factor {Q : Set E} (hQ : Convex ℝ Q) (a : E →ᵃ[ℝ] F) (b : E →ᵃ[ℝ] G)
    (h : ∀ x ∈ Q, ∀ y ∈ Q, a x = a y → b x = b y) :
    ∃ c : F →ᵃ[ℝ] G, ∀ x ∈ Q, c (a x) = b x := by
  have hinj : InjOn (LinearMap.fst ℝ F G).toAffineMap (a.prod b '' Q) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ he
    exact Prod.ext he (h x hx y hy he)
  obtain ⟨c, hc⟩ := PiecewiseLinear.exists_affine_leftInverse (hQ.affine_image (a.prod b))
    (LinearMap.fst ℝ F G).toAffineMap hinj
  exact ⟨(LinearMap.snd ℝ F G).toAffineMap.comp c, fun x hx ↦
    congrArg Prod.snd (hc _ (mem_image_of_mem (a.prod b) hx))⟩

/-- A map which composed with a piecewise-affine map on finitely many compact convex sets gives a
piecewise-affine one is piecewise affine on their images. -/
theorem isPiecewiseAffineOn_of_comp [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] {ι : Type*}
    [Finite ι] {C : ι → Set E} {f : E → F} {u : E → G} {h : F → G}
    (hC : ∀ i, Convex ℝ (C i)) (hCc : ∀ i, IsCompact (C i))
    (hf : ∀ i, IsPiecewiseAffineOn f (C i)) (hu : ∀ i, IsPiecewiseAffineOn u (C i))
    (he : ∀ i, EqOn (h ∘ f) u (C i)) : IsPiecewiseAffineOn h (⋃ i, f '' C i) := by
  choose P hP hPc hPa using fun i ↦ (hf i).exists_polyhedral_cover (hC i) (hCc i)
  choose P' hP' hPc' hPa' using fun i ↦ (hu i).exists_polyhedral_cover (hC i) (hCc i)
  have : ∀ i, Finite (P i) := fun i ↦ (hP i).to_subtype
  have : ∀ i, Finite (P' i) := fun i ↦ (hP' i).to_subtype
  let Q : (Σ i, P i × P' i) → Set E := fun p ↦
    C p.1 ∩ halfSpaceInter p.2.1.1 ∩ halfSpaceInter p.2.2.1
  refine isPiecewiseAffineOn_of_finite_cover (s := fun p ↦ f '' Q p) (fun p ↦ ?_) ?_ fun p ↦ ?_
  · exact (((hCc p.1).inter_right (isClosed_halfSpaceInter _)).inter_right
      (isClosed_halfSpaceInter _) |>.image_of_continuousOn
        ((hf p.1).1.mono (inter_subset_left.trans inter_subset_left))).isClosed
  · refine iUnion_subset fun i ↦ ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨L, hL, hxL⟩ := hPc i x hx
    obtain ⟨L', hL', hxL'⟩ := hPc' i x hx
    exact mem_iUnion.2 ⟨⟨i, ⟨L, hL⟩, ⟨L', hL'⟩⟩, x, ⟨⟨hx, hxL⟩, hxL'⟩, rfl⟩
  obtain ⟨a, ha⟩ := hPa p.1 _ p.2.1.2
  obtain ⟨b, hb⟩ := hPa' p.1 _ p.2.2.2
  have hQ : ∀ x ∈ Q p, f x = a x ∧ h (f x) = b x := fun x hx ↦
    ⟨ha hx.1, (he p.1 hx.1.1).trans (hb ⟨hx.1.1, hx.2⟩)⟩
  obtain ⟨c, hc⟩ := exists_affine_factor (Q := Q p) (((hC p.1).inter
    (convex_halfSpaceInter _)).inter (convex_halfSpaceInter _)) (a : E →ᵃ[ℝ] F) (b : E →ᵃ[ℝ] G)
      fun x hx y hy hxy ↦ by
        change b x = b y
        rw [← (hQ x hx).2, ← (hQ y hy).2, (hQ x hx).1, (hQ y hy).1]
        exact congrArg h hxy
  refine (isPiecewiseAffineOn_continuousAffineMap
    ⟨c, c.continuous_of_finiteDimensional⟩ _).congr ?_
  rintro _ ⟨-, x, hx, rfl⟩
  rw [(hQ x hx).2]
  exact ((congrArg c (hQ x hx).1).trans (hc x hx)).symm

/-- A map which composed with a piecewise-affine map on a compact polyhedron gives a
piecewise-affine one is piecewise affine on its image. -/
theorem isPiecewiseAffineOn_of_comp_polyhedron [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
    {X : Set E} {f : E → F} {u : E → G} {h : F → G} (hX : IsCompactPolyhedron X)
    (hf : IsPiecewiseAffineOn f X) (hu : IsPiecewiseAffineOn u X) (he : EqOn (h ∘ f) u X) :
    IsPiecewiseAffineOn h (f '' X) := by
  obtain ⟨K, hK, rfl⟩ := hX
  have := hK.to_subtype
  have hsub : ∀ s : K.faces, convexHull ℝ ((s : Finset E) : Set E) ⊆ K.space :=
    fun s ↦ K.convexHull_subset_space s.2
  rw [SimplicialComplex.space, biUnion_eq_iUnion, image_iUnion]
  exact isPiecewiseAffineOn_of_comp (fun _ ↦ convex_convexHull ℝ _)
    (fun s ↦ s.1.finite_toSet.isCompact_convexHull (𝕜 := ℝ)) (fun s ↦ hf.mono (hsub s))
    (fun s ↦ hu.mono (hsub s)) fun s ↦ he.mono (hsub s)

end Canon.GluingSpines
