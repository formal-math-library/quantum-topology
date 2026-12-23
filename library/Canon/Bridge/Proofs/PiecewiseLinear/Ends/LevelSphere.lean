/-
A level of Euler characteristic two is a piecewise-linear sphere.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Basic
import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Regions
import Canon.Other.Proofs.Lemmas.Manifold.PL.TriangleSphere

/-!
# Levels of Euler characteristic two

When the frontier of the positive vertices among the tetrahedra of a complex is a connected
surface without boundary of Euler characteristic two, the zero level of the function with the
given vertex values is an injective piecewise-affine image of the surface of the cube; a part
which is a disc is one of the square.

## Main results

* `Canon.Ends.exists_bijOn_plSphere_of_realised`: realised spheres of triangles.
* `Canon.Ends.exists_bijOn_plSphere_levelSet`: the level of a function on a complex.
* `Canon.Ends.isPLCell_one_of_isDisc`: a disc in the frontier.
-/

noncomputable section

open Set Geometry
open Canon.TriangleSurface

namespace Canon.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section Realised

variable {α : Type*} [DecidableEq α] {T : Finset (Finset α)} {g : α → E}

omit [DecidableEq α] in
/-- A triangle realised on affinely independent points has three of them. -/
theorem injOn_of_affineIndependent {t : Finset α}
    (h : AffineIndependent ℝ fun x : t ↦ g x) : InjOn g t :=
  fun a ha b hb hab ↦ congrArg Subtype.val (h.injective (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) hab)

/-- Realised triangles meeting in common faces have distinct vertices at distinct points. -/
theorem injOn_vertices (hind : ∀ t ∈ T, AffineIndependent ℝ fun x : t ↦ g x)
    (hint : ∀ s ∈ T, ∀ t ∈ T, convexHull ℝ (g '' s) ∩ convexHull ℝ (g '' t) ⊆
      convexHull ℝ (g '' ↑(s ∩ t))) : InjOn g (vertices T) := by
  intro a ha b hb hab
  obtain ⟨s, hs, has⟩ := mem_vertices.1 ha
  obtain ⟨t, ht, hbt⟩ := mem_vertices.1 hb
  have hmem : g a ∈ convexHull ℝ (g '' s) ∩ convexHull ℝ (g '' t) :=
    ⟨subset_convexHull ℝ _ ⟨a, has, rfl⟩, subset_convexHull ℝ _ ⟨b, hbt, hab.symm⟩⟩
  have hg := hint s hs t ht hmem
  by_cases hc : a ∈ t
  · exact injOn_of_affineIndependent (hind t ht) hc hbt hab
  · exfalso
    refine (hind s hs).notMem_affineSpan_sdiff ⟨a, has⟩ univ ?_
    refine affineSpan_mono ℝ ?_ (convexHull_subset_affineSpan _ hg)
    rintro _ ⟨x, hx, rfl⟩
    have hx' := Finset.mem_inter.1 (Finset.mem_coe.1 hx)
    exact ⟨⟨x, hx'.1⟩, ⟨mem_univ _, fun h ↦ hc (by
      simp only [mem_singleton_iff, Subtype.mk.injEq] at h
      exact h ▸ hx'.2)⟩, rfl⟩

variable [DecidableEq E]

/-- The triangles are the largest faces of a complex. -/
theorem exists_complex_of_realised (hind : ∀ t ∈ T, AffineIndependent ℝ fun x : t ↦ g x)
    (hint : ∀ s ∈ T, ∀ t ∈ T, convexHull ℝ (g '' s) ∩ convexHull ℝ (g '' t) ⊆
      convexHull ℝ (g '' ↑(s ∩ t))) :
    ∃ L : SimplicialComplex ℝ E, ∀ t ∈ T, t.Nonempty → t.image g ∈ L.faces := by
  have hinj := injOn_vertices hind hint
  have hind' : ∀ t ∈ T, AffineIndependent ℝ ((↑) : ↥(↑(t.image g) : Set E) → E) := fun t ht ↦ by
    rw [Finset.coe_image, image_eq_range]
    exact (hind t ht).range
  refine ⟨
    { faces := {u | u.Nonempty ∧ ∃ t ∈ T, u ⊆ t.image g}
      isRelLowerSet_faces := fun u hu ↦ ⟨hu.1, fun v hv hne ↦
        ⟨hne, hu.2.imp fun t ht ↦ ⟨ht.1, hv.trans ht.2⟩⟩⟩
      indep := fun {u} hu ↦ by
        obtain ⟨-, t, ht, hut⟩ := hu
        exact (hind' t ht).mono (Finset.coe_subset.2 hut)
      inter_subset_convexHull := fun {u w} hu hw ↦ by
        obtain ⟨-, s, hs, hus⟩ := hu
        obtain ⟨-, t, ht, hwt⟩ := hw
        intro x hx
        have hst : x ∈ convexHull ℝ (↑((s ∩ t).image g) : Set E) := by
          rw [Finset.coe_image]
          refine hint s hs t ht ⟨?_, ?_⟩ <;> rw [← Finset.coe_image]
          exacts [convexHull_mono (Finset.coe_subset.2 hus) hx.1,
            convexHull_mono (Finset.coe_subset.2 hwt) hx.2]
        have h₁ : x ∈ convexHull ℝ (↑(u ∩ (s ∩ t).image g) : Set E) := by
          rw [Finset.coe_inter, ((hind' s hs).mono (Finset.coe_subset.2
            (Finset.union_subset hus (Finset.image_subset_image Finset.inter_subset_left))
            )).convexHull_inter']
          exact ⟨hx.1, hst⟩
        have h₂ : x ∈ convexHull ℝ (↑(u ∩ (s ∩ t).image g ∩ w) : Set E) := by
          rw [Finset.coe_inter, ((hind' t ht).mono (Finset.coe_subset.2
            (Finset.union_subset (Finset.inter_subset_right.trans
              (Finset.image_subset_image Finset.inter_subset_right)) hwt))).convexHull_inter']
          exact ⟨h₁, hx.2⟩
        rw [← Finset.coe_inter]
        exact convexHull_mono (Finset.coe_subset.2
          (Finset.inter_subset_inter Finset.inter_subset_left subset_rfl)) h₂ },
    fun t ht hne ↦ ⟨hne.image g, t, ht, subset_rfl⟩⟩

/-- A realised closed connected surface of Euler characteristic two is a piecewise-affine
sphere. -/
theorem exists_bijOn_plSphere_of_realised (hS : IsSurface T) (hS0 : boundary T = ∅)
    (hconn : TriangleSurface.IsConnected T) (hχ : eulerChar T = 2)
    (hind : ∀ t ∈ T, AffineIndependent ℝ fun x : t ↦ g x)
    (hint : ∀ s ∈ T, ∀ t ∈ T, convexHull ℝ (g '' s) ∩ convexHull ℝ (g '' t) ⊆
      convexHull ℝ (g '' ↑(s ∩ t))) :
    ∃ j, IsPiecewiseAffineBijOn j (plSphere 2) (⋃ t ∈ T, convexHull ℝ (g '' t)) := by
  obtain ⟨L, hL⟩ := exists_complex_of_realised hind hint
  have hr := injOn_vertices hind hint
  obtain ⟨j, hj⟩ := exists_bijOn_plSphere_of_eulerChar (K := L) (T := T.image (Finset.image g))
    (fun t ht ↦ by
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 ht
      exact hL s hs (Finset.card_pos.1 (by rw [hS.card_eq s hs]; omega)))
    (hS.image hr) (by rw [boundary_image hr, hS0, Finset.image_empty]) (hconn.image hr)
    ((eulerChar_image hr).trans hχ)
  refine ⟨j, ?_⟩
  convert hj using 1
  simp

end Realised

variable [LinearOrder E] {K : SimplicialComplex ℝ E} {P : E → ℝ}

omit [LinearOrder E] in
/-- A vertex outside the positive ones is negative. -/
theorem neg_of_notMem_posVertices (hK : K.faces.Finite)
    (hP : ∀ s ∈ K.faces, ∀ w ∈ s, P w ≠ 0) {s : Finset E} (hs : s ∈ K.faces) {w : E} (hw : w ∈ s)
    (hwp : w ∉ posVertices K P hK) : P w < 0 := by
  refine (hP s hs w hw).lt_or_gt.resolve_right fun h ↦ hwp ?_
  simp only [posVertices, Finset.mem_filter, Finset.mem_biUnion, id]
  exact ⟨⟨s, hK.mem_toFinset.2 hs, hw⟩, h⟩

omit [LinearOrder E] in
/-- A positive vertex has a positive value. -/
theorem pos_of_mem_posVertices (hK : K.faces.Finite) {w : E} (hw : w ∈ posVertices K P hK) :
    0 < P w := by
  simp only [posVertices, Finset.mem_filter] at hw
  exact hw.2

/-- The cuts of the frontier are affinely independent and meet in common faces. -/
theorem frontier_realised (hK : K.faces.Finite) (hP : ∀ s ∈ K.faces, ∀ w ∈ s, P w ≠ 0) :
    (∀ Y ∈ frontier (topFaces hK 3) (posVertices K P hK),
      AffineIndependent ℝ fun p : Y ↦ cutPoint P p) ∧
    ∀ Y ∈ frontier (topFaces hK 3) (posVertices K P hK),
      ∀ Y' ∈ frontier (topFaces hK 3) (posVertices K P hK),
        convexHull ℝ (cutPoint P '' Y) ∩ convexHull ℝ (cutPoint P '' Y') ⊆
          convexHull ℝ (cutPoint P '' ↑(Y ∩ Y')) := by
  have hA : ∀ a ∈ posVertices K P hK, 0 < P a := fun _ ↦ pos_of_mem_posVertices hK
  have hQ : ∀ q ∈ topFaces hK 3, q ∈ K.faces := fun q hq ↦ ((mem_topFaces hK).1 hq).1
  have hB : ∀ q ∈ topFaces hK 3, ∀ b ∈ q, b ∉ posVertices K P hK → P b < 0 :=
    fun q hq b ↦ neg_of_notMem_posVertices hK hP (hQ q hq)
  refine ⟨fun Y hY ↦ ?_, fun Y hY Y' hY' ↦ cutPoint_inter hA hB hQ hY hY'⟩
  obtain ⟨q, hq, hYq⟩ := mem_frontier.1 hY
  exact affineIndependent_cutPoint hA (hB q hq) (hQ q hq) hYq

/-- Where every face lies in a tetrahedron the cuts of the frontier fill the level. -/
theorem iUnion_frontier_eq_levelSet (hK : K.faces.Finite)
    (hP : ∀ s ∈ K.faces, ∀ w ∈ s, P w ≠ 0)
    (hpure : ∀ s ∈ K.faces, ∃ q ∈ topFaces hK 3, s ⊆ q) :
    ⋃ Y ∈ frontier (topFaces hK 3) (posVertices K P hK), convexHull ℝ (cutPoint P '' ↑Y) =
      levelSet K P := by
  have hA : ∀ a ∈ posVertices K P hK, 0 < P a := fun _ ↦ pos_of_mem_posVertices hK
  have hQ : ∀ q ∈ topFaces hK 3, q ∈ K.faces := fun q hq ↦ ((mem_topFaces hK).1 hq).1
  have hB : ∀ q ∈ topFaces hK 3, ∀ b ∈ q, b ∉ posVertices K P hK → P b < 0 :=
    fun q hq b ↦ neg_of_notMem_posVertices hK hP (hQ q hq)
  refine Subset.antisymm (iUnion₂_subset fun Y hY z hz ↦ ?_) fun z hz ↦ ?_
  · obtain ⟨q, hq, hYq⟩ := mem_frontier.1 hY
    exact vertexMap_eq_zero_of_mem hA (hB q hq) (hQ q hq) hYq hz
  · obtain ⟨Y, hY, hzY⟩ := exists_cell_of_eq_zero (fun q hq ↦ ((mem_topFaces hK).1 hq).2) hpure
      hA hB hz.1 hz.2
    exact mem_iUnion₂.2 ⟨Y, hY, hzY⟩

/-- A closed connected level of Euler characteristic two is a piecewise-affine sphere. -/
theorem exists_bijOn_plSphere_levelSet (hK : K.faces.Finite)
    (hP : ∀ s ∈ K.faces, ∀ w ∈ s, P w ≠ 0)
    (hpure : ∀ s ∈ K.faces, ∃ q ∈ topFaces hK 3, s ⊆ q)
    (hsurf : IsSurface (frontier (topFaces hK 3) (posVertices K P hK)))
    (hbd : boundary (frontier (topFaces hK 3) (posVertices K P hK)) = ∅)
    (hconn : TriangleSurface.IsConnected (frontier (topFaces hK 3) (posVertices K P hK)))
    (hχ : eulerChar (frontier (topFaces hK 3) (posVertices K P hK)) = 2) :
    ∃ j, IsPiecewiseAffineBijOn j (plSphere 2) (levelSet K P) := by
  classical
  obtain ⟨hind, hint⟩ := frontier_realised hK hP
  rw [← iUnion_frontier_eq_levelSet hK hP hpure]
  exact exists_bijOn_plSphere_of_realised hsurf hbd hconn hχ hind hint

/-- A disc of cuts in the frontier is a cell whose boundary is the union of its boundary cuts. -/
theorem isPLCell_one_of_isDisc (hK : K.faces.Finite) (hP : ∀ s ∈ K.faces, ∀ w ∈ s, P w ≠ 0)
    {D : Finset (Finset (E × E))}
    (hsub : D ⊆ frontier (topFaces hK 3) (posVertices K P hK)) (hD : IsDisc D) :
    IsPLCell 1 (⋃ Y ∈ D, convexHull ℝ (cutPoint P '' ↑Y))
      (⋃ X ∈ boundary D, convexHull ℝ (cutPoint P '' ↑X)) := by
  obtain ⟨hind, hint⟩ := frontier_realised hK hP
  exact hD.exists_bijOn_plBall (fun Y hY ↦ hind Y (hsub hY))
    fun Y hY Y' hY' ↦ hint Y (hsub hY) Y' (hsub hY')

end Canon.Ends
