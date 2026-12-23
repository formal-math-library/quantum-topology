/-
A special polyhedron has one thickening that collapses onto it.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.FullNeighbourhoods
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.Uniqueness
import Canon.Topology.PiecewiseLinear.Shadow.Gleam.Proofs.Regular.CollapseNhd

/-!
# Manifolds collapsing onto special polyhedra

Two three-manifolds that collapse onto special polyhedra in their interiors are piecewise linearly
homeomorphic as soon as the polyhedra are: each is the derived neighbourhood of its polyhedron, and
a special polyhedron has one thickening.

## Main results

* `Canon.GluingSpines.exists_bijOn_of_collapses`: the bijection of the manifolds.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex Canon.Ends

namespace Canon.GluingSpines

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [DecidableEq F]

omit [FiniteDimensional ℝ E] in
/-- The blocks of a full subcomplex form its derived neighbourhood. -/
theorem iUnion_blocks_eq_derivedNhd {K : SimplicialComplex ℝ E} {c : Finset E → E} {A : Set E} :
    ⋃ i : BlockIndex K A, chainSet K c i.1 = HandleCalculus.derivedNhd K c A := by
  ext y
  rw [mem_iUnion, HandleCalculus.mem_derivedNhd]
  constructor
  · rintro ⟨i, hy⟩
    obtain ⟨C, ⟨hC, hCi⟩, hyC⟩ := mem_iUnion₂.1 hy
    have hne : C.Nonempty := Finset.nonempty_iff_ne_empty.2 fun h ↦ by simp [h] at hyC
    obtain ⟨s, hs, hsA, hsub⟩ : ∃ s ∈ K.faces, ↑s ⊆ A ∧ ∀ r ∈ i.1, s ⊆ r := by
      obtain ⟨s, hs, hsA, hi⟩ | ⟨s, σ, hs, hsA, hσ, hi⟩ := i.2
      · exact ⟨s, hs, hsA, fun r hr ↦ (hi ▸ hr : r ∈ blockFaces K s).2⟩
      · exact ⟨s, hs, hsA, fun r hr ↦ (isOuterAt_of_mem hσ (hi ▸ hr)).2.1⟩
    obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces hs
    exact ⟨C, hC, hne, ⟨v, hsA hv, fun r hr ↦ hsub r (hCi hr) hv⟩, hyC⟩
  · rintro ⟨C, hC, ⟨r, hr⟩, ⟨v, hv, hCv⟩, hyC⟩
    have hvK : {v} ∈ K.faces := K.down_closed (hC.1 r hr)
      (Finset.singleton_subset_iff.2 (hCv r hr)) (Finset.singleton_nonempty v)
    exact ⟨⟨blockFaces K {v}, .inl ⟨{v}, hvK, by simpa using hv, rfl⟩⟩, mem_iUnion₂.2
      ⟨C, ⟨hC, fun q hq ↦ ⟨hC.1 q hq, Finset.singleton_subset_iff.2 (hCv q hq)⟩⟩, hyC⟩⟩

/-- An inner point of a triangulated three-manifold has a chart and is not on the boundary. -/
theorem exists_isPLChartOn_of_interior {W : SimplicialComplex ℝ E}
    (hW : W.IsCombinatorialManifoldWithBoundary 3) {x : E}
    (hx : x ∈ W.space \ (W.boundary 3).space) :
    ∃ U f, IsPLChartOn 3 W.space U f ∧ x ∈ U ∧ x ∉ plBoundary 3 W.space := by
  have h := isPLManifoldSet_of_links hW
  obtain ⟨U, f, hf, hxU⟩ := h x hx.1
  exact ⟨U, f, hf, hxU, plBoundary_eq_space_boundary hW.1 h ▸ hx.2⟩

/-- A three-manifold that collapses onto a polyhedron in its interior is carried onto the derived
neighbourhood of it in every triangulation with the polyhedron as a full subcomplex. -/
theorem exists_bijOn_derivedNhd_of_collapses {W T : SimplicialComplex ℝ E} {e : Finset E → E}
    {X : Set E} (hW : W.IsCombinatorialManifoldWithBoundary 3)
    (hXW : X ⊆ W.space \ (W.boundary 3).space) (hcol : PolyhedronCollapses W.space X)
    (hT : T.faces.Finite) (hTW : T.space = W.space) (he : IsCentreMap T e)
    (hfull : fullSet T X = X) :
    ∃ f : E → E, IsPiecewiseAffineBijOn f W.space (HandleCalculus.derivedNhd T e X) ∧
      EqOn f id X := by
  obtain ⟨D, d, f, hD, hDW, hfullD, hd, hf, hfX, -⟩ :=
    HandleCalculus.exists_bijOn_near_collapsed (m := 1) hW
      (plBoundary_eq_space_boundary hW.1 (isPLManifoldSet_of_links hW) ▸
        disjoint_left.2 fun x hx ↦ (hXW hx).2) hcol
  obtain ⟨h, hh, hhX, himg, -⟩ := HandleCalculus.exists_bijOn_derivedNhd_image hD hT hd he hfullD
    hfull (g := id) (.of_affine (ContinuousAffineMap.id ℝ E) (hDW.trans hTW.symm ▸ bijOn_id _))
    (image_id X)
  have hsub := HandleCalculus.derivedNhd_subset_space (V := X) hd
  refine ⟨h ∘ f, .comp ⟨hh.isPiecewiseAffineOn.mono hsub,
    himg ▸ (hh.bijOn.injOn.mono hsub).bijOn_image⟩ hf, fun x hx ↦ ?_⟩
  rw [Function.comp_apply, hfX hx]
  exact hhX hx

/-- **A manifold is known by a special polyhedron in its interior onto which it collapses.** -/
theorem exists_bijOn_of_collapses {W L : SimplicialComplex ℝ E} {W' L' : SimplicialComplex ℝ F}
    (hW : W.IsCombinatorialManifoldWithBoundary 3) (hW' : W'.IsCombinatorialManifoldWithBoundary 3)
    (hL : L.faces.Finite) (hL' : L'.faces.Finite) (hLW : L.space ⊆ W.space \ (W.boundary 3).space)
    (hLW' : L'.space ⊆ W'.space \ (W'.boundary 3).space) (hspec : IsSpecialPolyhedron L.space)
    (hspec' : IsSpecialPolyhedron L'.space) {φ : E → F}
    (hφ : IsPiecewiseAffineBijOn φ L.space L'.space) (hcol : PolyhedronCollapses W.space L.space)
    (hcol' : PolyhedronCollapses W'.space L'.space) :
    ∃ g : E → F, IsPiecewiseAffineBijOn g W.space W'.space ∧ g '' L.space = L'.space := by
  obtain ⟨T, T', e, e', g, hT, hT', hTs, hTs', he, he', hfull, hfull', hg, hgL⟩ :=
    exists_thickening_blocks hW.1 hW'.1 hL hL' (fun x hx ↦ (hLW hx).1) (fun x hx ↦ (hLW' hx).1)
      hspec hspec' (fun x hx ↦ exists_isPLChartOn_of_interior hW (hLW hx))
      (fun x hx ↦ exists_isPLChartOn_of_interior hW' (hLW' hx)) hφ
  rw [iUnion_blocks_eq_derivedNhd, iUnion_blocks_eq_derivedNhd] at hg
  obtain ⟨f, hf, hfL⟩ := exists_bijOn_derivedNhd_of_collapses hW hLW hcol hT hTs he hfull
  obtain ⟨f', hf', hfL'⟩ := exists_bijOn_derivedNhd_of_collapses hW' hLW' hcol' hT' hTs' he' hfull'
  obtain ⟨k, hk, hinv⟩ := exists_symm_space hW'.1 hf'
  refine ⟨k ∘ g ∘ f, hk.comp (hg.comp hf), ?_⟩
  have hkL : EqOn k id L'.space := fun y hy ↦ by
    have h := hinv.1 (hLW' hy).1
    rwa [hfL' hy] at h
  rw [image_comp, image_comp, hfL.image_eq, image_id, hgL, hkL.image_eq, image_id]

end Canon.GluingSpines
