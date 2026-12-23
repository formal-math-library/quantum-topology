/-
Piecewise linear maps are the maps that are linear on the simplices of a subdivision.
-/
import Canon.PL.Map
import Canon.Lemmas.SimplicialComplex.BasisRealization
import Canon.Lemmas.SimplicialComplex.LinearImage
import Canon.Lemmas.SimplicialComplex.PiecewiseAffine

/-!
# Piecewise linear maps and subdivisions

Let `K` be a finite simplicial complex in a normed space `V` of finite dimension. The maps on its
polyhedron that are piecewise linear in the sense of `PL.IsPLMap`, that is, near every point a
selection among finitely many affine maps, are the maps that are affine on every simplex of a
subdivision of `K`.

## Main result

* `Checks.PiecewiseLinearMaps.isPLMap_iff_exists_subdivision`
-/

open Set Geometry
open scoped Manifold

namespace Checks.PiecewiseLinearMaps

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

omit [FiniteDimensional ℝ V] in
/-- A map to a normed space is piecewise linear when it is continuous and near every point a
selection among finitely many affine maps; no other charts are needed. -/
theorem isPLMap_iff_isAffineSelectionAt {P : Set V} {f : P → W} :
    PL.IsPLMap 𝓘(ℝ, W) f ↔
      Continuous f ∧ ∀ p : P, PL.IsAffineSelectionAt (Subtype.val : P → V) f p := by
  have hid := (PL.plGroupoid 𝓘(ℝ, W)).id_mem_maximalAtlas
  refine and_congr_right fun hf => ⟨fun h p => h _ hid p (mem_univ _), fun h e he p hp => ?_⟩
  exact (((PL.plGroupoid 𝓘(ℝ, W)).compatible_of_mem_maximalAtlas hid he).1 (f p)
    ⟨mem_univ _, hp⟩).comp (h p) hf.continuousAt

/-- **Piecewise linear maps and subdivisions.** A map from the polyhedron of a finite simplicial
complex `K` to a space `W` of finite dimension is piecewise linear exactly when there is a finite
complex `T` with the same polyhedron, a subdivision of `K`, on each of whose simplices the map is
affine. -/
theorem isPLMap_iff_exists_subdivision [FiniteDimensional ℝ W] {K : SimplicialComplex ℝ V}
    (hK : K.faces.Finite) (f : K.space → W) :
    PL.IsPLMap 𝓘(ℝ, W) f ↔ ∃ T : SimplicialComplex ℝ V, T.faces.Finite ∧ T.space = K.space ∧
      ∀ s ∈ T.faces, ∃ a : V →ᵃ[ℝ] W,
        ∀ x : K.space, (x : V) ∈ convexHull ℝ (s : Set V) → f x = a x := by
  classical
  rw [isPLMap_iff_isAffineSelectionAt]
  constructor
  · rintro ⟨hf, h⟩
    -- finitely many affine maps are enough
    have : CompactSpace K.space :=
      isCompact_iff_compactSpace.1 (SimplicialComplex.isCompact_space_of_finite_faces hK)
    choose u hu A hA using h
    obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover u hu
    -- the map in coordinates, on the whole space
    let e := (Module.finBasis ℝ W).equivFun
    let F : V → Fin (Module.finrank ℝ W) → ℝ := fun x =>
      if h : x ∈ K.space then e (f ⟨x, h⟩) else 0
    have hF : ∀ x : K.space, F x = e (f x) := fun x => dif_pos x.2
    have hFc : ContinuousOn F K.space := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact ((LinearMap.continuous_of_finiteDimensional e.toLinearMap).comp hf).congr
        fun x => (hF x).symm
    obtain ⟨-, T, hT, hTK, h⟩ := SimplicialComplex.isPLMap_of_forall_exists_mem hK hFc
      (A := (t.biUnion A).image fun a => e.toLinearMap.toAffineMap.comp a) fun x hx => by
        obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 (ht.ge (mem_univ (⟨x, hx⟩ : K.space)))
        obtain ⟨a, ha, hfa⟩ := hA p _ hxp
        exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_biUnion.2 ⟨p, hp, ha⟩),
          (hF ⟨x, hx⟩).trans (congrArg e hfa)⟩
    refine ⟨T, hT, hTK, fun s hs => ?_⟩
    obtain ⟨g, hg⟩ := h s hs
    refine ⟨e.symm.toLinearMap.toAffineMap.comp g, fun x hx => ?_⟩
    exact (e.symm_apply_eq.2 ((hg x hx).symm.trans (hF x))).symm
  · rintro ⟨T, hT, hTK, h⟩
    refine ⟨SimplicialComplex.continuous_of_forall_faces_exists_affineMap T hT hTK f h,
      fun p => ?_⟩
    choose! a ha using h
    refine ⟨univ, Filter.univ_mem, hT.toFinset.image a, fun x _ => ?_⟩
    obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 (hTK.ge x.2)
    exact ⟨a s, Finset.mem_image_of_mem _ (hT.mem_toFinset.2 hs), ha s hs x hxs⟩

end Checks.PiecewiseLinearMaps
