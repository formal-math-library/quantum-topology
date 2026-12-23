/-
Small extended surfaces: the empty one, and the coordinate triangle with its three cyclic
parameterisations of the boundary.
-/
import Canon.Topology.PiecewiseLinear.ExtendedSurface
import Canon.Lemmas.SimplicialComplex.CoordinateTriangle
import Canon.Lemmas.SimplicialComplex.OnFinsupp

/-!
# Small extended surfaces

* `PLExtendedSurface.emptySurface`: the empty extended surface.
* `PLExtendedSurface.triangleSurface a`: the coordinate triangle, its boundary parameterised
  affinely with the vertex `k` of the circle at the vertex `k + a`.
-/

open Geometry Geometry.SimplicialComplex Set PLIntersection

noncomputable section

namespace PLExtendedSurface

open scoped Classical

/-- The empty extended surface. -/
def emptySurface : PLExtendedSurface where
  carrier := Empty
  pl := PLManifold.mk 0 ⊥
    ⟨by simp [SimplicialComplex.faces_bot], fun v hv => absurd hv (by
      simp [SimplicialComplex.mem_vertices, SimplicialComplex.faces_bot])⟩
    (@Homeomorph.empty _ _ _ _ ⟨fun x => by
      have := x.2; simp [SimplicialComplex.space_bot] at this⟩ _)
  orientation := ⟨fun _ => 0, fun _ _ => rfl,
    fun f hf => by
      simp only [SimplicialComplex.IsOrderedFace, SimplicialComplex.faces_bot] at hf
      exact ((Set.mem_empty_iff_false _).1 hf.2).elim,
    fun _ _ => by simp, fun _ _ _ _ _ _ _ => by simp⟩
  boundaryIndex := Empty
  param i := i.elim
  param_isPLMap i := i.elim
  param_disjoint i := i.elim
  iUnion_range_param := by ext x; exact (x : Empty).elim
  param_orientation i := i.elim
  lagrangian := ⊤
  isLagrangian := ⟨fun c hc d hd _ _ => by
    obtain rfl : c = 0 := Finsupp.ext fun e => by
      obtain ⟨s, hs, -⟩ := e.2
      exact absurd hs (by simp [SimplicialComplex.faces_bot])
    exact Finsupp.sum_zero_index, fun _ _ _ => le_top⟩

/-- The circle map that moves the vertex `k` to `k + a`. -/
def circleShift (a : Fin 3) : stdPLCircle ↪ stdPLCircle where
  toFun s := ⟨Finsupp.equivMapDomain (Equiv.addRight a) (s : Fin (2 + 1) →₀ ℝ), by
    have hs := s.2
    unfold stdSimplexBoundary at hs ⊢
    obtain ⟨u, ⟨hu, hu'⟩, h0, h1, hoff⟩ := (mem_space_onFinsupp _ _).1 hs
    refine (mem_space_onFinsupp _ _).2 ⟨u.map (Equiv.addRight a).toEmbedding,
      ⟨hu.map, fun h => hu' (Finset.map_injective (Equiv.addRight a).toEmbedding
        (h.trans (Finset.map_univ_equiv _).symm))⟩, fun i => h0 _, ?_, fun i hi => hoff _ fun h => hi ?_⟩
    · rw [Finset.sum_map]
      simpa [Finsupp.equivMapDomain_apply] using h1
    · exact Finset.mem_map.2 ⟨_, h, Equiv.apply_symm_apply _ _⟩⟩
  inj' s t h := Subtype.ext (by
    ext k
    simpa [Finsupp.equivMapDomain_apply] using
      DFunLike.congr_fun (congrArg Subtype.val h) (k + a))

/-- The vertices of the standard circle. -/
def circleVertex (k : Fin 3) : stdPLCircle :=
  ⟨Finsupp.single k 1, by
    unfold stdSimplexBoundary
    refine (mem_space_onFinsupp _ _).2 ⟨{k}, ⟨Finset.singleton_nonempty k, ?_⟩, fun i => ?_,
      by simp, fun i hi => Finsupp.single_eq_of_ne (by simpa using hi)⟩
    · intro h
      have := congrArg Finset.card h
      simp at this
    · rw [Finsupp.single_apply]; split_ifs <;> norm_num⟩

/-- The shift moves vertices by `a`. -/
theorem circleShift_vertex (a k : Fin 3) : circleShift a (circleVertex k) = circleVertex (k + a) :=
  Subtype.ext (Finsupp.equivMapDomain_single _ _ _)

/-- The coordinate triangle as an extended surface. -/
def triangleSurface (a : Fin 3) : PLExtendedSurface where
  carrier := CoordinateTriangle.complex.space
  pl := ⟨3, CoordinateTriangle.complex,
    CoordinateTriangle.isCombinatorialManifoldWithBoundary_complex, Homeomorph.refl _⟩
  orientation := CoordinateTriangle.orientation
  boundaryIndex := Fin 1
  param _ := (circleShift a).trans
    ⟨fun s => ⟨CoordinateTriangle.toEuclid (s : Fin (2 + 1) →₀ ℝ),
      CoordinateTriangle.toEuclid_mem_space _ s.2⟩, fun s t h =>
        Subtype.ext (CoordinateTriangle.toEuclid.injective (congrArg Subtype.val h))⟩
  param_isPLMap _ := ⟨(Set.toFinite _).image _, stdSimplexBoundary 2, (Set.toFinite _).image _,
    rfl, fun _ _ => ⟨(CoordinateTriangle.toEuclid.toLinearMap.comp
      (Finsupp.domLCongr (R := ℝ) (M := ℝ) (Equiv.addRight a)).toLinearMap).toAffineMap,
      fun _ _ => rfl⟩⟩
  param_disjoint := fun i j h => absurd (Subsingleton.elim i j) h
  iUnion_range_param := by
    rw [Set.iUnion_const]
    ext x
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨_, CoordinateTriangle.boundary_space.ge ⟨_, (circleShift a s).2, rfl⟩, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨z, hz, hzy⟩ := CoordinateTriangle.boundary_space.le hy
      refine ⟨circleShift (-a) ⟨z, hz⟩, Subtype.ext (hzy ▸ ?_)⟩
      show CoordinateTriangle.toEuclid (Finsupp.equivMapDomain (Equiv.addRight a)
        (Finsupp.equivMapDomain (Equiv.addRight (-a)) z)) = _
      congr 1
      ext k
      simp [Finsupp.equivMapDomain_apply]
  param_orientation _ := by
    refine ⟨Finset.univ.image fun k => (circleVertex k, circleVertex (k + 1)),
      fun z => ?_, fun xy hxy => ?_⟩
    · have hz := z.2
      unfold stdSimplexBoundary at hz
      obtain ⟨u, ⟨-, hu⟩, h0, h1, hoff⟩ := (mem_space_onFinsupp _ _).1 hz
      obtain ⟨m, hm⟩ : ∃ m, m ∉ u := by
        by_contra h
        push Not at h
        exact hu (Finset.eq_univ_of_forall h)
      have hsum : ∑ i, (z : Fin (2 + 1) →₀ ℝ) i = 1 := by
        rw [← h1]
        exact (Finset.sum_subset (Finset.subset_univ u) fun i _ hi => hoff i hi).symm
      rw [Fin.sum_univ_three] at hsum
      have hzm := hoff m hm
      refine ⟨(circleVertex (m + 1), circleVertex (m + 1 + 1)),
        Finset.mem_image.2 ⟨m + 1, Finset.mem_univ _, rfl⟩, ?_⟩
      refine ⟨(z : Fin (2 + 1) →₀ ℝ) (m + 1), (z : Fin (2 + 1) →₀ ℝ) (m + 1 + 1), h0 _, h0 _,
        ?_, ?_⟩
      · fin_cases m <;> simp_all <;> linarith
      · ext i
        fin_cases m <;> fin_cases i <;> simp_all [circleVertex]
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hxy
      refine ⟨⟨k, 0, 1, le_rfl, zero_lt_one, le_rfl, by simp [circleVertex],
        by simp [circleVertex]⟩, CoordinateTriangle.vertex (k + a + 2),
        CoordinateTriangle.vertex (k + a), CoordinateTriangle.vertex (k + a + 1),
        CoordinateTriangle.orientation_vertex _, ?_, 0, 1, le_rfl, zero_lt_one, le_rfl, ?_, ?_⟩
      · have := CoordinateTriangle.edge_mem_boundary (u := {k + a, k + a + 1})
          (Finset.card_pair (by generalize k + a = j; fin_cases j <;> decide))
        rwa [Finset.image_insert, Finset.image_singleton] at this
      · rw [AffineMap.lineMap_apply_zero]
        show CoordinateTriangle.toEuclid (circleShift a (circleVertex k) : Fin (2 + 1) →₀ ℝ) = _
        rw [circleShift_vertex]
        rfl
      · rw [AffineMap.lineMap_apply_one]
        show CoordinateTriangle.toEuclid (circleShift a (circleVertex (k + 1)) : Fin (2 + 1) →₀ ℝ) = _
        rw [circleShift_vertex, add_right_comm]
        rfl
  lagrangian := ⊤
  isLagrangian := by
    refine ⟨fun c hc d hd _ _ => ?_, fun _ _ _ => le_top⟩
    let P : PLManifold 2 CoordinateTriangle.complex.space := ⟨3, CoordinateTriangle.complex,
      CoordinateTriangle.isCombinatorialManifoldWithBoundary_complex, Homeomorph.refl _⟩
    have : IsEmpty (DualEdge P) := ⟨fun f => by
      have h := f.2.2.2.2.2
      rw [CoordinateTriangle.eq_of_card_three f.2.1 f.2.2.2.1 f.2.2.1 f.2.2.2.2.1,
        Finset.inter_self] at h
      have h' := f.2.2.2.2.1
      omega⟩
    rw [show d = 0 from Subsingleton.elim (α := DualEdge P →₀ ℝ) d 0]
    simp [crossing]

end PLExtendedSurface

end
