/-
What a setting gives to the row of its triangulated shadow.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Cells.Chart
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Germs.PositiveFrame
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.TriangleTori.HalfAngle
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.VertexPair.Rim
import Canon.Bridge.Proofs.ShadowStateSum.Rows.Germs
import Canon.Bridge.Proofs.ShadowStateSum.Subdivision.Induced
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Frame.GermFrame
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Frame.Regions
import Canon.Topology.PiecewiseLinear.Shadow.StateSum

/-!
# The row of a setting

In a setting the shadow is triangulated by a refinement of the given triangulation, so this carries
an induced orientation, a frame that is positive in the charts and the map to the regions.  Each of
its vertices is cut by the halves of its chart, with an angle on the circle of each triangle.

## Main results

* `Canon.ShadowRow.IsSetting.exists_row`: the triangulation with orientation, frame and regions.
* `Canon.ShadowRow.IsSetting.exists_vertexAngles`: the cuts and angles at the vertices.
-/

open Set Geometry Geometry.SimplicialComplex Canon Canon.Ends Canon.GluingSpines
open Canon.CraneYetter (sideSign)

noncomputable section

namespace Canon.ShadowRow

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]

/-- The two sides of each triangle at a vertex. -/
theorem exists_triangleEnds (K : SimplicialComplex ℝ E) (X : Set E) (v : E) :
    ∃ ends : facesAt K X v 3 → Bool → facesAt K X v 2,
      ∀ t, (ends t false : Finset E) ∪ ends t true = t := by
  have h : ∀ t : facesAt K X v 3, ∃ e : Bool → facesAt K X v 2,
      (e false : Finset E) ∪ e true = t := by
    rintro ⟨t, ht, hvt, h3⟩
    obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.1 (show (t.erase v).card = 2 by
      rw [Finset.card_erase_of_mem hvt, h3])
    have hmem : ∀ u ∈ ({a, b} : Finset E), u ≠ v ∧ u ∈ t := fun u hu =>
      Finset.mem_erase.1 (he.symm ▸ hu)
    have hside : ∀ u ∈ ({a, b} : Finset E), ({v, u} : Finset E) ∈ facesAt K X v 2 := fun u hu =>
      ⟨(restrict K X).down_closed ht (Finset.insert_subset hvt
        (Finset.singleton_subset_iff.2 (hmem u hu).2)) (Finset.insert_nonempty _ _),
        Finset.mem_insert_self _ _, Finset.card_pair (hmem u hu).1.symm⟩
    refine ⟨fun c => cond c ⟨_, hside b (by simp)⟩ ⟨_, hside a (by simp)⟩, ?_⟩
    show ({v, a} : Finset E) ∪ {v, b} = t
    rw [← Finset.insert_erase hvt, he]
    ext u
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  choose e he using h
  exact ⟨e, he⟩

variable {W : SimplicialComplex ℝ E} {oW : W.Orientation 4} {X : Set E}
  {T K : SimplicialComplex ℝ E} {g : E → (Fin 4 → ℝ) → E}

/-- In a setting the triangulated shadow is the shadow. -/
theorem IsSetting.space_restrict_eq (h : IsSetting oW X T K g) : (restrict K X).space = X :=
  space_restrict.trans h.fullSet_eq

/-- The triangulated shadow is finite. -/
theorem IsSetting.finite_restrict (h : IsSetting oW X T K g) : (restrict K X).faces.Finite :=
  h.isManifold.1.subset fun _ hs => hs.1

/-- The triangulated shadow is a spine complex. -/
theorem IsSetting.isSpineComplex (h : IsSetting oW X T K g) (hX : IsClosedPLSimplePolyhedron X) :
    IsSpineComplex (restrict K X) :=
  isSpineComplex_of_isClosedPLSimplePolyhedron h.finite_restrict (by rwa [h.space_restrict_eq])

/-- **The triangulated shadow refines the given triangulation.** -/
theorem IsSetting.isSurfaceRefinement (h : IsSetting oW X T K g)
    (hX : IsClosedPLSimplePolyhedron X) (hT : T.faces.Finite) :
    IsSurfaceRefinement (restrict K X) T where
  toIsSubdivision := h.isSubdivision_restrict
  finite := hT
  finite' := h.finite_restrict
  card_le := (isSpineComplex_of_isClosedPLSimplePolyhedron hT
    (by rwa [← h.isSubdivision_restrict.space_eq, h.space_restrict_eq])).card_le

/-- There is a triangle. -/
theorem IsSetting.nonempty_triangle (h : IsSetting oW X T K g)
    (hX : IsClosedPLSimplePolyhedron X) : Nonempty (Triangle (restrict K X)) := by
  obtain ⟨x, hx⟩ := hX.1
  obtain ⟨s, hs, -⟩ := SimplicialComplex.mem_space_iff.1 (h.space_restrict_eq.superset hx)
  obtain ⟨t, ht, -, h3⟩ := (h.isSpineComplex hX).exists_triangle s hs
  exact ⟨⟨t, ht, h3⟩⟩

/-- The halves of the chart at a vertex cut its corner. -/
theorem IsSetting.isVertexCut [FiniteDimensional ℝ E] (h : IsSetting oW X T K g) {v : E}
    (hv : {v} ∈ (restrict K X).faces) : IsVertexCut K X v (chartHalf g v) :=
  { h.isHalvedAt (hv.2 (Finset.mem_singleton_self v)) with mem := hv }

/-- **The row of a setting.**  An orientation of the regions of the given triangulation induces one
of the triangulated shadow, which has a positive frame and a map to the regions. -/
theorem IsSetting.exists_row (h : IsSetting oW X T K g) (hX : IsClosedPLSimplePolyhedron X)
    (hT : T.faces.Finite) (ε : T.RegionOrientation) :
    IsSpineComplex (restrict K X) ∧ IsSurfaceRefinement (restrict K X) T ∧
      Nonempty (Triangle (restrict K X)) ∧
      ∃ (ε' : (restrict K X).RegionOrientation) (F : (restrict K X).GermFrame)
        (region : Finset E → Regions X),
        IsInducedOrientation ε ε' ∧ IsPositiveFrame g F ∧
        ∀ t ∈ (restrict K X).faces, t.card = 3 →
          (region t).1 = regionAt X ((3 : ℝ)⁻¹ • ∑ y ∈ t, y) := by
  have hK := h.isSpineComplex hX
  have href := h.isSurfaceRefinement hX hT
  refine ⟨hK, href, h.nonempty_triangle hX, ?_⟩
  have hX' : IsClosedPLSimplePolyhedron (restrict K X).space := by rwa [h.space_restrict_eq]
  obtain ⟨ε', hε⟩ := href.exists_isInducedOrientation ε
  obtain ⟨F₀⟩ := nonempty_germFrame h.finite_restrict hX'
  obtain ⟨F, -, hF⟩ := h.exists_positiveFrame hK F₀
  have hmap := exists_regionMap h.finite_restrict hX'
  rw [h.space_restrict_eq] at hmap
  obtain ⟨region, hregion⟩ := hmap
  exact ⟨ε', F, region, hε, hF, hregion⟩

variable [FiniteDimensional ℝ E]

/-- **The cuts and angles at the vertices.**  At each vertex the halves of the chart cut the
corner, each triangle there has two sides and a circle with an angle whose half circles are the
halves. -/
theorem IsSetting.exists_vertexAngles (h : IsSetting oW X T K g) :
    ∃ (ends : ∀ v, facesAt K X v 3 → Bool → facesAt K X v 2)
      (θ : ∀ v, facesAt K X v 3 → E → Circle),
      ∀ v, {v} ∈ (restrict K X).faces →
        IsVertexCut K X v (chartHalf g v) ∧
        IsVertexAngles (chartHalf g v) (ends v) (fun t _ x => (θ v t x : ℂ).re) ∧
        ∀ t : facesAt K X v 3, ContinuousOn (θ v t) (levelFibre K X t) ∧
          BijOn (θ v t) (levelFibre K X t) univ ∧
          ∀ x ∈ levelFibre K X t, ∀ b,
            x ∈ chartHalf g v b ↔ 0 ≤ sideSign b * (θ v t x : ℂ).im := by
  choose ends hends using exists_triangleEnds K X
  have hang : ∀ v, ∀ t : facesAt K X v 3, ∃ θ : E → Circle,
      ContinuousOn θ (levelFibre K X t) ∧ BijOn θ (levelFibre K X t) univ ∧
      (∀ x ∈ levelFibre K X t, ∀ b, x ∈ chartHalf g v b ↔ 0 ≤ sideSign b * (θ x : ℂ).im) ∧
      ∀ b, BijOn (fun x => (θ x : ℂ).re) (levelFibre K X t ∩ chartHalf g v b) (Icc (-1) 1) :=
    fun v t => (h.isVertexCut ((restrict K X).down_closed t.2.1
      (Finset.singleton_subset_iff.2 t.2.2.1) (Finset.singleton_nonempty v))).exists_halfAngle t.2
  choose θ hθc hθb hθh hθr using hang
  refine ⟨ends, θ, fun v hv => ⟨h.isVertexCut hv,
    ⟨hends v, fun t b => ?_, hθr v, fun t => eqOn_refl _ _⟩,
    fun t => ⟨hθc v t, hθb v t, hθh v t⟩⟩⟩
  exact Complex.continuous_re.comp_continuousOn
    (continuous_subtype_val.comp_continuousOn ((hθc v t).mono inter_subset_left))

end Canon.ShadowRow

end
