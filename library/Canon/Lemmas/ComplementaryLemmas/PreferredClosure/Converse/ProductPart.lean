/-
The surface of a closure in the product attached to the exterior of a knot.
-/
import Canon.Lemmas.ComplementaryLemmas.PreferredClosure.ProductAttached
import Canon.Sutured.KnotClosure

/-!
# The product part of a closure

If a closure of the exterior of a knot is a thinner exterior with a product attached, then the
surface of the closure lies in the product, as does the boundary of the exterior.

## Main results

* `ComplementaryLemmas.PreferredClosure.inclM_mem_range_product`,
  `ComplementaryLemmas.PreferredClosure.inclT_mem_range_product`,
  `ComplementaryLemmas.PreferredClosure.surface_subset_range_product`
-/

open Set Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace ComplementaryLemmas.PreferredClosure

variable {Z : Type*} [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z]
  {K : Knot.Link (𝓡 3) Z 1} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] {j : M → Z} {T : Knot.Tube K}

/-- The boundary of the exterior lies in a thicker tube. -/
theorem mem_closedTube_of_boundary (hT : T.exterior ⊆ j '' (𝓡∂ 3).interior M) (hj : Injective j)
    {x : M} (hx : x ∈ (𝓡∂ 3).boundary M) : j x ∈ T.closedTube := by
  refine (T.exterior_union_closedTube.ge (mem_univ (j x))).resolve_left fun h1 => ?_
  obtain ⟨x', hx', e⟩ := hT h1
  exact ModelWithCorners.disjoint_interior_boundary.notMem_of_mem_left hx' (hj e ▸ hx)

variable [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡∂ 3) M} {γ : Sutured.SuturedManifold o} {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H} {Y : Type*}
  [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y] {oY : Manifold.Orientation I Y}
  {C : γ.Closure oY} {S : Type*} [TopologicalSpace S] {δ : Circle → S} {i : T.exterior → Y}
  {k : S × Circle → Y}

/-- The points of `R₊` and `R₋` are boundary points. -/
theorem notMem_sides {x : M} (hx : x ∈ (𝓡∂ 3).interior M) : x ∉ γ.rPlus ∧ x ∉ γ.rMinus := by
  have h : x ∉ (𝓡∂ 3).boundary M :=
    ModelWithCorners.disjoint_interior_boundary.notMem_of_mem_left hx
  rw [γ.boundary_eq] at h
  exact ⟨fun h' => h (.inl (.inl (.inl h'))), fun h' => h (.inl (.inl (.inr h')))⟩

/-- No other point of `M` is glued to an interior point. -/
theorem eq_of_inclM_eq {x x' : M} (hx : x' ∈ (𝓡∂ 3).interior M) (h : C.inclM x = C.inclM x') :
    x = x' := by
  obtain ⟨h1, h2⟩ := notMem_sides (γ := γ) hx
  by_cases h3 : x ∈ γ.rMinus
  · exact C.injOn_inclM_minus (disjoint_right.1 γ.disjoint_rPlus_rMinus h3) h1 h
  · exact C.injOn_inclM_plus h3 h2 h

variable (h : IsProductAttached T δ i k) (hT : T.exterior ⊆ j '' (𝓡∂ 3).interior M)
  (hi : ∀ x hx, C.inclM x = i ⟨j x, hx⟩)

include h hT hi

/-- The part of the exterior in the thick tube lies in the product. -/
theorem inclM_mem_range_product {x : M} (hx : j x ∈ T.closedTube) : C.inclM x ∈ range k := by
  by_cases hx' : j x ∈ T.exterior
  · obtain ⟨n, ⟨t, w⟩, ⟨-, hw⟩, e⟩ := mem_iUnion.1 hx
    rw [Subsingleton.elim n 0] at e
    have h1 : ‖w‖ = 1 := le_antisymm (mem_closedBall_zero_iff.1 hw)
      (T.apply_mem_exterior_iff.1 (e ▸ hx'))
    obtain ⟨z, rfl⟩ : ∃ z : Circle, (z : ℂ) = w := ⟨⟨w, mem_sphere_zero_iff_norm.2 h1⟩, rfl⟩
    refine ⟨(δ (Circle.exp t), z), (h.attached t z (e ▸ hx')).symm.trans ?_⟩
    rw [hi x hx']
    exact congrArg i (Subtype.ext e)
  · refine (h.range_union.ge (mem_univ _)).resolve_left ?_
    rintro ⟨⟨_, hp⟩, e⟩
    obtain ⟨x', hx1, rfl⟩ := hT hp
    rw [← hi x' hp] at e
    exact hx' (eq_of_inclM_eq hx1 e.symm ▸ hp)

/-- The product piece of the closure lies in the attached product. -/
theorem inclT_mem_range_product (p : Icc (-1 : ℝ) 1 × C.T) : C.inclT p ∈ range k := by
  refine (h.range_union.ge (mem_univ _)).resolve_left ?_
  rintro ⟨⟨_, hp⟩, e⟩
  obtain ⟨x, hx, rfl⟩ := hT hp
  rw [← hi x hp] at e
  have hb : ∃ i z, p.2 = C.edge i z ∧ x = γ.collar i (z, (p.1 : ℝ)) := by
    by_cases h1 : (p.1 : ℝ) = -1
    · exact C.meet_minus x (notMem_sides hx).1 p.1 (by rw [h1]; norm_num) p.2 e
    · exact C.meet_plus x (notMem_sides hx).2 p.1 h1 p.2 e
  obtain ⟨n, z, -, rfl⟩ := hb
  exact ModelWithCorners.disjoint_interior_boundary.notMem_of_mem_left hx
    (γ.collar_subset n (mem_range_self _))

/-- The surface of the closure lies in the attached product. -/
theorem surface_subset_range_product (hb : ∀ x ∈ (𝓡∂ 3).boundary M, j x ∈ T.closedTube) :
    C.surface ⊆ range k := by
  rintro _ (⟨x, hx, rfl⟩ | ⟨p, -, rfl⟩)
  · exact inclM_mem_range_product h hT hi (hb x (γ.boundary_eq ▸ .inl (.inl (.inl hx))))
  · exact inclT_mem_range_product h hT hi p

end ComplementaryLemmas.PreferredClosure
