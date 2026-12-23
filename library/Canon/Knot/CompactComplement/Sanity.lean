/-
Tests for the compact complement of a link in the 3-sphere.
-/
import Canon.Knot.CompactComplement
import Canon.Knot.Complement
import Canon.Knot.Exterior
import Canon.Lemmas.Knot.ExteriorRetraction
import Canon.Lemmas.Knot.SmoothIsotopyExtension
import Canon.Lemmas.Knot.SphereTube
import Canon.Lemmas.Knot.TorusKnotTube
import Canon.Lemmas.Knot.TubeBoundary
import Canon.Lemmas.Knot.TubeExteriorManifold
import Canon.Lemmas.Knot.TubeOpenEmbedding
import Canon.Lemmas.Knot.TubeTransfer
import Canon.Lemmas.Knot.TubeUnique
import Canon.Lemmas.Surgery.UnknotSolidTorus

/-!
# Tests for `Knot.Link.IsCompactComplement`

* Link with `Knot.Tube.exterior`: the compact complements of a link are its exteriors.
* Link with `Knot.IsExterior`: the compact complements of a knot are exteriors of its image.
* Examples: the set `x₂² + x₃² ≥ 1/2` is a compact complement of the great circle
  `x₂ = x₃ = 0`, the unknot of the 3-sphere, and every compact complement of the great circle is
  a solid torus; every link of the 3-sphere has compact complements, as large as we like; a link
  of `ℝ³` has one that contains the point at infinity, so that a bounded open set is removed from
  `ℝ³`; the link without components has the whole sphere as its only compact complement.
* Non-examples: the complement `S³ ∖ L` of a link with at least one component is not a compact
  complement of it, nor is the whole sphere, nor the empty set, nor the complement of a closed
  tubular neighbourhood; the set `x₂² + x₃² ≥ 1/2` is not a compact complement of the torus
  knots, which lie in it.
* Properties: a compact complement is compact, it misses the link, it is a 3-manifold whose
  boundary is a union of tori, one for each component; its interior is homeomorphic to the
  complement of the link, which deformation retracts onto it; two compact complements of a link
  are homeomorphic, and so are those of isotopic links; a compact complement of a knot is path
  connected with a finitely generated fundamental group.
-/

namespace Knot

namespace CompactComplementSanity

open scoped Manifold ContDiff
open Metric Link

variable {n : ℕ} {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {X Y : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}

/-! ### The link with the exterior of a tube -/

/-- The exterior of a link of the 3-sphere with respect to any tube is a compact complement of
the link. -/
theorem isCompactComplement_exterior (T : Tube L) : L.IsCompactComplement T.exterior :=
  ⟨T, rfl⟩

/-- The compact complements of a link of the 3-sphere are its exteriors `Knot.Tube.exterior` with
respect to its tubes. -/
theorem isCompactComplement_iff_exists_exterior :
    L.IsCompactComplement X ↔ ∃ T : Tube L, T.exterior = X :=
  ⟨fun ⟨T, h⟩ => ⟨T, h.symm⟩, fun ⟨T, h⟩ => ⟨T, h.symm⟩⟩

/-- Link with `Knot.IsExterior`, where the knot is a subset of the sphere and no smoothness is asked:
every compact complement of a knot is an exterior of its image. -/
theorem IsCompactComplement.isExterior
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (h : K.IsCompactComplement X) :
    IsExterior K.carrier X := by
  obtain ⟨T, rfl⟩ := h
  exact ⟨_, T.isOpenEmbedding_apply_arg, T.image_apply_arg_core,
    congrArg _ T.image_apply_arg_unitTube.symm⟩

/-! ### Examples -/

/-- Example of the source's kind: the unknot.  The set `x₂² + x₃² ≥ 1/2` is a compact complement
of the great circle `x₂ = x₃ = 0` of the 3-sphere; it is what remains when the open solid torus
`x₂² + x₃² < 1/2` around the great circle is removed. -/
theorem isCompactComplement_greatCircle :
    SphereTube.greatCircle.IsCompactComplement {y | 1 / 2 ≤ y.1 2 ^ 2 + y.1 3 ^ 2} :=
  ⟨SphereTube.tube 0, Surgery.Unknot.exterior_tube_zero.symm⟩

/-- Example of the source's kind: every compact complement of the unknot of the 3-sphere is a
solid torus `D² × S¹`. -/
theorem nonempty_homeomorph_of_isCompactComplement_greatCircle
    (h : SphereTube.greatCircle.IsCompactComplement X) :
    Nonempty (closedBall (0 : ℂ) 1 × Circle ≃ₜ X) := by
  obtain ⟨T, rfl⟩ := h
  obtain ⟨e⟩ := Tube.nonempty_homeomorph_exterior (SphereTube.tube 0) T
  exact ⟨Surgery.Unknot.exteriorHomeo.trans e⟩

/-- Existence: every link of the 3-sphere has a compact complement, and one that contains any
given closed set that misses the link. -/
theorem exists_isCompactComplement_superset
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (C : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (hC : IsClosed C)
    (hCL : Disjoint C L.carrier) : ∃ X, L.IsCompactComplement X ∧ C ⊆ X := by
  obtain ⟨T, hT⟩ := Tube.exists_closedTube_subset_sphere L hC.isOpen_compl
    (fun x hx hxC => Set.disjoint_left.1 hCL hxC hx)
  refine ⟨T.exterior, ⟨T, rfl⟩, fun x hx hxT => ?_⟩
  have h1 : x ∈ T.closedTube := by
    rw [T.closedTube_eq]
    exact Or.inl hxT
  exact hT h1 hx

/-- Existence: every link of the 3-sphere has a compact complement. -/
theorem exists_isCompactComplement
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    ∃ X, L.IsCompactComplement X := by
  obtain ⟨X, hX, -⟩ := exists_isCompactComplement_superset L ∅ isClosed_empty
    (Set.empty_disjoint _)
  exact ⟨X, hX⟩

/-- The source's picture `S³ = ℝ³ ∪ {∞}`.  A link `K` of `ℝ³`, seen in the 3-sphere through the
inverse stereographic projection from the point `∞ = (0, 0, 0, 1)`, has a compact complement `X`
that contains the point at infinity.  The part of `X` in `ℝ³` is then a closed set that misses
`K`, and what is removed from `ℝ³`, the open tubular neighbourhood, is bounded. -/
theorem exists_isCompactComplement_toSphere (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    ∃ X, K.toSphere.IsCompactComplement X ∧
      (∀ y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, (y : EuclideanSpace ℝ (Fin 4)) 3 = 1 →
        y ∈ X) ∧
      IsClosed (stereoInv ⁻¹' X) ∧ Disjoint (stereoInv ⁻¹' X) K.carrier ∧
      Bornology.IsBounded (stereoInv ⁻¹' X)ᶜ := by
  have hU : IsOpen {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      (y : EuclideanSpace ℝ (Fin 4)) 3 ≠ 1} := by
    have hc : Continuous fun y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        (y : EuclideanSpace ℝ (Fin 4)) 3 := by fun_prop
    exact (isClosed_eq hc continuous_const).isOpen_compl
  have hKU : K.toSphere.carrier ⊆ {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      (y : EuclideanSpace ℝ (Fin 4)) 3 ≠ 1} := by
    intro y hy
    obtain ⟨i, t, rfl⟩ := Set.mem_iUnion.1 hy
    exact stereoInv_apply_three_ne_one _
  obtain ⟨T, hT⟩ := Tube.exists_closedTube_subset_sphere K.toSphere hU hKU
  have hsub : T.openTube ⊆ T.closedTube := by
    rw [T.closedTube_eq]
    exact Set.subset_union_left
  refine ⟨T.exterior, ⟨T, rfl⟩, fun y hy hyT => hT (hsub hyT) hy,
    T.isClosed_exterior.preimage continuous_stereoInv, ?_, ?_⟩
  · refine Set.disjoint_left.2 fun x hx hxK => hx ?_
    obtain ⟨i, t, rfl⟩ := Set.mem_iUnion.1 hxK
    rw [← toSphere_apply, ← T.core i t, T.apply_mem_openTube_iff]
    simp
  · have hc : IsCompact (stereoInv ⁻¹' T.closedTube) :=
      (isOpenEmbedding_stereoInv.isInducing.isCompact_preimage_iff
        (by rw [range_stereoInv]; exact hT)).2 T.isClosed_closedTube.isCompact
    refine hc.isBounded.subset fun x hx => hsub ?_
    by_contra hxT
    exact hx hxT

/-- Degenerate case: the only compact complement of the link without components is the whole
sphere. -/
theorem isCompactComplement_fin_zero_iff
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0) :
    L.IsCompactComplement X ↔ X = Set.univ := by
  have h : ∀ T : Tube L, T.exterior = Set.univ := fun T => by
    simp [Tube.exterior, Tube.openTube]
  constructor
  · rintro ⟨T, rfl⟩
    exact h T
  · rintro rfl
    obtain ⟨Y, ⟨T, rfl⟩⟩ := exists_isCompactComplement L
    exact ⟨T, (h T).symm⟩

/-! ### Properties -/

/-- Property of the source: a compact complement of a link is compact. -/
theorem IsCompactComplement.isCompact (h : L.IsCompactComplement X) : IsCompact X := by
  obtain ⟨T, rfl⟩ := h
  exact T.isCompact_exterior

/-- Property: a compact complement of a link does not meet the link. -/
theorem IsCompactComplement.disjoint_carrier (h : L.IsCompactComplement X) :
    Disjoint X L.carrier := by
  obtain ⟨T, rfl⟩ := h
  refine Set.disjoint_left.2 fun x hx hxL => hx ?_
  obtain ⟨i, t, rfl⟩ := Set.mem_iUnion.1 hxL
  rw [← T.core i t, T.apply_mem_openTube_iff]
  simp

/-- Property: what is removed from the sphere is an open neighbourhood of the link, and a compact
complement with one more closed neighbourhood covers the sphere: for every compact complement
`X` of `L` there is a closed set `N` containing `L` in its interior with `X ∪ N` the whole
sphere and `X ∩ N` the frontier of `X`. -/
theorem IsCompactComplement.exists_isClosed_union_eq (h : L.IsCompactComplement X) :
    ∃ N : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), IsClosed N ∧ L.carrier ⊆ interior N ∧
      X ∪ N = Set.univ ∧ X ∩ N = frontier X ∧ interior N = Xᶜ := by
  obtain ⟨T, rfl⟩ := h
  have h1 : T.openTube ⊆ interior T.closedTube := by
    refine interior_maximal ?_ T.isOpen_openTube
    rw [T.closedTube_eq]
    exact Set.subset_union_left
  have h2 : interior T.closedTube = T.exteriorᶜ := by
    refine Set.Subset.antisymm (fun x hx hxe => ?_) (by rw [Tube.exterior, compl_compl]; exact h1)
    have h3 : x ∈ frontier T.exterior := by
      rw [T.frontier_exterior, ← T.exterior_inter_closedTube]
      exact ⟨hxe, interior_subset hx⟩
    have h4 : x ∈ frontier T.closedTube := by
      rw [T.frontier_closedTube, ← T.frontier_exterior]
      exact h3
    exact h4.2 hx
  refine ⟨T.closedTube, T.isClosed_closedTube, fun x hx => h1 ?_, T.exterior_union_closedTube,
    ?_, h2⟩
  · obtain ⟨i, t, rfl⟩ := Set.mem_iUnion.1 hx
    rw [← T.core i t, T.apply_mem_openTube_iff]
    simp
  · rw [T.frontier_exterior, T.exterior_inter_closedTube]

/-- Property of the source: a compact complement of a link is a 3-manifold with boundary. -/
theorem IsCompactComplement.isTopologicalManifold (h : L.IsCompactComplement X) :
    TopManifold.IsTopologicalManifold 3 X := by
  obtain ⟨T, rfl⟩ := h
  exact T.isTopologicalManifold_exterior

/-- Property of the source: the boundary of a compact complement consists of tori, one around
each component.  The frontier of a compact complement of a link with `n` components is the union
of `n` pairwise disjoint subsets, each homeomorphic to the torus `S¹ × S¹`, and these are its
boundary points as a manifold. -/
theorem IsCompactComplement.exists_frontier_eq_iUnion (h : L.IsCompactComplement X) :
    ∃ B : Fin n → Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), frontier X = ⋃ i, B i ∧
      TopManifold.boundary 3 X = Subtype.val ⁻¹' ⋃ i, B i ∧
      (∀ i, Nonempty (B i ≃ₜ Circle × Circle)) ∧ ∀ i k, i ≠ k → Disjoint (B i) (B k) := by
  obtain ⟨T, rfl⟩ := h
  exact ⟨T.boundaryTorus, T.frontier_exterior, T.boundary_exterior,
    T.nonempty_homeomorph_boundaryTorus, fun i k hik => T.disjoint_boundaryTorus hik⟩

/-- Property of the source: the interior of a compact complement of a link is homeomorphic to
the complement of the link. -/
theorem IsCompactComplement.nonempty_homeomorph_interior (h : L.IsCompactComplement X) :
    Nonempty (L.complement ≃ₜ interior X) := by
  obtain ⟨T, rfl⟩ := h
  exact T.nonempty_complement_homeomorph_interior_exterior

/-- Property of the source: a compact complement has the homotopy type of the complement of the
link.  The inclusion of a compact complement of a link into the complement of the link is a
homotopy equivalence. -/
theorem IsCompactComplement.exists_homotopyEquiv (h : L.IsCompactComplement X) :
    ∃ e : ContinuousMap.HomotopyEquiv X L.complement,
      ∀ x, (e x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = x := by
  obtain ⟨T, rfl⟩ := h
  exact ⟨T.exteriorHomotopyEquiv, fun _ => rfl⟩

/-- Property: the choice of the tubular neighbourhood is harmless.  Two compact complements of a
link are homeomorphic, by a homeomorphism of the sphere that fixes the link. -/
theorem IsCompactComplement.exists_homeomorph_image_eq (hX : L.IsCompactComplement X)
    (hY : L.IsCompactComplement Y) :
    ∃ h : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (∀ x ∈ L.carrier, h x = x) ∧ h '' X = Y := by
  obtain ⟨T, rfl⟩ := hX
  obtain ⟨T', rfl⟩ := hY
  obtain ⟨h, h1, -, -, h3, -⟩ := Tube.exists_homeomorph_image_eq T T'
  exact ⟨h, h1, h3⟩

/-- Property: the compact complement is well defined up to homeomorphism. -/
theorem IsCompactComplement.nonempty_homeomorph (hX : L.IsCompactComplement X)
    (hY : L.IsCompactComplement Y) : Nonempty (X ≃ₜ Y) := by
  obtain ⟨T, rfl⟩ := hX
  obtain ⟨T', rfl⟩ := hY
  exact Tube.nonempty_homeomorph_exterior T T'

/-- Property: the compact complement is an invariant of the link.  Compact complements of
isotopic links of the 3-sphere are homeomorphic. -/
theorem nonempty_homeomorph_of_isotopicB
    {K K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (h : K.IsotopicB K')
    (hX : K.IsCompactComplement X) (hY : K'.IsCompactComplement Y) : Nonempty (X ≃ₜ Y) := by
  obtain ⟨T, rfl⟩ := hX
  obtain ⟨T', rfl⟩ := hY
  obtain ⟨Φ, rfl⟩ := h.exists_mapDiffeo_sphere
  have hΦ : ∀ x, Function.Injective (mfderiv (𝓡 3) (𝓡 3) Φ x) := fun x =>
    (Φ.mfderivToContinuousLinearEquiv (by simp) x).injective
  obtain ⟨e⟩ := Tube.nonempty_homeomorph_exterior (T.map Φ Φ.contMDiff Φ.injective hΦ) T'
  have hext := T.exterior_map Φ Φ.contMDiff Φ.injective hΦ Φ.surjective
  exact ⟨((Φ.toHomeomorph.image T.exterior).trans (Homeomorph.setCongr hext.symm)).trans e⟩

/-- Property: a compact complement of a knot of the 3-sphere is path connected, and its
fundamental group, the group of the knot, is finitely generated. -/
theorem IsCompactComplement.pathConnectedSpace_and_fg
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (h : K.IsCompactComplement X) :
    PathConnectedSpace X ∧ ∀ x : X, Group.FG (FundamentalGroup X x) := by
  obtain ⟨T, rfl⟩ := h
  have hK : PathConnectedSpace K.complement := K.pathConnectedSpace_complement_knot
  refine ⟨Function.Surjective.pathConnectedSpace (f := T.exteriorRetraction)
    (fun x => ⟨T.exteriorInclusion x, T.exteriorRetraction_exteriorInclusion x⟩)
    T.exteriorRetraction.continuous, fun x => ?_⟩
  let f := FundamentalGroup.mulEquivOfHomotopyEquiv T.exteriorHomotopyEquiv x
  have h := K.fg_fundamentalGroup_complement (T.exteriorHomotopyEquiv x)
  exact Group.fg_of_surjective (f := f.symm.toMonoidHom) f.symm.surjective

/-! ### Non-examples -/

/-- The 3-sphere is connected. -/
theorem preconnectedSpace_sphere :
    PreconnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  have h : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 4)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  exact isPreconnected_iff_preconnectedSpace.1
    (isConnected_sphere h (0 : EuclideanSpace ℝ (Fin 4)) zero_le_one).isPreconnected

/-- A compact complement of a link with at least one component is not empty: it contains a
torus. -/
theorem IsCompactComplement.nonempty (h : L.IsCompactComplement X) : X.Nonempty := by
  obtain ⟨T, rfl⟩ := h
  by_cases hn : n = 0
  · subst hn
    exact ⟨SphereTube.greatCircle 0 0, by simp [Tube.exterior, Tube.openTube]⟩
  · exact ⟨T ⟨0, Nat.pos_of_ne_zero hn⟩ (0, 1), T.apply_mem_exterior_iff.2 (by simp)⟩

/-- Non-example: the empty set is not a compact complement of any link. -/
theorem not_isCompactComplement_empty : ¬ L.IsCompactComplement ∅ := fun h =>
  Set.not_nonempty_empty (IsCompactComplement.nonempty h)

/-- Non-example of the source: the complement `S³ ∖ L` of a link with at least one component is
not a compact complement of the link. -/
theorem not_isCompactComplement_compl_carrier (hn : 0 < n) :
    ¬ L.IsCompactComplement L.carrierᶜ := by
  rintro ⟨T, hT⟩
  have h1 : T ⟨0, hn⟩ (0, 1 / 2) ∈ L.carrierᶜ := by
    intro hx
    obtain ⟨i, t, ht⟩ := Set.mem_iUnion.1 hx
    rw [← T.core i t] at ht
    have := (T.injective ht).2.1
    norm_num at this
  rw [hT, T.apply_mem_exterior_iff] at h1
  norm_num at h1

/-- Non-example of the source: the complement `S³ ∖ L` of a link with at least one component is
not compact, unlike the compact complements. -/
theorem not_isCompact_compl_carrier (hn : 0 < n) : ¬ IsCompact L.carrierᶜ := by
  intro h
  have := preconnectedSpace_sphere
  have h1 : IsClopen L.carrierᶜ := ⟨h.isClosed, L.isClosed_carrier.isOpen_compl⟩
  obtain ⟨T, -⟩ : ∃ T : Tube L, T.closedTube ⊆ Set.univ :=
    Tube.exists_closedTube_subset_sphere L isOpen_univ (Set.subset_univ _)
  rcases isClopen_iff.1 h1 with h2 | h2
  · have h3 : T ⟨0, hn⟩ (0, 1) ∈ L.carrierᶜ := fun hx => by
      obtain ⟨i, t, ht⟩ := Set.mem_iUnion.1 hx
      rw [← T.core i t] at ht
      have := (T.injective ht).2.1
      norm_num at this
    rw [h2] at h3
    exact h3
  · have h3 : L ⟨0, hn⟩ 0 ∈ L.carrierᶜ := by
      rw [h2]
      exact Set.mem_univ _
    exact h3 (Set.mem_iUnion.2 ⟨⟨0, hn⟩, 0, rfl⟩)

/-- Non-example: the whole sphere is not a compact complement of a link with at least one
component. -/
theorem not_isCompactComplement_univ (hn : 0 < n) : ¬ L.IsCompactComplement Set.univ := fun h =>
  Set.disjoint_left.1 (IsCompactComplement.disjoint_carrier h) (Set.mem_univ (L ⟨0, hn⟩ 0))
    (Set.mem_iUnion.2 ⟨⟨0, hn⟩, 0, rfl⟩)

/-- Non-example: the complement of a closed tubular neighbourhood of a link with at least one
component, which is the interior of a compact complement, is not a compact complement. -/
theorem not_isCompactComplement_compl_closedTube (hn : 0 < n) (T : Tube L) :
    ¬ L.IsCompactComplement T.closedTubeᶜ := by
  intro h
  have := preconnectedSpace_sphere
  have h1 : IsClopen T.closedTubeᶜ :=
    ⟨(IsCompactComplement.isCompact h).isClosed, T.isClosed_closedTube.isOpen_compl⟩
  rcases isClopen_iff.1 h1 with h2 | h2
  · have h3 : T ⟨0, hn⟩ (0, 2) ∈ T.closedTubeᶜ := fun hx => by
      rw [T.apply_mem_closedTube_iff] at hx
      norm_num at hx
    rw [h2] at h3
    exact h3
  · have h3 : T ⟨0, hn⟩ (0, 0) ∈ T.closedTubeᶜ := by
      rw [h2]
      exact Set.mem_univ _
    exact h3 (T.apply_mem_closedTube_iff.2 (by simp))

/-- Non-example: a compact complement of one knot need not be one of another.  The set
`x₂² + x₃² ≥ 1/2`, a compact complement of the great circle `x₂ = x₃ = 0`, is not a compact
complement of any link that passes through one of its points. -/
theorem not_isCompactComplement_of_mem_carrier
    (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (hp : 1 / 2 ≤ p.1 2 ^ 2 + p.1 3 ^ 2)
    (hpL : p ∈ L.carrier) : ¬ L.IsCompactComplement {y | 1 / 2 ≤ y.1 2 ^ 2 + y.1 3 ^ 2} :=
  fun h => Set.disjoint_left.1 (IsCompactComplement.disjoint_carrier h) hp hpL

/-- Non-example: the set `x₂² + x₃² ≥ 1/2`, a compact complement of the unknot
`x₂ = x₃ = 0`, is not a compact complement of the torus knot `T(p, q)`, the curve
`t ↦ (e^{iqt}, e^{ipt}) / √2` on the torus `x₂² + x₃² = 1/2`. -/
theorem not_isCompactComplement_torusKnot (p q : ℤ) (h : Int.gcd p q = 1) :
    ¬ (torusKnot p q h).IsCompactComplement {y | 1 / 2 ≤ y.1 2 ^ 2 + y.1 3 ^ 2} := by
  refine not_isCompactComplement_of_mem_carrier (torusKnot p q h 0 0) ?_
    (Set.mem_iUnion.2 ⟨0, 0, rfl⟩)
  rw [TorusKnotTube.coe_torusKnot p q h 0 0]
  simp [torusPoint]

/-- The compact complement depends on the tubular neighbourhood: a link with at least one
component has two different compact complements. -/
theorem exists_isCompactComplement_ne (hn : 0 < n) :
    ∃ X Y, L.IsCompactComplement X ∧ L.IsCompactComplement Y ∧ X ≠ Y := by
  obtain ⟨X, ⟨T, rfl⟩⟩ := exists_isCompactComplement L
  have hp : T ⟨0, hn⟩ (0, 1 / 2) ∉ L.carrier := fun hx => by
    obtain ⟨i, t, ht⟩ := Set.mem_iUnion.1 hx
    rw [← T.core i t] at ht
    have := (T.injective ht).2.1
    norm_num at this
  obtain ⟨Y, hY, hpY⟩ := exists_isCompactComplement_superset L {T ⟨0, hn⟩ (0, 1 / 2)}
    isClosed_singleton (Set.disjoint_singleton_left.2 hp)
  refine ⟨T.exterior, Y, ⟨T, rfl⟩, hY, fun h => ?_⟩
  have h1 : T ⟨0, hn⟩ (0, 1 / 2) ∈ T.exterior := h ▸ hpY rfl
  rw [T.apply_mem_exterior_iff] at h1
  norm_num at h1

end CompactComplementSanity

end Knot
