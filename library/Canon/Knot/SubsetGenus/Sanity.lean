/-
Tests of Seifert surfaces for subsets and of the genus of a subset.
-/
import Canon.Knot.SubsetGenus
import Canon.Knot.Seifert.Sanity
import Canon.Knot.SeifertGenus.Sanity
import Canon.Knot.SeifertSurface.Sanity
import Canon.Lemmas.Knot.GreatCircleGroup
import Canon.Lemmas.Knot.TameLink
import Canon.Lemmas.Knot.TameLinkSmooth
import Canon.Lemmas.Knot.TameSurface
import Canon.Lemmas.TopManifold.FlatChart

/-!
# Tests of `Knot.subsetGenus` and of its helper `Knot.IsSeifertSurfaceOf`

* Smooth surfaces are tame: a smooth Seifert surface of a knot (`Knot.IsSeifertSurface`) is a
  Seifert surface for the image of the knot, and a connected smooth Seifert surface of a link
  (`Knot.Link.IsSeifertSurface`) is one for the image of the link; so the genus of the image of
  a knot is at most the genus of the knot (`Knot.genus`, `Knot.seifertGenus`).
* Tame knots: every tame knot of the 3-sphere (`Knot.IsTameKnot`), smooth or not, has a Seifert
  surface and a finite genus; the bent great circle, a tame knot with two corners that is not
  the image of any smooth knot, has genus zero.
* The boundary: a Seifert surface for `X` contains `X`, and `X` is the set of its points near
  which it is not a surface without boundary, so that the surface determines `X`; a Seifert
  surface is compact and connected and has one genus.
* The form of the source: the genus is the least genus of a Seifert surface, it is attained when
  there is a Seifert surface, and it is `⊤` exactly when there is none.
* Values: `0` for the unit circle, at most `1` for the trefoil, `0` for the two boundary circles
  of a flat annulus, a subset that is not connected; `0` for the empty subset of `ℝ³`, the
  boundary of the closed surfaces; `⊤` for a point and for the whole of `ℝ³`.
* Non-examples of Seifert surfaces: a disc that is too large, the annulus for one of its two
  boundary circles, the empty set for a knot.
* Invariance under homeomorphisms of the ambient space and under ambient isotopy.
* Two-sided surfaces: a closed surface with a bicollar is a Seifert surface for the empty set.
-/

namespace Knot.SubsetGenusSanity

open scoped Manifold ContDiff

open TopManifold

variable {M : Type*} [TopologicalSpace M] {n : ℕ} {X X' F : Set M}

/-! ### Smooth surfaces are tame -/

section Smooth

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- Widening.  A compact connected orientable surface that is smoothly embedded with boundary
curve `X`, in the sense of the charts of `Knot.IsSeifertSurface`, is a Seifert surface for
`X`: a smooth surface is tame. -/
theorem isSeifertSurfaceOf_of_smooth (hT : ∃ g b : ℕ, Surface.IsOfType F g b 0)
    (h1 : ∀ p ∈ F \ X, IsSurfaceAt F p) (h2 : ∀ p ∈ X, IsSurfaceWithEdgeAt F X p) :
    IsSeifertSurfaceOf X F :=
  ⟨hT, fun p hp => (h2 p hp).mem hp, fun p hp => (h1 p hp).hasFlatChartAt,
    fun p hp => (h2 p hp).hasInteriorBoundaryChartAt hp⟩

/-- Link.  A Seifert surface of a knot in the sense of `Knot.IsSeifertSurface`, a smooth
surface, is a Seifert surface for the image of the knot. -/
theorem isSeifertSurfaceOf_carrier {K : Link (𝓡 3) M 1} (h : IsSeifertSurface K F) :
    IsSeifertSurfaceOf K.carrier F := by
  obtain ⟨⟨g, hg⟩, h1, h2⟩ := h
  exact isSeifertSurfaceOf_of_smooth ⟨g, 1, hg⟩ h1 h2

/-- Link.  A connected Seifert surface of a link in the sense of `Knot.Link.IsSeifertSurface`
is a Seifert surface for the image of the link. -/
theorem isSeifertSurfaceOf_carrier_link {L : Link (𝓡 3) M n} (h : L.IsSeifertSurface F)
    (hF : IsConnected F) : IsSeifertSurfaceOf L.carrier F := by
  obtain ⟨g, hg⟩ := SeifertSurfaceSanity.exists_isOfType_of_isConnected h hF
  exact isSeifertSurfaceOf_of_smooth ⟨g, n, hg⟩ h.2.1 h.2.2.1

end Smooth

/-! ### The boundary of a Seifert surface -/

/-- Property.  A Seifert surface for `X` contains `X`. -/
theorem IsSeifertSurfaceOf.subset (h : IsSeifertSurfaceOf X F) : X ⊆ F :=
  h.2.1

/-- Property, the boundary.  The subset `X` is the set of the points of its Seifert surface
near which the surface is not a surface without boundary: the boundary of the surface is `X`
and nothing else. -/
theorem IsSeifertSurfaceOf.eq_setOf (h : IsSeifertSurfaceOf X F) :
    X = {p | p ∈ F ∧ ¬ HasFlatChartAt 3 2 F p} := by
  ext p
  constructor
  · intro hp
    exact ⟨h.2.1 hp, fun h' =>
      h'.not_hasInteriorBoundaryChartAt (h.2.1 hp) (h.2.2.2 p hp)⟩
  · rintro ⟨hpF, hp⟩
    by_contra hpX
    exact hp (h.2.2.1 p ⟨hpF, hpX⟩)

/-- Property, the boundary again.  The subset `X` is the set of the points of its Seifert
surface near which the surface is a half-plane with the point on the edge. -/
theorem IsSeifertSurfaceOf.eq_setOf_edge (h : IsSeifertSurfaceOf X F) :
    X = {p | p ∈ F ∧ HasInteriorBoundaryChartAt 3 2 F p} := by
  ext p
  constructor
  · intro hp
    exact ⟨h.2.1 hp, h.2.2.2 p hp⟩
  · rintro ⟨hpF, hp⟩
    by_contra hpX
    exact (h.2.2.1 p ⟨hpF, hpX⟩).not_hasInteriorBoundaryChartAt hpF hp

/-- Property.  A surface is a Seifert surface for one subset only, its boundary. -/
theorem IsSeifertSurfaceOf.eq {X X' F : Set M} (h : IsSeifertSurfaceOf X F)
    (h' : IsSeifertSurfaceOf X' F) : X = X' := by
  rw [IsSeifertSurfaceOf.eq_setOf h, IsSeifertSurfaceOf.eq_setOf h']

/-- Property.  A Seifert surface is compact and connected. -/
theorem IsSeifertSurfaceOf.isCompact_and_isConnected (h : IsSeifertSurfaceOf X F) :
    IsCompact F ∧ IsConnected F := by
  obtain ⟨⟨g, b, hgb⟩, -, -, -⟩ := h
  exact ⟨isCompact_iff_compactSpace.2 hgb.compactSpace,
    isConnected_iff_connectedSpace.2 hgb.connectedSpace⟩

/-- Property.  A Seifert surface has exactly one genus. -/
theorem IsSeifertSurfaceOf.existsUnique_genus (h : IsSeifertSurfaceOf X F) :
    ∃! g : ℕ, ∃ b : ℕ, Surface.IsOfType F g b 0 := by
  obtain ⟨⟨g, b, hgb⟩, -, -, -⟩ := h
  exact ⟨g, ⟨b, hgb⟩, fun g' ⟨b', hgb'⟩ => (hgb'.type_unique hgb).1⟩

/-! ### The genus: the form of the source -/

/-- Property.  The genus of a subset is at most the genus of each of its Seifert surfaces. -/
theorem subsetGenus_le (h : IsSeifertSurfaceOf X F) {g b : ℕ} (hg : Surface.IsOfType F g b 0) :
    subsetGenus X ≤ g :=
  iInf_le_of_le F (iInf_le_of_le g (iInf_le _ ⟨h, b, hg⟩))

/-- Property.  An element of `ℕ ∪ {∞}` is at most the genus of `X` exactly when it is at most
the genus of every Seifert surface for `X`: the genus is the greatest lower bound of the genera
of the Seifert surfaces. -/
theorem le_subsetGenus_iff {a : ℕ∞} :
    a ≤ subsetGenus X ↔ ∀ (F : Set M) (g b : ℕ), IsSeifertSurfaceOf X F →
      Surface.IsOfType F g b 0 → a ≤ g := by
  constructor
  · intro ha F g b h hg
    exact ha.trans (subsetGenus_le h hg)
  · intro ha
    exact le_iInf fun F => le_iInf fun g => le_iInf fun hF => ha F g hF.2.choose hF.1
      hF.2.choose_spec

/-- Property, the default.  The genus of a subset is `⊤` exactly when the subset has no Seifert
surface. -/
theorem subsetGenus_eq_top_iff : subsetGenus X = ⊤ ↔ ∀ F : Set M, ¬ IsSeifertSurfaceOf X F := by
  rw [← top_le_iff, le_subsetGenus_iff]
  constructor
  · intro h F hF
    obtain ⟨g, b, hgb⟩ := hF.1
    exact ENat.natCast_ne_top g (top_le_iff.1 (h F g b hF hgb))
  · intro h F g b hF
    exact (h F hF).elim

/-- Property.  A subset with a Seifert surface has a Seifert surface whose genus is the genus of
the subset: the least genus is attained, and it is a natural number. -/
theorem exists_isSeifertSurfaceOf_subsetGenus (h : IsSeifertSurfaceOf X F) :
    ∃ (F' : Set M) (g b : ℕ), IsSeifertSurfaceOf X F' ∧ Surface.IsOfType F' g b 0 ∧
      subsetGenus X = g := by
  classical
  have hne : ∃ g : ℕ, ∃ (F' : Set M) (b : ℕ), IsSeifertSurfaceOf X F' ∧
      Surface.IsOfType F' g b 0 := by
    obtain ⟨g, b, hgb⟩ := h.1
    exact ⟨g, F, b, h, hgb⟩
  obtain ⟨F', b, hF', hg⟩ := Nat.find_spec hne
  refine ⟨F', Nat.find hne, b, hF', hg, le_antisymm (subsetGenus_le hF' hg) ?_⟩
  rw [le_subsetGenus_iff]
  intro F'' g' b' hF'' hg'
  exact_mod_cast Nat.find_min' hne ⟨F'', b', hF'', hg'⟩

/-- Property, the form of the source.  The genus of a subset is the natural number `g₀` exactly
when the subset has a Seifert surface of genus `g₀` and none of smaller genus. -/
theorem subsetGenus_eq_coe_iff {g₀ : ℕ} :
    subsetGenus X = g₀ ↔
      (∃ (F : Set M) (b : ℕ), IsSeifertSurfaceOf X F ∧ Surface.IsOfType F g₀ b 0) ∧
        ∀ (F : Set M) (g b : ℕ), IsSeifertSurfaceOf X F → Surface.IsOfType F g b 0 → g₀ ≤ g := by
  constructor
  · intro h
    have hne : ∃ F : Set M, IsSeifertSurfaceOf X F := by
      by_contra hcon
      rw [not_exists] at hcon
      rw [subsetGenus_eq_top_iff.2 hcon] at h
      exact ENat.natCast_ne_top g₀ h.symm
    obtain ⟨F, hF⟩ := hne
    obtain ⟨F', g, b, hF', hg, hgX⟩ := exists_isSeifertSurfaceOf_subsetGenus hF
    obtain rfl : g = g₀ := by exact_mod_cast hgX.symm.trans h
    refine ⟨⟨F', b, hF', hg⟩, fun F'' g' b' hF'' hg' => ?_⟩
    exact_mod_cast hgX ▸ subsetGenus_le hF'' hg'
  · rintro ⟨⟨F, b, hF, hg⟩, hmin⟩
    refine le_antisymm (subsetGenus_le hF hg) ?_
    rw [le_subsetGenus_iff]
    intro F' g' b' hF' hg'
    exact_mod_cast hmin F' g' b' hF' hg'

/-- Property.  The genus of a subset is a natural number exactly when the subset has a Seifert
surface. -/
theorem subsetGenus_lt_top_iff : subsetGenus X < ⊤ ↔ ∃ F : Set M, IsSeifertSurfaceOf X F := by
  rw [lt_top_iff_ne_top, Ne, subsetGenus_eq_top_iff, not_forall]
  exact exists_congr fun F => not_not

/-! ### Invariance -/

/-- Property.  A homeomorphism of the ambient spaces carries a Seifert surface for `X` to a
Seifert surface for the image of `X`: tameness belongs to the topological category. -/
theorem IsSeifertSurfaceOf.image {M' : Type*} [TopologicalSpace M'] (e : M ≃ₜ M')
    (h : IsSeifertSurfaceOf X F) : IsSeifertSurfaceOf (e '' X) (e '' F) := by
  obtain ⟨⟨g, b, hgb⟩, h0, h1, h2⟩ := h
  refine ⟨⟨g, b, hgb.of_homeomorph (e.image F)⟩, Set.image_mono h0, ?_, ?_⟩
  · rintro _ ⟨⟨p, hpF, rfl⟩, hpX⟩
    exact (h1 p ⟨hpF, fun hp => hpX ⟨p, hp, rfl⟩⟩).image_homeomorph e
  · rintro _ ⟨p, hpX, rfl⟩
    exact (h2 p hpX).image_homeomorph e

/-- Property.  A homeomorphism of the ambient spaces does not increase the genus of a
subset. -/
theorem subsetGenus_image_le {M' : Type*} [TopologicalSpace M'] (e : M ≃ₜ M') (X : Set M) :
    subsetGenus (e '' X) ≤ subsetGenus X := by
  rw [le_subsetGenus_iff]
  intro F g b hF hg
  exact subsetGenus_le (IsSeifertSurfaceOf.image e hF) (hg.of_homeomorph (e.image F))

/-- Property.  The genus of a subset is invariant under homeomorphisms of the ambient
spaces. -/
theorem subsetGenus_image {M' : Type*} [TopologicalSpace M'] (e : M ≃ₜ M') (X : Set M) :
    subsetGenus (e '' X) = subsetGenus X := by
  refine le_antisymm (subsetGenus_image_le e X) ?_
  have h := subsetGenus_image_le e.symm (e '' X)
  have hX : e.symm '' (e '' X) = X := by
    rw [← Set.image_comp]
    exact (Set.image_congr fun x _ => e.symm_apply_apply x).trans (Set.image_id X)
  rwa [hX] at h

/-- Property.  Ambient isotopic subsets have the same genus. -/
theorem subsetGenus_eq_of_ambientIsotopic (h : AmbientIsotopic X X') :
    subsetGenus X = subsetGenus X' := by
  obtain ⟨e, -, -, he⟩ := h
  rw [← he, subsetGenus_image]

/-! ### The genus of a knot -/

section Knots

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- Link.  The genus of the image of a knot that has a smooth Seifert surface is at most the
genus of the knot in the sense of `Knot.genus`, the least genus of a smooth Seifert surface. -/
theorem subsetGenus_carrier_le {K : Link (𝓡 3) M 1} (h : ∃ F : Set M, IsSeifertSurface K F) :
    subsetGenus K.carrier ≤ genus K := by
  obtain ⟨F, hF⟩ := h
  obtain ⟨F', hF', hg⟩ := Knot.exists_isSeifertSurface_genus hF
  exact subsetGenus_le (isSeifertSurfaceOf_carrier hF') hg

/-- Property.  The genus of the image of a knot does not depend on the direction of the knot:
it is a function of the subset. -/
theorem subsetGenus_carrier_reverse (K : Link (𝓡 3) M 1) :
    subsetGenus K.reverse.carrier = subsetGenus K.carrier := by
  rw [Link.carrier_reverse]

end Knots

/-- Value, the case of the source.  The genus of the image of a smooth knot of the 3-sphere is
a natural number, at most the Seifert genus of the knot in the sense of `Knot.seifertGenus`:
every knot of the 3-sphere has a Seifert surface. -/
theorem subsetGenus_carrier_sphere
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    subsetGenus K.carrier ≤ seifertGenus K ∧ subsetGenus K.carrier < ⊤ := by
  have h := subsetGenus_carrier_le (Knot.exists_isSeifertSurface_sphere K)
  rw [← SeifertGenusSanity.seifertGenus_eq_genus] at h
  exact ⟨h, lt_of_le_of_lt h (ENat.natCast_lt_top _)⟩

/-- Value.  The genus of the image of a knot of `ℝ³` is at most the genus of the knot, so it is
a natural number. -/
theorem subsetGenus_carrier_space (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    subsetGenus K.carrier ≤ genus K :=
  subsetGenus_carrier_le (Knot.exists_isSeifertSurface K)

/-- Property, the claim of the source.  Every tame knot of the 3-sphere in the sense of
`Knot.IsTameKnot`, a subset ambient isotopic to a polygonal knot, bounds a Seifert surface, so
its genus is a natural number.  The knot need not be smooth: a homeomorphism of the sphere
carries a smooth knot onto it, and Seifert surfaces go along. -/
theorem exists_isSeifertSurfaceOf_of_isTameKnot
    {C : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (h : IsTameKnot C) :
    (∃ F, IsSeifertSurfaceOf C F) ∧ subsetGenus C < ⊤ := by
  obtain ⟨L, hL, rfl⟩ := isTameKnot_iff_exists_isTameLink.1 h
  obtain ⟨K, e, σ, θ, -, -, hK⟩ := hL.exists_link_orientedLinkAmbientIsotopic
  have hC : e '' K.carrier = Set.range (L 0) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨i, t, rfl⟩ := Link.mem_carrier.1 hx
      have h1 := hK i t
      rw [Subsingleton.elim (σ i) 0] at h1
      exact ⟨θ i t, h1.symm⟩
    · rintro ⟨s, rfl⟩
      refine ⟨K 0 ((θ 0).symm s), K.apply_mem_carrier 0 _, ?_⟩
      have h1 := hK 0 ((θ 0).symm s)
      rw [Subsingleton.elim (σ 0) 0, OrderIso.apply_symm_apply] at h1
      exact h1
  obtain ⟨F, hF⟩ := Knot.exists_isSeifertSurface_sphere K
  have hS : IsSeifertSurfaceOf (Set.range (L 0)) (e '' F) :=
    hC ▸ IsSeifertSurfaceOf.image e (isSeifertSurfaceOf_carrier hF)
  exact ⟨⟨_, hS⟩, subsetGenus_lt_top_iff.2 ⟨_, hS⟩⟩

/-! ### Values -/

/-- Value.  The unit circle of the plane `x₂ = 0` in `ℝ³` has genus zero: it bounds a disc. -/
theorem subsetGenus_unitCircle :
    subsetGenus {x : EuclideanSpace ℝ (Fin 3) | x 0 ^ 2 + x 1 ^ 2 = 1 ∧ x 2 = 0} = 0 := by
  have h : {x : EuclideanSpace ℝ (Fin 3) | x 0 ^ 2 + x 1 ^ 2 = 1 ∧ x 2 = 0} =
      Knot.unknot.carrier := Set.ext fun x => mem_carrier_unknot_iff.symm
  have h1 := subsetGenus_carrier_space Knot.unknot
  rw [SeifertSanity.genus_unknot] at h1
  rw [h]
  exact le_antisymm h1 zero_le

/-- Value.  The trefoil curve `t ↦ ((2 + cos 3t) cos 2t, (2 + cos 3t) sin 2t, sin 3t)` of `ℝ³`
has genus at most one: it bounds a smooth surface of genus one. -/
theorem subsetGenus_trefoilCurve :
    subsetGenus (Set.range fun t : ℝ =>
      (!₂[(2 + Real.cos (3 * t)) * Real.cos (2 * t), (2 + Real.cos (3 * t)) * Real.sin (2 * t),
        Real.sin (3 * t)] : EuclideanSpace ℝ (Fin 3))) ≤ 1 := by
  have h : (Set.range fun t : ℝ =>
      (!₂[(2 + Real.cos (3 * t)) * Real.cos (2 * t), (2 + Real.cos (3 * t)) * Real.sin (2 * t),
        Real.sin (3 * t)] : EuclideanSpace ℝ (Fin 3))) = Knot.leftTrefoil.carrier :=
    carrier_leftTrefoil_eq_range.symm
  have h1 := subsetGenus_carrier_space Knot.leftTrefoil
  rw [SeifertSanity.genus_leftTrefoil] at h1
  rw [h]
  exact h1

/-- Value, a tame knot that is not smooth.  The bent great circle of the 3-sphere, the image of
the great circle under a homeomorphism that is the identity off a shear, is a tame knot with
two corners; it is not the image of any smooth knot, and its genus is zero: the image of a disc
spanned by the great circle is a tame disc. -/
theorem subsetGenus_bentCircle :
    IsTameKnot bentCircle ∧
      (¬ ∃ K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
        K.carrier = bentCircle) ∧
      subsetGenus bentCircle = 0 := by
  refine ⟨?_, not_exists_carrier_eq_bentCircle, ?_⟩
  · have h := isTameLink_bend_greatCircle.isTameKnot_range 0
    have e : (Set.range fun t : ℝ => bend (SphereTube.greatCircle 0 t)) = bentCircle := by
      ext y
      constructor
      · rintro ⟨t, rfl⟩
        exact ⟨_, SphereTube.greatCircle.apply_mem_carrier 0 t, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨i, t, rfl⟩ := Link.mem_carrier.1 hx
        exact ⟨t, by rw [Subsingleton.elim i 0]⟩
    rwa [e] at h
  · have h1 : subsetGenus bentCircle = subsetGenus SphereTube.greatCircle.carrier :=
      subsetGenus_image bend _
    have h2 := (subsetGenus_carrier_le
      (Knot.exists_isSeifertSurface_sphere Knot.unknot.toSphere))
    rw [SeifertSanity.genus_unknot_toSphere] at h2
    have h3 : SphereTube.greatCircle.carrier = Knot.unknot.toSphere.carrier := by
      rw [carrier_unknot_toSphere_eq_greatCircle]
      exact SphereTube.carrier_greatCircle
    rw [h1, h3]
    exact le_antisymm h2 zero_le

/-- Example, a subset that is not connected.  The flat annulus `x₂ = 0`,
`1/4 ≤ x₀² + x₁² ≤ 4` is a Seifert surface for the union of its two boundary circles, of radius
`2` and `1/2`, and this union of two circles has genus zero. -/
theorem subsetGenus_two_circles :
    IsSeifertSurfaceOf
        {x : EuclideanSpace ℝ (Fin 3) |
          x 2 = 0 ∧ (x 0 ^ 2 + x 1 ^ 2 = 4 ∨ x 0 ^ 2 + x 1 ^ 2 = 1 / 4)}
        {x : EuclideanSpace ℝ (Fin 3) | x 2 = 0 ∧ 1 / 4 ≤ x 0 ^ 2 + x 1 ^ 2 ∧
          x 0 ^ 2 + x 1 ^ 2 ≤ 4} ∧
      subsetGenus {x : EuclideanSpace ℝ (Fin 3) |
        x 2 = 0 ∧ (x 0 ^ 2 + x 1 ^ 2 = 4 ∨ x 0 ^ 2 + x 1 ^ 2 = 1 / 4)} = 0 := by
  have hT : Surface.IsOfType planeAnnulus 0 2 0 :=
    Surface.isOfType_cylinder.of_homeomorph annulusHomeomorph.symm
  have hS : IsSeifertSurfaceOf annulusLink.carrier planeAnnulus :=
    isSeifertSurfaceOf_of_smooth ⟨0, 2, hT⟩ (fun p hp => isSurfaceAt_planeAnnulus hp)
      fun p hp => isSurfaceWithEdgeAt_planeAnnulus hp
  rw [← carrier_annulusLink]
  exact ⟨hS, le_antisymm (subsetGenus_le hS hT) zero_le⟩

/-- Value, the empty subset.  The standard closed surface of genus `g` in `ℝ³` is a Seifert
surface for the empty set, a surface without boundary, and the empty subset of `ℝ³` has genus
zero. -/
theorem subsetGenus_empty (g : ℕ) :
    IsSeifertSurfaceOf (∅ : Set (EuclideanSpace ℝ (Fin 3))) (Surface.standard g) ∧
      subsetGenus (∅ : Set (EuclideanSpace ℝ (Fin 3))) = 0 := by
  have hT : ∀ g : ℕ, Surface.IsOfType (Surface.standard g) g 0 0 := fun g =>
    Surface.isOfType_of_homeomorph_standard (Homeomorph.refl _)
  have hS : ∀ g : ℕ,
      IsSeifertSurfaceOf (∅ : Set (EuclideanSpace ℝ (Fin 3))) (Surface.standard g) := fun g =>
    isSeifertSurfaceOf_of_smooth ⟨g, 0, hT g⟩ (fun p hp => by
      have h := isSurfaceAt_standard_inter g isOpen_univ (p := p) ⟨hp.1, Set.mem_univ p⟩
      rwa [Set.inter_univ] at h) fun p hp => hp.elim
  exact ⟨hS g, le_antisymm (subsetGenus_le (hS 0) (hT 0)) zero_le⟩

/-- Value, the default.  The whole of `ℝ³` has no Seifert surface, and its genus is `⊤`: a
Seifert surface contains its boundary and is compact. -/
theorem subsetGenus_univ :
    subsetGenus (Set.univ : Set (EuclideanSpace ℝ (Fin 3))) = ⊤ := by
  refine subsetGenus_eq_top_iff.2 fun F hF => ?_
  have hF' : F = Set.univ := Set.univ_subset_iff.1 (IsSeifertSurfaceOf.subset hF)
  exact noncompact_univ (EuclideanSpace ℝ (Fin 3))
    (hF' ▸ (IsSeifertSurfaceOf.isCompact_and_isConnected hF).1)

/-- Value, the default again.  A point has no Seifert surface, and its genus is `⊤`: the
boundary of a surface near one of its points is an arc, not a point. -/
theorem subsetGenus_singleton (p : M) : subsetGenus ({p} : Set M) = ⊤ := by
  refine subsetGenus_eq_top_iff.2 fun F hF => ?_
  have hpF : p ∈ F := hF.2.1 rfl
  obtain ⟨q, hqF, hqp, hq⟩ := (hF.2.2.2 p rfl).exists_ne_hasInteriorBoundaryChartAt hpF
  exact (hF.2.2.1 q ⟨hqF, hqp⟩).not_hasInteriorBoundaryChartAt hqF hq

/-! ### Non-examples of Seifert surfaces -/

/-- Non-example.  The flat disc of radius `2` is not a Seifert surface for the unit circle: its
boundary is a larger circle, and near the points of the unit circle it is a plane. -/
theorem not_isSeifertSurfaceOf_unitCircle_disc_two :
    ¬ IsSeifertSurfaceOf Knot.unknot.carrier
      {x : EuclideanSpace ℝ (Fin 3) | x 2 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ 4} := by
  intro h
  have hp : (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) ∈ Knot.unknot.carrier :=
    mem_carrier_unknot_iff.2 (by simp)
  have hflat : HasFlatChartAt 3 2
      {x : EuclideanSpace ℝ (Fin 3) | x 2 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ 4}
      (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) := by
    refine ⟨OpenPartialHomeomorph.ofSet {x : EuclideanSpace ℝ (Fin 3) | x 0 ^ 2 + x 1 ^ 2 < 4}
      (isOpen_lt (by fun_prop) continuous_const), by simp,
      image_source_inter_eq_of_mem_iff _ _ _ fun y hy => ?_⟩
    have hy' : y 0 ^ 2 + y 1 ^ 2 < 4 := hy
    rw [mem_coordPlane_three_two]
    exact ⟨fun hyD => hyD.1, fun hy2 => ⟨hy2, hy'.le⟩⟩
  exact hflat.not_hasInteriorBoundaryChartAt (h.2.1 hp) (h.2.2.2 _ hp)

/-- Non-example.  The flat annulus is not a Seifert surface for its outer boundary circle
alone: the boundary of a Seifert surface for `X` is the whole of `X` and nothing more. -/
theorem not_isSeifertSurfaceOf_outer_circle :
    ¬ IsSeifertSurfaceOf (Set.range (Knot.annulusLink 0))
      {x : EuclideanSpace ℝ (Fin 3) | x 2 = 0 ∧ 1 / 4 ≤ x 0 ^ 2 + x 1 ^ 2 ∧
        x 0 ^ 2 + x 1 ^ 2 ≤ 4} := by
  intro h
  have h2 := subsetGenus_two_circles.1
  rw [← carrier_annulusLink] at h2
  have h3 : Knot.annulusLink 1 0 ∈ Set.range (Knot.annulusLink 0) := by
    rw [IsSeifertSurfaceOf.eq h h2]
    exact Knot.annulusLink.apply_mem_carrier 1 0
  obtain ⟨t, ht⟩ := h3
  exact absurd (Knot.annulusLink.injective ht).1 (by decide)

/-- Non-example.  The empty set is not a Seifert surface for any subset: a surface is not
empty. -/
theorem not_isSeifertSurfaceOf_empty (X : Set M) : ¬ IsSeifertSurfaceOf X (∅ : Set M) := by
  rintro ⟨⟨g, b, hgb⟩, -, -, -⟩
  obtain ⟨x⟩ := hgb.connectedSpace.toNonempty
  exact x.2

/-! ### Two-sided surfaces -/

/-- Property, the tameness of the source.  A closed surface with a bicollar, the image of
`Y × {0}` under an open embedding of `Y × ℝ` into the ambient space for a closed orientable
surface `Y`, is tame: it is a Seifert surface for the empty set. -/
theorem isSeifertSurfaceOf_empty_of_bicollar {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] {c : Y × ℝ → M}
    (hc : Topology.IsOpenEmbedding c) {g : ℕ}
    (hT : Surface.IsOfType (Set.range fun y => c (y, 0)) g 0 0) :
    IsSeifertSurfaceOf (∅ : Set M) (Set.range fun y => c (y, 0)) := by
  refine ⟨⟨g, 0, hT⟩, Set.empty_subset _, ?_, fun p hp => hp.elim⟩
  rintro _ ⟨⟨y, rfl⟩, -⟩
  exact hasFlatChartAt_of_bicollar hc y

end Knot.SubsetGenusSanity
