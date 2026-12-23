/-
Tests for the pleated surfaces with pleating locus an ideal triangulation.
-/
import Canon.Hyperbolic.PleatingLocus
import Canon.Hyperbolic.PleatedSurface.Sanity
import Canon.Lemmas.Hyperbolic.DeckExamples

/-!
# Tests for `Hyperbolic.PleatedSurface`

The group `PSL(2, ℂ)` acts on hyperbolic space through the matrices above its elements,
faithfully, and its image in the isometry group is the group of the Möbius isometries.

A pair of a map and a homomorphism from the fundamental group to `SL(2, ℂ)` that satisfies
`Hyperbolic.IsPleatedSurface` gives a pleated surface, whose homomorphism sends a deck
transformation to the class of the matrix of its class in the fundamental group; conversely a
pleated surface whose homomorphism has this form satisfies `Hyperbolic.IsPleatedSurface`, when
the deck transformations are transitive on the fibres.  The surface under a pleated surface is
path connected, every face is reached, the map determines the homomorphism, and moving the map
by an isometry conjugates the homomorphism.

The ideal triangle carries the pleated surface of its chart, and no pleated surface with a
constant map or with a map that collapses the face.  Two disjoint ideal triangles carry none.
The punctured monogon carries a pleated surface bent by any angle, whose homomorphism sends the
translation by `n` of the cover to the class of the `n`-th power of the bending matrix, and the
homomorphism of a pleated surface on it is never trivial.  The sphere with three punctures
carries the pleated surface of the vertical half-plane, whose homomorphism sends the Möbius
transformation of an integer matrix of the level two group to the class of that matrix.
-/

namespace Hyperbolic

namespace PleatedSurface

open Matrix UpperHalfSpace Geodesic Pleated Pleated.Sanity

universe u

section Isometry

/-- Value. The class of a matrix of `SL(2, ℂ)` acts on hyperbolic space as the matrix does, by
the Poincaré extension of its Möbius transformation. -/
theorem pslIsometry_coe (g : SpecialLinearGroup (Fin 2) ℂ) (q : UpperHalfSpace) :
    pslIsometry (g : ProjectiveSpecialLinearGroup (Fin 2) ℂ) q = g • q :=
  rfl

/-- Property. The group `PSL(2, ℂ)` acts faithfully on hyperbolic space: different classes give
different isometries. -/
theorem pslIsometry_injective : Function.Injective pslIsometry := by
  refine (injective_iff_map_eq_one pslIsometry).2 fun a ha => ?_
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
  have h1 : moebius g = 1 := ha
  exact ((coe_eq_coe_iff 1 g).2 ((moebius_eq_one_iff g).1 h1)).symm

/-- Link. The isometries of hyperbolic space that come from `PSL(2, ℂ)` are those of the group
`Hyperbolic.orientationPreserving` of the Möbius isometries. -/
theorem range_pslIsometry : pslIsometry.range = orientationPreserving := by
  ext φ
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
    exact ⟨g, rfl⟩
  · rintro ⟨g, rfl⟩
    exact ⟨(g : ProjectiveSpecialLinearGroup (Fin 2) ℂ), rfl⟩

end Isometry

section General

variable {S : Type u} [TopologicalSpace S] {F E : Type*} {X : Type*} [TopologicalSpace X]
  {T : Surface.IdealTriangulation S F E} {p : C(X, S)}

/-- The pleated surface of a map `f` and a homomorphism `ρ` from the fundamental group to
`SL(2, ℂ)` that form a pleated surface in the sense of `Hyperbolic.IsPleatedSurface`: its
homomorphism sends a deck transformation to the class of the matrix that `ρ` attaches to the
class `Hyperbolic.deckLoopHom` of the deck transformation in the fundamental group. -/
noncomputable def ofIsPleatedSurface [SimplyConnectedSpace X] {x₀' : X}
    (ρ : FundamentalGroup S (p x₀') →* SpecialLinearGroup (Fin 2) ℂ) (f : X → UpperHalfSpace)
    (h : IsPleatedSurface T p x₀' ρ f) : PleatedSurface T p where
  toFun := f
  holonomy := (QuotientGroup.mk' (Subgroup.center (SpecialLinearGroup (Fin 2) ℂ))).comp
    (ρ.comp (deckLoopHom p x₀'))
  isCoveringMap := h.1
  surjective := h.2.1
  simplyConnectedSpace := h.2.2.1
  edge := h.2.2.2.1
  face := h.2.2.2.2.1
  equivariant := fun D x => apply_deck_of_isPleatedSurface h D x

/-- Link. A map `f` and a homomorphism `ρ` from the fundamental group to `SL(2, ℂ)` that form a
pleated surface in the sense of `Hyperbolic.IsPleatedSurface` give a pleated surface with the
map `f`, whose homomorphism sends a deck transformation `D` to the class of the matrix that `ρ`
attaches to the class of `D` in the fundamental group. -/
theorem exists_of_isPleatedSurface [SimplyConnectedSpace X] {x₀' : X}
    (ρ : FundamentalGroup S (p x₀') →* SpecialLinearGroup (Fin 2) ℂ) (f : X → UpperHalfSpace)
    (h : IsPleatedSurface T p x₀' ρ f) :
    ∃ P : PleatedSurface T p, P.toFun = f ∧ ∀ D, P.holonomy D =
      (ρ (deckLoopHom p x₀' D) : ProjectiveSpecialLinearGroup (Fin 2) ℂ) :=
  ⟨ofIsPleatedSurface ρ f h, rfl, fun _ => rfl⟩

/-- Link. Conversely, when the deck transformations are transitive on the fibres, as for a
universal cover of a surface, the map of a pleated surface and a homomorphism `ρ` from the
fundamental group to `SL(2, ℂ)`, whose matrices on the classes of the deck transformations are
above the homomorphism of the pleated surface, form a pleated surface in the sense of
`Hyperbolic.IsPleatedSurface`. -/
theorem isPleatedSurface_of_coe_eq_holonomy [SimplyConnectedSpace X] (P : PleatedSurface T p)
    {x₀' : X} (ρ : FundamentalGroup S (p x₀') →* SpecialLinearGroup (Fin 2) ℂ)
    (hρ : ∀ D, (ρ (deckLoopHom p x₀' D) : ProjectiveSpecialLinearGroup (Fin 2) ℂ) =
      P.holonomy D)
    (hD : ∀ x y : X, p x = p y → ∃ D : deckTransformations (p : X → S), D.1 x = y) :
    IsPleatedSurface T p x₀' ρ P.toFun :=
  isPleatedSurface_of_apply_deck P.isCoveringMap P.surjective P.edge P.face hD fun D x => by
    rw [P.equivariant D x, ← hρ D]
    rfl

/-- Property. A surface that carries a pleated surface is path connected: the universal cover
is simply connected and its covering map is onto. -/
theorem pathConnectedSpace_of_pleatedSurface (P : PleatedSurface T p) : PathConnectedSpace S :=
  haveI := P.simplyConnectedSpace
  P.surjective.pathConnectedSpace p.continuous

/-- Property. Every face is reached: over a point of the surface off the edges lies a face of
the lifted triangulation that the map sends onto an ideal triangle. -/
theorem exists_isIdealTriangle (P : PleatedSurface T p) (s : S)
    (hs : s ∉ ⋃ e, T.edgeSet e) :
    ∃ x, p x = s ∧ IsIdealTriangle
      (P.toFun '' closure (connectedComponentIn (p ⁻¹' ⋃ e, T.edgeSet e)ᶜ x)) := by
  obtain ⟨x, rfl⟩ := P.surjective s
  exact ⟨x, rfl, (P.face x hs).2⟩

/-- Property. The equivariance through matrices: every matrix of `SL(2, ℂ)` above the class
that the homomorphism attaches to a deck transformation `D` moves the image of a point `x` to
the image of `D x`. -/
theorem toFun_deck_eq_smul (P : PleatedSurface T p) (D : deckTransformations (p : X → S))
    (g : SpecialLinearGroup (Fin 2) ℂ)
    (hg : (g : ProjectiveSpecialLinearGroup (Fin 2) ℂ) = P.holonomy D) (x : X) :
    P.toFun (D.1 x) = g • P.toFun x := by
  rw [P.equivariant D x, ← hg]
  rfl

/-- Property. The homomorphism of a pleated surface takes its values in the Möbius isometries
of hyperbolic space, the group `Hyperbolic.orientationPreserving`: the isometry attached to a
deck transformation is the Poincaré extension of a Möbius transformation. -/
theorem pslIsometry_holonomy_mem (P : PleatedSurface T p)
    (D : deckTransformations (p : X → S)) :
    pslIsometry (P.holonomy D) ∈ orientationPreserving := by
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (P.holonomy D)
  exact ⟨g, by rw [← hg]; rfl⟩

/-- Property. The deck transformations act by isometries on the image: the images of two points
are as far apart in hyperbolic space as the images of their translates by a deck
transformation. -/
theorem dist_toFun_deck (P : PleatedSurface T p) (D : deckTransformations (p : X → S))
    (x y : X) :
    dist (P.toFun (D.1 x)) (P.toFun (D.1 y)) = dist (P.toFun x) (P.toFun y) := by
  rw [P.equivariant D x, P.equivariant D y]
  exact (pslIsometry (P.holonomy D)).dist_eq _ _

/-- Property. The map determines the homomorphism: two pleated surfaces with the same map, with
pleating locus a triangulation that has a face, have the same homomorphism. -/
theorem holonomy_eq_of_toFun_eq (P P' : PleatedSurface T p) (h : P'.toFun = P.toFun)
    (x₁ : X) (hx₁ : p x₁ ∉ ⋃ e, T.edgeSet e) : P'.holonomy = P.holonomy := by
  refine MonoidHom.ext fun D => ?_
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (P.holonomy D)
  obtain ⟨g', hg'⟩ := QuotientGroup.mk_surjective (P'.holonomy D)
  have key : ∀ q ∈ P.toFun '' closure (connectedComponentIn (p ⁻¹' ⋃ e, T.edgeSet e)ᶜ x₁),
      g • q = g' • q := by
    rintro q ⟨x, -, rfl⟩
    rw [← toFun_deck_eq_smul P D g hg x, ← h, ← toFun_deck_eq_smul P' D g' hg' x]
  rw [← hg, ← hg']
  exact ((coe_eq_coe_iff g g').2 (eq_or_eq_neg_of_smul_eq (P.face x₁ hx₁).2 key)).symm

/-- Property. Moving a pleated surface by an isometry of hyperbolic space gives a pleated
surface, whose homomorphism is conjugated by the isometry: the position in hyperbolic space
does not matter. -/
theorem exists_toFun_eq_smul (P : PleatedSurface T p) (g : SpecialLinearGroup (Fin 2) ℂ) :
    ∃ P' : PleatedSurface T p, (∀ x, P'.toFun x = g • P.toFun x) ∧
      ∀ D, P'.holonomy D = (g : ProjectiveSpecialLinearGroup (Fin 2) ℂ) * P.holonomy D *
        (g : ProjectiveSpecialLinearGroup (Fin 2) ℂ)⁻¹ := by
  refine ⟨{ toFun := fun x => g • P.toFun x
            holonomy := (MulAut.conj
              (g : ProjectiveSpecialLinearGroup (Fin 2) ℂ)).toMonoidHom.comp P.holonomy
            isCoveringMap := P.isCoveringMap
            surjective := P.surjective
            simplyConnectedSpace := P.simplyConnectedSpace
            edge := fun e x hx =>
              ⟨(moebius g).toHomeomorph.isEmbedding.comp (P.edge e x hx).1, ?_⟩
            face := fun x hx =>
              ⟨(moebius g).toHomeomorph.isEmbedding.comp (P.face x hx).1, ?_⟩
            equivariant := fun D x => ?_ }, fun _ => rfl, fun _ => rfl⟩
  · rw [← Set.image_image (fun q : UpperHalfSpace => g • q) P.toFun]
    exact isGeodesicLine_image_smul g (P.edge e x hx).2
  · rw [← Set.image_image (fun q : UpperHalfSpace => g • q) P.toFun]
    exact isIdealTriangle_image_smul g (P.face x hx).2
  · show g • P.toFun (D.1 x) = pslIsometry ((g : ProjectiveSpecialLinearGroup (Fin 2) ℂ) *
      P.holonomy D * (g : ProjectiveSpecialLinearGroup (Fin 2) ℂ)⁻¹) (g • P.toFun x)
    rw [map_mul, map_mul, map_inv, P.equivariant D x]
    have e : (pslIsometry (g : ProjectiveSpecialLinearGroup (Fin 2) ℂ))⁻¹ (g • P.toFun x) =
        P.toFun x :=
      (pslIsometry (g : ProjectiveSpecialLinearGroup (Fin 2) ℂ)).symm_apply_apply (P.toFun x)
    show _ = pslIsometry (g : ProjectiveSpecialLinearGroup (Fin 2) ℂ) (pslIsometry (P.holonomy D)
      ((pslIsometry (g : ProjectiveSpecialLinearGroup (Fin 2) ℂ))⁻¹ (g • P.toFun x)))
    rw [e]
    rfl

end General

section Triangle

/-- Example. The ideal triangle, triangulated by itself and covered by itself, carries a pleated
surface whose map is the chart `triangleChart` onto the ideal triangle with vertices `0`, `1`,
`∞` of hyperbolic space. -/
theorem exists_toFun_eq_triangleChart :
    ∃ P : PleatedSurface Surface.IdealTriangulation.triangle
      (ContinuousMap.id Surface.idealTriangle), P.toFun = triangleChart := by
  have := simplyConnectedSpace_idealTriangle
  exact ⟨ofIsPleatedSurface 1 triangleChart
    (isPleatedSurface_triangle ⟨_, barycentre_mem_idealTriangle⟩), rfl⟩

/-- Non-example. The map of a pleated surface on the ideal triangle is not constant: a constant
map collapses the edges to points, which are not geodesic lines. -/
theorem toFun_ne_const
    (P : PleatedSurface Surface.IdealTriangulation.triangle
      (ContinuousMap.id Surface.idealTriangle)) (q : UpperHalfSpace) :
    P.toFun ≠ fun _ => q := by
  intro h
  obtain ⟨x, hx⟩ := Surface.IdealTriangulation.triangle.edgeSet_nonempty 0
  have h1 := (P.edge 0 x hx).2
  have h2 : (fun _ : Surface.idealTriangle => q) ''
      connectedComponentIn ((ContinuousMap.id Surface.idealTriangle) ⁻¹'
        Surface.IdealTriangulation.triangle.edgeSet 0) x = {q} := by
    apply Set.Nonempty.image_const
    exact ⟨x, mem_connectedComponentIn hx⟩
  rw [h, h2] at h1
  exact not_isGeodesicLine_singleton q h1

/-- Non-example. The map of a pleated surface on the ideal triangle is not the map that agrees
with the chart `triangleChart` on the three sides and is constant in the interior: this map
sends the edges onto geodesic lines, but not the face onto an ideal triangle. -/
theorem toFun_ne_collapsedChart
    (T : Surface.IdealTriangulation Surface.idealTriangle Unit (Fin 3))
    (hface : ∀ x, T.faceMap () x = x) (hside : ∀ k, T.side () k = k)
    (P : PleatedSurface T (ContinuousMap.id Surface.idealTriangle)) (q : UpperHalfSpace) :
    P.toFun ≠ collapsedChart q := by
  intro h
  obtain ⟨a, b, hab, ha, hb⟩ := exists_ne_coord_ne_zero
  have hmem : ∀ c : Surface.idealTriangle, (∀ i, c.1 i ≠ 0) →
      c ∈ ((ContinuousMap.id Surface.idealTriangle) ⁻¹' ⋃ e, T.edgeSet e)ᶜ := by
    intro c hc
    show c ∈ (⋃ e, T.edgeSet e)ᶜ
    rw [compl_iUnion_edgeSet_of_faceMap_eq T hface hside]
    exact hc
  have hcl : closure (connectedComponentIn
      ((ContinuousMap.id Surface.idealTriangle) ⁻¹' ⋃ e, T.edgeSet e)ᶜ a) = Set.univ :=
    closure_connectedComponentIn_compl_edges T hface hside a (hmem a ha)
  have hinj := (P.face a (hmem a ha)).1.injective
  have h1 := @hinj ⟨a, by rw [hcl]; trivial⟩ ⟨b, by rw [hcl]; trivial⟩
    (by
      show P.toFun a = P.toFun b
      rw [h, collapsedChart_of_coord_ne_zero q ha, collapsedChart_of_coord_ne_zero q hb])
  exact hab (congrArg Subtype.val h1)

/-- Non-example. Two disjoint ideal triangles, each triangulated by itself, carry no pleated
surface on any cover: a simply connected space covers only one of them. -/
theorem isEmpty_twoTriangles {X : Type*} [TopologicalSpace X]
    (p : C(X, Surface.IdealRealization Surface.IdealTriangulation.twoSide)) :
    IsEmpty (PleatedSurface Surface.IdealTriangulation.twoTriangles p) :=
  ⟨fun P => by
    have hpc := pathConnectedSpace_of_pleatedSurface P
    obtain ⟨a, -⟩ := Surface.IdealTriangulation.triangle.edgeSet_nonempty 0
    have hc := PreconnectedSpace.constant
      (inferInstance :
        PreconnectedSpace (Surface.IdealRealization Surface.IdealTriangulation.twoSide))
      Surface.IdealTriangulation.continuous_twoIndex
      (x := Surface.IdealTriangulation.twoTriangles.faceMap 0 a)
      (y := Surface.IdealTriangulation.twoTriangles.faceMap 1 a)
    rw [Surface.IdealTriangulation.twoIndex_faceMap,
      Surface.IdealTriangulation.twoIndex_faceMap] at hc
    exact absurd hc (by decide)⟩

end Triangle

section Monogon

attribute [local instance] simplyConnectedSpace_fan

/-- Example. The punctured monogon, covered by the fan of the ideal triangles with vertices `n`,
`n + 1`, `∞`, carries for every complex number `u` of modulus `1` a pleated surface bent by the
angle of `u²` along the lifts of the interior edge: its map is the developing map `fanDev` of
the matrix `bendMatrix u`, which acts by `z ↦ u² z + 1`, and its homomorphism sends the
translation by `n` of the fan to the class of the `n`-th power of this matrix. -/
theorem exists_toFun_eq_fanDev (u : ℂ) (hu : Complex.normSq u = 1) :
    ∃ P : PleatedSurface monogonTriangulation fanProj,
      P.toFun = fanDev (bendMatrix u hu) ∧ ∀ n : ℤ, P.holonomy (fanShiftDeck n) =
        ((bendMatrix u hu ^ n : SpecialLinearGroup (Fin 2) ℂ) :
          ProjectiveSpecialLinearGroup (Fin 2) ℂ) :=
  ⟨ofIsPleatedSurface _ _ (isPleatedSurface_monogon u hu), rfl, fun n =>
    congrArg (fun g : SpecialLinearGroup (Fin 2) ℂ =>
      (g : ProjectiveSpecialLinearGroup (Fin 2) ℂ)) (monogonHolonomy_deckLoopHom _ n)⟩

/-- Value. The developing map fixes the homomorphism: every pleated surface on the punctured
monogon whose map is the developing map of the matrix `bendMatrix u` sends the translation by
`n` of the fan to the class of the `n`-th power of this matrix, not of its inverse. -/
theorem holonomy_fanShiftDeck_of_toFun_eq (u : ℂ) (hu : Complex.normSq u = 1)
    (P : PleatedSurface monogonTriangulation fanProj)
    (h : P.toFun = fanDev (bendMatrix u hu)) (n : ℤ) :
    P.holonomy (fanShiftDeck n) =
      ((bendMatrix u hu ^ n : SpecialLinearGroup (Fin 2) ℂ) :
        ProjectiveSpecialLinearGroup (Fin 2) ℂ) := by
  obtain ⟨P₀, h₀, hn⟩ := exists_toFun_eq_fanDev u hu
  rw [holonomy_eq_of_toFun_eq P₀ P (h.trans h₀.symm) fanBase fanBase_mem_compl_edges]
  exact hn n

/-- Non-example. The homomorphism of a pleated surface on the punctured monogon is never
trivial: a face of the lifted triangulation contains two points of one fibre, which an
equivariant map for the trivial homomorphism would identify. -/
theorem holonomy_ne_one (P : PleatedSurface monogonTriangulation fanProj) :
    P.holonomy ≠ 1 := by
  intro h
  obtain ⟨q₁, q₂, hne, hq, h₁, h₂⟩ := exists_ne_mem_closure_face_fanProj_eq
  obtain ⟨n, hn⟩ := fanProj_eq_iff.mp hq
  have h3 : P.toFun q₁ = P.toFun q₂ := by
    have h4 := P.equivariant (fanShiftDeck n) q₂
    rw [h, MonoidHom.one_apply, map_one] at h4
    rw [← hn]
    exact h4
  have hinj := (P.face fanBase fanBase_mem_compl_edges).1.injective
  exact hne (congrArg Subtype.val (@hinj ⟨q₁, h₁⟩ ⟨q₂, h₂⟩ h3))

/-- Value. The homomorphisms of the pleated surfaces on the punctured monogon take, on the
translation by `1` of the fan, the classes of matrices of every trace between `-2` and `2`. -/
theorem exists_trace_eq (c : ℝ) (hc : |c| ≤ 2) :
    ∃ (P : PleatedSurface monogonTriangulation fanProj) (g : SpecialLinearGroup (Fin 2) ℂ),
      (g : ProjectiveSpecialLinearGroup (Fin 2) ℂ) = P.holonomy (fanShiftDeck 1) ∧
        Matrix.trace g.1 = c := by
  have hc2 : 0 ≤ 1 - (c / 2) ^ 2 := by
    rw [abs_le] at hc
    nlinarith
  have hu : Complex.normSq (⟨c / 2, √(1 - (c / 2) ^ 2)⟩ : ℂ) = 1 := by
    rw [Complex.normSq_mk, Real.mul_self_sqrt hc2]
    ring
  obtain ⟨P, -, hn⟩ := exists_toFun_eq_fanDev _ hu
  refine ⟨P, bendMatrix _ hu, ?_, ?_⟩
  · rw [hn 1, zpow_one]
  · rw [trace_bendMatrix]
    push_cast
    ring

end Monogon

section Sphere

open scoped MatrixGroups

/-- Example. The sphere with three punctures, covered by the upper half-plane, carries a pleated
surface without bending: its map is the inclusion `verticalPlane` of the upper half-plane as the
vertical half-plane over the real axis, and its homomorphism sends the Möbius transformation of
an integer matrix of the level two group, a deck transformation of the cover, to the class of
that matrix.  The deck transformations do not commute here. -/
theorem exists_toFun_eq_verticalPlane :
    ∃ P : PleatedSurface sphereTriangulation sphereProj,
      P.toFun = verticalPlane ∧ ∀ γ : FareySet.Modular.sanov, P.holonomy (sanovDeck γ) =
        ((SpecialLinearGroup.map (Int.castRingHom ℂ) (γ : SL(2, ℤ)) :
          SpecialLinearGroup (Fin 2) ℂ) : ProjectiveSpecialLinearGroup (Fin 2) ℂ) :=
  ⟨ofIsPleatedSurface sphereHolonomy verticalPlane isPleatedSurface_sphere, rfl, fun γ =>
    congrArg (fun g : SpecialLinearGroup (Fin 2) ℂ =>
      (g : ProjectiveSpecialLinearGroup (Fin 2) ℂ)) (sphereHolonomy_deckLoopHom γ)⟩

end Sphere

end PleatedSurface

end Hyperbolic
