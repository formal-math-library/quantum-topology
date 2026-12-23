/-
Tests for pleated surfaces and for characters realizing an ideal triangulation.
-/
import Canon.Hyperbolic.PleatedSurface
import Canon.Lemmas.Hyperbolic.PleatedSurface
import Canon.Lemmas.Hyperbolic.PleatedExamples
import Canon.Surface.IdealTriangulation.Witnesses.Triangle

/-!
# Tests for `Hyperbolic.IsPleatedSurface` and `Hyperbolic.RealizesIdealTriangulation`

The classes of `Hyperbolic.deckClass` compose as a left action, do not depend on the paths
chosen on a simply connected cover, and are natural in the cover.  Pleated surfaces are stable
under conjugation of the homomorphism together with the map, and under twisting the homomorphism
by signs, so that a realizing character may be multiplied by a homomorphism to `±1`; conversely
the map determines the homomorphism up to signs.  The universal cover and its base point are
immaterial: a pleated surface moves along the homeomorphism between two universal covers, and a
character realizes a triangulation if and only if one of its homomorphisms carries a pleated
surface on a universal cover fixed in advance.  The ideal triangle, triangulated and covered by
itself, is a pleated surface with the chart `triangleChart`; constant maps are not, nor is the
chart with two values exchanged, which is bijective but not continuous.  A surface
that carries a pleated surface is path connected and none of its faces is left out: two disjoint
ideal triangles carry no pleated surface, and no function realizes their triangulation.

The punctured monogon, one ideal triangle with two sides glued, has infinite cyclic fundamental
group; its universal cover is a fan of ideal triangles, and for every unit complex number `u` it
carries a pleated surface bent by the angle of `u²` along the lifts of the interior edge, whose
homomorphism is not trivial.  The characters of these homomorphisms realize the triangulation and
take every value between `-2` and `2`.  The trivial homomorphism carries no pleated surface on
any universal cover, yet its character, the constant function `2`, realizes the triangulation:
it is also the character of the homomorphism of the flat pleated surface.

The sphere with three punctures, two ideal triangles glued along their three sides, has no
boundary edge and its fundamental group is not commutative.  It is the quotient of the upper
half-plane by a group of integer matrices, and the inclusion of the upper half-plane as the
vertical half-plane over the real axis is a pleated surface without bending whose homomorphism
sends the class that moves a point to another point of its fibre to the integer matrix that does
so; this homomorphism is injective, and its character takes the values `2`, `6` and `-2`.  For
the trivial homomorphism the same map is not a pleated surface.
-/

namespace Hyperbolic

namespace Pleated

namespace Sanity

open Matrix UpperHalfSpace Geodesic ComplexConjugate

universe u

variable {S : Type u} [TopologicalSpace S] {F E : Type*} {X : Type*} [TopologicalSpace X]
  {X' : Type*} [TopologicalSpace X']

/-- Law. The classes of `Hyperbolic.deckClass` compose: the class moving `y` to `z` times the
class moving `x` to `y` is the class moving `x` to `z`. -/
theorem deckClass_mul (p : C(X, S)) {x₀' x y z : X} {x₀ : S} (h₀ : p x₀' = x₀) (a : Path x₀' x)
    (b : Path x₀' y) (c : Path x₀' z) (hxy : p x = p y) (hyz : p y = p z) :
    deckClass p h₀ b c hyz * deckClass p h₀ a b hxy = deckClass p h₀ a c (hxy.trans hyz) := by
  subst h₀
  exact fromPath_trans_symm_mul _ _ _ hxy hyz

/-- Law. The class moving a point to itself is trivial. -/
theorem deckClass_self (p : C(X, S)) {x₀' x : X} {x₀ : S} (h₀ : p x₀' = x₀) (a : Path x₀' x) :
    deckClass p h₀ a a rfl = 1 := by
  have h := deckClass_mul p h₀ a a a rfl rfl
  exact mul_eq_right.mp h

/-- Choice. On a simply connected space the class of `Hyperbolic.deckClass` does not depend on
the two paths, only on their end points. -/
theorem deckClass_congr [SimplyConnectedSpace X] (p : C(X, S)) {x₀' x y : X} {x₀ : S}
    (h₀ : p x₀' = x₀) (a a' : Path x₀' x) (b b' : Path x₀' y) (h : p x = p y) :
    deckClass p h₀ a b h = deckClass p h₀ a' b' h := by
  have e1 : Path.Homotopic a a' := SimplyConnectedSpace.paths_homotopic a a'
  have e2 : Path.Homotopic b b' := SimplyConnectedSpace.paths_homotopic b b'
  subst h₀
  unfold deckClass
  congr 1
  rw [Path.Homotopic.Quotient.eq]
  exact Path.Homotopic.hcomp ((e1.map p).pathCast _ _) ((e2.map p).symm₂.pathCast _ _)

/-- Property. Conjugating the homomorphism by a matrix `g` and moving the map by `g` gives again
a pleated surface: the notion does not depend on the position in hyperbolic space. -/
theorem isPleatedSurface_conj (T : Surface.IdealTriangulation S F E) (p : C(X, S)) (x₀' : X)
    {x₀ : S} (ρ : FundamentalGroup S x₀ →* SpecialLinearGroup (Fin 2) ℂ) (f : X → UpperHalfSpace)
    (g : SpecialLinearGroup (Fin 2) ℂ) (h : IsPleatedSurface T p x₀' ρ f) :
    IsPleatedSurface T p x₀' ((MulAut.conj g).toMonoidHom.comp ρ) (fun x => g • f x) := by
  obtain ⟨hcov, hsurj, hsc, hedge, hface, h₀, heq⟩ := h
  have hg : Topology.IsEmbedding (fun q : UpperHalfSpace => g • q) :=
    (isometry_smul UpperHalfSpace g).isEmbedding
  refine ⟨hcov, hsurj, hsc, fun e x hx => ?_, fun x hx => ?_, h₀, fun x y a b hxy => ?_⟩
  · obtain ⟨h1, h2⟩ := hedge e x hx
    refine ⟨hg.comp h1, ?_⟩
    have h3 := isGeodesicLine_image_smul g h2
    rwa [Set.image_image] at h3
  · obtain ⟨h1, h2⟩ := hface x hx
    refine ⟨hg.comp h1, ?_⟩
    have h3 := isIdealTriangle_image_smul g h2
    rwa [Set.image_image] at h3
  · show g • f y = (g * ρ (deckClass p h₀ a b hxy) * g⁻¹) • g • f x
    rw [heq x y a b hxy, smul_smul, smul_smul, inv_mul_cancel_right]

/-- Property. The homomorphism of a pleated surface is determined by its map, up to sign: two
homomorphisms that make the same map a pleated surface, with pleating locus a triangulation that
has a face, have the same image in `PSL(2, ℂ)`. -/
theorem eq_or_eq_neg_of_isPleatedSurface (T : Surface.IdealTriangulation S F E) (p : C(X, S))
    (x₀' : X) {x₀ : S} (ρ ρ' : FundamentalGroup S x₀ →* SpecialLinearGroup (Fin 2) ℂ)
    (f : X → UpperHalfSpace) (h : IsPleatedSurface T p x₀' ρ f)
    (h' : IsPleatedSurface T p x₀' ρ' f) (x₁ : X) (hx₁ : x₁ ∉ p ⁻¹' ⋃ e, T.edgeSet e)
    (γ : FundamentalGroup S x₀) : ρ' γ = ρ γ ∨ ρ' γ = -ρ γ := by
  obtain ⟨hcov, -, hsc, -, hface, h₀, heq⟩ := h
  obtain ⟨-, -, -, -, -, h₀', heq'⟩ := h'
  subst h₀
  refine eq_or_eq_neg_of_smul_eq (hface x₁ hx₁).2 ?_
  rintro _ ⟨x, -, rfl⟩
  obtain ⟨y, b, hxy, hγ⟩ := exists_path_fromPath_eq p hcov (PathConnectedSpace.somePath x₀' x) γ
  have e : deckClass p rfl (PathConnectedSpace.somePath x₀' x) b hxy = γ := hγ
  rw [← e, ← heq x y _ b hxy, ← heq' x y _ b hxy]

/-- Property. Twisting the homomorphism by a homomorphism to the signs `±1` gives again a
pleated surface with the same map: only the image of the homomorphism in `PSL(2, ℂ)` matters. -/
theorem isPleatedSurface_signTwist (T : Surface.IdealTriangulation S F E) (p : C(X, S))
    (x₀' : X) {x₀ : S} (ρ : FundamentalGroup S x₀ →* SpecialLinearGroup (Fin 2) ℂ)
    (f : X → UpperHalfSpace) (ε : FundamentalGroup S x₀ →* ℤˣ)
    (h : IsPleatedSurface T p x₀' ρ f) : IsPleatedSurface T p x₀' (signTwist ε ρ) f := by
  obtain ⟨hcov, hsurj, hsc, hedge, hface, h₀, heq⟩ := h
  refine ⟨hcov, hsurj, hsc, hedge, hface, h₀, fun x y a b hxy => ?_⟩
  rw [signTwist_apply, mul_smul, signSL_smul]
  exact heq x y a b hxy

/-- Property. If a character realizes an ideal triangulation, then so does its product with any
homomorphism to the signs `±1`: the notion depends only on the image of the character in the
character variety of `PSL(2, ℂ)`. -/
theorem realizes_sign_mul (T : Surface.IdealTriangulation S F E) {x₀ : S}
    (r : FundamentalGroup S x₀ → ℂ) (ε : FundamentalGroup S x₀ →* ℤˣ)
    (h : RealizesIdealTriangulation T r) :
    RealizesIdealTriangulation T (fun γ => ((ε γ : ℤ) : ℂ) * r γ) := by
  obtain ⟨ρ, rfl, X, _, p, x₀', f, hf⟩ := h
  exact ⟨signTwist ε ρ, funext fun γ => character_signTwist ε ρ γ, X, _, p, x₀', f,
    isPleatedSurface_signTwist T p x₀' ρ f ε hf⟩

/-- Property. A function that realizes an ideal triangulation is an `SL(2, ℂ)`-character of the
fundamental group. -/
theorem realizes_mem_characterSet (T : Surface.IdealTriangulation S F E) {x₀ : S}
    (r : FundamentalGroup S x₀ → ℂ) (h : RealizesIdealTriangulation T r) :
    r ∈ CharacterVariety.characterSet (FundamentalGroup S x₀) := by
  obtain ⟨ρ, rfl, -⟩ := h
  exact ⟨ρ, rfl⟩

/-- Value. A function that realizes an ideal triangulation takes the value `2` at the neutral
element. -/
theorem realizes_apply_one (T : Surface.IdealTriangulation S F E) {x₀ : S}
    (r : FundamentalGroup S x₀ → ℂ) (h : RealizesIdealTriangulation T r) : r 1 = 2 := by
  obtain ⟨ρ, rfl, -⟩ := h
  show Matrix.trace (ρ 1).1 = 2
  rw [map_one, Matrix.SpecialLinearGroup.coe_one, Matrix.trace_one]
  simp

/-- Non-example. The zero function realizes no ideal triangulation. -/
theorem not_realizes_zero (T : Surface.IdealTriangulation S F E) {x₀ : S} :
    ¬ RealizesIdealTriangulation T (fun _ : FundamentalGroup S x₀ => (0 : ℂ)) := by
  intro h
  have h1 := realizes_apply_one T _ h
  norm_num at h1

/-- Example. The ideal triangle, triangulated by itself and covered by itself, with the chart
`triangleChart` onto the ideal triangle with vertices `0`, `1`, `∞` of hyperbolic space and the
trivial homomorphism, is a pleated surface. -/
theorem isPleatedSurface_triangle (x₀ : Surface.idealTriangle) :
    IsPleatedSurface Surface.IdealTriangulation.triangle
      (ContinuousMap.id Surface.idealTriangle) x₀
      (1 : FundamentalGroup Surface.idealTriangle x₀ →* SpecialLinearGroup (Fin 2) ℂ)
      triangleChart := by
  refine ⟨isCoveringMap_id _, Function.surjective_id, simplyConnectedSpace_idealTriangle,
    fun e x hx => ?_, fun x hx => ?_, rfl, fun x y a b h => ?_⟩
  · exact triangleChart_edge _ Surface.IdealTriangulation.triangle_faceMap
      Surface.IdealTriangulation.triangle_side e x hx
  · exact triangleChart_face _ Surface.IdealTriangulation.triangle_faceMap
      Surface.IdealTriangulation.triangle_side x hx
  · have hxy : x = y := h
    subst hxy
    simp

/-- Example. The constant function `2`, the character of the trivial homomorphism, realizes the
triangulation of the ideal triangle by itself. -/
theorem realizes_triangle (x₀ : Surface.idealTriangle) :
    RealizesIdealTriangulation Surface.IdealTriangulation.triangle
      (fun _ : FundamentalGroup Surface.idealTriangle x₀ => (2 : ℂ)) := by
  refine ⟨1, funext fun γ => ?_, _, _, ContinuousMap.id _, x₀, triangleChart,
    isPleatedSurface_triangle x₀⟩
  show Matrix.trace (1 : SpecialLinearGroup (Fin 2) ℂ).1 = 2
  rw [Matrix.SpecialLinearGroup.coe_one, Matrix.trace_one]
  simp

/-- Non-example. A constant map is not a pleated surface on the ideal triangle: it collapses the
edges to points, which are not geodesic lines. -/
theorem not_isPleatedSurface_const (x₀ : Surface.idealTriangle) (q : UpperHalfSpace) :
    ¬ IsPleatedSurface Surface.IdealTriangulation.triangle
      (ContinuousMap.id Surface.idealTriangle) x₀
      (1 : FundamentalGroup Surface.idealTriangle x₀ →* SpecialLinearGroup (Fin 2) ℂ)
      (fun _ => q) := by
  rintro ⟨-, -, -, hedge, -⟩
  obtain ⟨x, hx⟩ := Surface.IdealTriangulation.triangle.edgeSet_nonempty 0
  have h1 := (hedge 0 x hx).2
  have h2 : (fun _ : Surface.idealTriangle => q) ''
      connectedComponentIn ((ContinuousMap.id Surface.idealTriangle) ⁻¹'
        Surface.IdealTriangulation.triangle.edgeSet 0) x = {q} := by
    apply Set.Nonempty.image_const
    exact ⟨x, mem_connectedComponentIn hx⟩
  rw [h2] at h1
  exact not_isGeodesicLine_singleton q h1

/-- Property. The base point of the cover of a pleated surface lies over the base point of the
fundamental group. -/
theorem apply_basePoint (T : Surface.IdealTriangulation S F E) (p : C(X, S)) (x₀' : X) {x₀ : S}
    (ρ : FundamentalGroup S x₀ →* SpecialLinearGroup (Fin 2) ℂ) (f : X → UpperHalfSpace)
    (h : IsPleatedSurface T p x₀' ρ f) : p x₀' = x₀ := by
  obtain ⟨-, -, -, -, -, h₀, -⟩ := h
  exact h₀

/-- Property. On the ideal triangle covered by itself, the base point of a pleated surface is
the base point of the fundamental group. -/
theorem basePoint_eq_of_isPleatedSurface_triangle
    (T : Surface.IdealTriangulation Surface.idealTriangle Unit (Fin 3))
    (x₀' x₀ : Surface.idealTriangle)
    (ρ : FundamentalGroup Surface.idealTriangle x₀ →* SpecialLinearGroup (Fin 2) ℂ)
    (f : Surface.idealTriangle → UpperHalfSpace)
    (h : IsPleatedSurface T (ContinuousMap.id Surface.idealTriangle) x₀' ρ f) : x₀' = x₀ :=
  apply_basePoint T _ x₀' ρ f h

/-- Non-example. On the ideal triangle triangulated and covered by itself, the map that agrees
with the chart `triangleChart` on the three sides and is constant in the interior is not a
pleated surface: it sends the edges onto geodesic lines, but not the face onto an ideal
triangle. -/
theorem not_isPleatedSurface_collapsedChart
    (T : Surface.IdealTriangulation Surface.idealTriangle Unit (Fin 3))
    (hface : ∀ x, T.faceMap () x = x) (hside : ∀ k, T.side () k = k)
    (x₀ : Surface.idealTriangle) (q : UpperHalfSpace) :
    ¬ IsPleatedSurface T (ContinuousMap.id Surface.idealTriangle) x₀
      (1 : FundamentalGroup Surface.idealTriangle x₀ →* SpecialLinearGroup (Fin 2) ℂ)
      (collapsedChart q) := by
  rintro ⟨-, -, -, -, hf, -⟩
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
  have hinj := (hf a (hmem a ha)).1.injective
  have h1 := @hinj ⟨a, by rw [hcl]; trivial⟩ ⟨b, by rw [hcl]; trivial⟩
    (by
      show collapsedChart q a = collapsedChart q b
      rw [collapsedChart_of_coord_ne_zero q ha, collapsedChart_of_coord_ne_zero q hb])
  exact hab (congrArg Subtype.val h1)

open Classical in
/-- Non-example. On the ideal triangle triangulated and covered by itself, the chart with the
images of two interior points exchanged is not a pleated surface: it maps the triangle
bijectively onto an ideal triangle, but not continuously. -/
theorem not_isPleatedSurface_swappedChart
    (T : Surface.IdealTriangulation Surface.idealTriangle Unit (Fin 3))
    (hface : ∀ x, T.faceMap () x = x) (hside : ∀ k, T.side () k = k)
    (x₀ a b : Surface.idealTriangle) (hab : a ≠ b) (ha : ∀ i, a.1 i ≠ 0) :
    ¬ IsPleatedSurface T (ContinuousMap.id Surface.idealTriangle) x₀
      (1 : FundamentalGroup Surface.idealTriangle x₀ →* SpecialLinearGroup (Fin 2) ℂ)
      (triangleChart ∘ Equiv.swap a b) := by
  rintro ⟨-, -, -, -, hf, -⟩
  have hmem : a ∈ ((ContinuousMap.id Surface.idealTriangle) ⁻¹' ⋃ e, T.edgeSet e)ᶜ := by
    show a ∈ (⋃ e, T.edgeSet e)ᶜ
    rw [compl_iUnion_edgeSet_of_faceMap_eq T hface hside]
    exact ha
  have hcl : closure (connectedComponentIn
      ((ContinuousMap.id Surface.idealTriangle) ⁻¹' ⋃ e, T.edgeSet e)ᶜ a) = Set.univ :=
    closure_connectedComponentIn_compl_edges T hface hside a hmem
  have hc := (hf a hmem).1.continuous
  rw [← continuousOn_iff_continuous_domRestrict, hcl, continuousOn_univ] at hc
  have hs : Continuous (Equiv.swap a b) := isEmbedding_triangleChart.continuous_iff.2 hc
  have hopen : IsOpen ({a} : Set Surface.idealTriangle) := by
    have he : ({a} : Set Surface.idealTriangle) =
        {x | Equiv.swap a b x ≠ x} ∩ {b}ᶜ := by
      ext x
      simp only [Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_compl_iff]
      refine ⟨fun h => ?_, fun h => by_contra fun hxa =>
        h.1 (Equiv.swap_apply_of_ne_of_ne hxa h.2)⟩
      subst h
      exact ⟨by rw [Equiv.swap_apply_left]; exact hab.symm, hab⟩
    rw [he]
    exact (isClosed_eq hs continuous_id).isOpen_compl.inter isClosed_singleton.isOpen_compl
  have := simplyConnectedSpace_idealTriangle
  have huniv := IsClopen.eq_univ
    (show IsClopen ({a} : Set Surface.idealTriangle) from ⟨isClosed_singleton, hopen⟩)
    (Set.singleton_nonempty a)
  exact hab (Set.mem_singleton_iff.1 (huniv ▸ Set.mem_univ b)).symm

/-- Property. A surface that carries a pleated surface is path connected: the universal cover is
simply connected and its covering map is onto. -/
theorem pathConnectedSpace_of_isPleatedSurface (T : Surface.IdealTriangulation S F E)
    (p : C(X, S)) (x₀' : X) {x₀ : S}
    (ρ : FundamentalGroup S x₀ →* SpecialLinearGroup (Fin 2) ℂ) (f : X → UpperHalfSpace)
    (h : IsPleatedSurface T p x₀' ρ f) : PathConnectedSpace S := by
  obtain ⟨-, hsurj, hsc, -⟩ := h
  exact hsurj.pathConnectedSpace p.continuous

/-- Property. A pleated surface leaves no face of the triangulation out: over every point of the
surface off the edges lies a face of the lifted triangulation, and the map sends it onto an ideal
triangle. -/
theorem exists_isIdealTriangle_of_isPleatedSurface (T : Surface.IdealTriangulation S F E)
    (p : C(X, S)) (x₀' : X) {x₀ : S}
    (ρ : FundamentalGroup S x₀ →* SpecialLinearGroup (Fin 2) ℂ) (f : X → UpperHalfSpace)
    (h : IsPleatedSurface T p x₀' ρ f) (s : S) (hs : s ∉ ⋃ e, T.edgeSet e) :
    ∃ x, p x = s ∧
      IsIdealTriangle (f '' closure (connectedComponentIn (p ⁻¹' ⋃ e, T.edgeSet e)ᶜ x)) := by
  obtain ⟨-, hsurj, -, -, hface, -⟩ := h
  obtain ⟨x, rfl⟩ := hsurj s
  exact ⟨x, rfl, (hface x hs).2⟩

/-- Property. Only a path connected surface has a character that realizes an ideal
triangulation. -/
theorem pathConnectedSpace_of_realizes (T : Surface.IdealTriangulation S F E) {x₀ : S}
    (r : FundamentalGroup S x₀ → ℂ) (h : RealizesIdealTriangulation T r) :
    PathConnectedSpace S := by
  obtain ⟨ρ, -, X, _, p, x₀', f, hf⟩ := h
  exact pathConnectedSpace_of_isPleatedSurface T p x₀' ρ f hf

/-- Non-example. Two disjoint ideal triangles, each triangulated by itself, carry no pleated
surface, on any cover and for any homomorphism: a map from a simply connected space reaches only
one of the two triangles, so it does not cover their union. -/
theorem not_isPleatedSurface_twoTriangles
    (p : C(X, Surface.IdealRealization Surface.IdealTriangulation.twoSide)) (x₀' : X)
    {x₀ : Surface.IdealRealization Surface.IdealTriangulation.twoSide}
    (ρ : FundamentalGroup (Surface.IdealRealization Surface.IdealTriangulation.twoSide) x₀ →*
      SpecialLinearGroup (Fin 2) ℂ) (f : X → UpperHalfSpace) :
    ¬ IsPleatedSurface Surface.IdealTriangulation.twoTriangles p x₀' ρ f := by
  intro h
  have hpc := pathConnectedSpace_of_isPleatedSurface _ p x₀' ρ f h
  obtain ⟨a, -⟩ := Surface.IdealTriangulation.triangle.edgeSet_nonempty 0
  have hc := PreconnectedSpace.constant
    (inferInstance :
      PreconnectedSpace (Surface.IdealRealization Surface.IdealTriangulation.twoSide))
    Surface.IdealTriangulation.continuous_twoIndex
    (x := Surface.IdealTriangulation.twoTriangles.faceMap 0 a)
    (y := Surface.IdealTriangulation.twoTriangles.faceMap 1 a)
  rw [Surface.IdealTriangulation.twoIndex_faceMap, Surface.IdealTriangulation.twoIndex_faceMap]
    at hc
  exact absurd hc (by decide)

/-- Non-example. The first of two disjoint ideal triangles, included in their union, with the
chart `triangleChart` and the trivial homomorphism, is not a pleated surface with pleating locus
the triangulation of the union by the two triangles: the inclusion is a covering map of a simply
connected space onto the first triangle, whose edges and face the chart sends onto geodesic
lines and an ideal triangle, but the second triangle is not covered. -/
theorem not_isPleatedSurface_twoTriangles_faceMap_zero (x₀ : Surface.idealTriangle) :
    ¬ IsPleatedSurface Surface.IdealTriangulation.twoTriangles
      (⟨Surface.IdealTriangulation.twoTriangles.faceMap 0,
        Surface.IdealTriangulation.twoTriangles.continuous_faceMap 0⟩ :
        C(Surface.idealTriangle, Surface.IdealRealization Surface.IdealTriangulation.twoSide)) x₀
      (1 : FundamentalGroup (Surface.IdealRealization Surface.IdealTriangulation.twoSide)
        (Surface.IdealTriangulation.twoTriangles.faceMap 0 x₀) →* SpecialLinearGroup (Fin 2) ℂ)
      triangleChart :=
  not_isPleatedSurface_twoTriangles _ _ _ _

/-- Non-example. No function on the fundamental group realizes the triangulation of two disjoint
ideal triangles by themselves, not even the constant function `2`, the character of the trivial
homomorphism, which realizes the triangulation of one ideal triangle. -/
theorem not_realizes_twoTriangles
    {x₀ : Surface.IdealRealization Surface.IdealTriangulation.twoSide}
    (r : FundamentalGroup (Surface.IdealRealization Surface.IdealTriangulation.twoSide) x₀ → ℂ) :
    ¬ RealizesIdealTriangulation Surface.IdealTriangulation.twoTriangles r := by
  rintro ⟨ρ, -, X, _, p, x₀', f, hf⟩
  exact not_isPleatedSurface_twoTriangles p x₀' ρ f hf

/-- Non-example. The zero function realizes no triangulation of the ideal triangle. -/
theorem not_realizes_zero_triangle
    (T : Surface.IdealTriangulation Surface.idealTriangle Unit (Fin 3))
    (x₀ : Surface.idealTriangle) :
    ¬ RealizesIdealTriangulation T
      (fun _ : FundamentalGroup Surface.idealTriangle x₀ => (0 : ℂ)) :=
  not_realizes_zero T

/-- Law. The classes of `Hyperbolic.deckClass` are natural in the cover: a continuous map of
covers over the base carries the class of two paths to the class of their images. -/
theorem deckClass_map (p : C(X, S)) (p' : C(X', S)) (φ : X' → X) (hc : Continuous φ)
    (hφ : ∀ y, p (φ y) = p' y) {x₀' x y : X'} {x₀ : S} (h₀ : p' x₀' = x₀) (a : Path x₀' x)
    (b : Path x₀' y) (h : p' x = p' y) :
    deckClass p ((hφ x₀').trans h₀) (a.map hc) (b.map hc)
      ((hφ x).trans (h.trans (hφ y).symm)) = deckClass p' h₀ a b h := by
  subst h₀
  unfold deckClass
  congr 2
  refine Path.ext (funext fun t => ?_)
  simp only [Path.trans_apply, Path.cast_coe, Path.map_coe, Path.symm_apply, Function.comp_apply]
  split_ifs <;> exact hφ _

/-- Choice. A pleated surface can be moved along a homeomorphism of covers over the surface that
matches the base points: the composite map is a pleated surface on the other cover, for the same
homomorphism. -/
theorem isPleatedSurface_comp_homeomorph (T : Surface.IdealTriangulation S F E) (p : C(X, S))
    (p' : C(X', S)) (φ : X' ≃ₜ X) (hφ : ∀ y, p (φ y) = p' y) (x₀' : X') {x₀ : S}
    (ρ : FundamentalGroup S x₀ →* SpecialLinearGroup (Fin 2) ℂ) (f : X → UpperHalfSpace)
    (h : IsPleatedSurface T p (φ x₀') ρ f) : IsPleatedSurface T p' x₀' ρ (f ∘ φ) := by
  obtain ⟨hcov, hsurj, hsc, hedge, hface, h₀, heq⟩ := h
  have hpre : ∀ A : Set S, p' ⁻¹' A = φ ⁻¹' (p ⁻¹' A) := fun A => by
    ext y
    simp only [Set.mem_preimage, hφ]
  have e : (p' : X' → S) = p ∘ φ := funext fun y => (hφ y).symm
  refine ⟨?_, ?_, ?_, fun e x hx => ?_, fun x hx => ?_, (hφ x₀').symm.trans h₀,
    fun x y a b hxy => ?_⟩
  · rw [e]
    exact hcov.comp_homeomorph φ
  · rw [e]
    exact hsurj.comp φ.surjective
  · exact φ.toHomotopyEquiv.simplyConnectedSpace
  · rw [hpre] at hx ⊢
    rw [connectedComponentIn_preimage_homeomorph]
    obtain ⟨h1, h2⟩ := hedge e (φ x) hx
    refine ⟨isEmbedding_domRestrict_comp_homeomorph φ _ f h1, ?_⟩
    rw [image_comp_preimage_homeomorph]
    exact h2
  · rw [hpre] at hx ⊢
    rw [← Set.preimage_compl, connectedComponentIn_preimage_homeomorph, ← φ.preimage_closure]
    obtain ⟨h1, h2⟩ := hface (φ x) hx
    refine ⟨isEmbedding_domRestrict_comp_homeomorph φ _ f h1, ?_⟩
    rw [image_comp_preimage_homeomorph]
    exact h2
  · have h1 := heq (φ x) (φ y) (a.map φ.continuous) (b.map φ.continuous)
      ((hφ x).trans (hxy.trans (hφ y).symm))
    rw [deckClass_map p p' φ φ.continuous hφ ((hφ x₀').symm.trans h₀) a b hxy] at h1
    exact h1

/-- Choice. The universal cover and its base point are immaterial: a pleated surface on one
universal cover gives a pleated surface for the same homomorphism on any other universal cover,
with any base point over the base point of the fundamental group. -/
theorem exists_isPleatedSurface_of_isCoveringMap (T : Surface.IdealTriangulation S F E)
    (p : C(X, S)) (x₀' : X) {x₀ : S}
    (ρ : FundamentalGroup S x₀ →* SpecialLinearGroup (Fin 2) ℂ) (f : X → UpperHalfSpace)
    (h : IsPleatedSurface T p x₀' ρ f) (p' : C(X', S)) (hp' : IsCoveringMap p')
    [SimplyConnectedSpace X'] (x₁ : X') (h₁ : p' x₁ = x₀) :
    ∃ f' : X' → UpperHalfSpace, IsPleatedSurface T p' x₁ ρ f' := by
  have hcov : IsCoveringMap p := h.1
  have hsc : SimplyConnectedSpace X := h.2.2.1
  have h₀ := apply_basePoint T p x₀' ρ f h
  have := locallyPathConnectedSpace_of_idealTriangulation T
  have := hcov.locallyPathConnectedSpace
  have := hp'.locallyPathConnectedSpace
  obtain ⟨φ, hφ, hφ₀⟩ := hp'.exists_homeomorph_of_simplyConnected hcov x₁ x₀' (h₁.trans h₀.symm)
  refine ⟨f ∘ φ, isPleatedSurface_comp_homeomorph T p p' φ (fun y => congrFun hφ y) x₁ ρ f ?_⟩
  rw [hφ₀]
  exact h

/-- Choice. In the definition of a realizing character the universal cover may be fixed in
advance: a function realizes an ideal triangulation if and only if it is the character of a
homomorphism that carries a pleated surface on a given universal cover with a given base
point. -/
theorem realizes_iff_exists_isPleatedSurface {X' : Type u} [TopologicalSpace X']
    (T : Surface.IdealTriangulation S F E) {x₀ : S} (r : FundamentalGroup S x₀ → ℂ)
    (p' : C(X', S)) (hp' : IsCoveringMap p') [SimplyConnectedSpace X'] (x₁ : X')
    (h₁ : p' x₁ = x₀) :
    RealizesIdealTriangulation T r ↔
      ∃ ρ : FundamentalGroup S x₀ →* SpecialLinearGroup (Fin 2) ℂ,
        CharacterVariety.character ρ = r ∧
          ∃ f : X' → UpperHalfSpace, IsPleatedSurface T p' x₁ ρ f := by
  constructor
  · rintro ⟨ρ, hρ, X, _, p, x₀', f, hf⟩
    exact ⟨ρ, hρ, exists_isPleatedSurface_of_isCoveringMap T p x₀' ρ f hf p' hp' x₁ h₁⟩
  · rintro ⟨ρ, hρ, f, hf⟩
    exact ⟨ρ, hρ, X', _, p', x₁, f, hf⟩

/-- Example. The punctured monogon: one ideal triangle with two sides glued, a disc with one
puncture bounded by the third side.  It has one interior edge and one boundary edge, and its
fundamental group is infinite cyclic. -/
theorem monogon_edges_and_group :
    monogonTriangulation.IsBoundaryEdge 1 ∧ ¬ monogonTriangulation.IsBoundaryEdge 0 ∧
      Nonempty (FundamentalGroup (Surface.IdealRealization monogonSide) (fanProj fanBase) ≃*
        Multiplicative ℤ) := by
  refine ⟨⟨((), 0), rfl, ?_⟩, ?_, nonempty_fundamentalGroup_monogon_mulEquiv⟩
  · rintro ⟨⟨⟩, k⟩ hk
    have hk' : monogonSide () k = 1 := hk
    fin_cases k <;> simp_all [monogonSide]
  · rintro ⟨p, -, hp⟩
    have h1 := hp ((), 1) rfl
    have h2 := hp ((), 2) rfl
    rw [← h2] at h1
    exact absurd (congrArg Prod.snd h1) (by decide)

/-- Value. The fibres of the projection of the fan onto the punctured monogon are the orbits of
the integer translations. -/
theorem fanProj_eq_iff_exists_int (q₁ q₂ : fan) :
    fanProj q₁ = fanProj q₂ ↔ ∃ n : ℤ, q₁.1.1 = q₂.1.1 + n ∧ q₁.1.2 = q₂.1.2 := by
  rw [fanProj_eq_iff]
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨n, rfl, rfl⟩
  · rintro ⟨n, h1, h2⟩
    exact ⟨n, Subtype.ext (Prod.ext h1.symm h2.symm)⟩

/-- Value. For a complex number `u` of modulus `1` the matrix `bendMatrix u` acts on hyperbolic
space by `z ↦ u² z + 1` at every height: a translation by `1` followed by a rotation about the
vertical line over `1`. -/
theorem bendMatrix_smul_coords (u : ℂ) (hu : Complex.normSq u = 1) (p : UpperHalfSpace) :
    (bendMatrix u hu • p).z = u ^ 2 * p.z + 1 ∧ (bendMatrix u hu • p).t = p.t :=
  Pleated.bendMatrix_smul_coords u hu p

/-- Value. On the triangle of the fan over the interval from `0` to `1` the developing map
`fanDev g` is the inclusion into the vertical half-plane over the real axis, and a translation
by `n` in the fan multiplies it by `g ^ n`. -/
theorem fanDev_coords (g : SpecialLinearGroup (Fin 2) ℂ) (q : fan) (n : ℤ) (h0 : 0 ≤ q.1.1)
    (h1 : q.1.1 < 1) :
    (fanDev g q).z = q.1.1 ∧ (fanDev g q).t = q.1.2 ∧
      fanDev g (fanShift n q) = g ^ n • fanDev g q := by
  have hfl : ⌊q.1.1⌋ = 0 := Int.floor_eq_iff.mpr ⟨by simpa using h0, by simpa using h1⟩
  have e : fanDev g q = mk (q.1.1 : ℂ) q.1.2 q.2.1 := by
    unfold fanDev
    rw [hfl, zpow_zero, one_smul]
    apply UpperHalfSpace.ext
    · simp [fanPoint]
    · rfl
  exact ⟨by rw [e, mk_z], by rw [e, mk_t], fanDev_fanShift g n q⟩

/-- Example. The punctured monogon, covered by the fan of the ideal triangles with vertices `n`,
`n + 1`, `∞`, carries a pleated surface for every complex number `u` of modulus `1`: the
developing map sends the `n`-th triangle of the fan onto the image under `g ^ n` of the ideal
triangle with vertices `0`, `1`, `∞`, where `g` acts by `z ↦ u² z + 1`, and the homomorphism
sends the class of a loop to the power of `g` that undoes the translation of its lift.  The
surface is bent by the angle of `u²` along every lift of the interior edge; it is flat for
`u = 1`. -/
theorem isPleatedSurface_monogon (u : ℂ) (hu : Complex.normSq u = 1) :
    IsPleatedSurface monogonTriangulation fanProj fanBase (monogonHolonomy (bendMatrix u hu))
      (fanDev (bendMatrix u hu)) :=
  ⟨isCoveringMap_fanProj, isQuotientMap_fanProjFun.surjective, simplyConnectedSpace_fan,
    fun e x hx => fanDev_edge (bendMatrix_smul u hu) e x hx,
    fun x hx => fanDev_face (bendMatrix_smul u hu) x hx, rfl,
    fun _ _ a b h => fanDev_equivariant _ a b h⟩

/-- Value. The homomorphism of the pleated surfaces on the punctured monogon is not trivial: some
loop is sent to the matrix `bendMatrix u` itself. -/
theorem exists_monogonHolonomy_eq_bendMatrix (u : ℂ) (hu : Complex.normSq u = 1) :
    ∃ γ, monogonHolonomy (bendMatrix u hu) γ = bendMatrix u hu :=
  exists_monogonHolonomy_eq _

/-- Example. For every complex number `u` of modulus `1` the character of the homomorphism that
sends the generator of the fundamental group of the punctured monogon to a power of
`bendMatrix u` realizes its ideal triangulation. -/
theorem realizes_monogon (u : ℂ) (hu : Complex.normSq u = 1) :
    RealizesIdealTriangulation monogonTriangulation
      (CharacterVariety.character (monogonHolonomy (bendMatrix u hu))) :=
  ⟨_, rfl, _, _, fanProj, fanBase, _, isPleatedSurface_monogon u hu⟩

/-- Value. Every real number between `-2` and `2` is a value of a character that realizes the
ideal triangulation of the punctured monogon: realizing characters are not only the character of
the trivial homomorphism. -/
theorem exists_realizes_monogon_apply_eq (c : ℝ) (hc : |c| ≤ 2) :
    ∃ r : FundamentalGroup (Surface.IdealRealization monogonSide) (fanProj fanBase) → ℂ,
      RealizesIdealTriangulation monogonTriangulation r ∧ ∃ γ, r γ = c := by
  have hc2 : 0 ≤ 1 - (c / 2) ^ 2 := by
    rw [abs_le] at hc
    nlinarith
  have hu : Complex.normSq (⟨c / 2, √(1 - (c / 2) ^ 2)⟩ : ℂ) = 1 := by
    rw [Complex.normSq_mk, Real.mul_self_sqrt hc2]
    ring
  obtain ⟨γ, hγ⟩ := exists_monogonHolonomy_eq_bendMatrix _ hu
  refine ⟨_, realizes_monogon _ hu, γ, ?_⟩
  show Matrix.trace (monogonHolonomy (bendMatrix _ hu) γ).1 = c
  rw [hγ, trace_bendMatrix]
  push_cast
  ring

/-- Non-example. On the fan over the punctured monogon the trivial homomorphism carries no
pleated surface: a face of the lifted triangulation contains two points of one fibre, which an
equivariant map for the trivial homomorphism identifies. -/
theorem not_isPleatedSurface_monogon_one (f : fan → UpperHalfSpace) :
    ¬ IsPleatedSurface monogonTriangulation fanProj fanBase
      (1 : FundamentalGroup (Surface.IdealRealization monogonSide) (fanProj fanBase) →*
        SpecialLinearGroup (Fin 2) ℂ) f := by
  rintro ⟨-, -, -, -, hface, h₀, heq⟩
  obtain ⟨q₁, q₂, hne, hpq, hm₁, hm₂⟩ := exists_ne_mem_closure_face_fanProj_eq
  have := simplyConnectedSpace_fan
  have h1 := heq q₁ q₂ (PathConnectedSpace.somePath fanBase q₁)
    (PathConnectedSpace.somePath fanBase q₂) hpq
  rw [MonoidHom.one_apply, one_smul] at h1
  have h2 := (hface fanBase fanBase_mem_compl_edges).1.injective
    (a₁ := ⟨q₁, hm₁⟩) (a₂ := ⟨q₂, hm₂⟩) h1.symm
  exact hne (congrArg Subtype.val h2)

/-- Non-example. On no universal cover of the punctured monogon does the trivial homomorphism
carry a pleated surface. -/
theorem not_isPleatedSurface_monogon_one_cover (p : C(X, Surface.IdealRealization monogonSide))
    (x₀' : X) (f : X → UpperHalfSpace) :
    ¬ IsPleatedSurface monogonTriangulation p x₀'
      (1 : FundamentalGroup (Surface.IdealRealization monogonSide) (fanProj fanBase) →*
        SpecialLinearGroup (Fin 2) ℂ) f := by
  intro h
  have := simplyConnectedSpace_fan
  obtain ⟨f', hf'⟩ := exists_isPleatedSurface_of_isCoveringMap monogonTriangulation p x₀' 1 f h
    fanProj isCoveringMap_fanProj fanBase rfl
  exact not_isPleatedSurface_monogon_one f' hf'

/-- Example. The constant function `2` realizes the ideal triangulation of the punctured
monogon.  It is the character of the trivial homomorphism, which carries no pleated surface on
any universal cover, and also of the homomorphism of the flat pleated surface, whose values are
the powers of the translation `z ↦ z + 1`: a character realizes a triangulation as soon as some
homomorphism with this character carries a pleated surface, not necessarily all of them. -/
theorem realizes_monogon_two :
    RealizesIdealTriangulation monogonTriangulation
      (fun _ : FundamentalGroup (Surface.IdealRealization monogonSide) (fanProj fanBase) =>
        (2 : ℂ)) := by
  have h1 : Complex.normSq 1 = 1 := by simp
  have h := realizes_monogon 1 h1
  have e : CharacterVariety.character (monogonHolonomy (bendMatrix 1 h1)) = fun _ => (2 : ℂ) :=
    funext fun γ => trace_monogonHolonomy_bendMatrix_one h1 γ
  rwa [e] at h

/-- Example. The sphere with three punctures: two ideal triangles glued along their three sides,
the side `k` of the first to the side `-k` of the second.  No edge is a boundary edge, and the
fundamental group is isomorphic to the group of the integer matrices of determinant one that are
congruent to the identity modulo `2` with diagonal entries congruent to `1` modulo `4`; it is not
commutative. -/
theorem sphere_edges_and_group :
    (∀ e, ¬ sphereTriangulation.IsBoundaryEdge e) ∧
      Nonempty (FundamentalGroup (Surface.IdealRealization sphereSide)
        (sphereProj UpperHalfPlane.I) ≃* FareySet.Modular.sanov) ∧
      ∃ c d : FundamentalGroup (Surface.IdealRealization sphereSide)
        (sphereProj UpperHalfPlane.I), c * d ≠ d * c := by
  refine ⟨not_isBoundaryEdge_sphere, nonempty_fundamentalGroup_sphere_mulEquiv, ?_⟩
  obtain ⟨c, hc⟩ := exists_sphereHolonomy_eq ⟨_, FareySet.Modular.translation_mem⟩
  obtain ⟨d, hd⟩ := exists_sphereHolonomy_eq ⟨_, parabolicZero_mem⟩
  refine ⟨c, d, fun h => ?_⟩
  have h1 := congrArg (fun g => (sphereHolonomy g).1 0 0) h
  simp only [map_mul, hc, hd, SpecialLinearGroup.coe_mul, map_translation, map_parabolicZero] at h1
  norm_num [Matrix.mul_apply, Fin.sum_univ_two] at h1

/-- Value. The ideal triangulation of the sphere with three punctures: the side `k` of the face
`0` and the side `-k` of the face `1` carry the edge `k`, and the characteristic map of a face is
the inclusion of its triangle in the glued space. -/
theorem sphereTriangulation_side_faceMap (f : Fin 2) (k : Fin 3) (x : Surface.idealTriangle) :
    sphereSide 0 k = k ∧ sphereSide 1 (-k) = k ∧ sphereTriangulation.side f k = sphereSide f k ∧
      sphereTriangulation.faceMap f x = Surface.IdealRealization.mk sphereSide f x :=
  ⟨rfl, by simp [sphereSide], rfl, rfl⟩

/-- Value. The fibres of the projection of the upper half-plane onto the sphere with three
punctures are the orbits of the Möbius action of the integer matrices of determinant one that
are congruent to the identity modulo `2` with diagonal entries congruent to `1` modulo `4`. -/
theorem sphereProj_eq_iff_exists (z₁ z₂ : UpperHalfPlane) :
    sphereProj z₁ = sphereProj z₂ ↔
      ∃ γ : SpecialLinearGroup (Fin 2) ℤ, ((4 : ℤ) ∣ γ 0 0 - 1 ∧ (2 : ℤ) ∣ γ 0 1 ∧
        (2 : ℤ) ∣ γ 1 0 ∧ (4 : ℤ) ∣ γ 1 1 - 1) ∧ γ • z₂ = z₁ := by
  rw [sphereProj_eq_iff]
  constructor
  · rintro ⟨γ, h⟩
    exact ⟨γ, γ.2, h⟩
  · rintro ⟨γ, hγ, h⟩
    exact ⟨⟨γ, hγ⟩, h⟩

/-- Value. On the ideal triangle of the upper half-plane with vertices `-i`, `1 - i`, `∞`, for
`i = 0, 1`, the projection onto the sphere with three punctures is the chart of the triangle `i`:
the point with abscissa `x₁ / (x₀ + x₁) - i` and height `√(x₀ x₁ + x₁ x₂ + x₂ x₀) / (x₀ + x₁)`
goes to the point of the triangle `i` with barycentric coordinates `x`. -/
theorem sphereProj_tile (i : Fin 2) (x : Surface.idealTriangle) (z : UpperHalfPlane)
    (hre : z.re = x.1 1 / (x.1 0 + x.1 1) - (i : ℕ))
    (him : z.im = √(x.1 0 * x.1 1 + x.1 1 * x.1 2 + x.1 2 * x.1 0) / (x.1 0 + x.1 1)) :
    sphereProj z = Surface.IdealRealization.mk sphereSide i x := by
  have hz : z = tileChart i x := by
    apply UpperHalfPlane.ext
    apply Complex.ext
    · show z.re = (tileChart i x).re
      rw [hre, tileChart_re]
      show _ = (((x.1 1 / (x.1 0 + x.1 1) : ℝ) : ℂ)).re - _
      rw [Complex.ofReal_re]
    · show z.im = (tileChart i x).im
      rw [him, tileChart_im]
      rfl
  rw [hz]
  exact sphereProjFun_tileChart i x

/-- Value. The map `verticalPlane` sends the point `x + y I` of the upper half-plane to the point of
height `y` over the real number `x`: it is the inclusion of the upper half-plane as the vertical
half-plane over the real axis. -/
theorem verticalPlane_coords (z : UpperHalfPlane) :
    (verticalPlane z).z = (z.re : ℂ) ∧ (verticalPlane z).t = z.im :=
  ⟨rfl, rfl⟩

/-- Example. The sphere with three punctures, covered by the upper half-plane, carries a pleated
surface without bending: the map is the inclusion of the upper half-plane as the vertical
half-plane over the real axis, which sends the translates of the ideal triangles with vertices
`0`, `1`, `∞` and `-1`, `0`, `∞` onto ideal triangles, and the homomorphism sends the class that
moves a point `x` to a point `y` of the same fibre to the integer matrix whose Möbius
transformation sends `x` to `y`. -/
theorem isPleatedSurface_sphere :
    IsPleatedSurface sphereTriangulation sphereProj UpperHalfPlane.I sphereHolonomy verticalPlane :=
  ⟨isCoveringMap_sphereProj, isQuotientMap_sphereProjFun.surjective, inferInstance,
    verticalPlane_edge, verticalPlane_face, rfl, fun _ _ a b h => verticalPlane_equivariant a b h⟩

/-- Value. The homomorphism of the pleated surface on the sphere with three punctures sends the
class that moves `x` to `y` to the integer matrix that sends `x` to `y`. -/
theorem sphereHolonomy_deckClass {x y : UpperHalfPlane} (a : Path UpperHalfPlane.I x)
    (b : Path UpperHalfPlane.I y) (h : sphereProj x = sphereProj y)
    (γ : SpecialLinearGroup (Fin 2) ℤ) (hγ : γ ∈ FareySet.Modular.sanov) (hxy : γ • x = y) :
    sphereHolonomy (deckClass sphereProj rfl a b h) =
      SpecialLinearGroup.map (Int.castRingHom ℂ) γ := by
  have h1 : (⟨γ, hγ⟩⁻¹ : FareySet.Modular.sanov) • y = x := by
    rw [← hxy]
    exact inv_smul_smul (⟨γ, hγ⟩ : FareySet.Modular.sanov) x
  have h2 := sphereHolonomy_fromPath a b h h1
  rw [inv_inv] at h2
  exact h2

/-- Value. The homomorphism of the pleated surface on the sphere with three punctures is
injective, and its image is the group of the integer matrices of determinant one that are
congruent to the identity modulo `2` with diagonal entries congruent to `1` modulo `4`. -/
theorem sphereHolonomy_injective_and_range :
    Function.Injective sphereHolonomy ∧
      ∀ g : SpecialLinearGroup (Fin 2) ℂ, (∃ c, sphereHolonomy c = g) ↔
        ∃ γ : SpecialLinearGroup (Fin 2) ℤ, ((4 : ℤ) ∣ γ 0 0 - 1 ∧ (2 : ℤ) ∣ γ 0 1 ∧
          (2 : ℤ) ∣ γ 1 0 ∧ (4 : ℤ) ∣ γ 1 1 - 1) ∧
          SpecialLinearGroup.map (Int.castRingHom ℂ) γ = g := by
  refine ⟨sphereHolonomy_injective, fun g => ⟨?_, ?_⟩⟩
  · rintro ⟨c, rfl⟩
    exact exists_mem_sanov_eq_sphereHolonomy c
  · rintro ⟨γ, hγ, rfl⟩
    exact exists_sphereHolonomy_eq ⟨γ, hγ⟩

/-- Value. Two loops of the sphere with three punctures are sent to the matrices of `z ↦ z + 2`
and of `z ↦ z / (2 z + 1)`, of trace `2`; the character takes the value `6` at their product and
the value `-2` at the product of the first with the inverse of the second. -/
theorem exists_sphereHolonomy_eq_parabolic :
    ∃ c d, (sphereHolonomy c).1 = !![1, 2; 0, 1] ∧ (sphereHolonomy d).1 = !![1, 0; 2, 1] ∧
      CharacterVariety.character sphereHolonomy (c * d) = 6 ∧
      CharacterVariety.character sphereHolonomy (c * d⁻¹) = -2 := by
  obtain ⟨c, hc⟩ := exists_sphereHolonomy_eq ⟨_, FareySet.Modular.translation_mem⟩
  obtain ⟨d, hd⟩ := exists_sphereHolonomy_eq ⟨_, parabolicZero_mem⟩
  have hc' : (sphereHolonomy c).1 = !![1, 2; 0, 1] := by rw [hc]; exact map_translation
  have hd' : (sphereHolonomy d).1 = !![1, 0; 2, 1] := by rw [hd]; exact map_parabolicZero
  refine ⟨c, d, hc', hd', ?_, ?_⟩
  · unfold CharacterVariety.character
    rw [map_mul, SpecialLinearGroup.coe_mul, hc', hd']
    norm_num [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  · unfold CharacterVariety.character
    rw [map_mul, map_inv, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv, hc', hd',
      Matrix.adjugate_fin_two]
    norm_num [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]

/-- Example. The character of the homomorphism of the pleated surface without bending realizes
the ideal triangulation of the sphere with three punctures. -/
theorem realizes_sphere :
    RealizesIdealTriangulation sphereTriangulation (CharacterVariety.character sphereHolonomy) :=
  ⟨_, rfl, _, _, sphereProj, UpperHalfPlane.I, _, isPleatedSurface_sphere⟩

/-- Non-example. On the sphere with three punctures the inclusion of the upper half-plane is not
a pleated surface for the trivial homomorphism: the points `I` and `I + 2` lie over the same
point and have different images. -/
theorem not_isPleatedSurface_sphere_one :
    ¬ IsPleatedSurface sphereTriangulation sphereProj UpperHalfPlane.I
      (1 : FundamentalGroup (Surface.IdealRealization sphereSide) (sphereProj UpperHalfPlane.I) →*
        SpecialLinearGroup (Fin 2) ℂ) verticalPlane := by
  rintro ⟨-, -, -, -, -, h₀, heq⟩
  have hfib : sphereProj UpperHalfPlane.I =
      sphereProj (FareySet.Modular.translation • UpperHalfPlane.I) :=
    (sphereProjFun_smul ⟨_, FareySet.Modular.translation_mem⟩ UpperHalfPlane.I).symm
  have h := heq _ _ (Path.refl UpperHalfPlane.I)
    (PathConnectedSpace.somePath UpperHalfPlane.I
      (FareySet.Modular.translation • UpperHalfPlane.I)) hfib
  rw [MonoidHom.one_apply, one_smul] at h
  have h' := congrArg UpperHalfPlane.re (isEmbedding_verticalPlane.injective h)
  have h2 := (translation_zpow_smul 1 UpperHalfPlane.I).1
  rw [zpow_one, h'] at h2
  norm_num at h2

end Sanity

end Pleated

end Hyperbolic
