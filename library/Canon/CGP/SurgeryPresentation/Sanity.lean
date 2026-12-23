/-
Tests for `Canon.CGP.SurgeryPresentation`.
-/
import Canon.CGP.SurgeryPresentation
import Canon.Lemmas.CGP.RoundLinkClass
import Canon.Lemmas.CGP.RoundLinkPresentation
import Canon.Lemmas.CGP.RoundLinkSurgery
import Canon.Lemmas.CGP.PresentationMeridian
import Canon.Lemmas.CGP.SpherePresentation
import Canon.Lemmas.Manifold3.OrientedSurgeryLink
import Canon.Lemmas.Manifold3.OrientedSurgeryUnique
import Canon.Lemmas.Manifold3.SurgeryLinkingHomology
import Canon.Lemmas.Manifold3.SurgeryMap
import Canon.Lemmas.Manifold3.TrivialSurgery
import Canon.Lemmas.QuantumGroup.TypicalDegree
import Canon.Lemmas.QuantumGroup.UnrolledProjective
import Canon.Lemmas.RibbonGraph.Carries
import Canon.Lemmas.RibbonGraph.DrawingFigure
import Canon.Lemmas.RibbonGraph.MeridianDisc
import Canon.Lemmas.RibbonGraph.RoundMeridian
import Canon.Lemmas.RibbonGraph.RoundSphere
import Canon.Lemmas.CGP.Keychain.Instance

/-!
# Tests for surgery presentations, induced colourings and computable presentations

* Annuli of framed knots.  The round annulus of the cube, with its vertical framing, is the
  annulus of the round framed knot of the 3-sphere, and not of that knot run twice or framed the
  other way.
* Surgery presentations.  The unknot of the 3-sphere is presented by the empty link and the round
  annulus of the cube of its colour.  The round annulus, taken as the surgery link, presents the
  empty graph of a compact oriented 3-manifold, the result of the surgery on the round circle
  framed by its vertical push-offs.  A surgery presentation exhibits the manifold as the result
  of the surgery with coefficients `0 / 1` on the link, so the manifold is compact; the new
  solid tori are embedded and pairwise disjoint, and a parallel of the tube bounds a disc in
  each; its annuli are the components of the link, and their push-offs along the framing are
  the parallels of the tube; two components cannot lie over one annulus, and a constant map
  presents nothing.  The identity of the 3-sphere presents nothing through a link with a
  component: the surgery along the parallels is not the trivial surgery.  The manifold presented
  by a knot has cyclic first homology of order `|f|`, for `f` the framing, the linking number of
  the knot with the parallel of the tube; so a simply connected manifold is only presented by
  knots of framing `1` or `-1`, and the manifold presented by the round annulus with its vertical
  framing, of framing `0`, is `S¹ × S²`, has infinite cyclic first homology and is not the
  3-sphere.
* Induced colourings.  An induced colouring is a colouring of a surgery presentation: a
  constant map presents nothing and induces no colouring.  On a surgery presentation the zero
  class induces the zero colouring and no other; on the presentation of the empty graph by the
  round annulus as surgery link this is a colouring of a link component.  For a graph of the
  3-sphere presented by the empty link, the induced colouring gives the values of the class on
  meridians of the ribbons of the graph, and when the triple is compatible each colour is
  homogeneous of the degree that the induced colouring gives to its ribbon; the unknot coloured
  by `X`, with the class of value `a` on its meridians, is compatible exactly when `X` is
  homogeneous of degree `a`, or `-a` for the other direction.  On the
  unknot of the 3-sphere drawn by the round annulus and presented by the empty link, with the
  class that takes the value `a` on the loops that wind once around it, the induced colouring
  is `a` when the annulus is directed as its parametrization and `-a` when it is directed
  against it, and nothing else.  The induced colouring is additive in the class and changes
  sign with it, and a class induces at most one colouring, so the colouring of a computable
  presentation is determined by the rest.
* Computable presentations.  The empty presentation of the unknot coloured `X` is computable,
  with the zero class, exactly when `X` is projective, and with the class of value `a` on the
  meridians exactly when moreover the colouring is the induced one.  For the typical module
  `V_α` as the colour, `α` not an integer or a multiple of `r`, and the class of value
  `α + r - 1` modulo `2`, this is a compatible triple with a computable presentation.  A
  presentation with a component on which the class is integral is not computable: the
  presentation of the empty graph by the round annulus as surgery link is not, with the zero
  class; with a class that gives the component the colour `a` it is computable exactly when
  `a` is not the class of an integer, a presentation of `S¹ × S²` by the unknot with framing
  `0`, and for `a = 1/2` and weight modules it is a computable presentation, by a knot, of a
  compatible triple.  The edges of the graph may have the colour `0`.  With the zero class a
  presentation is computable exactly when the link is empty, the colouring is zero and some ribbon
  has a projective colour; a diagram without ribbons is never a computable presentation.
-/

namespace CGP

universe u

open CategoryTheory MonoidalCategory Set Metric AlgebraicTopology RibbonGraphB
open scoped Manifold ContDiff Topology

section Sphere

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]

/-! ### The unknot of the 3-sphere and the empty link -/

/-- Real example. The round annulus of the cube is a surgery presentation, by the empty link, of
the unknot that it draws in the 3-sphere. -/
theorem isSurgeryPresentation_roundAnnulus (X : C) (d : Bool)
    (κ : Fin 0 → Fin (Diagram.roundAnnulus X d).graph.ribbons) :
    IsSurgeryPresentation emptyTube id (Diagram.roundAnnulus X d) κ
      (sphereGraph (Diagram.roundAnnulus X d)) :=
  isSurgeryPresentation_sphereGraph _ κ

/-- Real example and failing examples. The round annulus coloured `X` presents, through the
identity and the empty link, the unknot coloured `X` and the unknot in no other colour: the graph
of the manifold is the image of the drawing. -/
theorem isSurgeryPresentation_roundAnnulus_iff (X Y : C) (d : Bool)
    (κ : Fin 0 → Fin (Diagram.roundAnnulus X d).graph.ribbons) :
    IsSurgeryPresentation emptyTube id (Diagram.roundAnnulus X d) κ
      (sphereGraph (Diagram.roundAnnulus Y d)) ↔ Y = X := by
  refine ⟨fun ⟨_, _, _, h⟩ => ?_, fun h => h ▸ isSurgeryPresentation_sphereGraph _ κ⟩
  have hY : _ ∈ (Diagram.roundAnnulus Y d).figure.1 :=
    ⟨(0 : Fin 1), 0, ⟨le_rfl, zero_le_one⟩, 1, one_pos, 1, one_pos, 0, rfl⟩
  obtain ⟨z, ⟨⟨ρ, s, -, a, -, b, -, c, rfl⟩, -⟩, e⟩ :=
    (congrArg Prod.fst h).subset (mem_image_of_mem _ hY)
  exact (congrArg (fun w => w.2.2.2) e).symm

/-- Real example and failing example. With the zero class, the empty presentation of the unknot
coloured `X` is computable exactly when `X` is projective. -/
theorem isComputablePresentation_roundAnnulus_iff (X : C) (d : Bool)
    (κ : Fin 0 → Fin (Diagram.roundAnnulus X d).graph.ribbons) :
    IsComputablePresentation (sphereGraph (Diagram.roundAnnulus X d)) 0 emptyTube id
        (Diagram.roundAnnulus X d) κ 0 ↔ Projective X := by
  rw [isComputablePresentation_sphereGraph_iff]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨(0 : Fin 1), h⟩⟩

/-! ### The annulus of a framed knot -/

/-- The round framed knot of the 3-sphere: at the angle `θ` and the disc coordinate `z`, the
point of the round circle of the cube of parameter `θ / 2π`, pushed upwards by the real part of
`z`, read in the 3-sphere. -/
noncomputable def roundTube (x : ℝ × ℂ) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  sphereChart (roundStrand (x.1 / (2 * Real.pi)) + x.2.re • ((0 : ℝ), (0 : ℝ), (1 : ℝ)))

/-- Real example. The round annulus of the cube, whose framing is vertical, is the annulus of
the round framed knot: it runs once along the round circle, and its push-off is the parallel. -/
theorem isAnnulusOf_roundTube (X : C) (d : Bool)
    (ρ : Fin (Diagram.roundAnnulus X d).graph.ribbons) :
    IsAnnulusOf roundTube (Diagram.roundAnnulus X d) ρ := by
  refine ⟨1, one_pos, fun s c _ => ?_⟩
  show sphereChart (roundStrand s + (c * 1) • ((0 : ℝ), (0 : ℝ), (1 : ℝ))) =
    sphereChart (roundStrand (2 * Real.pi * s / (2 * Real.pi)) +
      (c : ℂ).re • ((0 : ℝ), (0 : ℝ), (1 : ℝ)))
  rw [mul_one, Complex.ofReal_re, mul_div_cancel_left₀ _ (by positivity)]

/-- Failing example. The round annulus is not the annulus of the round framed knot run twice:
an annulus runs once along its knot. -/
theorem not_isAnnulusOf_roundTube_twice (X : C) (d : Bool)
    (ρ : Fin (Diagram.roundAnnulus X d).graph.ribbons) :
    ¬ IsAnnulusOf (fun x => roundTube (2 * x.1, x.2)) (Diagram.roundAnnulus X d) ρ := by
  rintro ⟨ε, -, h⟩
  have e : 2 * (2 * Real.pi * (1 / 2)) / (2 * Real.pi) = 1 := by
    field_simp
  have h1 : roundStrand (1 / 2) + ((0 : ℝ) * ε) • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) =
      roundStrand (2 * (2 * Real.pi * (1 / 2)) / (2 * Real.pi)) +
        ((0 : ℝ) : ℂ).re • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) :=
    sphereChart_injective (h (1 / 2) 0 ⟨le_rfl, zero_le_one⟩)
  rw [e] at h1
  have h2 : roundStrand (1 / 2) = roundStrand 1 := by simpa using h1
  obtain ⟨k, hk⟩ := roundStrand_eq_iff.1 h2
  have h3 : (2 : ℝ) * k = -1 := by rw [← hk]; norm_num
  have h4 : (2 : ℤ) * k = -1 := by exact_mod_cast h3
  omega

/-- Failing example. The round annulus is not the annulus of the round knot with the opposite
framing, pushed downwards: the framing of an annulus is the framing of its knot. -/
theorem not_isAnnulusOf_roundTube_neg (X : C) (d : Bool)
    (ρ : Fin (Diagram.roundAnnulus X d).graph.ribbons) :
    ¬ IsAnnulusOf (fun x => roundTube (x.1, -x.2)) (Diagram.roundAnnulus X d) ρ := by
  rintro ⟨ε, hε, h⟩
  have h1 := sphereChart_injective (h 0 1 ⟨zero_le_one, le_rfl⟩)
  have h2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h1
  simp [Diagram.roundAnnulus, roundStrand] at h2
  linarith

/-- Failing example. A constant map of the 3-sphere presents nothing: it is not a surgery map. -/
theorem not_isSurgeryPresentation_const
    (Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty) (κ : Fin 0 → Fin Λ.graph.ribbons)
    (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (T : InManifold C (Manifold.sphereOrientation 3)) :
    ¬ IsSurgeryPresentation emptyTube (fun _ => y) Λ κ T := by
  rintro ⟨h, -⟩
  have hinj := h.injOn
  have hmem : ∀ z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      z ∈ (emptyLink.complement : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
    fun z => by
    rw [SetLike.mem_coe, Knot.Link.mem_complement]
    exact fun i => i.elim0
  have h1 : (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) ∈
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by simp
  have h2 : -(EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) ∈
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by simp
  have h3 := hinj (hmem ⟨_, h1⟩) (hmem ⟨_, h2⟩) rfl
  have h4 := congrArg (fun z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
    (z : EuclideanSpace ℝ (Fin 4)) 0) h3
  simp at h4
  linarith

end Sphere

section General

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {n : ℕ}
  {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-! ### Properties of surgery presentations -/

/-- A surgery presentation exhibits the manifold as the result of the surgery with coefficients
`0 / 1` on the link, framed by the parallels of its tube. -/
theorem IsSurgeryPresentation.isOrientedDehnSurgery {Tb : Knot.Tube L}
    {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    {Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty} {κ : Fin n → Fin Λ.graph.ribbons}
    {T : InManifold C o} (h : IsSurgeryPresentation Tb φ Λ κ T) :
    Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) Tb 0 1 o :=
  h.1.isOrientedDehnSurgery

/-- A manifold with a surgery presentation is compact. -/
theorem IsSurgeryPresentation.compactSpace {Tb : Knot.Tube L}
    {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    {Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty} {κ : Fin n → Fin Λ.graph.ribbons}
    {T : InManifold C o} (h : IsSurgeryPresentation Tb φ Λ κ T) : CompactSpace M := by
  obtain ⟨hN, -, h', r', s, he, hes, heo, hhs, hho, hcov, hdet, hglue, -⟩ := h.1
  exact Manifold3.SurgeryData.compactSpace he.isEmbedding hhs
    (fun i x => Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (hho i x)) hcov hdet hglue

/-- The new solid tori of a surgery presentation. The manifold is covered by the image of the
complement of the link and by solid tori `h i`, glued along the punctured tubes by the rule
`h i (t, e^{u + iθ}) = φ (Tb i (θ + s i t, e^{u - it}))`, so that the parallel `θ ↦ Tb i (θ, 1)`
of the tube bounds the disc `h i (0, ·)` of the new solid torus. These solid tori are embedded
and pairwise disjoint, their parametrizations being injective up to the period `2π` of `t`, and
their cores lie outside the image of the complement of the link. -/
theorem IsSurgeryPresentation.exists_solidTori {Tb : Knot.Tube L}
    {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    {Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty} {κ : Fin n → Fin Λ.graph.ribbons}
    {T : InManifold C o} (hP : IsSurgeryPresentation Tb φ Λ κ T) :
    ∃ (h : Fin n → ℝ × ℂ → M) (s : Fin n → ℤ),
      (∀ (i : Fin n) (y : L.complement) (t u θ : ℝ),
        (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
          Tb i (θ + (s i : ℝ) * t, Complex.exp ((u : ℂ) + ((-t : ℝ) : ℂ) * Complex.I)) →
        φ y = h i (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I))) ∧
      (∀ (i j : Fin n) (t t' : ℝ) (w w' : ℂ), h i (t, w) = h j (t', w') →
        i = j ∧ w = w' ∧ ∃ k : ℤ, t - t' = k * (2 * Real.pi)) ∧
      (∀ (i : Fin n) (t : ℝ), h i (t, 0) ∉ range fun y : L.complement => φ y) ∧
      (range (fun y : L.complement => φ y) ∪ ⋃ i, range (h i)) = univ := by
  obtain ⟨hN, -, h, r, s, he, hes, heo, hhs, hho, hcov, hdet, hglue, hinj, hcore⟩ := hP.1
  have hr : ∀ i, r i = -1 := fun i => by
    have h1 := hdet i
    simp only [Pi.zero_apply, Pi.one_apply, mul_zero, one_mul, zero_sub] at h1
    linarith
  refine ⟨h, s, ?_, hinj, hcore, hcov⟩
  intro i y t u θ hy
  refine hglue i y t u θ ?_
  rw [hy]
  simp [hr i]

/-- Real example, with a link. The round annulus of the cube, taken as the surgery link with its
vertical framing, is a surgery presentation of the empty graph in a compact oriented 3-manifold:
the result of the surgery on the round circle of the 3-sphere framed by its vertical push-offs.
The link is a knot of the 3-sphere, and its tube is the round framed knot on the real disc
coordinates. -/
theorem exists_isSurgeryPresentation_roundAnnulus_link (X : C) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) ∞ M) (o : Manifold.Orientation (𝓡 3) M)
      (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (Tb : Knot.Tube L)
      (φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M) (T : InManifold C o),
      (∀ θ c : ℝ, Tb 0 (θ, (c : ℂ)) = roundTube (θ, (c : ℂ))) ∧ T.support = ∅ ∧
        CompactSpace M ∧
        IsSurgeryPresentation Tb φ (Diagram.roundAnnulus X true) (fun _ => (0 : Fin 1)) T := by
  obtain ⟨M, _, _, _, o, φ, T, hT, hP⟩ := exists_isSurgeryPresentation_roundLinkTube X
  refine ⟨M, inferInstance, inferInstance, inferInstance, o, roundLink, roundLinkTube, φ, T,
    fun θ c => ?_, hT, hP.compactSpace, hP⟩
  rw [roundLinkTube_ofReal]
  simp [roundTube]

/-- Failing example, with a link. The identity of the 3-sphere presents nothing through a link
with a component: the surgery is made along the parallels of the tube, with coefficients `0 / 1`,
and is not the trivial surgery, which glues the solid tori of the tube back as they were. -/
theorem not_isSurgeryPresentation_id {Tb : Knot.Tube L} (i : Fin n)
    (Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty) (κ : Fin n → Fin Λ.graph.ribbons)
    (T : InManifold C (Manifold.sphereOrientation 3)) :
    ¬ IsSurgeryPresentation Tb id Λ κ T :=
  fun h => Manifold3.not_isSurgeryMap_id_zero_one _ _ Tb i h.1

/-- Failing example. Euclidean space has no surgery presentation. -/
theorem not_isSurgeryPresentation_euclideanSpace {Tb : Knot.Tube L}
    {o : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 3))
    (Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty) (κ : Fin n → Fin Λ.graph.ribbons)
    (T : InManifold C o) : ¬ IsSurgeryPresentation Tb φ Λ κ T := fun h =>
  noncompact_univ (EuclideanSpace ℝ (Fin 3)) (isCompact_univ_iff.2 h.compactSpace)

/-- The first homology of the manifold presented by a framed knot. For a surgery presentation by
a link with one component, the abelianised fundamental group of the manifold is cyclic of order
`|f|`, where `f` is the linking number of the component with the parallel of the tube, the
framing of the surgery; it is infinite cyclic for `f = 0`. -/
theorem IsSurgeryPresentation.nonempty_abelianization_mulEquiv_zmod
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {Tb : Knot.Tube L}
    {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    {Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty} {κ : Fin 1 → Fin Λ.graph.ribbons}
    {T : InManifold C o} (h : IsSurgeryPresentation Tb φ Λ κ T) (x : M) :
    Nonempty (Abelianization (FundamentalGroup M x) ≃*
      Multiplicative (ZMod ((Tb.corePair 0).sphereLinkingNumber 0 1).natAbs)) :=
  h.1.nonempty_abelianization_mulEquiv_zmod x

/-- Failing examples. A surgery presentation of a simply connected manifold, such as the
3-sphere, by a knot has framing `1` or `-1`: with any other framing the knot presents no such
manifold. -/
theorem IsSurgeryPresentation.framing_eq_one_or_eq_neg_one [SimplyConnectedSpace M]
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {Tb : Knot.Tube L}
    {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    {Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty} {κ : Fin 1 → Fin Λ.graph.ribbons}
    {T : InManifold C o} (h : IsSurgeryPresentation Tb φ Λ κ T) :
    (Tb.corePair 0).sphereLinkingNumber 0 1 = 1 ∨ (Tb.corePair 0).sphereLinkingNumber 0 1 = -1 :=
  h.1.eq_one_or_eq_neg_one_of_simplyConnectedSpace

/-- Real example, the surgery on the unknot with framing `0`. For every surgery presentation by
the round annulus of the cube with its vertical framing, the manifold has infinite cyclic first
homology, as `S² × S¹` has. -/
theorem IsSurgeryPresentation.nonempty_abelianization_mulEquiv_int_of_roundLinkTube
    {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    {Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty} {κ : Fin 1 → Fin Λ.graph.ribbons}
    {T : InManifold C o} (h : IsSurgeryPresentation roundLinkTube φ Λ κ T) (x : M) :
    Nonempty (Abelianization (FundamentalGroup M x) ≃* Multiplicative ℤ) :=
  nonempty_abelianization_mulEquiv_int_of_isSurgeryMap_roundLinkTube h.1 x

/-- Failing example. The manifold of a surgery presentation by the round annulus with its
vertical framing is not simply connected: the 3-sphere has no such presentation. -/
theorem IsSurgeryPresentation.not_simplyConnectedSpace_of_roundLinkTube
    {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    {Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty} {κ : Fin 1 → Fin Λ.graph.ribbons}
    {T : InManifold C o} (h : IsSurgeryPresentation roundLinkTube φ Λ κ T) :
    ¬ SimplyConnectedSpace M :=
  not_simplyConnectedSpace_of_isSurgeryMap_roundLinkTube h.1

/-- In a surgery presentation the annulus over a component of the link is that component, read
in the 3-sphere. -/
theorem IsSurgeryPresentation.sphereChart_strand {Tb : Knot.Tube L}
    {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    {Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty} {κ : Fin n → Fin Λ.graph.ribbons}
    {T : InManifold C o} (h : IsSurgeryPresentation Tb φ Λ κ T) (i : Fin n) (s : ℝ) :
    sphereChart (Λ.strand (κ i) s) = L i (2 * Real.pi * s) := by
  obtain ⟨ε, -, hε⟩ := (h.2.2.1 i).2.2
  have := hε s 0 ⟨le_rfl, zero_le_one⟩
  simpa [Tb.core'] using this

/-- In a surgery presentation the push-off of the annulus over a component along its framing is
the parallel of the tube: the framing of the annulus is the framing of the surgery. -/
theorem IsSurgeryPresentation.exists_sphereChart_pushoff {Tb : Knot.Tube L}
    {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    {Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty} {κ : Fin n → Fin Λ.graph.ribbons}
    {T : InManifold C o} (h : IsSurgeryPresentation Tb φ Λ κ T) (i : Fin n) :
    ∃ ε > (0 : ℝ), ∀ s : ℝ,
      sphereChart (Λ.strand (κ i) s + ε • Λ.framing (κ i) s) = Tb i (2 * Real.pi * s, 1) := by
  obtain ⟨ε, hε0, hε⟩ := (h.2.2.1 i).2.2
  refine ⟨ε, hε0, fun s => ?_⟩
  have := hε s 1 ⟨zero_le_one, le_rfl⟩
  simpa using this

/-- Failing example. Two components of the link cannot lie over the same annulus. -/
theorem not_isSurgeryPresentation_of_eq {Tb : Knot.Tube L}
    {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    {Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty} {κ : Fin n → Fin Λ.graph.ribbons}
    {T : InManifold C o} {i j : Fin n} (hij : i ≠ j) (hκ : κ i = κ j) :
    ¬ IsSurgeryPresentation Tb φ Λ κ T := fun h => hij (h.2.1 hκ)

/-- Failing example. The round annulus directed against its parametrization is not a presentation
by a link of which it is a component: the annuli over the components of the link run along them,
so that a class induces a colour of each component and not its opposite. -/
theorem not_isSurgeryPresentation_roundAnnulus_reversed (X : C) {Tb : Knot.Tube L}
    {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M} {T : InManifold C o} (i : Fin n)
    (κ : Fin n → Fin (Diagram.roundAnnulus X false).graph.ribbons) :
    ¬ IsSurgeryPresentation Tb φ (Diagram.roundAnnulus X false) κ T := fun h =>
  Bool.false_ne_true (h.2.2.1 i).2.1

/-! ### Computable presentations -/

/-- A computable surgery presentation is a surgery presentation with its induced colouring. -/
theorem IsComputablePresentation.isSurgeryPresentation {T : InManifold C o}
    {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    {Tb : Knot.Tube L} {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    {Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty} {κ : Fin n → Fin Λ.graph.ribbons}
    {g : Fin Λ.graph.ribbons → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (h : IsComputablePresentation T w Tb φ Λ κ g) :
    IsSurgeryPresentation Tb φ Λ κ T ∧ IsPresentationColouring Tb φ Λ κ T w g :=
  ⟨h.1.1, h.1⟩

/-- Failing example. A presentation is not computable when the induced colouring is integral on
some component of the link. -/
theorem not_isComputablePresentation_of_integral {T : InManifold C o}
    {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    {Tb : Knot.Tube L} {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    {Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty} {κ : Fin n → Fin Λ.graph.ribbons}
    {g : Fin Λ.graph.ribbons → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)} (i : Fin n) (k : ℤ)
    (hk : g (κ i) = ((k : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) :
    ¬ IsComputablePresentation T w Tb φ Λ κ g := by
  rintro ⟨-, ⟨-, h⟩ | ⟨h, -⟩⟩
  · exact h i k hk
  · subst h
    exact i.elim0

/-- With an empty link, a computable presentation has a ribbon with a projective colour. -/
theorem IsComputablePresentation.exists_projective {T : InManifold C o}
    {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0}
    {Tb : Knot.Tube L} {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    {Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty} {κ : Fin 0 → Fin Λ.graph.ribbons}
    {g : Fin Λ.graph.ribbons → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (h : IsComputablePresentation T w Tb φ Λ κ g) : ∃ ρ, Projective (Λ.colouring.ribbon ρ) := by
  obtain ⟨-, ⟨h, -⟩ | ⟨-, h⟩⟩ := h
  · exact absurd rfl h
  · exact h

/-! ### Uniqueness of the induced colouring -/

/-- In a surgery presentation, a point of space that is on none of the annuli over the link goes
to the complement of the link under the inverse stereographic projection. -/
theorem IsSurgeryPresentation.sphereChart_mem_complement {Tb : Knot.Tube L}
    {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    {Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty} {κ : Fin n → Fin Λ.graph.ribbons}
    {T : InManifold C o} (h : IsSurgeryPresentation Tb φ Λ κ T) {q : ℝ × ℝ × ℝ}
    (hq : ∀ i s, q ≠ Λ.strand (κ i) s) :
    sphereChart q ∈ (L.complement : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
  rw [SetLike.mem_coe, Knot.Link.mem_complement]
  intro i t ht
  obtain ⟨-, -, ε, hε, hA⟩ := h.2.2.1 i
  have h1 := hA (t / (2 * Real.pi)) 0 ⟨le_rfl, zero_le_one⟩
  have h2 : 2 * Real.pi * (t / (2 * Real.pi)) = t := by
    field_simp
  simp only [zero_mul, zero_smul, add_zero, Complex.ofReal_zero, h2] at h1
  rw [Tb.core' i, ht] at h1
  exact hq i _ (sphereChart_injective h1).symm

/-- The induced colouring is unique. A class induces at most one colouring of the ribbons of a
surgery presentation: every ribbon of the drawing has a meridian disc, and the boundary of the
disc, read in the 3-sphere and carried by the surgery map, is a closed curve in the complement
of the graph, on which the class has one value. -/
theorem IsPresentationColouring.unique {Tb : Knot.Tube L}
    {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    {Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty} {κ : Fin n → Fin Λ.graph.ribbons}
    {T : InManifold C o} {G : Type*} [AddCommGroup G]
    {w : singularCohomologyB ℤ ↥(T.support)ᶜ G 1} {g g' : Fin Λ.graph.ribbons → G}
    (h : IsPresentationColouring Tb φ Λ κ T w g)
    (h' : IsPresentationColouring Tb φ Λ κ T w g') : g = g' := by
  funext ρ
  obtain ⟨p, u, v, μ, hd, hμ⟩ := h.1.exists_meridian ρ
  rw [← h.2 ρ p u v hd μ hμ, ← h'.2 ρ p u v hd μ hμ]

/-- The colouring of a computable presentation is determined by the rest: the triple, the link
with its tube, the surgery map and the diagram admit at most one colouring `g_w`. -/
theorem IsComputablePresentation.colouring_unique {T : InManifold C o}
    {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    {Tb : Knot.Tube L} {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    {Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty} {κ : Fin n → Fin Λ.graph.ribbons}
    {g g' : Fin Λ.graph.ribbons → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (h : IsComputablePresentation T w Tb φ Λ κ g)
    (h' : IsComputablePresentation T w Tb φ Λ κ g') : g = g' :=
  h.1.unique h'.1

/-- An induced colouring is a colouring of a surgery presentation. -/
theorem IsPresentationColouring.isSurgeryPresentation {Tb : Knot.Tube L}
    {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    {Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty} {κ : Fin n → Fin Λ.graph.ribbons}
    {T : InManifold C o} {G : Type*} [AddCommGroup G]
    {w : singularCohomologyB ℤ ↥(T.support)ᶜ G 1} {g : Fin Λ.graph.ribbons → G}
    (h : IsPresentationColouring Tb φ Λ κ T w g) : IsSurgeryPresentation Tb φ Λ κ T :=
  h.1

/-- Real example and failing examples. On a surgery presentation the zero class induces the
zero colouring, and no other. -/
theorem isPresentationColouring_zero_iff {Tb : Knot.Tube L}
    {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    {Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty} {κ : Fin n → Fin Λ.graph.ribbons}
    {T : InManifold C o} {G : Type*} [AddCommGroup G] (hP : IsSurgeryPresentation Tb φ Λ κ T)
    (g : Fin Λ.graph.ribbons → G) :
    IsPresentationColouring Tb φ Λ κ T (0 : singularCohomologyB ℤ ↥(T.support)ᶜ G 1) g ↔
      g = 0 :=
  ⟨fun h => h.unique (isPresentationColouring_zero hP),
    fun h => h ▸ isPresentationColouring_zero hP⟩

/-- The colouring of a computable presentation is not integral on any component of the link. -/
theorem IsComputablePresentation.ne_intCast {T : InManifold C o}
    {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    {Tb : Knot.Tube L} {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    {Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty} {κ : Fin n → Fin Λ.graph.ribbons}
    {g : Fin Λ.graph.ribbons → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (h : IsComputablePresentation T w Tb φ Λ κ g) (i : Fin n) (k : ℤ) :
    g (κ i) ≠ ((k : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :=
  fun hk => not_isComputablePresentation_of_integral i k hk h

/-- Failing example. With the zero class a presentation with a non-empty link is never
computable: the induced colouring is zero, an integer, on the components of the link. -/
theorem not_isComputablePresentation_zero_of_ne_zero {T : InManifold C o} {Tb : Knot.Tube L}
    {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    {Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty} {κ : Fin n → Fin Λ.graph.ribbons}
    {g : Fin Λ.graph.ribbons → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)} (hn : n ≠ 0) :
    ¬ IsComputablePresentation T 0 Tb φ Λ κ g := by
  intro h
  have hg : g = 0 := (isPresentationColouring_zero_iff h.1.1 g).1 h.1
  have i : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
  refine not_isComputablePresentation_of_integral i 0 ?_ h
  rw [hg, Pi.zero_apply, Int.cast_zero, QuotientAddGroup.mk_zero]

/-- Real example and failing examples. With the zero class, a presentation is computable exactly
when the link is empty, the colouring is zero and some ribbon of the graph has a projective
colour. -/
theorem isComputablePresentation_zero_iff {T : InManifold C o} {Tb : Knot.Tube L}
    {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    {Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty} {κ : Fin n → Fin Λ.graph.ribbons}
    {g : Fin Λ.graph.ribbons → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)} :
    IsComputablePresentation T 0 Tb φ Λ κ g ↔
      n = 0 ∧ IsSurgeryPresentation Tb φ Λ κ T ∧ g = 0 ∧
        ∃ ρ, Projective (Λ.colouring.ribbon ρ) := by
  constructor
  · intro h
    have hn : n = 0 := by
      by_contra hn
      exact not_isComputablePresentation_zero_of_ne_zero hn h
    exact ⟨hn, h.1.1, (isPresentationColouring_zero_iff h.1.1 g).1 h.1,
      (h.2.resolve_left fun h' => h'.1 hn).2⟩
  · rintro ⟨hn, hP, hg, hρ⟩
    exact ⟨(isPresentationColouring_zero_iff hP g).2 hg, Or.inr ⟨hn, hρ⟩⟩

/-- Failing example. A diagram without ribbons is not a computable presentation, whatever the
class: there is neither a component of the link nor an edge with a projective colour. -/
theorem not_isComputablePresentation_of_ribbons_eq_zero {T : InManifold C o}
    {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    {Tb : Knot.Tube L} {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    {Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty} {κ : Fin n → Fin Λ.graph.ribbons}
    {g : Fin Λ.graph.ribbons → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (h0 : Λ.graph.ribbons = 0) : ¬ IsComputablePresentation T w Tb φ Λ κ g := by
  rintro ⟨-, ⟨hn, -⟩ | ⟨-, ρ, -⟩⟩
  · exact (Fin.cast h0 (κ ⟨0, Nat.pos_of_ne_zero hn⟩)).elim0
  · exact (Fin.cast h0 ρ).elim0

end General

section Colouring

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]

/-! ### Induced colourings -/

/-- The induced colouring is additive in the class. -/
theorem IsPresentationColouring.add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type u}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {o : Manifold.Orientation I M}
    {G : Type*} [AddCommGroup G] {n : ℕ}
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {Tb : Knot.Tube L}
    {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    {Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty} {κ : Fin n → Fin Λ.graph.ribbons}
    {T : InManifold C o}
    {w w' : singularCohomologyB ℤ ↥(T.support)ᶜ G 1} {g g' : Fin Λ.graph.ribbons → G}
    (h : IsPresentationColouring Tb φ Λ κ T w g)
    (h' : IsPresentationColouring Tb φ Λ κ T w' g') :
    IsPresentationColouring Tb φ Λ κ T (w + w') (g + g') := by
  refine ⟨h.1, fun ρ p a b hd μ hμ => ?_⟩
  rw [map_add, h.2 ρ p a b hd μ hμ, h'.2 ρ p a b hd μ hμ]
  rfl

/-- The colouring induced by the opposite class is the opposite colouring. -/
theorem IsPresentationColouring.neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type u}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {o : Manifold.Orientation I M}
    {G : Type*} [AddCommGroup G] {n : ℕ}
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {Tb : Knot.Tube L}
    {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    {Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty} {κ : Fin n → Fin Λ.graph.ribbons}
    {T : InManifold C o} {w : singularCohomologyB ℤ ↥(T.support)ᶜ G 1}
    {g : Fin Λ.graph.ribbons → G} (h : IsPresentationColouring Tb φ Λ κ T w g) :
    IsPresentationColouring Tb φ Λ κ T (-w) (-g) := by
  refine ⟨h.1, fun ρ p a b hd μ hμ => ?_⟩
  rw [map_neg, h.2 ρ p a b hd μ hμ]
  rfl

/-- Property. For a ribbon graph of the 3-sphere drawn in the cube and presented by the empty
link, a colouring is induced by a class exactly when the class takes, on the boundary of every
flat meridian disc of a ribbon of the drawing, read in the 3-sphere, the value that the colouring
gives to the ribbon. -/
theorem isPresentationColouring_sphereGraph_iff
    (Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty) (κ : Fin 0 → Fin Λ.graph.ribbons)
    {G : Type*} [AddCommGroup G] (w : singularCohomologyB ℤ ↥((sphereGraph Λ).support)ᶜ G 1)
    (g : Fin Λ.graph.ribbons → G) :
    IsPresentationColouring emptyTube id Λ κ (sphereGraph Λ) w g ↔
      ∀ (ρ : Fin Λ.graph.ribbons) (p a b : ℝ × ℝ × ℝ), Λ.IsMeridianDisc ρ p a b →
        ∀ μ : C(Circle, ↥((sphereGraph Λ).support)ᶜ),
          (∀ z : Circle, ((μ z : ↥((sphereGraph Λ).support)ᶜ) :
              Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
            sphereChart (p + (z : ℂ).re • a + (z : ℂ).im • b)) →
          singularCohomologyB.evalLoop ℤ G (FundamentalGroup.circleLoop μ) w = g ρ :=
  ⟨fun h => h.2, fun h => ⟨isSurgeryPresentation_sphereGraph Λ κ, h⟩⟩

/-- Property. For a ribbon graph of the 3-sphere drawn in the cube and presented by the empty
link, the induced colouring gives values of the class on meridians of the ribbons of the graph,
in the sense of `RibbonGraphB.InManifold.IsMeridian`: every ribbon `ρ` of the drawing has a
meridian of the edge that it draws, on which the class takes the value `g ρ`. -/
theorem IsPresentationColouring.exists_isMeridian_sphereGraph
    {Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty} {κ : Fin 0 → Fin Λ.graph.ribbons}
    {G : Type*} [AddCommGroup G] {w : singularCohomologyB ℤ ↥((sphereGraph Λ).support)ᶜ G 1}
    {g : Fin Λ.graph.ribbons → G}
    (h : IsPresentationColouring emptyTube id Λ κ (sphereGraph Λ) w g)
    (ρ : Fin Λ.graph.ribbons) :
    ∃ μ : C(Circle, ↥((sphereGraph Λ).support)ᶜ),
      (sphereGraph Λ).IsMeridian ((sphereDrawing Λ).edge ρ) μ ∧
        singularCohomologyB.evalLoop ℤ G (FundamentalGroup.circleLoop μ) w = g ρ := by
  obtain ⟨p, a, b, hd, -⟩ := Λ.exists_isMeridianDisc ρ isOpen_univ (subset_univ _)
  obtain ⟨μ, hμ, hμ'⟩ : ∃ μ : C(Circle, ↥((sphereGraph Λ).support)ᶜ),
      (sphereGraph Λ).IsMeridian ((sphereDrawing Λ).edge ρ) μ ∧ ∀ z : Circle,
        ((μ z : ↥((sphereGraph Λ).support)ᶜ) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
          sphereChart (p + (z : ℂ).re • a + (z : ℂ).im • b) :=
    (sphereDrawing Λ).exists_isMeridian_of_isMeridianDisc hd (fun _ _ _ => mem_univ _)
  exact ⟨μ, hμ, h.2 ρ p a b hd μ hμ'⟩

/-- Property. In a compatible triple of the 3-sphere presented by the empty link, with the induced
colouring `g`, the colour of each ribbon `ρ` of the drawing is homogeneous of degree `g ρ`. -/
theorem hasDegree_of_isPresentationColouring {r : ℕ} [NeZero r]
    (Λ : Diagram (Boundary.empty : Boundary (QuantumGroup.UnrolledSl2.WeightModuleB r))
      Boundary.empty) (κ : Fin 0 → Fin Λ.graph.ribbons)
    (w : singularCohomologyB ℤ ↥((sphereGraph Λ).support)ᶜ
      (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1)
    (g : Fin Λ.graph.ribbons → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (h : IsPresentationColouring emptyTube id Λ κ (sphereGraph Λ) w g)
    (hc : IsCompatible r (sphereGraph Λ) w) (ρ : Fin Λ.graph.ribbons) :
    QuantumGroup.UnrolledSl2.WeightModuleB.hasDegree r (g ρ) (Λ.colouring.ribbon ρ) := by
  obtain ⟨μ, hμ, hval⟩ := h.exists_isMeridian_sphereGraph ρ
  have h1 := hc _ _ ((sphereDrawing Λ).isEdge ρ) μ hμ
  rwa [hval] at h1

/-- Real example and failing examples. The unknot of the 3-sphere drawn by the round annulus
coloured by `X`, with the class that takes the value `a` on the loops winding once around it, is
a compatible triple exactly when `X` is homogeneous of degree `a`, for the annulus directed as
its parametrization, or `-a`, for the annulus directed against it: all the meridians of the
annulus, and not only the flat ones of the drawing, carry this value. -/
theorem isCompatible_sphereGraph_roundAnnulus_iff {r : ℕ} [NeZero r]
    (X : QuantumGroup.UnrolledSl2.WeightModuleB r) (d : Bool)
    (a : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    IsCompatible r (sphereGraph (Diagram.roundAnnulus X d))
        (sphereRoundClass X d (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) a) ↔
      QuantumGroup.UnrolledSl2.WeightModuleB.hasDegree r (roundSign d • a) X := by
  constructor
  · intro hc
    obtain ⟨μ, hμ, -⟩ : ∃ μ : C(Circle, ↥((sphereGraph (Diagram.roundAnnulus X d)).support)ᶜ),
        (sphereGraph (Diagram.roundAnnulus X d)).IsMeridian
          ((sphereDrawing (Diagram.roundAnnulus X d)).edge (0 : Fin 1)) μ ∧ ∀ z : Circle,
          ((μ z : ↥((sphereGraph (Diagram.roundAnnulus X d)).support)ᶜ) :
            Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
            sphereChart (_ + (z : ℂ).re • _ + (z : ℂ).im • _) :=
      (sphereDrawing (Diagram.roundAnnulus X d)).exists_isMeridian_of_isMeridianDisc
        (Diagram.isMeridianDisc_roundAnnulus X d (0 : Fin 1)) (fun _ _ _ => mem_univ _)
    have h1 := hc _ _ ((sphereDrawing (Diagram.roundAnnulus X d)).isEdge (0 : Fin 1)) μ hμ
    rwa [evalLoop_sphereRoundClass_of_isMeridian X d a _ μ hμ] at h1
  · intro h e Y he μ hμ
    obtain ⟨ρ, rfl⟩ := he.exists_ribbon (P := sphereDrawing (Diagram.roundAnnulus X d))
    rw [evalLoop_sphereRoundClass_of_isMeridian X d a _ μ hμ]
    exact h

/-- Failing example. A constant map of the 3-sphere presents nothing, so no colouring is induced
through it, whatever the class. -/
theorem not_isPresentationColouring_const
    (Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty) (κ : Fin 0 → Fin Λ.graph.ribbons)
    (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (T : InManifold C (Manifold.sphereOrientation 3)) {G : Type*} [AddCommGroup G]
    (w : singularCohomologyB ℤ ↥(T.support)ᶜ G 1) (g : Fin Λ.graph.ribbons → G) :
    ¬ IsPresentationColouring emptyTube (fun _ => y) Λ κ T w g :=
  fun h => not_isSurgeryPresentation_const Λ κ y T h.1

/-- Real example and failing examples. For the unknot of the 3-sphere drawn by the round
annulus, presented by the empty link, and the class that takes the value `a` on the loops
winding once around it, the induced colouring of the annulus is `a` when the annulus is
directed as its parametrization and `-a` when it is directed against it, and no other
colouring is induced. -/
theorem isPresentationColouring_roundAnnulus_iff (X : C) (d : Bool) {G : Type*}
    [AddCommGroup G] (a : G) (κ : Fin 0 → Fin (Diagram.roundAnnulus X d).graph.ribbons)
    (g : Fin (Diagram.roundAnnulus X d).graph.ribbons → G) :
    IsPresentationColouring emptyTube id (Diagram.roundAnnulus X d) κ
        (sphereGraph (Diagram.roundAnnulus X d)) (sphereRoundClass X d G a) g ↔
      ∀ ρ, g ρ = roundSign d • a :=
  isPresentationColouring_sphereRoundClass_iff X d a κ g

/-- Failing example. The zero colouring is not induced by a class with a non-zero value on the
meridian. -/
theorem not_isPresentationColouring_roundAnnulus_zero (X : C) (d : Bool) {G : Type*}
    [AddCommGroup G] {a : G} (ha : a ≠ 0)
    (κ : Fin 0 → Fin (Diagram.roundAnnulus X d).graph.ribbons) :
    ¬ IsPresentationColouring emptyTube id (Diagram.roundAnnulus X d) κ
      (sphereGraph (Diagram.roundAnnulus X d)) (sphereRoundClass X d G a) 0 := by
  rw [isPresentationColouring_roundAnnulus_iff]
  intro h
  have h0 : (0 : G) = roundSign d • a := h (0 : Fin 1)
  cases d
  · have h1 : (0 : G) = -a := by simpa [roundSign] using h0
    exact ha (neg_eq_zero.1 h1.symm)
  · have h1 : (0 : G) = a := by simpa [roundSign] using h0
    exact ha h1.symm

/-- Real example and failing examples. The empty presentation of the unknot coloured `X`, with
the class that takes the value `a` on the loops winding once around it and a colouring `g` of
the annulus, is computable exactly when `g` is the induced colouring, `a` or `-a` according to
the direction of the annulus, and `X` is projective. -/
theorem isComputablePresentation_roundAnnulus_class_iff (X : C) (d : Bool)
    (a : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (κ : Fin 0 → Fin (Diagram.roundAnnulus X d).graph.ribbons)
    (g : Fin (Diagram.roundAnnulus X d).graph.ribbons → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    IsComputablePresentation (sphereGraph (Diagram.roundAnnulus X d))
        (sphereRoundClass X d (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) a) emptyTube id
        (Diagram.roundAnnulus X d) κ g ↔ (∀ ρ, g ρ = roundSign d • a) ∧ Projective X := by
  constructor
  · rintro ⟨h, ⟨h0, -⟩ | ⟨-, ρ, hρ⟩⟩
    · exact absurd rfl h0
    · exact ⟨(isPresentationColouring_roundAnnulus_iff X d a κ g).1 h, hρ⟩
  · rintro ⟨h, hX⟩
    exact ⟨(isPresentationColouring_roundAnnulus_iff X d a κ g).2 h,
      Or.inr ⟨rfl, (0 : Fin 1), hX⟩⟩

/-- Real example and failing example, with a link. On the presentation of the empty graph by
the round annulus of the cube as surgery link, the zero class induces the zero colouring, which
is a colouring of a component of the link; for it the presentation is not computable, the
colour of the component being an integer. -/
theorem exists_isPresentationColouring_roundAnnulus_link (X : C) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) ∞ M) (o : Manifold.Orientation (𝓡 3) M)
      (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (Tb : Knot.Tube L)
      (φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M) (T : InManifold C o),
      IsPresentationColouring Tb φ (Diagram.roundAnnulus X true) (fun _ => (0 : Fin 1)) T
          (0 : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1) 0 ∧
        ¬ IsComputablePresentation T 0 Tb φ (Diagram.roundAnnulus X true)
          (fun _ => (0 : Fin 1)) 0 := by
  obtain ⟨M, _, _, _, o, φ, T, -, hP⟩ := exists_isSurgeryPresentation_roundLinkTube X
  exact ⟨M, inferInstance, inferInstance, inferInstance, o, roundLink, roundLinkTube, φ, T,
    isPresentationColouring_zero hP,
    not_isComputablePresentation_of_integral (0 : Fin 1) 0
      (by
        show (0 : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = _
        rw [Int.cast_zero, QuotientAddGroup.mk_zero])⟩

/-- Real example, a compatible triple with a computable presentation. For `α` not an integer
or an integer multiple of `r`, the unknot of the 3-sphere coloured by the typical module `V_α`
and directed as its parametrization, with the class that takes the value `α + r - 1` modulo `2`
on the loops winding once around it, is a compatible triple, and its presentation by the empty
link, with the induced colouring, is computable. -/
theorem isCompatible_isComputablePresentation_unknot {r : ℕ} [NeZero r] {α : ℂ}
    (hα : (∀ a : ℤ, α ≠ a) ∨ ∃ a : ℤ, α = a * r)
    (κ : Fin 0 → Fin (Diagram.roundAnnulus (QuantumGroup.UnrolledSl2.typicalModule r α)
      true).graph.ribbons) :
    IsCompatible r (sphereGraph (Diagram.roundAnnulus
          (QuantumGroup.UnrolledSl2.typicalModule r α) true))
        (sphereRoundClass (QuantumGroup.UnrolledSl2.typicalModule r α) true
          (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) ((α + r - 1 : ℂ) : ℂ ⧸ _)) ∧
      IsComputablePresentation
        (sphereGraph (Diagram.roundAnnulus (QuantumGroup.UnrolledSl2.typicalModule r α) true))
        (sphereRoundClass (QuantumGroup.UnrolledSl2.typicalModule r α) true
          (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) ((α + r - 1 : ℂ) : ℂ ⧸ _)) emptyTube id
        (Diagram.roundAnnulus (QuantumGroup.UnrolledSl2.typicalModule r α) true) κ
        (fun _ => ((α + r - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) := by
  have hC := (isComputablePresentation_roundAnnulus_class_iff
    (QuantumGroup.UnrolledSl2.typicalModule r α) true
    ((α + r - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) κ
    (fun _ => ((α + r - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))).2
    ⟨fun _ => by simp [roundSign],
      QuantumGroup.UnrolledSl2.WeightModuleB.projective_typicalModule hα⟩
  refine ⟨(isCompatible_sphereGraph_roundAnnulus_iff _ true _).2 ?_, hC⟩
  exact (QuantumGroup.UnrolledSl2.hasDegree_typicalModule_iff r α _).2 (by simp [roundSign])

/-- Real example and failing examples, with a link. On the presentation of the empty graph by
the round annulus of the cube as surgery link, every element `a` of `ℂ/2ℤ` is the colour that
some class induces on the component of the link; the presentation with this class is computable
exactly when `a` is not the class of an integer. -/
theorem exists_isComputablePresentation_roundAnnulus_link_iff (X : C)
    (a : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) ∞ M) (o : Manifold.Orientation (𝓡 3) M)
      (φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M) (T : InManifold C o)
      (w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1),
      T.support = ∅ ∧
        IsPresentationColouring roundLinkTube φ (Diagram.roundAnnulus X true)
          (fun _ => (0 : Fin 1)) T w (fun _ => a) ∧
        (IsComputablePresentation T w roundLinkTube φ (Diagram.roundAnnulus X true)
            (fun _ => (0 : Fin 1)) (fun _ => a) ↔
          ∀ k : ℤ, a ≠ ((k : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) := by
  obtain ⟨M, _, _, _, o, φ, T, w, hT, -, hP, hw⟩ :=
    exists_isSurgeryPresentation_roundLinkTube_evalLoop X a
  exact ⟨M, inferInstance, inferInstance, inferInstance, o, φ, T, w, hT, ⟨hP, hw⟩,
    fun h k hk => not_isComputablePresentation_of_integral (0 : Fin 1) k hk h,
    fun h => ⟨⟨hP, hw⟩, Or.inl ⟨one_ne_zero, fun _ k => h k⟩⟩⟩

/-- Real example, a compatible triple with a computable presentation by a knot. For the weight
modules of the unrolled quantum group, the round annulus of the cube as surgery link, with a
class that takes the value `1/2` modulo `2` on its meridians, is a computable presentation of a
compatible triple, the empty graph of the surgered manifold: the link is not empty and the
colour `1/2` of its component is not the class of an integer. -/
theorem exists_isCompatible_isComputablePresentation_roundAnnulus_link {r : ℕ} [NeZero r]
    (X : QuantumGroup.UnrolledSl2.WeightModuleB r) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) ∞ M) (o : Manifold.Orientation (𝓡 3) M)
      (φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M)
      (T : InManifold (QuantumGroup.UnrolledSl2.WeightModuleB r) o)
      (w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1),
      IsCompatible r T w ∧
        IsComputablePresentation T w roundLinkTube φ (Diagram.roundAnnulus X true)
          (fun _ => (0 : Fin 1))
          (fun _ => ((1 / 2 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) := by
  obtain ⟨M, _, _, _, o, φ, T, w, -, h0, hP, hw⟩ :=
    exists_isSurgeryPresentation_roundLinkTube_evalLoop X
      ((1 / 2 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
  exact ⟨M, inferInstance, inferInstance, inferInstance, o, φ, T, w,
    fun e _ _ μ hμ => absurd hμ (InManifold.not_isMeridian_of_strands_eq_empty h0 e μ),
    ⟨hP, hw⟩, Or.inl ⟨one_ne_zero, fun _ k => half_ne_intCast k⟩⟩

/-- Real example, with edges of integral colour. Only the components of the link need a colour that
is not integral. Surgery on the first of four loops, the round circle, gives `S² × S¹`, and a class
of this manifold with the value `1/2` on the meridians of the first loop vanishes on those of the
three others, which bound discs off the first: so the graph of the three others has a computable
presentation with the colour `0` on its edges. -/
theorem exists_isComputablePresentation_zero_edge (r : ℕ) [NeZero r] :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanHalfSpace 3) M)
      (_ : IsManifold (𝓡∂ 3) ∞ M) (o : Manifold.Orientation (𝓡∂ 3) M)
      (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (Tb : Knot.Tube L)
      (φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M)
      (T : InManifold (QuantumGroup.UnrolledSl2.WeightModuleB r) o)
      (w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1)
      (Λ : Diagram (Boundary.empty : Boundary (QuantumGroup.UnrolledSl2.WeightModuleB r))
        Boundary.empty)
      (κ : Fin 1 → Fin Λ.graph.ribbons)
      (g : Fin Λ.graph.ribbons → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)),
      IsComputablePresentation T w Tb φ Λ κ g ∧ ∃ ρ, g ρ = 0 := by
  classical
  let a : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ) := ((1 / 2 : ℂ) : ℂ ⧸ _)
  let col : Fin 4 → QuantumGroup.UnrolledSl2.WeightModuleB r :=
    fun _ => QuantumGroup.UnrolledSl2.typicalModule r 0
  have hP := Keychain.isSurgeryPresentation_drawing Keychain.isSurgeryMap_surgeryMap
    Keychain.loops.isLoopSystem col (Keychain.isAnnulusOf_loops col)
  let ι := Keychain.complVal Keychain.isSurgeryMap_surgeryMap Keychain.loops.isLoopSystem col
    (Keychain.isAnnulusOf_loops col)
  refine ⟨Keychain.Space, inferInstance, inferInstance, inferInstance, Keychain.orientation,
    roundLink, Keychain.tube, Keychain.surgeryMap, _,
    singularCohomologyB.map ℤ _ 1 ι (Keychain.windingClass a), _, _,
    fun ρ : Fin 4 => if ρ = 0 then a else 0,
    ⟨⟨hP, fun ρ p u v hd μ hμ => ?_⟩, Or.inl ⟨one_ne_zero, fun _ k => half_ne_intCast k⟩⟩,
    (1 : Fin 4), if_neg (by decide)⟩
  rw [singularCohomologyB.evalLoop_map]
  by_cases hρ : ρ = (0 : Fin 4)
  · subst hρ
    exact (Keychain.evalLoop_meridian_loops col a hd (ι.comp μ) hμ).trans (if_pos rfl).symm
  · refine Eq.trans ?_ (if_neg hρ).symm
    have hmem : ∀ x ∈ closedBall (0 : ℂ) 1,
        sphereChart (p + x.re • u + x.im • v) ∈ roundLink.complement := fun x hx =>
      sphereChart_mem_complement_of_forall_ne (fun i => (hP.2.2.1 i).2.2) fun i =>
        ne_strand_of_isMeridianDisc (hP.2.2.1 i).1 hρ hd (by
          have h1 : ‖x‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg x) (mem_closedBall_zero_iff.1 hx)
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h1
          linarith)
    refine singularCohomologyB.evalLoop_circleLoop_eq_zero (ι.comp μ)
      (f := fun x => Keychain.surgeryMap (sphereChart (p + x.re • u + x.im • v))) ?_ hμ _
    exact fun x hx => (ContinuousAt.comp (f := fun x : ℂ => sphereChart (p + x.re • u + x.im • v))
      (g := Keychain.surgeryMap) (Keychain.contMDiffAt_surgeryMap (hmem x hx)).continuousAt
      (continuous_sphereChart.comp (by fun_prop)).continuousAt).continuousWithinAt

/-- Real example, the product `S¹ × S²`. The surgery on the unknot with framing zero, the round
annulus of the cube, gives `S¹ × S²`; for every `a` in `(ℂ/2ℤ) ∖ (ℤ/2ℤ)` it is a computable
presentation, by a link with one component, of `S¹ × S²` with the empty graph and a class that
takes the value `a` on the meridians of the component. -/
theorem exists_isComputablePresentation_circle_prod_sphere (X : C)
    {a : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (ha : ∀ k : ℤ, a ≠ ((k : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) ∞ M) (o : Manifold.Orientation (𝓡 3) M)
      (φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M) (T : InManifold C o)
      (w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1),
      Nonempty (M ≃ₜ Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧ T.support = ∅ ∧
        IsComputablePresentation T w roundLinkTube φ (Diagram.roundAnnulus X true)
          (fun _ => (0 : Fin 1)) (fun _ => a) := by
  obtain ⟨M, _, _, _, o, φ, T, w, hT, hP, h⟩ :=
    exists_isComputablePresentation_roundAnnulus_link_iff X a
  exact ⟨M, inferInstance, inferInstance, inferInstance, o, φ, T, w,
    nonempty_homeomorph_of_isSurgeryMap_roundLinkTube hP.1.1, hT, h.2 ha⟩

end Colouring

end CGP
