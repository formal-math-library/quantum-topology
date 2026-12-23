/-
Tests for `Canon.CGP.SurgeryInvariant`.
-/
import Canon.CGP.CompatibleTriple
import Canon.CGP.ModifiedDim.Sanity
import Canon.CGP.SurgeryInvariant
import Canon.Lemmas.CGP.KirbyColor
import Canon.Lemmas.CGP.ModifiedDim
import Canon.Lemmas.CGP.ModifiedTrace
import Canon.Lemmas.CGP.PresentationMeridian
import Canon.Lemmas.CGP.RenormalizedGraph
import Canon.Lemmas.CGP.ReversedRibbons.Surgery
import Canon.Lemmas.CGP.RoundAnnulusValue
import Canon.Lemmas.CGP.RoundLinkClass
import Canon.Lemmas.CGP.SpherePresentation
import Canon.Lemmas.CGP.TripleDiffeomorphism
import Canon.Lemmas.Inertia.Basic
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold3.OrientedSurgeryLink
import Canon.Lemmas.Manifold3.OrientedSurgeryUnique
import Canon.Lemmas.Manifold3.SurgeryMap
import Canon.Lemmas.Manifold3.SurgeryMapDiffeomorph
import Canon.Lemmas.RefinedNotions.ColourDegeneration.ReversedLink
import Canon.Lemmas.RefinedNotions.DownwardGraphs.Comparison
import Canon.Lemmas.RefinedNotions.DownwardGraphs.Links
import Canon.Lemmas.QuantumGroup.TypicalDegree
import Canon.Lemmas.QuantumGroup.UnrolledProjective
import Canon.Lemmas.RibbonDiagram.ClosureFigure
import Canon.Lemmas.RibbonDiagram.Colours
import Canon.Lemmas.RibbonDiagram.FigureDiagram
import Canon.Lemmas.RibbonGraph.Carries
import Canon.Lemmas.RibbonGraph.CarriesInverse
import Canon.Lemmas.RibbonGraph.DrawingFigure
import Canon.Lemmas.RibbonGraph.InManifold
import Canon.Lemmas.RibbonGraph.InManifoldFigure
import Canon.Lemmas.RibbonGraph.InManifoldMap
import Canon.Lemmas.RibbonGraph.RoundAnnulus
import Canon.Lemmas.RibbonGraph.SpaceChart
import Canon.Lemmas.RibbonGraph.SphereGraph
import Canon.Lemmas.SingularCohomology.Basic
import Canon.Lemmas.SingularCohomology.EvalLoop

/-!
# Tests for the surgery invariant `N` and for diffeomorphisms of triples

* Diffeomorphisms of triples: the identity is one, exactly for equal classes; every
  orientation-preserving diffeomorphism is one, from a triple onto its image; an
  orientation-reversing diffeomorphism is not one; each of the classes of the two triples is
  determined by the diffeomorphism and the other class; the points of the graph go onto the
  points of the graph, so a triple with the empty graph is not diffeomorphic to a triple whose
  graph has a point; the complement of the graph goes onto the complement of the graph; the zero
  class comes from the zero class, and the classes add up; the colours of the ribbons are kept,
  so the unknots of the 3-sphere with two different colours are not diffeomorphic triples; the
  directions and the framings are kept: the identity of a manifold takes a graph only to the
  same graph, with the same ribbons, directions, framings, colours and coupons, so not the
  round unknot of the 3-sphere to the same unknot directed the other way; the inverse of a
  diffeomorphism of triples and the composite of two are diffeomorphisms of triples; meridians
  go to meridians of the same colours, with the same values of the classes.
* The normalisation factor: `1` for the empty link and for a knot with framing `0`, `Δ₊` for a
  knot with framing `1` and `Δ₋` for a knot with framing `-1`; for a knot with framing `f` it is
  `Δ₊`, `Δ₋` or `1` by the sign of `f`; `Δ₊ Δ₋` for a symmetric matrix of size two with
  negative determinant, as the linking matrix `((0, 1), (1, 0))` of the Hopf link with framings
  `0`.
* The surgery invariant, for `r ≥ 2` not divisible by `4`: a triple with a value is compatible;
  the unknot of the 3-sphere with framing `0`, coloured by a typical module `V_α` of degree `0`
  (`r` odd, `α` an even multiple of `r`), with the zero class, is a compatible triple with the
  value `d(α)`, the modified dimension, and the unknot with one full twist has the value
  `d(α) q^((α² - (r - 1)²) / 2)`; for odd `r` and `α = 0` these values are `1` and
  `q^(-(r - 1)² / 2)`; for any typical module `V_α`, `α` not an integer or an integer multiple of
  `r`, a class compatible with the unknot coloured `V_α` has the value `α + r - 1` on its
  meridians, and with every such class the value is `d(α)`, and `d(α) q^((α² - (r - 1)²) / 2)`
  with one full twist; in the 3-sphere with the zero class every value of `F'` on a graph with
  colours of degree `0` is a value of `N`: the closure of an expression cut on an edge coloured
  `V_α` has the value `d(α) ⟨T⟩`; the round unknot coloured by any typical module `V_α`, with the
  class of value `α + r - 1` on its meridians, is a compatible triple on which every value of `F'`
  is a value of `N`; a triple that is not compatible has no value, as the unknot or the Hopf link
  with a colour `V_α`, `α` not an integer, and the zero class; a triple with a value is Hausdorff
  and compact, so the triples of Euclidean space have no value, and there is no value for `r = 1`
  or for `4 ∣ r`; a triple with an integral class and no ribbon of projective colour, as the empty
  graph with the zero class, has no value; for a presentation by the empty link nothing is divided
  out, for one by a knot the value of `F'` is divided by `Δ₊`, by `Δ₋` or by `1`, by the sign of
  the framing, for one by an algebraically split link the factor is `Δ₊^p Δ₋^s` with `p` the
  number of positive and `s` the number of negative framings, and for a link of two components
  whose linking matrix has negative determinant, as the Hopf link with framings `0`, the factor is
  `Δ₊ Δ₋`; two triples with a diffeomorphism of triples between them, as a triple and its image
  under an orientation-preserving diffeomorphism with the class that pulls back to the given
  one, are compatible together and have the same values of `N`; with a surgery link: the round
  annulus with its vertical framing presents the empty graph of the manifold of the surgery on the
  unknot with framing `0`, with a class of value `1/2` on the meridian this is a compatible triple
  with a computable presentation, and every value of `F'` on the round annulus coloured by the Kirby
  colour `Ω_{1/2}` is a value of `N` on it; with a class of value `α`, not an integer, on the
  meridian, the manifold is not simply connected and `∑_{k ∈ H_r} d(α + k)²` is a value, for `r = 2`
  the number `2 / sin(π α / 2)²`, so `4` for `α = 1/2` and `8` for `α = 1/3`; a link in any colours
  and the link with all its components directed the other way, with the same colours, have the same
  values, for classes `ω` and `-ω`; the same holds for graphs with coupons, where projective colours
  are kept and the colours of the coupons are twisted by the Cartan involution; with the empty graph
  the classes `ω` and `-ω` have the same values.
* The source, in which a ribbon stands for its colour where it is directed downwards: its values on
  a graph, with coupons or without, are those of `N` on the graph with all its ribbons directed the
  other way, for the opposite class, and every graph comes from exactly one of the source in this
  way; on a link they are those of `N` on the link itself, for the same class; with coupons they are
  those of `N` on a graph in the same directions, where projective colours are kept.
-/

namespace CGP

universe u

open CategoryTheory MonoidalCategory Set QuantumGroup UnrolledSl2 AlgebraicTopology Metric
open scoped Manifold ContDiff Topology

section Triple

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type u} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M'] {o' : Manifold.Orientation I' M'}
  {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]
  {G : Type*} [AddCommGroup G]

/-- The restriction of the identity to the complement of a ribbon graph is the identity. -/
theorem restrict_refl_eq_id (T : RibbonGraphB.InManifold C o)
    (hm : MapsTo (Diffeomorph.refl I M ∞) (T.support)ᶜ (T.support)ᶜ)
    (hc : Continuous (hm.restrict (Diffeomorph.refl I M ∞) _ _)) :
    (⟨hm.restrict (Diffeomorph.refl I M ∞) _ _, hc⟩ : C(↥(T.support)ᶜ, ↥(T.support)ᶜ)) =
      ContinuousMap.id _ := by
  ext x
  rfl

/-- Real example. The identity is an orientation-preserving diffeomorphism of a triple with
itself. -/
theorem isTripleDiffeomorphism_refl (T : RibbonGraphB.InManifold C o)
    (w : singularCohomologyB ℤ ↥(T.support)ᶜ G 1) :
    IsTripleDiffeomorphism (Diffeomorph.refl I M ∞) T w T w := by
  refine ⟨fun p => Manifold.Orientation.preservesAt_id o p, T.carries_id, fun x hx => hx, ?_⟩
  exact (congrArg (fun g => singularCohomologyB.map ℤ G 1 g w)
    (restrict_refl_eq_id T _ _)).trans (by rw [singularCohomologyB.map_id]; rfl)

/-- The class matters: the identity is a diffeomorphism from `(M, T, w)` to `(M, T, w')` exactly
when `w' = w`. -/
theorem isTripleDiffeomorphism_refl_iff (T : RibbonGraphB.InManifold C o)
    (w w' : singularCohomologyB ℤ ↥(T.support)ᶜ G 1) :
    IsTripleDiffeomorphism (Diffeomorph.refl I M ∞) T w T w' ↔ w' = w := by
  constructor
  · rintro ⟨-, -, hm, h⟩
    have h2 := (congrArg (fun g => singularCohomologyB.map ℤ G 1 g w')
      (restrict_refl_eq_id T hm _)).symm.trans h
    simpa [singularCohomologyB.map_id] using h2
  · rintro rfl
    exact isTripleDiffeomorphism_refl T _

/-- The class of the source triple is determined: it is the pull-back of the class of the target
triple. -/
theorem IsTripleDiffeomorphism.class_unique {f : M ≃ₘ^∞⟮I, I'⟯ M'}
    {T : RibbonGraphB.InManifold C o} {w₁ w₂ : singularCohomologyB ℤ ↥(T.support)ᶜ G 1}
    {T' : RibbonGraphB.InManifold C o'} {w' : singularCohomologyB ℤ ↥(T'.support)ᶜ G 1}
    (h₁ : IsTripleDiffeomorphism f T w₁ T' w') (h₂ : IsTripleDiffeomorphism f T w₂ T' w') :
    w₁ = w₂ := by
  obtain ⟨-, -, hm₁, e₁⟩ := h₁
  obtain ⟨-, -, _, e₂⟩ := h₂
  exact e₁.symm.trans e₂

/-- A diffeomorphism of triples maps the graph onto the graph: the points of `T` go onto the
points of `T'`. -/
theorem IsTripleDiffeomorphism.image_support {f : M ≃ₘ^∞⟮I, I'⟯ M'}
    {T : RibbonGraphB.InManifold C o} {w : singularCohomologyB ℤ ↥(T.support)ᶜ G 1}
    {T' : RibbonGraphB.InManifold C o'} {w' : singularCohomologyB ℤ ↥(T'.support)ᶜ G 1}
    (h : IsTripleDiffeomorphism f T w T' w') : f '' T.support = T'.support :=
  h.2.1.image_support

/-- Failing example. The graph matters: no diffeomorphism of triples goes from a triple with the
empty graph to a triple whose graph has a point. -/
theorem not_isTripleDiffeomorphism_of_support_eq_empty {f : M ≃ₘ^∞⟮I, I'⟯ M'}
    {T : RibbonGraphB.InManifold C o} (w : singularCohomologyB ℤ ↥(T.support)ᶜ G 1)
    {T' : RibbonGraphB.InManifold C o'} (w' : singularCohomologyB ℤ ↥(T'.support)ᶜ G 1)
    (hT : T.support = ∅) (hT' : T'.support.Nonempty) : ¬ IsTripleDiffeomorphism f T w T' w' :=
  fun h => hT'.ne_empty (by rw [← h.image_support, hT, image_empty])

/-- Failing example. A diffeomorphism that reverses orientation at some point is not a
diffeomorphism of triples. -/
theorem not_isTripleDiffeomorphism_of_preservesAt_neg {f : M ≃ₘ^∞⟮I, I'⟯ M'}
    (T : RibbonGraphB.InManifold C o) (w : singularCohomologyB ℤ ↥(T.support)ᶜ G 1)
    (T' : RibbonGraphB.InManifold C o') (w' : singularCohomologyB ℤ ↥(T'.support)ᶜ G 1)
    {p : M} (hp : o.PreservesAt (-o') f p) : ¬ IsTripleDiffeomorphism f T w T' w' :=
  fun h => (h.1 p).not_neg hp

/-- Failing example. The identity is not a diffeomorphism of triples from a manifold to the same
manifold with the opposite orientation. -/
theorem not_isTripleDiffeomorphism_refl_neg [Nonempty M] (T : RibbonGraphB.InManifold C o)
    (w : singularCohomologyB ℤ ↥(T.support)ᶜ G 1) (T' : RibbonGraphB.InManifold C (-o))
    (w' : singularCohomologyB ℤ ↥(T'.support)ᶜ G 1) :
    ¬ IsTripleDiffeomorphism (Diffeomorph.refl I M ∞) T w T' w' := by
  obtain ⟨p⟩ := ‹Nonempty M›
  exact fun h => (Manifold.Orientation.preservesAt_id o p).not_neg (h.1 p)

/-- The classes of the two triples live on the complements of the graphs: a diffeomorphism of
triples maps the complement of `T` onto the complement of `T'`. -/
theorem IsTripleDiffeomorphism.image_compl_support {f : M ≃ₘ^∞⟮I, I'⟯ M'}
    {T : RibbonGraphB.InManifold C o} {w : singularCohomologyB ℤ ↥(T.support)ᶜ G 1}
    {T' : RibbonGraphB.InManifold C o'} {w' : singularCohomologyB ℤ ↥(T'.support)ᶜ G 1}
    (h : IsTripleDiffeomorphism f T w T' w') : f '' (T.support)ᶜ = (T'.support)ᶜ := by
  have hb : Function.Bijective (f : M → M') := f.bijective
  rw [image_compl_eq hb, h.image_support]

/-- Value. The zero class pulls back to the zero class: a diffeomorphism of triples onto a triple
with the zero class starts from a triple with the zero class. -/
theorem IsTripleDiffeomorphism.eq_zero {f : M ≃ₘ^∞⟮I, I'⟯ M'}
    {T : RibbonGraphB.InManifold C o} {w : singularCohomologyB ℤ ↥(T.support)ᶜ G 1}
    {T' : RibbonGraphB.InManifold C o'} (h : IsTripleDiffeomorphism f T w T' 0) : w = 0 := by
  obtain ⟨-, -, _, e⟩ := h
  rw [← e, map_zero]

/-- The pull-back of classes is additive: two diffeomorphisms of triples given by the same map
between the same graphs add up in the classes. -/
theorem IsTripleDiffeomorphism.add {f : M ≃ₘ^∞⟮I, I'⟯ M'}
    {T : RibbonGraphB.InManifold C o} {w₁ w₂ : singularCohomologyB ℤ ↥(T.support)ᶜ G 1}
    {T' : RibbonGraphB.InManifold C o'} {w₁' w₂' : singularCohomologyB ℤ ↥(T'.support)ᶜ G 1}
    (h₁ : IsTripleDiffeomorphism f T w₁ T' w₁') (h₂ : IsTripleDiffeomorphism f T w₂ T' w₂') :
    IsTripleDiffeomorphism f T (w₁ + w₂) T' (w₁' + w₂') := by
  obtain ⟨ho, hc, hm, e₁⟩ := h₁
  obtain ⟨-, -, _, e₂⟩ := h₂
  exact ⟨ho, hc, hm, (map_add _ _ _).trans (congrArg₂ (· + ·) e₁ e₂)⟩

/-- The class of the target triple is determined as well: a diffeomorphism of triples restricts
to a homeomorphism of the complements of the graphs, and the pull-back along it is injective. -/
theorem IsTripleDiffeomorphism.class_unique_right {f : M ≃ₘ^∞⟮I, I'⟯ M'}
    {T : RibbonGraphB.InManifold C o} {w : singularCohomologyB ℤ ↥(T.support)ᶜ G 1}
    {T' : RibbonGraphB.InManifold C o'} {w₁' w₂' : singularCohomologyB ℤ ↥(T'.support)ᶜ G 1}
    (h₁ : IsTripleDiffeomorphism f T w T' w₁') (h₂ : IsTripleDiffeomorphism f T w T' w₂') :
    w₁' = w₂' := by
  have himg := h₁.image_support
  obtain ⟨-, -, hm, e₁⟩ := h₁
  obtain ⟨-, -, hm₂, e₂⟩ := h₂
  have hm' : MapsTo f.symm (T'.support)ᶜ (T.support)ᶜ := by
    intro y hy hx
    exact hy (himg ▸ ⟨f.symm y, hx, f.apply_symm_apply y⟩)
  set F : C(↥(T.support)ᶜ, ↥(T'.support)ᶜ) :=
    ⟨hm.restrict f _ _, (f.continuous.comp continuous_subtype_val).subtype_mk _⟩ with hF
  set K : C(↥(T'.support)ᶜ, ↥(T.support)ᶜ) :=
    ⟨hm'.restrict f.symm _ _, (f.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩
    with hK
  have hFK : F.comp K = ContinuousMap.id _ := by
    ext y
    exact f.apply_symm_apply y
  have key : ∀ c : singularCohomologyB ℤ ↥(T'.support)ᶜ G 1,
      singularCohomologyB.map ℤ G 1 K (singularCohomologyB.map ℤ G 1 F c) = c := by
    intro c
    have h := congrArg (fun g => g c) (singularCohomologyB.map_comp ℤ G 1 F K)
    simp only [hFK, singularCohomologyB.map_id, LinearMap.id_coe, id_eq, LinearMap.coe_comp,
      Function.comp_apply] at h
    exact h.symm
  rw [← key w₁', ← key w₂']
  exact congrArg _ (e₁.trans e₂.symm)

/-- A diffeomorphism of triples keeps the colours: the ribbons of the two graphs have the same
colours. -/
theorem IsTripleDiffeomorphism.exists_colour_iff {f : M ≃ₘ^∞⟮I, I'⟯ M'}
    {T : RibbonGraphB.InManifold C o} {w : singularCohomologyB ℤ ↥(T.support)ᶜ G 1}
    {T' : RibbonGraphB.InManifold C o'} {w' : singularCohomologyB ℤ ↥(T'.support)ᶜ G 1}
    (h : IsTripleDiffeomorphism f T w T' w') (V : C) :
    (∃ z ∈ T'.strands, z.2.2.2 = V) ↔ ∃ z ∈ T.strands, z.2.2.2 = V := by
  obtain ⟨-, ⟨hk, -⟩, -⟩ := h
  rw [hk]
  constructor
  · rintro ⟨-, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨z, hz, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨_, ⟨z, hz, rfl⟩, rfl⟩

/-- Failing example. The colours matter: no diffeomorphism of triples goes from a graph with a
ribbon of colour `V` to a graph without a ribbon of colour `V`. -/
theorem not_isTripleDiffeomorphism_of_colour {f : M ≃ₘ^∞⟮I, I'⟯ M'}
    {T : RibbonGraphB.InManifold C o} (w : singularCohomologyB ℤ ↥(T.support)ᶜ G 1)
    {T' : RibbonGraphB.InManifold C o'} (w' : singularCohomologyB ℤ ↥(T'.support)ᶜ G 1) {V : C}
    (hT : ∃ z ∈ T.strands, z.2.2.2 = V)
    (hT' : ∀ z ∈ T'.strands, z.2.2.2 ≠ V) : ¬ IsTripleDiffeomorphism f T w T' w' := by
  intro h
  obtain ⟨z, hz, hV⟩ := (h.exists_colour_iff V).2 hT
  exact hT' z hz hV

/-- Failing example. No diffeomorphism of the 3-sphere is a diffeomorphism of triples from the
unknot coloured `X` to the unknot coloured `Y`, for `X ≠ Y`, whatever the directions and the
classes. -/
theorem not_isTripleDiffeomorphism_unknot {X Y : C} (hXY : X ≠ Y) (d d' : Bool)
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (w : singularCohomologyB ℤ
      ↥((RibbonGraphB.sphereGraph (RibbonGraphB.Diagram.roundAnnulus X d)).support)ᶜ G 1)
    (w' : singularCohomologyB ℤ
      ↥((RibbonGraphB.sphereGraph (RibbonGraphB.Diagram.roundAnnulus Y d')).support)ᶜ G 1) :
    ¬ IsTripleDiffeomorphism f (RibbonGraphB.sphereGraph (RibbonGraphB.Diagram.roundAnnulus X d)) w
      (RibbonGraphB.sphereGraph (RibbonGraphB.Diagram.roundAnnulus Y d')) w' := by
  refine not_isTripleDiffeomorphism_of_colour w w' (V := X) ?_ ?_
  · exact ⟨_, (RibbonGraphB.sphereDrawing (RibbonGraphB.Diagram.roundAnnulus X d)
      ).mem_strands_graph_iff.2
        ⟨(0 : Fin 1), 0, ⟨le_rfl, zero_le_one⟩, 1, one_pos, 1, one_pos, 0, rfl⟩, rfl⟩
  · intro z hz h
    obtain ⟨ρ, s, hs, a, ha, b, hb, c, rfl⟩ :=
      (RibbonGraphB.sphereDrawing (RibbonGraphB.Diagram.roundAnnulus Y d')
        ).mem_strands_graph_iff.1 hz
    exact hXY h.symm

/-- Property from the source. The ribbons go to ribbons with their directions, framings and
colours, and the coupons to coupons with their colours and bases: the identity of a manifold is
a diffeomorphism of triples only from a graph to the same graph, with the same points, the same
ribbons, each with its direction, its framing and its colour, and the same coupons. -/
theorem IsTripleDiffeomorphism.eq_of_refl {T T' : RibbonGraphB.InManifold C o}
    {w : singularCohomologyB ℤ ↥(T.support)ᶜ G 1} {w' : singularCohomologyB ℤ ↥(T'.support)ᶜ G 1}
    (hf : IsTripleDiffeomorphism (Diffeomorph.refl I M ∞) T w T' w') : T' = T := by
  obtain ⟨-, hc, -⟩ := hf
  have hc' := T.carries_id
  exact RibbonGraphB.InManifold.ext_figure
    (Prod.ext (hc.1.trans hc'.1.symm)
      ((RibbonGraphB.InManifold.carries_iff.1 hc).2.trans
        (RibbonGraphB.InManifold.carries_iff.1 hc').2.symm))

/-- Failing example. The direction of a ribbon is kept: the identity of the 3-sphere is not a
diffeomorphism of triples from the round unknot to the same unknot directed the other way,
whatever the colour and the classes. -/
theorem not_isTripleDiffeomorphism_refl_roundAnnulus_not (X : C) (d : Bool)
    (w : singularCohomologyB ℤ
      ↥((RibbonGraphB.sphereGraph (RibbonGraphB.Diagram.roundAnnulus X d)).support)ᶜ G 1)
    (w' : singularCohomologyB ℤ
      ↥((RibbonGraphB.sphereGraph (RibbonGraphB.Diagram.roundAnnulus X (!d))).support)ᶜ G 1) :
    ¬ IsTripleDiffeomorphism
      (Diffeomorph.refl (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞)
      (RibbonGraphB.sphereGraph (RibbonGraphB.Diagram.roundAnnulus X d)) w
      (RibbonGraphB.sphereGraph (RibbonGraphB.Diagram.roundAnnulus X (!d))) w' := by
  intro hf
  have heq := hf.eq_of_refl
  have hz := (RibbonGraphB.sphereDrawing (RibbonGraphB.Diagram.roundAnnulus X d)
    ).mem_strands_graph_iff.2
      ⟨(0 : Fin 1), 0, ⟨le_rfl, zero_le_one⟩, 1, one_pos, 1, one_pos, 0, rfl⟩
  have hz' := (RibbonGraphB.sphereDrawing (RibbonGraphB.Diagram.roundAnnulus X (!d))
    ).mem_strands_graph_iff.2
      ⟨(0 : Fin 1), 0, ⟨le_rfl, zero_le_one⟩, 1, one_pos, 1, one_pos, 0, rfl⟩
  have hz'' := (congrArg (fun T : RibbonGraphB.InManifold C (Manifold.sphereOrientation 3) =>
    T.strands) heq).subst (motive := fun S => _ ∈ S) hz'
  obtain ⟨-, t, ht, e⟩ := RibbonGraphB.InManifold.eq_of_mem_strands _ hz hz''
  have hinj := (RibbonGraphB.bijective_mfderiv_stereoInv_coords (RibbonGraphB.roundStrand 0)).1
  have e' : ((1 : ℝ) * RibbonGraphB.outward (!d)) • deriv RibbonGraphB.roundStrand 0 =
      t • (((1 : ℝ) * RibbonGraphB.outward d) • deriv RibbonGraphB.roundStrand 0) :=
    hinj (e.trans (map_smul _ t _).symm)
  have e2 : (((1 : ℝ) * RibbonGraphB.outward (!d)) • deriv RibbonGraphB.roundStrand 0).2.1 =
      (t • (((1 : ℝ) * RibbonGraphB.outward d) • deriv RibbonGraphB.roundStrand 0)).2.1 :=
    congrArg (fun z : ℝ × ℝ × ℝ => z.2.1) e'
  rw [RibbonGraphB.deriv_roundStrand] at e2
  simp only [Prod.smul_mk, smul_eq_mul, mul_zero, Real.cos_zero] at e2
  have hpi := Real.pi_pos
  cases d <;> simp [RibbonGraphB.outward] at e2 <;> nlinarith

/-- Real example, other than the identity. An orientation-preserving diffeomorphism `f : M → M'`
is a diffeomorphism of triples from every triple `(M, T, ω)` onto its image: the graph `f(T)`,
whose points, ribbons and coupons are the images of those of `T`, with the class whose pull-back
along `f` is `ω`. -/
theorem exists_isTripleDiffeomorphism_mapDiffeomorph (f : M ≃ₘ^∞⟮I, I'⟯ M')
    (hf : o.Preserves o' f) (T : RibbonGraphB.InManifold C o)
    (w : singularCohomologyB ℤ ↥(T.support)ᶜ G 1) :
    ∃ w' : singularCohomologyB ℤ ↥((T.mapDiffeomorph f hf).support)ᶜ G 1,
      IsTripleDiffeomorphism f T w (T.mapDiffeomorph f hf) w' := by
  have hsupp : (T.mapDiffeomorph f hf).support = f '' T.support :=
    T.mapDiffeomorph_support f hf
  have hm : MapsTo f (T.support)ᶜ ((T.mapDiffeomorph f hf).support)ᶜ := by
    intro x hx hx'
    rw [hsupp] at hx'
    obtain ⟨y, hy, hxy⟩ := hx'
    exact hx (f.injective hxy ▸ hy)
  have hm' : MapsTo f.symm ((T.mapDiffeomorph f hf).support)ᶜ (T.support)ᶜ := by
    intro y hy hx
    exact hy (hsupp ▸ ⟨f.symm y, hx, f.apply_symm_apply y⟩)
  set F : C(↥(T.support)ᶜ, ↥((T.mapDiffeomorph f hf).support)ᶜ) :=
    ⟨hm.restrict f _ _, (f.continuous.comp continuous_subtype_val).subtype_mk _⟩ with hF
  set K : C(↥((T.mapDiffeomorph f hf).support)ᶜ, ↥(T.support)ᶜ) :=
    ⟨hm'.restrict f.symm _ _, (f.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩
    with hK
  have hKF : K.comp F = ContinuousMap.id _ := by
    ext x
    exact f.symm_apply_apply x
  refine ⟨singularCohomologyB.map ℤ G 1 K w, hf, T.carries_mapDiffeomorph f hf, hm, ?_⟩
  · have h := congrArg (fun g => g w) (singularCohomologyB.map_comp ℤ G 1 K F)
    simp only [hKF, singularCohomologyB.map_id, LinearMap.id_coe, id_eq, LinearMap.coe_comp,
      Function.comp_apply] at h
    exact h.symm

end Triple

section TripleInverse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type u} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M'] {o' : Manifold.Orientation I' M'}
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*}
  [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''} {M'' : Type u}
  [TopologicalSpace M''] [ChartedSpace H'' M''] [IsManifold I'' ∞ M'']
  {o'' : Manifold.Orientation I'' M''}
  {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]
  {G : Type*} [AddCommGroup G]

/-- Property from the source: diffeomorphisms of triples have inverses. If `f` is a
diffeomorphism of triples from `(M, T, ω)` to `(M', T', ω')`, its inverse is a diffeomorphism of
triples from `(M', T', ω')` to `(M, T, ω)`. -/
theorem isTripleDiffeomorphism_symm {f : M ≃ₘ^∞⟮I, I'⟯ M'}
    {T : RibbonGraphB.InManifold C o} {w : singularCohomologyB ℤ ↥(T.support)ᶜ G 1}
    {T' : RibbonGraphB.InManifold C o'} {w' : singularCohomologyB ℤ ↥(T'.support)ᶜ G 1}
    (h : IsTripleDiffeomorphism f T w T' w') : IsTripleDiffeomorphism f.symm T' w' T w :=
  h.symm

/-- Property from the source: a diffeomorphism of triples carries the meridians of the ribbons
of the first graph to meridians of ribbons of the second graph with the same colours, and the
class of the second triple takes on the image of a closed curve the value of the class of the
first triple on the curve. -/
theorem IsTripleDiffeomorphism.isMeridian_and_evalLoop_eq {f : M ≃ₘ^∞⟮I, I'⟯ M'}
    {T : RibbonGraphB.InManifold C o} {w : singularCohomologyB ℤ ↥(T.support)ᶜ G 1}
    {T' : RibbonGraphB.InManifold C o'} {w' : singularCohomologyB ℤ ↥(T'.support)ᶜ G 1}
    (h : IsTripleDiffeomorphism f T w T' w') {e : Set M} {μ : C(Circle, ↥(T.support)ᶜ)}
    (hX : T.IsMeridian e μ) (μ' : C(Circle, ↥(T'.support)ᶜ))
    (hμ : ∀ z, (μ' z : M') = f (μ z)) :
    T'.IsMeridian (f '' e) μ' ∧
      singularCohomologyB.evalLoop ℤ G (FundamentalGroup.circleLoop μ') w' =
        singularCohomologyB.evalLoop ℤ G (FundamentalGroup.circleLoop μ) w :=
  ⟨h.isMeridian hX μ' hμ, h.evalLoop_eq μ μ' hμ⟩

/-- Property from the source: diffeomorphisms of triples compose. If `f` is a diffeomorphism of
triples from `(M, T, ω)` to `(M', T', ω')` and `g` one from `(M', T', ω')` to `(M'', T'', ω'')`,
then `g ∘ f` is a diffeomorphism of triples from `(M, T, ω)` to `(M'', T'', ω'')`. -/
theorem IsTripleDiffeomorphism.trans {f : M ≃ₘ^∞⟮I, I'⟯ M'}
    {g : M' ≃ₘ^∞⟮I', I''⟯ M''}
    {T : RibbonGraphB.InManifold C o} {w : singularCohomologyB ℤ ↥(T.support)ᶜ G 1}
    {T' : RibbonGraphB.InManifold C o'} {w' : singularCohomologyB ℤ ↥(T'.support)ᶜ G 1}
    {T'' : RibbonGraphB.InManifold C o''} {w'' : singularCohomologyB ℤ ↥(T''.support)ᶜ G 1}
    (h : IsTripleDiffeomorphism f T w T' w') (h' : IsTripleDiffeomorphism g T' w' T'' w'') :
    IsTripleDiffeomorphism (f.trans g) T w T'' w'' := by
  obtain ⟨hp, hC, hm, hw⟩ := h
  obtain ⟨hp', hC', hm', hw'⟩ := h'
  have hmm : MapsTo (f.trans g) (T.support)ᶜ (T''.support)ᶜ := fun x hx => hm' (hm hx)
  refine ⟨Manifold.Orientation.Preserves.diffeomorph_trans hp hp', ?_, hmm, ?_⟩
  · rw [Diffeomorph.coe_trans]
    exact RibbonGraphB.InManifold.Carries.trans f.contMDiff g.contMDiff hC hC'
  · set Fm : C(↥(T.support)ᶜ, ↥(T'.support)ᶜ) :=
      ⟨hm.restrict f _ _, (f.continuous.comp continuous_subtype_val).subtype_mk _⟩ with hF
    set Gm : C(↥(T'.support)ᶜ, ↥(T''.support)ᶜ) :=
      ⟨hm'.restrict g _ _, (g.continuous.comp continuous_subtype_val).subtype_mk _⟩ with hG
    have h := congrArg (fun k => k w'') (singularCohomologyB.map_comp ℤ G 1 Gm Fm)
    simp only [LinearMap.coe_comp, Function.comp_apply] at h
    rw [← hw, ← hw']
    exact h

end TripleInverse

section Normalization

/-! ### The normalisation factor -/

/-- Value. A link with no component has the factor `1`. -/
theorem surgeryNormalization_of_isEmpty (r : ℕ) (B : Matrix (Fin 0) (Fin 0) ℤ) :
    surgeryNormalization r B = 1 := by
  rw [surgeryNormalization, Matrix.posInertia_of_isEmpty, Matrix.negInertia_of_isEmpty]
  simp

/-- Value. A knot with framing `1` has the factor `Δ₊`: the signature is `(1, 0)`. -/
theorem surgeryNormalization_one (r : ℕ) :
    surgeryNormalization r (1 : Matrix (Fin 1) (Fin 1) ℤ) = deltaPlus r := by
  have e : (1 : Matrix (Fin 1) (Fin 1) ℤ).map (Int.cast : ℤ → ℝ) =
      Matrix.diagonal fun _ => (1 : ℝ) := by
    ext i j
    fin_cases i; fin_cases j
    simp
  rw [surgeryNormalization, e, Matrix.posInertia_diagonal, Matrix.negInertia_diagonal]
  norm_num [Fintype.card_subtype]

/-- Value. A knot with framing `-1` has the factor `Δ₋`: the signature is `(0, 1)`. -/
theorem surgeryNormalization_neg_one (r : ℕ) :
    surgeryNormalization r (-1 : Matrix (Fin 1) (Fin 1) ℤ) = deltaMinus r := by
  have e : (-1 : Matrix (Fin 1) (Fin 1) ℤ).map (Int.cast : ℤ → ℝ) =
      Matrix.diagonal fun _ => (-1 : ℝ) := by
    ext i j
    fin_cases i; fin_cases j
    simp
  rw [surgeryNormalization, e, Matrix.posInertia_diagonal, Matrix.negInertia_diagonal]
  norm_num [Fintype.card_subtype]

/-- Value. A knot with framing `0` has the factor `1`: the signature is `(0, 0)`. -/
theorem surgeryNormalization_zero (r : ℕ) :
    surgeryNormalization r (0 : Matrix (Fin 1) (Fin 1) ℤ) = 1 := by
  have e : (0 : Matrix (Fin 1) (Fin 1) ℤ).map (Int.cast : ℤ → ℝ) =
      Matrix.diagonal fun _ => (0 : ℝ) := by
    ext i j
    fin_cases i; fin_cases j
    simp
  rw [surgeryNormalization, e, Matrix.posInertia_diagonal, Matrix.negInertia_diagonal]
  simp

/-- Value. A framed knot with framing `f` has the factor `Δ₊` when `f > 0`, `Δ₋` when `f < 0`
and `1` when `f = 0`: the signature of the linking matrix `(f)` is `(1, 0)`, `(0, 1)` or
`(0, 0)`. -/
theorem surgeryNormalization_linkingMatrix_knot (r : ℕ)
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (f : Fin 1 → ℤ) :
    surgeryNormalization r (L.linkingMatrix f) =
      if 0 < f 0 then deltaPlus r else if f 0 < 0 then deltaMinus r else 1 := by
  have hB : (L.linkingMatrix f).map (Int.cast : ℤ → ℝ) =
      Matrix.diagonal fun _ => (f 0 : ℝ) := by
    ext i j
    fin_cases i; fin_cases j
    simp [Knot.Link.linkingMatrix]
  rw [surgeryNormalization, hB, Matrix.posInertia_diagonal, Matrix.negInertia_diagonal]
  rcases lt_trichotomy (f 0) 0 with h | h | h
  · have h1 : ¬ (0 : ℝ) < (f 0 : ℝ) := by exact_mod_cast not_lt.2 h.le
    have h2 : (f 0 : ℝ) < 0 := by exact_mod_cast h
    simp [Fintype.card_subtype, h1, h2, not_lt.2 h.le, h]
  · simp [h]
  · have h1 : (0 : ℝ) < (f 0 : ℝ) := by exact_mod_cast h
    have h2 : ¬ (f 0 : ℝ) < 0 := by exact_mod_cast not_lt.2 h.le
    simp [Fintype.card_subtype, h1, h2, h]

/-- Value, a linking matrix that is not diagonal. A symmetric integer matrix of size two with
negative determinant, as the linking matrix `((0, 1), (1, 0))` of the Hopf link with framings
`0`, has the signature `(1, 1)` and the factor `Δ₊ Δ₋`. -/
theorem surgeryNormalization_of_det_neg (r : ℕ) {B : Matrix (Fin 2) (Fin 2) ℤ} (hB : B.IsSymm)
    (hd : B.det < 0) : surgeryNormalization r B = deltaPlus r * deltaMinus r := by
  have hH : (B.map (Int.cast : ℤ → ℝ)).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.map_apply, star_trivial]
    exact congrArg (Int.cast : ℤ → ℝ) (congrFun (congrFun hB i) j)
  have hdet : (B.map (Int.cast : ℤ → ℝ)).det < 0 := by
    have h := (Int.castRingHom ℝ).map_det B
    have h2 : (B.map (Int.cast : ℤ → ℝ)).det = ((B.det : ℤ) : ℝ) := by
      simpa using h.symm
    rw [h2]
    exact_mod_cast hd
  obtain ⟨hp, hn⟩ := Matrix.posInertia_negInertia_of_card_two_of_det_neg hH (by simp) hdet
  rw [surgeryNormalization, hp, hn, pow_one, pow_one]

/-- Value. The linking matrix `((0, 1), (1, 0))` of the Hopf link with framings `0` has the
factor `Δ₊ Δ₋`: the signature is `(1, 1)`. -/
theorem surgeryNormalization_hopf (r : ℕ) :
    surgeryNormalization r !![0, 1; 1, 0] = deltaPlus r * deltaMinus r :=
  surgeryNormalization_of_det_neg r (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
    (by simp [Matrix.det_fin_two])

end Normalization

section Value

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- Property. A triple with a value of `N` is compatible: the class gives to the meridians of
every ribbon of the graph the degree of its colour. -/
theorem IsSurgeryValue.isCompatible {r : ℕ} [NeZero r]
    {T : RibbonGraphB.InManifold (WeightModuleB r) o}
    {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1} {x : ℂ}
    (h : IsSurgeryValue r T w x) : IsCompatible r T w :=
  h.2.1

/-- Real example, for `r ≥ 2` not divisible by `4`. The unknot of the 3-sphere with framing `0`,
coloured by a typical module `V_α`, `α` an integer multiple of `r`, that is homogeneous of
degree `0` (so `r` is odd and `α` is an even multiple of `r`), with the zero class, is a
compatible triple; the empty link presents it, and the modified dimension `d(α)` is a value of
`N_r`. -/
theorem isSurgeryValue_unknot {r : ℕ} [NeZero r] (hr : 2 ≤ r) (h4 : ¬ 4 ∣ r) {α : ℂ}
    (hα : ∃ n : ℤ, α = n * r) (hdeg : WeightModuleB.hasDegree r 0 (typicalModule r α)) :
    ∃ Λ : RibbonGraphB.Diagram
        (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary (WeightModuleB r))
        RibbonGraphB.Boundary.empty,
      Λ.figure = RibbonDiagramB.figure (RibbonDiagramB.closure
        (RibbonDiagramB.id (FreeMonoidalCategory.of (typicalModule r α, true)))) ∧
      IsSurgeryValue r (RibbonGraphB.sphereGraph Λ) 0 (modifiedDim r α) := by
  obtain ⟨Λ, hΛ⟩ := RibbonDiagramB.isDrawn_closure_id (typicalModule r α)
  refine ⟨Λ, hΛ, ?_⟩
  obtain ⟨ρ⟩ := RibbonDiagramB.nonempty_ribbons_of_figure_eq_closure _ Λ hΛ
  have hcol : ∀ ρ, Λ.colouring.ribbon ρ = typicalModule r α :=
    Λ.colouring_ribbon_eq_of_figure_eq_paint (hΛ.trans (RibbonDiagramB.paint_figure_closure _ _
      (RibbonDiagramB.paint_figure_id (typicalModule r α) (typicalModule r α) true)))
  have hv := isRenormalizedValue_of_figure_eq_closure_typical hr (Or.inr hα) hΛ (a := 1)
    (by rw [one_smul]; rfl)
  rw [mul_one] at hv
  exact isSurgeryValue_sphereGraph h4 Λ (fun ρ => (hcol ρ).symm ▸ hdeg)
    ⟨ρ, hcol ρ ▸ WeightModuleB.projective_typicalModule (Or.inr hα)⟩ (fun i : Fin 0 => i.elim0) hv

/-- Real example, a compatible triple. For odd `r ≥ 3` the module `V_0` is homogeneous of
degree `0`, so the unknot of the 3-sphere coloured by `V_0`, with framing `0` and the zero
class, is a compatible triple; the empty link presents it, and `1 = d(0)` is a value of
`N_r`. -/
theorem isSurgeryValue_unknot_zero {r : ℕ} [NeZero r] (hr2 : 2 ≤ r) (hr : Odd r) :
    ∃ Λ : RibbonGraphB.Diagram
        (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary (WeightModuleB r))
        RibbonGraphB.Boundary.empty,
      Λ.figure = RibbonDiagramB.figure (RibbonDiagramB.closure
        (RibbonDiagramB.id (FreeMonoidalCategory.of (typicalModule r 0, true)))) ∧
      IsCompatible r (RibbonGraphB.sphereGraph Λ) 0 ∧
        IsSurgeryValue r (RibbonGraphB.sphereGraph Λ) 0 1 := by
  obtain ⟨Λ, hΛ, hv⟩ := isSurgeryValue_unknot (r := r) hr2
    (fun h => hr.not_two_dvd_nat (dvd_trans (by norm_num) h)) (α := 0) ⟨0, by simp⟩
    (hasDegree_zero_typicalModule_zero hr)
  have h1 : modifiedDim r 0 = 1 := by
    have h : modifiedDim r 0 = (-1) ^ (r - 1) := ModifiedDim.zero r
    obtain ⟨k, hk⟩ := hr
    rw [h, hk, Nat.add_sub_cancel, pow_mul]
    norm_num
  rw [h1] at hv
  exact ⟨Λ, hΛ, hv.isCompatible, hv⟩

/-- Value and property, for `r` not divisible by `4`: the normalisation for a knot with positive
framing. The linking matrix `(1)` has the signature `(1, 0)` and the factor `Δ₊`. If a framed
knot `L`, with the diagram `Λ` of `L ∪ T`, is a computable surgery presentation of the
compatible triple `(M, T, ω)`, the number `α` has the class `g_ω(L)` modulo `2` and `v` is a
value of `F'` on `L ∪ T` with the Kirby colour `Ω_α` on `L`, then `v / Δ₊` is a value of
`N(M, T, ω)` when the framing of `L` is positive. -/
theorem isSurgeryValue_of_knot_pos {r : ℕ} [NeZero r] (h4 : ¬ 4 ∣ r) :
    surgeryNormalization r (1 : Matrix (Fin 1) (Fin 1) ℤ) = deltaPlus r ∧
      ∀ {T : RibbonGraphB.InManifold (WeightModuleB r) o}
        {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
        {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {Tb : Knot.Tube L}
        {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
        {Λ : RibbonGraphB.Diagram
          (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary (WeightModuleB r))
          RibbonGraphB.Boundary.empty}
        {κ : Fin 1 → Fin Λ.graph.ribbons}
        {g : Fin Λ.graph.ribbons → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)} {α : Fin 1 → ℂ} {v : ℂ},
        IsCompatible r T w → IsComputablePresentation T w Tb φ Λ κ g →
        (∀ i, ((α i : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = g (κ i)) →
        IsKirbyColouredValue r Λ κ α v →
        0 < (Tb.corePair 0).sphereLinkingNumber 0 1 →
        IsSurgeryValue r T w (v / deltaPlus r) := by
  refine ⟨surgeryNormalization_one r, fun {T w L Tb φ Λ κ g α v} hc hP hα hv hf => ?_⟩
  refine ⟨h4, hc, 1, L, Tb, φ, Λ, κ, g, α, v, hP, hα, hv, ?_⟩
  rw [surgeryNormalization_linkingMatrix_knot, if_pos hf]

/-- Value and property: the normalisation for a knot with negative framing. The linking matrix
`(-1)` has the signature `(0, 1)` and the factor `Δ₋`. In the same situation, `v / Δ₋` is a
value of `N(M, T, ω)` when the framing of `L` is negative. -/
theorem isSurgeryValue_of_knot_neg {r : ℕ} [NeZero r] (h4 : ¬ 4 ∣ r) :
    surgeryNormalization r (-1 : Matrix (Fin 1) (Fin 1) ℤ) = deltaMinus r ∧
      ∀ {T : RibbonGraphB.InManifold (WeightModuleB r) o}
        {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
        {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {Tb : Knot.Tube L}
        {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
        {Λ : RibbonGraphB.Diagram
          (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary (WeightModuleB r))
          RibbonGraphB.Boundary.empty}
        {κ : Fin 1 → Fin Λ.graph.ribbons}
        {g : Fin Λ.graph.ribbons → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)} {α : Fin 1 → ℂ} {v : ℂ},
        IsCompatible r T w → IsComputablePresentation T w Tb φ Λ κ g →
        (∀ i, ((α i : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = g (κ i)) →
        IsKirbyColouredValue r Λ κ α v →
        (Tb.corePair 0).sphereLinkingNumber 0 1 < 0 →
        IsSurgeryValue r T w (v / deltaMinus r) := by
  refine ⟨surgeryNormalization_neg_one r, fun {T w L Tb φ Λ κ g α v} hc hP hα hv hf => ?_⟩
  refine ⟨h4, hc, 1, L, Tb, φ, Λ, κ, g, α, v, hP, hα, hv, ?_⟩
  rw [surgeryNormalization_linkingMatrix_knot, if_neg (not_lt.2 hf.le), if_pos hf]

/-- Value and property: no normalisation for a knot with framing `0`. The linking matrix `(0)`
has the signature `(0, 0)` and the factor `1`. In the same situation, `v` itself is a value of
`N(M, T, ω)` when the framing of `L` is zero. -/
theorem isSurgeryValue_of_knot_zero {r : ℕ} [NeZero r] (h4 : ¬ 4 ∣ r) :
    surgeryNormalization r (0 : Matrix (Fin 1) (Fin 1) ℤ) = 1 ∧
      ∀ {T : RibbonGraphB.InManifold (WeightModuleB r) o}
        {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
        {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {Tb : Knot.Tube L}
        {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
        {Λ : RibbonGraphB.Diagram
          (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary (WeightModuleB r))
          RibbonGraphB.Boundary.empty}
        {κ : Fin 1 → Fin Λ.graph.ribbons}
        {g : Fin Λ.graph.ribbons → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)} {α : Fin 1 → ℂ} {v : ℂ},
        IsCompatible r T w → IsComputablePresentation T w Tb φ Λ κ g →
        (∀ i, ((α i : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = g (κ i)) →
        IsKirbyColouredValue r Λ κ α v →
        (Tb.corePair 0).sphereLinkingNumber 0 1 = 0 →
        IsSurgeryValue r T w v := by
  refine ⟨surgeryNormalization_zero r, fun {T w L Tb φ Λ κ g α v} hc hP hα hv hf => ?_⟩
  refine ⟨h4, hc, 1, L, Tb, φ, Λ, κ, g, α, v, hP, hα, hv, ?_⟩
  rw [surgeryNormalization_linkingMatrix_knot, hf, if_neg (lt_irrefl 0), if_neg (lt_irrefl 0),
    div_one]

/-- Failing example. For `r = 1`, outside the sources' range `r ≥ 2`, no triple has a value of
`N`. -/
theorem not_isSurgeryValue_of_lt_two {r : ℕ} [NeZero r] (hr : r < 2)
    (T : RibbonGraphB.InManifold (WeightModuleB r) o)
    (w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1) (x : ℂ) :
    ¬ IsSurgeryValue r T w x := by
  rintro ⟨-, -, n, L, Tb, φ, Λ, κ, g, α, v, -, -, hv, -⟩
  exact absurd hv.1 (not_le.2 hr)

/-- A triple with a value of `N` has a Hausdorff manifold. -/
theorem IsSurgeryValue.t2Space {r : ℕ} [NeZero r]
    {T : RibbonGraphB.InManifold (WeightModuleB r) o}
    {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1} {x : ℂ}
    (h : IsSurgeryValue r T w x) : T2Space M := by
  obtain ⟨-, -, n, L, Tb, φ, Λ, κ, g, α, v, hP, -⟩ := h
  exact hP.1.1.1.1

/-- A triple with a value of `N` has a compact manifold: it is obtained by surgery on the
3-sphere. -/
theorem IsSurgeryValue.compactSpace {r : ℕ} [NeZero r]
    {T : RibbonGraphB.InManifold (WeightModuleB r) o}
    {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1} {x : ℂ}
    (h : IsSurgeryValue r T w x) : CompactSpace M := by
  obtain ⟨-, -, n, L, Tb, φ, Λ, κ, g, α, v, hP, -⟩ := h
  obtain ⟨hN, -, h, r', s, he, hes, heo, hhs, hho, hcov, hdet, hglue, -⟩ := hP.1.1.1
  exact Manifold3.SurgeryData.compactSpace he.isEmbedding hhs
    (fun i x => Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (hho i x)) hcov hdet hglue

/-- Failing example. A triple of Euclidean space has no value of `N`: the invariant is defined
for closed manifolds. -/
theorem not_isSurgeryValue_euclideanSpace {r : ℕ} [NeZero r]
    {o : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (T : RibbonGraphB.InManifold (WeightModuleB r) o)
    (w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1) (x : ℂ) :
    ¬ IsSurgeryValue r T w x := fun h =>
  noncompact_univ (EuclideanSpace ℝ (Fin 3)) (isCompact_univ_iff.2 h.compactSpace)

/-- Failing example: an integral class. A triple with a value of `N` is admissible: its class has
a value outside `ℤ / 2ℤ` on a closed curve, or its graph has a ribbon of projective colour. So a
triple whose class takes integral values on all closed curves, as the zero class, and whose graph
has no ribbon of projective colour, as the empty graph, has no value of `N`: none of its surgery
presentations is computable. -/
theorem not_isSurgeryValue_of_integral_of_not_projective {r : ℕ} [NeZero r]
    (T : RibbonGraphB.InManifold (WeightModuleB r) o)
    (w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1)
    (hint : ∀ (y : ↥(T.support)ᶜ) (γ : Path y y), ∃ k : ℤ,
      singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) γ w =
        ((k : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))
    (hT : ∀ z ∈ T.strands, ¬ Projective z.2.2.2) (x : ℂ) :
    ¬ IsSurgeryValue r T w x := by
  intro h
  rcases h.exists_loop_not_integral_or_projective with ⟨y, γ, hγ⟩ | ⟨z, hz, hρ⟩
  · obtain ⟨k, hk⟩ := hint y γ
    exact hγ k hk
  · exact hT z hz hρ

/-- Failing example: the empty graph with the zero class. In any 3-manifold, the 3-sphere too,
the triple of a graph without ribbons and the zero class has no value of `N`: the zero class is
integral and no ribbon has a projective colour. -/
theorem not_isSurgeryValue_zero_of_strands_eq_empty {r : ℕ} [NeZero r]
    (T : RibbonGraphB.InManifold (WeightModuleB r) o) (hT : T.strands = ∅) (x : ℂ) :
    ¬ IsSurgeryValue r T 0 x :=
  not_isSurgeryValue_of_integral_of_not_projective T 0
    (fun y γ => ⟨0, by simp⟩) (fun z hz => absurd (hT ▸ hz) (notMem_empty z)) x

/-- Property, for `r` not divisible by `4`: the normalisation for the empty link. If the link
without components, with the diagram `Λ` of `T`, is a computable surgery presentation of the
compatible triple `(M, T, ω)` and `v` is a value of `F'` on `T`, then `v` is a value of
`N(M, T, ω)`: the signature is `(0, 0)` and nothing is divided out. -/
theorem isSurgeryValue_of_isEmpty {r : ℕ} [NeZero r] (h4 : ¬ 4 ∣ r)
    {T : RibbonGraphB.InManifold (WeightModuleB r) o}
    {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0} {Tb : Knot.Tube L}
    {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    {Λ : RibbonGraphB.Diagram
      (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary (WeightModuleB r))
      RibbonGraphB.Boundary.empty}
    {κ : Fin 0 → Fin Λ.graph.ribbons}
    {g : Fin Λ.graph.ribbons → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)} {α : Fin 0 → ℂ} {v : ℂ}
    (hc : IsCompatible r T w) (hP : IsComputablePresentation T w Tb φ Λ κ g)
    (hv : IsKirbyColouredValue r Λ κ α v) :
    IsSurgeryValue r T w v := by
  refine ⟨h4, hc, 0, L, Tb, φ, Λ, κ, g, α, v, hP, fun i => i.elim0, hv, ?_⟩
  rw [surgeryNormalization_of_isEmpty, div_one]

/-- Property, for `r` not divisible by `4`: the normalisation for an algebraically split link.
If a framed link `L` whose components have pairwise linking number zero, with the diagram `Λ`
of `L ∪ T`, is a computable surgery presentation of the compatible triple `(M, T, ω)`, the
numbers `α i` have the classes `g_ω(L_i)` modulo `2` and `v` is a value of `F'` on `L ∪ T` with
the Kirby colours `Ω_{α_i}` on `L`, then `v / (Δ₊^p Δ₋^s)` is a value of `N(M, T, ω)`, where
`p` components of `L` have a positive framing and `s` components a negative one: the linking
matrix is diagonal. -/
theorem isSurgeryValue_of_isAlgebraicallySplit {r : ℕ} [NeZero r] (h4 : ¬ 4 ∣ r)
    {T : RibbonGraphB.InManifold (WeightModuleB r) o}
    {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1} {n : ℕ}
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {Tb : Knot.Tube L}
    {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    {Λ : RibbonGraphB.Diagram
      (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary (WeightModuleB r))
      RibbonGraphB.Boundary.empty}
    {κ : Fin n → Fin Λ.graph.ribbons}
    {g : Fin Λ.graph.ribbons → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)} {α : Fin n → ℂ} {v : ℂ}
    (hL : L.IsAlgebraicallySplit) (hc : IsCompatible r T w)
    (hP : IsComputablePresentation T w Tb φ Λ κ g)
    (hα : ∀ i, ((α i : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = g (κ i))
    (hv : IsKirbyColouredValue r Λ κ α v) :
    IsSurgeryValue r T w
      (v / (deltaPlus r ^ Fintype.card {i // 0 < (Tb.corePair i).sphereLinkingNumber 0 1} *
        deltaMinus r ^ Fintype.card {i // (Tb.corePair i).sphereLinkingNumber 0 1 < 0})) := by
  refine ⟨h4, hc, n, L, Tb, φ, Λ, κ, g, α, v, hP, hα, hv, ?_⟩
  congr 1
  have hB : (L.linkingMatrix fun i => (Tb.corePair i).sphereLinkingNumber 0 1).map
      (Int.cast : ℤ → ℝ) =
      Matrix.diagonal fun i => (((Tb.corePair i).sphereLinkingNumber 0 1 : ℤ) : ℝ) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [Knot.Link.linkingMatrix]
    · simp [Knot.Link.linkingMatrix, hij, hL i j hij]
  rw [surgeryNormalization, hB, Matrix.posInertia_diagonal, Matrix.negInertia_diagonal]
  congr 2
  · exact Fintype.card_congr (Equiv.subtypeEquivRight fun i => by simp)
  · exact Fintype.card_congr (Equiv.subtypeEquivRight fun i => by simp)

/-- Property, for `r` not divisible by `4`: the normalisation for a linking matrix that is not
diagonal. If a framed link `L` with two components whose linking matrix has a negative
determinant, as the Hopf link with framings `0`, with the diagram `Λ` of `L ∪ T`, is a
computable surgery presentation of the compatible triple `(M, T, ω)`, the numbers `α i` have the
classes `g_ω(L_i)` modulo `2` and `v` is a value of `F'` on `L ∪ T` with the Kirby colours
`Ω_{α_i}` on `L`, then `v / (Δ₊ Δ₋)` is a value of `N(M, T, ω)`: the signature is `(1, 1)`. -/
theorem isSurgeryValue_of_det_neg {r : ℕ} [NeZero r] (h4 : ¬ 4 ∣ r)
    {T : RibbonGraphB.InManifold (WeightModuleB r) o}
    {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2} {Tb : Knot.Tube L}
    {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    {Λ : RibbonGraphB.Diagram
      (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary (WeightModuleB r))
      RibbonGraphB.Boundary.empty}
    {κ : Fin 2 → Fin Λ.graph.ribbons}
    {g : Fin Λ.graph.ribbons → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)} {α : Fin 2 → ℂ} {v : ℂ}
    (hc : IsCompatible r T w) (hP : IsComputablePresentation T w Tb φ Λ κ g)
    (hα : ∀ i, ((α i : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = g (κ i))
    (hv : IsKirbyColouredValue r Λ κ α v)
    (hd : (L.linkingMatrix fun i => (Tb.corePair i).sphereLinkingNumber 0 1).det < 0) :
    IsSurgeryValue r T w (v / (deltaPlus r * deltaMinus r)) := by
  refine ⟨h4, hc, 2, L, Tb, φ, Λ, κ, g, α, v, hP, hα, hv, ?_⟩
  rw [surgeryNormalization_of_det_neg r (L.linkingMatrix_isSymm _) hd]

/-- Property: cutting an edge. For `r ≥ 2` not divisible by `4`, let `T` be an expression in
elementary graphs with both ends coloured `V_α`, `α` an integer multiple of `r`, and
`F(T) = a id`, and let the ribbon diagram `Λ` of the cube draw its closure, with all colours
homogeneous of degree `0` (so `r` is odd and `α` is an even multiple of `r`). Then `Λ`, read in
the 3-sphere with the zero class, is a compatible triple, presented by the empty link, and
`d(α) a` is a value of `N_r`. -/
theorem isSurgeryValue_cut {r : ℕ} [NeZero r] (hr : 2 ≤ r) (h4 : ¬ 4 ∣ r) {α : ℂ}
    (hα : ∃ n : ℤ, α = n * r)
    {T : RibbonDiagramB (WeightModuleB r) (FreeMonoidalCategory.of (typicalModule r α, true))
      (FreeMonoidalCategory.of (typicalModule r α, true))} {a : ℂ}
    (ha : RibbonDiagramB.eval (WeightModuleB.twist r) T = a • 𝟙 (typicalModule r α))
    (Λ : RibbonGraphB.Diagram
      (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary (WeightModuleB r))
      RibbonGraphB.Boundary.empty) (hΛ : Λ.figure = T.closure.figure)
    (hdeg : ∀ ρ, WeightModuleB.hasDegree r 0 (Λ.colouring.ribbon ρ)) :
    IsSurgeryValue r (RibbonGraphB.sphereGraph Λ) 0 (modifiedDim r α * a) := by
  obtain ⟨z, ⟨ρ, s, hs, b, hb, c, hc, d, rfl⟩, hz⟩ :=
    RibbonDiagramB.mem_colours_figure_of_isotopic_closure (RibbonDiagramB.IsotopicB.refl _) hΛ
      (Relation.EqvGen.refl _)
  have hcol : Λ.colouring.ribbon ρ = typicalModule r α := hz
  exact isSurgeryValue_sphereGraph h4 Λ hdeg
    ⟨ρ, hcol ▸ WeightModuleB.projective_typicalModule (Or.inr hα)⟩ (fun i : Fin 0 => i.elim0)
    (isRenormalizedValue_of_figure_eq_closure_typical hr (Or.inr hα) hΛ ha)

/-- Real example, for `r ≥ 2` not divisible by `4`. The unknot of the 3-sphere with one full
twist, coloured by a typical module `V_α`, `α` an integer multiple of `r`, that is homogeneous
of degree `0` (so `r` is odd and `α` is an even multiple of `r`), with the zero class: a value
of `N_r` is `d(α) q^((α² - (r - 1)²) / 2)`, the modified dimension times the twist of `V_α`. -/
theorem isSurgeryValue_twisted_unknot {r : ℕ} [NeZero r] (hr : 2 ≤ r) (h4 : ¬ 4 ∣ r) {α : ℂ}
    (hα : ∃ n : ℤ, α = n * r) (hdeg : WeightModuleB.hasDegree r 0 (typicalModule r α)) :
    ∃ Λ : RibbonGraphB.Diagram
        (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary (WeightModuleB r))
        RibbonGraphB.Boundary.empty,
      Λ.figure = (RibbonDiagramB.twist
        (FreeMonoidalCategory.of (typicalModule r α, true))).closure.figure ∧
        IsSurgeryValue r (RibbonGraphB.sphereGraph Λ) 0
          (modifiedDim r α * qPow r ((α ^ 2 - ((r : ℂ) - 1) ^ 2) / 2)) := by
  obtain ⟨Λ, hΛ⟩ := (RibbonDiagramB.isDrawn_twist
    (FreeMonoidalCategory.of (typicalModule r α, true))).closure
  have hcol : ∀ ρ, Λ.colouring.ribbon ρ = typicalModule r α :=
    Λ.colouring_ribbon_eq_of_figure_eq_paint (hΛ.trans (RibbonDiagramB.paint_figure_closure _ _
      (RibbonDiagramB.paint_figure_twist (typicalModule r α) (typicalModule r α) true)))
  exact ⟨Λ, hΛ, isSurgeryValue_cut hr h4 hα
    (T := RibbonDiagramB.twist (FreeMonoidalCategory.of (typicalModule r α, true)))
    (WeightModuleB.hom_app_typicalModule_eq_smul _ ribbonSum_twist α) Λ hΛ
    fun ρ => (hcol ρ).symm ▸ hdeg⟩

/-- Real example, a compatible triple with a twist. For odd `r ≥ 3`, the unknot of the
3-sphere with one full twist, coloured by `V_0`, with the zero class: a value of `N_r` is
`q^(-(r - 1)² / 2)`, the twist of `V_0`. -/
theorem isSurgeryValue_twisted_unknot_zero {r : ℕ} [NeZero r] (hr2 : 2 ≤ r) (hr : Odd r) :
    ∃ Λ : RibbonGraphB.Diagram
        (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary (WeightModuleB r))
        RibbonGraphB.Boundary.empty,
      Λ.figure = (RibbonDiagramB.twist
        (FreeMonoidalCategory.of (typicalModule r 0, true))).closure.figure ∧
        IsSurgeryValue r (RibbonGraphB.sphereGraph Λ) 0 (qPow r (-((r : ℂ) - 1) ^ 2 / 2)) := by
  obtain ⟨Λ, hΛ, hv⟩ := isSurgeryValue_twisted_unknot (r := r) hr2
    (fun h => hr.not_two_dvd_nat (dvd_trans (by norm_num) h)) (α := 0) ⟨0, by simp⟩
    (hasDegree_zero_typicalModule_zero hr)
  have h1 : modifiedDim r 0 = 1 := by
    have h : modifiedDim r 0 = (-1) ^ (r - 1) := ModifiedDim.zero r
    obtain ⟨k, hk⟩ := hr
    rw [h, hk, Nat.add_sub_cancel, pow_mul]
    norm_num
  refine ⟨Λ, hΛ, ?_⟩
  have e : modifiedDim r 0 * qPow r (((0 : ℂ) ^ 2 - ((r : ℂ) - 1) ^ 2) / 2) =
      qPow r (-((r : ℂ) - 1) ^ 2 / 2) := by
    rw [h1, one_mul]
    congr 1
    ring
  rwa [e] at hv

/-- Value, for `r ≥ 2` not divisible by `4`: `N_r(S³, u_α, ω_α) = d(α)`. Let `α` be a complex
number that is not an integer or is an integer multiple of `r`, and `u_α` the unknot of the
3-sphere with framing `0` coloured by the typical module `V_α`. A class compatible with `u_α`
takes the value `α + r - 1` modulo `2` on every meridian of `u_α`, and with every such class
the empty link presents the triple and the modified dimension `d(α)` is a value of `N_r`. -/
theorem isSurgeryValue_unknot_of_isCompatible {r : ℕ} [NeZero r] (hr : 2 ≤ r) (h4 : ¬ 4 ∣ r)
    {α : ℂ} (hα : (∀ n : ℤ, α ≠ n) ∨ ∃ n : ℤ, α = n * r) :
    ∃ Λ : RibbonGraphB.Diagram
        (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary (WeightModuleB r))
        RibbonGraphB.Boundary.empty,
      Λ.figure = RibbonDiagramB.figure (RibbonDiagramB.closure
        (RibbonDiagramB.id (FreeMonoidalCategory.of (typicalModule r α, true)))) ∧
      ∀ w, IsCompatible r (RibbonGraphB.sphereGraph Λ) w →
        (∀ e μ, (RibbonGraphB.sphereGraph Λ).IsMeridian e μ →
          singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
            (FundamentalGroup.circleLoop μ) w =
              ((α + r - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) ∧
        IsSurgeryValue r (RibbonGraphB.sphereGraph Λ) w (modifiedDim r α) := by
  obtain ⟨Λ, hΛ⟩ := RibbonDiagramB.isDrawn_closure_id (typicalModule r α)
  refine ⟨Λ, hΛ, fun w hc => ?_⟩
  obtain ⟨ρ⟩ := RibbonDiagramB.nonempty_ribbons_of_figure_eq_closure _ Λ hΛ
  have hcol : ∀ ρ, Λ.colouring.ribbon ρ = typicalModule r α :=
    Λ.colouring_ribbon_eq_of_figure_eq_paint (hΛ.trans (RibbonDiagramB.paint_figure_closure _ _
      (RibbonDiagramB.paint_figure_id (typicalModule r α) (typicalModule r α) true)))
  have hdeg : ∀ ρ a, WeightModuleB.hasDegree r a (Λ.colouring.ribbon ρ) →
      a = ((α + r - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) := fun ρ a ha =>
    (hasDegree_typicalModule_iff r α a).1 (hcol ρ ▸ ha)
  have hv := isRenormalizedValue_of_figure_eq_closure_typical hr hα hΛ (a := 1)
    (by rw [one_smul]; rfl)
  rw [mul_one] at hv
  refine ⟨fun e μ hμ => ?_, isSurgeryValue_sphereGraph_of_isCompatible h4 Λ hc
    _ hdeg ⟨ρ, hcol ρ ▸ WeightModuleB.projective_typicalModule hα⟩ (fun i : Fin 0 => i.elim0) hv⟩
  obtain ⟨X, he⟩ := hμ.exists_isEdge
  obtain ⟨ρ', rfl⟩ := he.exists_ribbon (P := RibbonGraphB.sphereDrawing Λ)
  exact hdeg ρ' _ (hc _ _ he μ hμ)

/-- Value, for `r ≥ 2` not divisible by `4`, a compatible triple with a twist. Let `α` be a
complex number that is not an integer or is an integer multiple of `r`. With every class
compatible with the unknot of the 3-sphere with one full twist coloured by the typical module
`V_α`, a value of `N_r` is `d(α) q^((α² - (r - 1)²) / 2)`, the modified dimension times the
twist of `V_α`. -/
theorem isSurgeryValue_twisted_unknot_of_isCompatible {r : ℕ} [NeZero r] (hr : 2 ≤ r)
    (h4 : ¬ 4 ∣ r) {α : ℂ} (hα : (∀ n : ℤ, α ≠ n) ∨ ∃ n : ℤ, α = n * r) :
    ∃ Λ : RibbonGraphB.Diagram
        (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary (WeightModuleB r))
        RibbonGraphB.Boundary.empty,
      Λ.figure = (RibbonDiagramB.twist
        (FreeMonoidalCategory.of (typicalModule r α, true))).closure.figure ∧
      ∀ w, IsCompatible r (RibbonGraphB.sphereGraph Λ) w →
        IsSurgeryValue r (RibbonGraphB.sphereGraph Λ) w
          (modifiedDim r α * qPow r ((α ^ 2 - ((r : ℂ) - 1) ^ 2) / 2)) := by
  obtain ⟨Λ, hΛ⟩ := (RibbonDiagramB.isDrawn_twist
    (FreeMonoidalCategory.of (typicalModule r α, true))).closure
  refine ⟨Λ, hΛ, fun w hc => ?_⟩
  obtain ⟨ρ⟩ := RibbonDiagramB.nonempty_ribbons_of_figure_eq_closure _ Λ hΛ
  have hcol : ∀ ρ, Λ.colouring.ribbon ρ = typicalModule r α :=
    Λ.colouring_ribbon_eq_of_figure_eq_paint (hΛ.trans (RibbonDiagramB.paint_figure_closure _ _
      (RibbonDiagramB.paint_figure_twist (typicalModule r α) (typicalModule r α) true)))
  exact isSurgeryValue_sphereGraph_of_isCompatible h4 Λ hc
    (fun _ => ((α + r - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))
    (fun ρ a ha => (hasDegree_typicalModule_iff r α a).1 (hcol ρ ▸ ha))
    ⟨ρ, hcol ρ ▸ WeightModuleB.projective_typicalModule hα⟩ (fun i : Fin 0 => i.elim0)
    (isRenormalizedValue_of_figure_eq_closure_typical hr hα hΛ
      (WeightModuleB.hom_app_typicalModule_eq_smul _ ribbonSum_twist α))

/-- Real example, the unknot with its compatible class. For `r` not divisible by `4` and `α`
not an integer or an integer multiple of `r`, the round unknot of the 3-sphere coloured by the
typical module `V_α`, with the class that takes the value `α + r - 1` modulo `2` on its
meridians, is a compatible triple, and it has a computable presentation by the empty link:
every value of `F'` on the round annulus coloured `V_α` is a value of `N`. -/
theorem isSurgeryValue_roundAnnulus_unknot {r : ℕ} [NeZero r] (h4 : ¬ 4 ∣ r) {α : ℂ}
    (hα : (∀ n : ℤ, α ≠ n) ∨ ∃ n : ℤ, α = n * r) :
    IsCompatible r (RibbonGraphB.sphereGraph (RibbonGraphB.Diagram.roundAnnulus
          (typicalModule r α) true))
        (RibbonGraphB.sphereRoundClass (typicalModule r α) true
          (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) ((α + r - 1 : ℂ) : ℂ ⧸ _)) ∧
      ∀ x : ℂ,
        IsRenormalizedValue r (RibbonGraphB.Diagram.roundAnnulus (typicalModule r α) true) x →
        IsSurgeryValue r (RibbonGraphB.sphereGraph (RibbonGraphB.Diagram.roundAnnulus
            (typicalModule r α) true))
          (RibbonGraphB.sphereRoundClass (typicalModule r α) true
            (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) ((α + r - 1 : ℂ) : ℂ ⧸ _)) x := by
  have hg := (isPresentationColouring_sphereRoundClass_iff (typicalModule r α) true
    ((α + r - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (fun i : Fin 0 => i.elim0)
    (fun _ => ((α + r - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))).2
    (fun _ => by simp [RibbonGraphB.roundSign])
  have hc : IsCompatible r (RibbonGraphB.sphereGraph (RibbonGraphB.Diagram.roundAnnulus
      (typicalModule r α) true))
      (RibbonGraphB.sphereRoundClass (typicalModule r α) true
        (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) ((α + r - 1 : ℂ) : ℂ ⧸ _)) := by
    intro e Y he μ hμ
    rw [RibbonGraphB.evalLoop_sphereRoundClass_of_isMeridian _ true _ e μ hμ]
    obtain ⟨ρ, rfl⟩ := he.exists_ribbon (P := RibbonGraphB.sphereDrawing
      (RibbonGraphB.Diagram.roundAnnulus (typicalModule r α) true))
    exact (hasDegree_typicalModule_iff r α _).2 (by simp [RibbonGraphB.roundSign])
  refine ⟨hc, fun x hx => ⟨h4, hc, 0, emptyLink, emptyTube, id, _, _, _, fun i => i.elim0, x,
    ⟨hg, Or.inr ⟨rfl, (0 : Fin 1), WeightModuleB.projective_typicalModule hα⟩⟩,
    fun i => i.elim0, ?_, ?_⟩⟩
  · exact (isColouredValue_zero_iff _ _ _).2 hx
  · rw [surgeryNormalization_of_isEmpty, div_one]

/-- Failing example. A triple that is not compatible has no value of `N`. For `α` not an
integer the module `V_α` is not homogeneous of degree `0`; so the closure of an expression with
both ends coloured `V_α`, as the unknot coloured `V_α` or the Hopf link coloured `V_α` and
`V_β`, read in the 3-sphere with the zero class, has no value of `N`, whichever diagram draws
it. -/
theorem not_isSurgeryValue_closure_of_not_integer {r : ℕ} [NeZero r] {α : ℂ}
    (hα : ∀ n : ℤ, α ≠ n)
    {T : RibbonDiagramB (WeightModuleB r) (FreeMonoidalCategory.of (typicalModule r α, true))
      (FreeMonoidalCategory.of (typicalModule r α, true))}
    (Λ : RibbonGraphB.Diagram
      (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary (WeightModuleB r))
      RibbonGraphB.Boundary.empty) (hΛ : Λ.figure = T.closure.figure) (x : ℂ) :
    ¬ IsSurgeryValue r (RibbonGraphB.sphereGraph Λ) 0 x := by
  intro h
  obtain ⟨z, ⟨ρ, s, hs, b, hb, c, hc, d, rfl⟩, hz⟩ :=
    RibbonDiagramB.mem_colours_figure_of_isotopic_closure (RibbonDiagramB.IsotopicB.refl _) hΛ
      (Relation.EqvGen.refl _)
  have hcol : Λ.colouring.ribbon ρ = typicalModule r α := hz
  have h0 : WeightModuleB.hasDegree r 0 (Λ.colouring.ribbon ρ) := h.isCompatible.hasDegree_zero ρ
  rw [hcol, hasDegree_typicalModule_iff] at h0
  obtain ⟨k, hk⟩ := (QuotientAddGroup.eq_zero_iff _).1 h0.symm
  refine hα (2 * k - r + 1) ?_
  have hk' : (k : ℂ) * 2 = α + r - 1 := by simpa using hk
  push_cast
  linear_combination -hk'

/-- Property: in the 3-sphere with the zero class, the values of `F'` are values of `N`. For
`r` not divisible by `4`, every value of `F'` on a closed ribbon diagram of the cube with
colours homogeneous of degree `0`, one of them projective, is a value of `N` on the graph that
the diagram draws in the 3-sphere: the triple is compatible, the empty link presents it, and
the normalisation is `1`. -/
theorem isSurgeryValue_sphereGraph_of_isRenormalizedValue {r : ℕ} [NeZero r] (h4 : ¬ 4 ∣ r)
    (Λ : RibbonGraphB.Diagram
      (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary (WeightModuleB r))
      RibbonGraphB.Boundary.empty)
    (hdeg : ∀ ρ, WeightModuleB.hasDegree r 0 (Λ.colouring.ribbon ρ))
    (hΛ : ∃ ρ, Projective (Λ.colouring.ribbon ρ)) {x : ℂ}
    (hx : IsRenormalizedValue r Λ x) :
    IsSurgeryValue r (RibbonGraphB.sphereGraph Λ) 0 x :=
  isSurgeryValue_sphereGraph h4 Λ hdeg hΛ (fun i : Fin 0 => i.elim0) hx

/-- Failing example. For `4 ∣ r`, outside the sources' range, no triple has a value of `N`:
there the constants `Δ₊` and `Δ₋` of the normalisation are zero. -/
theorem not_isSurgeryValue_of_four_dvd {r : ℕ} [NeZero r] (h4 : 4 ∣ r)
    (T : RibbonGraphB.InManifold (WeightModuleB r) o)
    (w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1) (x : ℂ) :
    ¬ IsSurgeryValue r T w x := fun h => h.1 h4

/-- Property: a diffeomorphism of triples keeps compatibility. If `f` is an
orientation-preserving diffeomorphism of triples from `(M, T, ω)` to `(M', T', ω')`, then
`(M', T', ω')` is compatible exactly when `(M, T, ω)` is: `f` carries the meridians of the
ribbons of `T` onto those of `T'`, and the two classes take the same values on them. -/
theorem isCompatible_iff_of_isTripleDiffeomorphism {r : ℕ} [NeZero r] {M' : Type u}
    [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M']
    {o' : Manifold.Orientation (𝓡 3) M'} {T : RibbonGraphB.InManifold (WeightModuleB r) o}
    {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    {T' : RibbonGraphB.InManifold (WeightModuleB r) o'}
    {w' : singularCohomologyB ℤ ↥(T'.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    {f : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M'} (hw : IsTripleDiffeomorphism f T w T' w') :
    IsCompatible r T' w' ↔ IsCompatible r T w :=
  hw.isCompatible_iff

/-- Property from the source: `N` is an invariant of diffeomorphism classes of triples, on the
level of its values. If `f` is an orientation-preserving diffeomorphism of triples from
`(M, T, ω)` to `(M', T', ω')`, then the values of `N(M', T', ω')` are the values of
`N(M, T, ω)`: a computable surgery presentation of the first triple through the surgery map `φ`
is one of the second through `f ∘ φ`, with the same link, diagram, induced colouring and Kirby
colours, and conversely through `f⁻¹ ∘ φ`. -/
theorem isSurgeryValue_iff_of_isTripleDiffeomorphism {r : ℕ} [NeZero r] {M' : Type u}
    [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M']
    {o' : Manifold.Orientation (𝓡 3) M'} {T : RibbonGraphB.InManifold (WeightModuleB r) o}
    {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    {T' : RibbonGraphB.InManifold (WeightModuleB r) o'}
    {w' : singularCohomologyB ℤ ↥(T'.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    {f : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M'} (hw : IsTripleDiffeomorphism f T w T' w') (x : ℂ) :
    IsSurgeryValue r T' w' x ↔ IsSurgeryValue r T w x :=
  hw.isSurgeryValue_iff x

/-- Property: a triple and its image under a diffeomorphism have the same values of `N`. Let
`f : M → M'` be an orientation-preserving diffeomorphism. For every class `ω` there is a class
`ω'` on the complement of the image graph `f(T)` such that `f` is a diffeomorphism of triples
from `(M, T, ω)` to `(M', f(T), ω')`, and then the two triples have the same values of `N`. -/
theorem exists_isSurgeryValue_mapDiffeomorph_iff {r : ℕ} [NeZero r] {M' : Type u}
    [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M']
    {o' : Manifold.Orientation (𝓡 3) M'} (T : RibbonGraphB.InManifold (WeightModuleB r) o)
    (w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1)
    (f : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M') (hf : o.Preserves o' f) :
    ∃ w' : singularCohomologyB ℤ ↥((T.mapDiffeomorph f hf).support)ᶜ
        (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1,
      IsTripleDiffeomorphism f T w (T.mapDiffeomorph f hf) w' ∧
        ∀ x : ℂ, IsSurgeryValue r (T.mapDiffeomorph f hf) w' x ↔ IsSurgeryValue r T w x := by
  obtain ⟨w', hw⟩ := exists_isTripleDiffeomorphism_mapDiffeomorph f hf T w
  exact ⟨w', hw, hw.isSurgeryValue_iff⟩

/-- Real example with a surgery link, the surgery on the unknot with framing `0`, for `r` not
divisible by `4`. The round annulus of the cube with its vertical framing, taken as the surgery
link, presents the empty graph of a closed oriented 3-manifold `M`, and `M` carries a class `ω`
with the value `1/2` on the meridian of the annulus. The triple `(M, ∅, ω)` is compatible, the
presentation is computable, and its linking matrix is `(0)`, of signature `(0, 0)`: every value
of `F'` on the round annulus coloured by the Kirby colour `Ω_{1/2}` is a value of
`N(M, ∅, ω)`, with no normalisation. -/
theorem exists_isSurgeryValue_roundAnnulus_link {r : ℕ} [NeZero r] (h4 : ¬ 4 ∣ r)
    (X : WeightModuleB r) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) ∞ M) (o : Manifold.Orientation (𝓡 3) M)
      (T : RibbonGraphB.InManifold (WeightModuleB r) o)
      (w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1),
      T.support = ∅ ∧ IsCompatible r T w ∧
        ∀ v : ℂ, IsKirbyColouredValue r (RibbonGraphB.Diagram.roundAnnulus X true)
            (fun _ : Fin 1 => (0 : Fin 1)) (fun _ : Fin 1 => 1 / 2) v →
          IsSurgeryValue r T w v := by
  obtain ⟨M, _, _, _, o, φ, T, w, hT, hrib, hP, hw⟩ :=
    exists_isSurgeryPresentation_roundLinkTube_evalLoop X
      (((1 / 2 : ℂ)) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
  have hc : IsCompatible r T w := fun e _ _ μ hμ =>
    absurd hμ (RibbonGraphB.InManifold.not_isMeridian_of_strands_eq_empty hrib e μ)
  refine ⟨M, inferInstance, inferInstance, inferInstance, o, T, w, hT, hc, fun v hv => ?_⟩
  exact (isSurgeryValue_of_knot_zero h4).2 (α := fun _ => 1 / 2) hc
    ⟨⟨hP, hw⟩, Or.inl ⟨one_ne_zero, fun _ k => half_ne_intCast k⟩⟩ (fun _ => rfl) hv
    sphereLinkingNumber_corePair_roundLinkTube

/-- Value with a surgery link: the surgery on the unknot with framing `0`, the manifold
`S² × S¹`. For `r ≥ 2` not divisible by `4` and `α` not an integer, the round annulus with its
vertical framing is a computable presentation of the empty graph in a closed oriented 3-manifold
`M`, not simply connected, with a class `ω` of value `α` on the meridian, and the number
`∑_{k ∈ H_r} d(α + k)²`, the value of `F'` on the unknot coloured by the Kirby colour `Ω_α`, is
a value of `N(M, ∅, ω)`: its linking matrix `(0)` divides out nothing. -/
theorem exists_isSurgeryValue_sum_sq_modifiedDim {r : ℕ} [NeZero r] (h4 : ¬ 4 ∣ r) (hr : 2 ≤ r)
    {α : ℂ} (hα : ∀ n : ℤ, α ≠ n) (X : WeightModuleB r) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) ∞ M) (o : Manifold.Orientation (𝓡 3) M)
      (T : RibbonGraphB.InManifold (WeightModuleB r) o)
      (w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1),
      T.support = ∅ ∧ ¬ SimplyConnectedSpace M ∧
        IsSurgeryValue r T w (∑ k ∈ weightSet r, modifiedDim r (α + k) ^ 2) := by
  obtain ⟨M, _, _, _, o, φ, T, w, hT, hrib, hP, hw⟩ :=
    exists_isSurgeryPresentation_roundLinkTube_evalLoop X
      ((α : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
  have hc : IsCompatible r T w := fun e _ _ μ hμ =>
    absurd hμ (RibbonGraphB.InManifold.not_isMeridian_of_strands_eq_empty hrib e μ)
  have hk : ∀ k : ℤ, ((α : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) ≠
      ((k : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) := by
    intro k h
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 h)
    rw [zsmul_eq_mul] at hm
    refine hα (k - 2 * m) ?_
    push_cast
    linear_combination hm
  refine ⟨M, inferInstance, inferInstance, inferInstance, o, T, w, hT,
    not_simplyConnectedSpace_of_isSurgeryMap_roundLinkTube hP.1, ?_⟩
  exact (isSurgeryValue_of_knot_zero h4).2 (α := fun _ => α) hc
    ⟨⟨hP, hw⟩, Or.inl ⟨one_ne_zero, fun _ k => hk k⟩⟩ (fun _ => rfl)
    (isKirbyColouredValue_roundAnnulus hr hα X _)
    sphereLinkingNumber_corePair_roundLinkTube

/-- Value with a surgery link at `r = 2`: on the surgery on the unknot with framing `0`, with a
class of value `α`, not an integer, on the meridian, the number `2 / sin(π α / 2)²` is a value
of `N`, the sum of the squares of `d(α - 1)` and `d(α + 1)`. It has the period `2` in `α`, as
the class does. -/
theorem exists_isSurgeryValue_two_div_sin_sq {α : ℂ} (hα : ∀ n : ℤ, α ≠ n)
    (X : WeightModuleB 2) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) ∞ M) (o : Manifold.Orientation (𝓡 3) M)
      (T : RibbonGraphB.InManifold (WeightModuleB 2) o)
      (w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1),
      T.support = ∅ ∧ ¬ SimplyConnectedSpace M ∧
        IsSurgeryValue 2 T w (2 / Complex.sin (Real.pi * α / 2) ^ 2) := by
  have hq : ∀ x : ℂ, modifiedDim 2 x = -(1 / Complex.sin (Real.pi * (x + 1) / 2)) := by
    intro x
    rw [modifiedDim_two, qBrace_eq_sin, qBrace_eq_sin,
      mul_div_mul_left _ _ (mul_ne_zero two_ne_zero Complex.I_ne_zero), Nat.cast_ofNat, mul_one,
      Complex.sin_pi_div_two]
  have hp : modifiedDim 2 (α + 1) = 1 / Complex.sin (Real.pi * α / 2) := by
    rw [hq, show (Real.pi : ℂ) * (α + 1 + 1) / 2 = Real.pi * α / 2 + Real.pi by ring,
      Complex.sin_add_pi, one_div, one_div, inv_neg, neg_neg]
  have h : ∑ k ∈ weightSet 2, modifiedDim 2 (α + k) ^ 2 =
      2 / Complex.sin (Real.pi * α / 2) ^ 2 := by
    rw [show weightSet 2 = {-1, 1} by decide, Finset.sum_insert (by decide),
      Finset.sum_singleton, Int.cast_neg, Int.cast_one, hp, hq, neg_add_cancel_right]
    ring
  rw [← h]
  exact exists_isSurgeryValue_sum_sq_modifiedDim (by decide) le_rfl hα X

/-- The values `4` and `8` at `r = 2`: on the surgery on the unknot with framing `0`, they are
values of `N` with classes of value `1/2` and `1/3` on the meridian. -/
theorem exists_isSurgeryValue_four_and_eight (X : WeightModuleB 2) :
    (∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
        (_ : IsManifold (𝓡 3) ∞ M) (o : Manifold.Orientation (𝓡 3) M)
        (T : RibbonGraphB.InManifold (WeightModuleB 2) o)
        (w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1),
        T.support = ∅ ∧ ¬ SimplyConnectedSpace M ∧ IsSurgeryValue 2 T w 4) ∧
      ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
        (_ : IsManifold (𝓡 3) ∞ M) (o : Manifold.Orientation (𝓡 3) M)
        (T : RibbonGraphB.InManifold (WeightModuleB 2) o)
        (w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1),
        T.support = ∅ ∧ ¬ SimplyConnectedSpace M ∧ IsSurgeryValue 2 T w 8 := by
  have key : ∀ q : ℕ, 2 ≤ q → ∀ n : ℤ, (1 / q : ℂ) ≠ n := by
    intro q hq n h
    rw [div_eq_iff (Nat.cast_ne_zero.2 (by omega))] at h
    have h' : ((1 : ℤ) : ℂ) = ((n * q : ℤ) : ℂ) := by push_cast; exact h
    have h'' : (n * q : ℤ) = 1 := (Int.cast_injective h').symm
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' h'' with ⟨-, e⟩ | ⟨-, e⟩ <;> omega
  constructor
  · have h : Complex.sin (Real.pi * (1 / (2 : ℕ)) / 2) ^ 2 = 1 / 2 := by
      rw [show (Real.pi : ℂ) * (1 / (2 : ℕ)) / 2 = ((Real.pi / 4 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_sin, Real.sin_pi_div_four, ← Complex.ofReal_pow, div_pow,
        Real.sq_sqrt (by norm_num)]
      norm_num
    have := exists_isSurgeryValue_two_div_sin_sq (key 2 le_rfl) X
    rw [h] at this
    norm_num at this ⊢
    exact this
  · have h : Complex.sin (Real.pi * (1 / (3 : ℕ)) / 2) ^ 2 = 1 / 4 := by
      rw [show (Real.pi : ℂ) * (1 / (3 : ℕ)) / 2 = ((Real.pi / 6 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_sin, Real.sin_pi_div_six]
      norm_num
    have := exists_isSurgeryValue_two_div_sin_sq (key 3 (by norm_num)) X
    rw [h] at this
    norm_num at this ⊢
    exact this

end Value

section Reversed

/-! ### Reversed ribbons -/

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {r : ℕ} [NeZero r]
  {T T' : RibbonGraphB.InManifold (WeightModuleB r) o}

/-- Property: it plays no role whether a ribbon stands for its colour where it is directed upwards
or where it is directed downwards. Let `T` be a graph without coupons, coloured by any weight
modules, and let `T'` have the same ribbons, with the same colours, directed the other way. Then
`N(M, T', -ω) = N(M, T, ω)` for all classes `ω`: on the meridians of `T'` the class `-ω` has the
values of `ω` on those of `T`. -/
theorem isSurgeryValue_reversed_iff (hT : T.coupons = ∅) (hT' : T'.coupons = ∅)
    (h : T'.strands = (fun z => ⟨z.1, -z.2.1, z.2.2⟩) '' T.strands)
    {ι : C(↥(T'.support)ᶜ, ↥(T.support)ᶜ)} (hι : ∀ y, (ι y : M) = y)
    (w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1) (x : ℂ) :
    IsSurgeryValue r T'
        (-singularCohomologyB.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 ι w) x ↔
      IsSurgeryValue r T w x :=
  RefinedNotions.ColourDegeneration.isSurgeryValue_iff_of_isReversedLink ⟨hT, hT', h⟩ hι

/-- Property: without a graph the sign of the class plays no role, `N(M, ∅, -ω) = N(M, ∅, ω)`. -/
theorem isSurgeryValue_neg_iff (hT : T.strands = ∅) (hT' : T.coupons = ∅)
    (w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1) (x : ℂ) :
    IsSurgeryValue r T (-w) x ↔ IsSurgeryValue r T w x := by
  have h := isSurgeryValue_reversed_iff hT' hT' (by rw [hT, image_empty])
    (ι := ContinuousMap.id _) (fun _ => rfl) w x
  simpa [singularCohomologyB.map_id] using h

/-- The graph `T'` has the ribbons of `T`, directed the other way and with the colour `c V` in place
of `V`, and the coupons of `T`, with the twists of their colours by the Cartan involution, up to
isomorphism. -/
def IsReversal (c : WeightModuleB r → WeightModuleB r)
    (T T' : RibbonGraphB.InManifold (WeightModuleB r) o) : Prop :=
  T'.strands = (fun z => ⟨z.1, -z.2.1, z.2.2.1, c z.2.2.2⟩) '' T.strands ∧
    (∀ s f, (s, f) ∈ T'.coupons → ∃ g, (s, g) ∈ T.coupons ∧
      Nonempty (f ≅ (WeightModuleB.cartan r).mapArrow.obj g)) ∧
    ∀ s g, (s, g) ∈ T.coupons → ∃ f, (s, f) ∈ T'.coupons ∧
      Nonempty (f ≅ (WeightModuleB.cartan r).mapArrow.obj g)

variable (T) in
/-- Property: the same holds for graphs with coupons. For every graph `T` there is a graph `T'` with
the ribbons of `T` directed the other way and with the coupons of `T`, such that
`N(M, T', -ω) = N(M, T, ω)` for all classes `ω`. Where `T` has the colour `V`, the colour of `T'` is
the module `c V` whose dual is the twist of `V` by the Cartan involution of the quantum group; this
is `V` itself for projective `V`. The colours of the coupons are the twists of those of `T`. -/
theorem exists_isSurgeryValue_reversed_iff [Nonempty M] :
    ∃ (c : WeightModuleB r → WeightModuleB r) (T' : RibbonGraphB.InManifold (WeightModuleB r) o)
      (ι : C(↥(T'.support)ᶜ, ↥(T.support)ᶜ)), IsReversal c T T' ∧
      (∀ V, Nonempty ((WeightModuleB.cartan r).obj V ≅ (c V)ᘁ)) ∧
      (∀ V, Projective V → c V = V) ∧ (∀ y, (ι y : M) = y) ∧
      ∀ (w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1) (x : ℂ),
        IsSurgeryValue r T'
            (-singularCohomologyB.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 ι w) x ↔
          IsSurgeryValue r T w x := by
  obtain ⟨c, hc, ⟨i⟩⟩ := ReversedRibbons.exists_colour (r := r)
  obtain ⟨T', h⟩ :=
    ReversedRibbons.exists_isReversed (ReversedRibbons.isRibbon_twist r) (WeightModuleB.cartan r) i
      T
  exact ⟨c, T', ⟨fun y => ⟨y, fun hy => y.2 (h.support_eq.ge hy)⟩, by fun_prop⟩,
    ⟨h.strands_eq, fun s f hf => h.exists_mem_coupons hf,
      fun s g hg => h.exists_mem_coupons_reversed hg⟩, fun V => ⟨i V⟩,
    fun V hV => hc V (RefinedNotions.ColourDegeneration.isSelfDual_of_projective hV), fun _ => rfl,
    fun w x => h.isSurgeryValue_iff hc fun _ => rfl⟩

end Reversed

end CGP

namespace RefinedNotions

open CategoryTheory MonoidalCategory QuantumGroup UnrolledSl2 AlgebraicTopology Set
open scoped Manifold ContDiff

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {r : ℕ} [NeZero r]
  {S : DownwardGraph (WeightModuleB r) o} {T : RibbonGraphB.InManifold (WeightModuleB r) o}

/-- Property: `N` is the invariant of its source, in which a ribbon stands for its colour where it
is directed downwards, and for the dual of its colour where it is directed upwards, as in Turaev's
functor. Let `S` be a graph of the source, with coupons or without, and let `T` have the coupons of
`S` and the ribbons of `S`, with the same colours, directed the other way. Then the value of the
source on `S` and `ω` is `N(M, T, -ω)`, for all classes `ω`: on the meridians of `T` the class `-ω`
has the values of `ω` on those of `S`. -/
theorem isDownwardSurgeryValue_iff (hs : T.strands = (fun z => ⟨z.1, -z.2.1, z.2.2⟩) '' S.strands)
    (hc : T.coupons = S.coupons) {ι : C(↥(T.support)ᶜ, ↥(S.shape.support)ᶜ)}
    (hι : ∀ y, (ι y : M) = y)
    (w : singularCohomologyB ℤ ↥(S.shape.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1) (x : ℂ) :
    IsDownwardSurgeryValue r S w x ↔ CGP.IsSurgeryValue r T
      (-singularCohomologyB.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 ι w) x := by
  obtain rfl : S.reversed = T :=
    RibbonGraphB.InManifold.ext_figure (Prod.ext hs.symm hc.symm)
  exact isDownwardSurgeryValue_iff_reversed S hι w x

variable (T) in
/-- Property: every graph `T` comes in this way from exactly one graph `S` of the source, so `N` has
no other values than the invariant of the source. -/
theorem existsUnique_downwardGraph : ∃! S : DownwardGraph (WeightModuleB r) o,
    T.strands = (fun z => ⟨z.1, -z.2.1, z.2.2⟩) '' S.strands ∧ T.coupons = S.coupons := by
  have h := DownwardGraph.reversed_ofReversed T
  refine ⟨.ofReversed T, ⟨(congrArg (·.strands) h).symm, (congrArg (·.coupons) h).symm⟩, ?_⟩
  rintro S ⟨hs, hc⟩
  obtain rfl : S.reversed = T :=
    RibbonGraphB.InManifold.ext_figure (Prod.ext hs.symm hc.symm)
  exact S.ofReversed_reversed.symm

/-- Property: for links, graphs without coupons, the ribbons need not be directed the other way. On
a link in any colours the invariant of the source and `N` have the same values, for every class. -/
theorem isDownwardSurgeryValue_iff_of_coupons_eq_empty (hS : S.coupons = ∅) (hT : T.coupons = ∅)
    (h : T.strands = S.strands) {ι : C(↥(T.support)ᶜ, ↥(S.shape.support)ᶜ)}
    (hι : ∀ y, (ι y : M) = y)
    (w : singularCohomologyB ℤ ↥(S.shape.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1) (x : ℂ) :
    IsDownwardSurgeryValue r S w x ↔ CGP.IsSurgeryValue r T
      (singularCohomologyB.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 ι w) x :=
  (isDownwardSurgeryValue_iff_of_link hS hT h hι w x).symm

variable (T) in
/-- Property: with coupons the directions may be kept when colours change. For every graph `T` there
is a graph `S` of the source with the ribbons and the coupons of `T`, in the same directions, such
that the values of the source on `S` are those of `N` on `T`, for all classes. Where `T` has the
colour `V`, the colour of `S` is the module `c V` whose dual is the twist of `V` by the Cartan
involution of the quantum group; this is `V` itself for projective `V`. -/
theorem exists_downwardGraph_isSurgeryValue_iff [Nonempty M] :
    ∃ (c : WeightModuleB r → WeightModuleB r) (S : DownwardGraph (WeightModuleB r) o)
      (ι : C(↥(S.shape.support)ᶜ, ↥(T.support)ᶜ)),
      S.strands = (fun z => ⟨z.1, z.2.1, z.2.2.1, c z.2.2.2⟩) '' T.strands ∧
      (∀ s, (∃ f, (s, f) ∈ S.coupons) ↔ ∃ f, (s, f) ∈ T.coupons) ∧
      (∀ V, Nonempty ((WeightModuleB.cartan r).obj V ≅ (c V)ᘁ)) ∧
      (∀ V, Projective V → c V = V) ∧ (∀ y, (ι y : M) = y) ∧
      ∀ (w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1) (x : ℂ),
        IsDownwardSurgeryValue r S
            (singularCohomologyB.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 ι w) x ↔
          CGP.IsSurgeryValue r T w x := by
  obtain ⟨c, S, ι, hs, h1, h2, h⟩ := exists_isDownwardSurgeryValue_iff T
  exact ⟨c, S, ι, hs, fun s => ⟨fun ⟨f, hf⟩ => (h1 s f hf).imp fun _ => And.left,
    fun ⟨g, hg⟩ => (h2 s g hg).imp fun _ => And.left⟩, h⟩

end RefinedNotions
