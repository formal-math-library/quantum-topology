/-
Ribbon graphs of the 3-sphere drawn in the cube, presented by the empty surgery link.
-/
import Canon.Lemmas.CGP.RenormalizedGraph
import Canon.CGP.SurgeryInvariant
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold3.SurgeryMap
import Canon.Lemmas.ReshetikhinTuraev.LinkingMatrix
import Canon.Lemmas.CGP.EmptyLink
import Canon.Lemmas.RibbonDiagram.ClosureFigure
import Canon.Lemmas.RibbonGraph.Diagrams
import Canon.Lemmas.RibbonGraph.DrawingFigure
import Canon.Lemmas.RibbonGraph.MeridianDisc
import Canon.Lemmas.RibbonGraph.SpaceChart
import Canon.Lemmas.RibbonGraph.SphereGraph

/-!
# The empty surgery presentation of a ribbon graph of the 3-sphere

A closed ribbon diagram `Λ` of the cube, read through the inverse stereographic projection, is a
ribbon graph `RibbonGraphB.sphereGraph Λ` of the 3-sphere.  It is presented by the empty link:
surgery on the empty link is the identity of the 3-sphere, and `L ∪ T` is `Λ` itself.

* `CGP.isSurgeryPresentation_sphereGraph`: `Λ` is a surgery presentation of
  `RibbonGraphB.sphereGraph Λ` by the empty link.
* `CGP.isPresentationColouring_zero`: on a surgery presentation the zero class induces the zero
  colouring.
* `CGP.isPresentationColouring_sphereRoundClass_iff`: the colouring of the round annulus induced
  by the class `RibbonGraphB.sphereRoundClass`.
* `CGP.isComputablePresentation_sphereGraph_iff`: for the zero class this presentation is
  computable exactly when some ribbon of `Λ` has a projective colour.
* `RibbonGraphB.Diagram.colouring_ribbon_eq_of_figure_eq_paint`: the ribbons of a diagram with
  a figure painted in one colour have that colour.
* `CGP.isCompatible_zero`, `CGP.IsCompatible.hasDegree_zero`: the zero class is compatible with
  a graph exactly when its colours have degree `0`.
* `CGP.isSurgeryValue_sphereGraph`: a value of `F'` on `Λ` is then a value of `N`, when the
  colours of `Λ` have degree `0`.
* `CGP.isSurgeryValue_sphereGraph_of_isCompatible`: with any class compatible with the graph,
  a value of `F'` on `Λ` is a value of `N`, when no colour of `Λ` has two degrees.
-/

open CategoryTheory MonoidalCategory Set Metric RibbonGraphB
open scoped Manifold ContDiff Topology

noncomputable section

namespace CGP

open AlgebraicTopology QuantumGroup UnrolledSl2

universe u

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]

/-- The inverse stereographic projection on `ℝ × ℝ × ℝ` is the composite of the identification
of space with Euclidean 3-space and of `Knot.stereoInv`. -/
theorem sphereChart_eq :
    sphereChart = fun p : ℝ × ℝ × ℝ => Knot.stereoInv (Skein.ofCoords3 p) := by
  funext p
  rw [sphereChart, Skein.ofCoords3_apply]

/-- The inverse stereographic projection on `ℝ × ℝ × ℝ` is injective. -/
theorem sphereChart_injective : Function.Injective sphereChart := by
  rw [sphereChart_eq]
  exact RibbonGraphB.injective_stereoInv_ofCoords3

/-- A closed ribbon diagram of the cube is a surgery presentation, by the empty link, of the
ribbon graph that it draws in the 3-sphere. -/
theorem isSurgeryPresentation_sphereGraph
    (Λ : RibbonGraphB.Diagram (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary C)
      RibbonGraphB.Boundary.empty) (κ : Fin 0 → Fin Λ.graph.ribbons) :
    IsSurgeryPresentation emptyTube id Λ κ (sphereGraph Λ) := by
  refine ⟨isSurgeryMap_id_emptyTube, Function.injective_of_subsingleton _, fun i => i.elim0, ?_⟩
  have he : ({z ∈ Λ.figure.1 | ∀ (i : Fin 0) s, z.1 ≠ Λ.strand (κ i) s}, Λ.figure.2) =
      Λ.figure := by
    refine Prod.ext ?_ rfl
    ext z
    simp only [mem_ofPred_eq, IsEmpty.forall_iff, and_true]
  rw [he]
  rfl

/-- On a surgery presentation the zero class induces the zero colouring. -/
theorem isPresentationColouring_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type u}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {o : Manifold.Orientation I M}
    {G : Type*} [AddCommGroup G] {n : ℕ}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {Tb : Knot.Tube L}
    {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    {Λ : RibbonGraphB.Diagram (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary C)
      RibbonGraphB.Boundary.empty} {κ : Fin n → Fin Λ.graph.ribbons}
    {T : RibbonGraphB.InManifold C o} (h : IsSurgeryPresentation Tb φ Λ κ T) :
    IsPresentationColouring Tb φ Λ κ T (0 : singularCohomologyB ℤ ↥(T.support)ᶜ G 1) 0 := by
  refine ⟨h, ?_⟩
  intro ρ p a b _ μ _
  simp

/-- The colouring of the round annulus of the 3-sphere, presented by the empty link, that the
class `RibbonGraphB.sphereRoundClass X d G a` induces: `a` when the annulus is directed as its
parametrization, `-a` when it is directed against it, and nothing else. -/
theorem isPresentationColouring_sphereRoundClass_iff (X : C) (d : Bool) {G : Type*}
    [AddCommGroup G] (a : G) (κ : Fin 0 → Fin (Diagram.roundAnnulus X d).graph.ribbons)
    (g : Fin (Diagram.roundAnnulus X d).graph.ribbons → G) :
    IsPresentationColouring emptyTube id (Diagram.roundAnnulus X d) κ
        (sphereGraph (Diagram.roundAnnulus X d)) (sphereRoundClass X d G a) g ↔
      ∀ ρ, g ρ = roundSign d • a := by
  constructor
  · rintro ⟨-, h⟩ ρ
    obtain ⟨μ, hμ, hμ'⟩ :=
      (sphereDrawing (Diagram.roundAnnulus X d)).exists_isMeridian_of_isMeridianDisc
        (Diagram.isMeridianDisc_roundAnnulus X d ρ) (fun _ _ _ => mem_univ _)
    rw [← h ρ _ _ _ (Diagram.isMeridianDisc_roundAnnulus X d ρ) μ hμ']
    exact evalLoop_sphereRoundClass_of_isMeridian X d a _ μ hμ
  · intro h
    refine ⟨isSurgeryPresentation_sphereGraph _ κ, fun ρ p u v hd μ hμ => ?_⟩
    rw [h ρ]
    exact evalLoop_sphereRoundClass_of_isMeridian X d a _ μ
      ((sphereDrawing (Diagram.roundAnnulus X d)).isMeridian_of_isMeridianDisc hd
        (fun _ _ _ => mem_univ _) hμ)

/-- For the zero class, the empty presentation of the ribbon graph drawn by `Λ` in the 3-sphere
is computable exactly when some ribbon of `Λ` is coloured by a projective object. -/
theorem isComputablePresentation_sphereGraph_iff
    (Λ : RibbonGraphB.Diagram (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary C)
      RibbonGraphB.Boundary.empty) (κ : Fin 0 → Fin Λ.graph.ribbons) :
    IsComputablePresentation (sphereGraph Λ) 0 emptyTube id Λ κ 0 ↔
      ∃ ρ, Projective (Λ.colouring.ribbon ρ) := by
  constructor
  · rintro ⟨-, ⟨h, -⟩ | ⟨-, h⟩⟩
    · exact absurd rfl h
    · exact h
  · intro h
    exact ⟨isPresentationColouring_zero (isSurgeryPresentation_sphereGraph Λ κ), Or.inr ⟨rfl, h⟩⟩

/-- A ribbon of a diagram whose figure is painted in the colour `V` has the colour `V`. -/
theorem _root_.RibbonGraphB.Diagram.colouring_ribbon_eq_of_figure_eq_paint
    {A B : RibbonGraphB.Boundary C} (Λ : RibbonGraphB.Diagram A B) {V : C}
    {F : RibbonGraphB.Figure C} (h : Λ.figure = RibbonGraphB.Figure.paint V F)
    (ρ : Fin Λ.graph.ribbons) : Λ.colouring.ribbon ρ = V := by
  have hz : (Λ.strand ρ 0,
      ((1 : ℝ) * RibbonGraphB.outward (Λ.graph.dir ρ)) • deriv (Λ.strand ρ) 0,
      (1 : ℝ) • Λ.framing ρ 0 + (0 : ℝ) • deriv (Λ.strand ρ) 0, Λ.colouring.ribbon ρ) ∈
      Λ.figure.1 := ⟨ρ, 0, ⟨le_rfl, zero_le_one⟩, 1, one_pos, 1, one_pos, 0, rfl⟩
  rw [h] at hz
  exact hz.choose_spec.2

/-- The zero class is compatible with the ribbon graph of a drawing all of whose colours are
homogeneous of degree `0`. -/
theorem isCompatible_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {o : Manifold.Orientation I M} {r : ℕ} [NeZero r]
    (P : RibbonGraphB.InManifold.Drawing (WeightModuleB r) o)
    (h : ∀ ρ, WeightModuleB.hasDegree r 0 (P.diagram.colouring.ribbon ρ)) :
    IsCompatible r P.graph 0 := by
  intro e X he μ _
  obtain ⟨ρ, rfl⟩ := he.exists_ribbon
  rw [map_zero]
  exact h ρ

/-- The colours of the ribbon graph of a drawing compatible with the zero class are homogeneous
of degree `0`: every ribbon has a meridian. -/
theorem IsCompatible.hasDegree_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type u}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {o : Manifold.Orientation I M}
    {r : ℕ} [NeZero r] {P : RibbonGraphB.InManifold.Drawing (WeightModuleB r) o}
    (h : IsCompatible r P.graph 0) (ρ : Fin P.diagram.graph.ribbons) :
    WeightModuleB.hasDegree r 0 (P.diagram.colouring.ribbon ρ) := by
  obtain ⟨μ, hμ⟩ := P.exists_isMeridian ρ
  have h' := h _ _ (P.isEdge ρ) μ hμ
  rwa [map_zero] at h'

/-- In the 3-sphere with the zero class, for `r` not divisible by `4`, the invariant `N` of a
ribbon graph with colours of degree `0` and an edge coloured by a projective module is the
renormalised invariant `F'` of the graph: every value of `F'` on a closed diagram `Λ` with
colours of degree `0`, one of them projective, is a value of `N` on the graph that `Λ` draws in
the 3-sphere. -/
theorem isSurgeryValue_sphereGraph {r : ℕ} [NeZero r] (h4 : ¬ 4 ∣ r)
    (Λ : RibbonGraphB.Diagram (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary (WeightModuleB r))
      RibbonGraphB.Boundary.empty)
    (hdeg : ∀ ρ, WeightModuleB.hasDegree r 0 (Λ.colouring.ribbon ρ))
    (hΛ : ∃ ρ, Projective (Λ.colouring.ribbon ρ)) (κ : Fin 0 → Fin Λ.graph.ribbons)
    {x : ℂ} (hx : IsRenormalizedValue r Λ x) :
    IsSurgeryValue r (sphereGraph Λ) 0 x := by
  refine ⟨h4, isCompatible_zero (sphereDrawing Λ) hdeg, 0, emptyLink, emptyTube, id, Λ, κ, 0,
    fun i => i.elim0, x,
    (isComputablePresentation_sphereGraph_iff Λ κ).2 hΛ, fun i => i.elim0, ?_, ?_⟩
  · exact (isColouredValue_zero_iff _ _ _).2 hx
  · rw [surgeryNormalization, Matrix.posInertia_of_isEmpty, Matrix.negInertia_of_isEmpty]
    simp

/-- In the 3-sphere, for `r` not divisible by `4`, the invariant `N` of a compatible triple whose
graph has an edge coloured by a projective module is the renormalised invariant `F'` of the
graph: if the class `w` is compatible with the graph that the closed diagram `Λ` draws in the
3-sphere, and the colour of every ribbon `ρ` of `Λ` has no other degree than `g ρ`, then every
value of `F'` on `Λ` is a value of `N`, and `g` is the colouring induced by `w`. -/
theorem isSurgeryValue_sphereGraph_of_isCompatible {r : ℕ} [NeZero r] (h4 : ¬ 4 ∣ r)
    (Λ : RibbonGraphB.Diagram (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary (WeightModuleB r))
      RibbonGraphB.Boundary.empty)
    {w : singularCohomologyB ℤ ↥((sphereGraph Λ).support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    (hc : IsCompatible r (sphereGraph Λ) w)
    (g : Fin Λ.graph.ribbons → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (hg : ∀ ρ a, WeightModuleB.hasDegree r a (Λ.colouring.ribbon ρ) → a = g ρ)
    (hΛ : ∃ ρ, Projective (Λ.colouring.ribbon ρ)) (κ : Fin 0 → Fin Λ.graph.ribbons)
    {x : ℂ} (hx : IsRenormalizedValue r Λ x) :
    IsSurgeryValue r (sphereGraph Λ) w x := by
  refine ⟨h4, hc, 0, emptyLink, emptyTube, id, Λ, κ, g, fun i => i.elim0, x,
    ⟨⟨isSurgeryPresentation_sphereGraph Λ κ, fun ρ p a b hd μ hμ => ?_⟩, Or.inr ⟨rfl, hΛ⟩⟩,
    fun i => i.elim0, ?_, ?_⟩
  · exact hg ρ _ (hc _ _ ((sphereDrawing Λ).isEdge ρ) μ
      ((sphereDrawing Λ).isMeridian_of_isMeridianDisc hd (fun _ _ _ => mem_univ _) hμ))
  · exact (isColouredValue_zero_iff _ _ _).2 hx
  · rw [surgeryNormalization, Matrix.posInertia_of_isEmpty, Matrix.negInertia_of_isEmpty]
    simp

end CGP
