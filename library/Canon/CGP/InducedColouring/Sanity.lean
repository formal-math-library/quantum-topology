/-
Tests for the colouring induced by a cohomology class on a surgery presentation.
-/
import Canon.CGP.InducedColouring
import Canon.Lemmas.CGP.RoundLinkClass
import Canon.Lemmas.CGP.PresentationMeridian
import Canon.Lemmas.CGP.SpherePresentation
import Canon.Lemmas.RibbonGraph.DrawingFigure
import Canon.Lemmas.QuantumGroup.TypicalDegree

/-!
# Tests for `CGP.IsInducedColouring`

* The notion is `CGP.IsPresentationColouring` for the coefficients `ℂ/2ℤ`.
* The unknot of the 3-sphere, drawn by the round annulus of the cube and presented by the empty
  link, with the class that takes the value `a` on the loops winding once around it: the induced
  colouring gives the annulus the value `a` when it is directed as its parametrization and `-a`
  when it is directed against it, and no other colouring is induced.
* The empty graph of the manifold of the surgery on the unknot framed by its vertical push-offs,
  presented by the round annulus as surgery link: every element `a` of `ℂ/2ℤ` is the colour
  that some class induces on the component of the link, and then no other colouring is induced:
  the components of the link are edges of `L ∪ T`.
* A class induces at most one colouring; the zero class induces the zero colouring; the induced
  colouring is additive in the class and changes sign with it.
* For a graph of the 3-sphere presented by the empty link, every edge has a meridian, in the
  sense of `RibbonGraphB.InManifold.IsMeridian`, on which the class takes the value of the
  induced colouring, and in a compatible triple the colour of every edge is homogeneous of the
  degree that the induced colouring gives to the edge.
-/

namespace CGP.InducedColouringSanity

universe u

open CategoryTheory MonoidalCategory Set Metric AlgebraicTopology RibbonGraphB
open scoped Manifold ContDiff Topology

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]

/-! ### The unknot of the 3-sphere and the empty link -/

/-- Value. For the unknot of the 3-sphere drawn by the round annulus, presented by the empty
link, and the class that takes the value `a` on the loops winding once around it, the induced
colouring of the annulus is `a` when the annulus is directed as its parametrization and `-a`
when it is directed against it, and no other colouring is induced. -/
theorem isInducedColouring_roundAnnulus_iff (X : C) (d : Bool)
    (a : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (κ : Fin 0 → Fin (Diagram.roundAnnulus X d).graph.ribbons)
    (g : Fin (Diagram.roundAnnulus X d).graph.ribbons → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    IsInducedColouring emptyTube id (Diagram.roundAnnulus X d) κ
        (sphereGraph (Diagram.roundAnnulus X d)) (sphereRoundClass X d _ a) g ↔
      ∀ ρ, g ρ = roundSign d • a :=
  isPresentationColouring_sphereRoundClass_iff X d a κ g

/-- Example. The class that takes the value `a` on the loops winding once around the unknot
induces the colour `a` on the unknot directed as its parametrization. -/
theorem isInducedColouring_roundAnnulus (X : C) (a : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (κ : Fin 0 → Fin (Diagram.roundAnnulus X true).graph.ribbons) :
    IsInducedColouring emptyTube id (Diagram.roundAnnulus X true) κ
      (sphereGraph (Diagram.roundAnnulus X true)) (sphereRoundClass X true _ a) fun _ => a :=
  (isInducedColouring_roundAnnulus_iff X true a κ _).2 fun _ => (one_zsmul a).symm

/-- Example. On the unknot directed against its parametrization the same class induces the
colour `-a`: the meridian of an edge is oriented by the direction of the edge. -/
theorem isInducedColouring_roundAnnulus_reversed (X : C)
    (a : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (κ : Fin 0 → Fin (Diagram.roundAnnulus X false).graph.ribbons) :
    IsInducedColouring emptyTube id (Diagram.roundAnnulus X false) κ
      (sphereGraph (Diagram.roundAnnulus X false)) (sphereRoundClass X false _ a) fun _ => -a :=
  (isInducedColouring_roundAnnulus_iff X false a κ _).2 fun _ => (neg_one_zsmul a).symm

/-- Non-example. The zero colouring is not induced by a class with a non-zero value on the
meridians of the unknot. -/
theorem not_isInducedColouring_roundAnnulus_zero (X : C) (d : Bool)
    {a : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)} (ha : a ≠ 0)
    (κ : Fin 0 → Fin (Diagram.roundAnnulus X d).graph.ribbons) :
    ¬ IsInducedColouring emptyTube id (Diagram.roundAnnulus X d) κ
      (sphereGraph (Diagram.roundAnnulus X d)) (sphereRoundClass X d _ a) 0 := by
  rw [isInducedColouring_roundAnnulus_iff]
  intro h
  have h0 : (0 : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = roundSign d • a := h (0 : Fin 1)
  cases d
  · have h1 : (0 : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = -a := by simpa [roundSign] using h0
    exact ha (neg_eq_zero.1 h1.symm)
  · have h1 : (0 : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = a := by simpa [roundSign] using h0
    exact ha h1.symm

/-- Non-example. The colouring by `1/2` is not induced on the unknot directed as its
parametrization by the class of value `-1/2` on its meridians: the orientation of the meridians
matters. -/
theorem not_isInducedColouring_roundAnnulus_half (X : C)
    (κ : Fin 0 → Fin (Diagram.roundAnnulus X true).graph.ribbons) :
    ¬ IsInducedColouring emptyTube id (Diagram.roundAnnulus X true) κ
      (sphereGraph (Diagram.roundAnnulus X true))
      (sphereRoundClass X true _ (-((1 / 2 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))))
      fun _ => ((1 / 2 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) := by
  rw [isInducedColouring_roundAnnulus_iff]
  intro h
  have h0 := h (0 : Fin 1)
  rw [show roundSign true = 1 from rfl, one_zsmul, ← QuotientAddGroup.mk_neg,
    QuotientAddGroup.eq] at h0
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 h0
  rw [zsmul_eq_mul] at hk
  have h4 : ((2 * k : ℤ) : ℂ) = ((-1 : ℤ) : ℂ) := by
    push_cast
    linear_combination hk
  have h5 : 2 * k = -1 := by exact_mod_cast h4
  omega

/-! ### A component of the link -/

/-- Value, with a link. On the presentation of the empty graph by the round annulus of the cube
as surgery link, every element `a` of `ℂ/2ℤ` is the colour that some class induces on the
component of the link, and that class induces no other colouring: the induced colouring is
defined on the components of the link as on the edges of the graph. -/
theorem exists_isInducedColouring_roundAnnulus_link (X : C)
    (a : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) ∞ M) (o : Manifold.Orientation (𝓡 3) M)
      (φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M) (T : InManifold C o)
      (w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1),
      T.support = ∅ ∧
        ∀ g : Fin (Diagram.roundAnnulus X true).graph.ribbons →
            ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ),
          IsInducedColouring roundLinkTube φ (Diagram.roundAnnulus X true)
            (fun _ => (0 : Fin 1)) T w g ↔ g = fun _ => a := by
  obtain ⟨M, _, _, _, o, φ, T, w, hT, -, hP, hw⟩ :=
    exists_isSurgeryPresentation_roundLinkTube_evalLoop X a
  refine ⟨M, inferInstance, inferInstance, inferInstance, o, φ, T, w, hT, fun g => ⟨fun h => ?_,
    fun h => h ▸ ⟨hP, hw⟩⟩⟩
  funext ρ
  obtain ⟨p, u, v, μ, hd, hμ⟩ := hP.exists_meridian ρ
  rw [← h.2 ρ p u v hd μ hμ, hw ρ p u v hd μ hμ]

/-! ### General presentations -/

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {n : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- Link. The induced colouring with values in `ℂ/2ℤ` is the colouring of the surgery
presentation induced by the class, in the sense of `CGP.IsPresentationColouring`. -/
theorem isInducedColouring_iff_isPresentationColouring {Tb : Knot.Tube L}
    {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    {Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty} {κ : Fin n → Fin Λ.graph.ribbons}
    {T : InManifold C o}
    {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    {g : Fin Λ.graph.ribbons → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)} :
    IsInducedColouring Tb φ Λ κ T w g ↔ IsPresentationColouring Tb φ Λ κ T w g :=
  Iff.rfl

/-- Property. A class induces at most one colouring: `g_ω` is a map. -/
theorem isInducedColouring_unique {Tb : Knot.Tube L}
    {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    {Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty} {κ : Fin n → Fin Λ.graph.ribbons}
    {T : InManifold C o}
    {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    {g g' : Fin Λ.graph.ribbons → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (h : IsInducedColouring Tb φ Λ κ T w g) (h' : IsInducedColouring Tb φ Λ κ T w g') :
    g = g' := by
  funext ρ
  obtain ⟨p, u, v, μ, hd, hμ⟩ := h.1.exists_meridian ρ
  rw [← h.2 ρ p u v hd μ hμ, ← h'.2 ρ p u v hd μ hμ]

/-- Value. On a surgery presentation the zero class induces the zero colouring, and no other. -/
theorem isInducedColouring_zero_iff {Tb : Knot.Tube L}
    {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    {Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty} {κ : Fin n → Fin Λ.graph.ribbons}
    {T : InManifold C o} (hP : IsSurgeryPresentation Tb φ Λ κ T)
    (g : Fin Λ.graph.ribbons → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    IsInducedColouring Tb φ Λ κ T 0 g ↔ g = 0 :=
  ⟨fun h => isInducedColouring_unique h (isPresentationColouring_zero hP),
    fun h => h ▸ isPresentationColouring_zero hP⟩

/-- Property. The induced colouring is additive in the class. -/
theorem isInducedColouring_add {Tb : Knot.Tube L}
    {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    {Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty} {κ : Fin n → Fin Λ.graph.ribbons}
    {T : InManifold C o}
    {w w' : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    {g g' : Fin Λ.graph.ribbons → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (h : IsInducedColouring Tb φ Λ κ T w g) (h' : IsInducedColouring Tb φ Λ κ T w' g') :
    IsInducedColouring Tb φ Λ κ T (w + w') (g + g') := by
  refine ⟨h.1, fun ρ p a b hd μ hμ => ?_⟩
  rw [map_add, h.2 ρ p a b hd μ hμ, h'.2 ρ p a b hd μ hμ]
  rfl

/-- Property. The colouring induced by the opposite class is the opposite colouring. -/
theorem isInducedColouring_neg {Tb : Knot.Tube L}
    {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    {Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty} {κ : Fin n → Fin Λ.graph.ribbons}
    {T : InManifold C o}
    {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    {g : Fin Λ.graph.ribbons → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (h : IsInducedColouring Tb φ Λ κ T w g) : IsInducedColouring Tb φ Λ κ T (-w) (-g) := by
  refine ⟨h.1, fun ρ p a b hd μ hμ => ?_⟩
  rw [map_neg, h.2 ρ p a b hd μ hμ]
  rfl

end General

/-! ### Graphs of the 3-sphere and the meridians of their edges -/

/-- Property. For a ribbon graph of the 3-sphere drawn in the cube and presented by the empty
link, the induced colouring gives the values of the class on meridians of the edges, in the
sense of `RibbonGraphB.InManifold.IsMeridian`: the edge drawn by every ribbon `ρ` has a meridian
on which the class takes the value `g ρ`. -/
theorem exists_isMeridian_sphereGraph_of_isInducedColouring
    {Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty} {κ : Fin 0 → Fin Λ.graph.ribbons}
    {w : singularCohomologyB ℤ ↥((sphereGraph Λ).support)ᶜ
      (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    {g : Fin Λ.graph.ribbons → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (h : IsInducedColouring emptyTube id Λ κ (sphereGraph Λ) w g) (ρ : Fin Λ.graph.ribbons) :
    ∃ μ : C(Circle, ↥((sphereGraph Λ).support)ᶜ),
      (sphereGraph Λ).IsMeridian ((sphereDrawing Λ).edge ρ) μ ∧
        singularCohomologyB.evalLoop ℤ _ (FundamentalGroup.circleLoop μ) w = g ρ := by
  obtain ⟨p, a, b, hd, -⟩ := Λ.exists_isMeridianDisc ρ isOpen_univ (subset_univ _)
  obtain ⟨μ, hμ, hμ'⟩ : ∃ μ : C(Circle, ↥((sphereGraph Λ).support)ᶜ),
      (sphereGraph Λ).IsMeridian ((sphereDrawing Λ).edge ρ) μ ∧ ∀ z : Circle,
        ((μ z : ↥((sphereGraph Λ).support)ᶜ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
          sphereChart (p + (z : ℂ).re • a + (z : ℂ).im • b) :=
    (sphereDrawing Λ).exists_isMeridian_of_isMeridianDisc hd (fun _ _ _ => mem_univ _)
  exact ⟨μ, hμ, h.2 ρ p a b hd μ hμ'⟩

/-- Property. In a compatible triple of the 3-sphere presented by the empty link, with the
induced colouring `g`, the colour of each edge `ρ` is homogeneous of degree `g ρ`: the value
that the induced colouring gives to an edge is the degree that compatibility asks of its
colour. -/
theorem hasDegree_of_isInducedColouring {r : ℕ} [NeZero r]
    (Λ : Diagram (Boundary.empty : Boundary (QuantumGroup.UnrolledSl2.WeightModuleB r))
      Boundary.empty) (κ : Fin 0 → Fin Λ.graph.ribbons)
    (w : singularCohomologyB ℤ ↥((sphereGraph Λ).support)ᶜ
      (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1)
    (g : Fin Λ.graph.ribbons → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (h : IsInducedColouring emptyTube id Λ κ (sphereGraph Λ) w g)
    (hc : IsCompatible r (sphereGraph Λ) w) (ρ : Fin Λ.graph.ribbons) :
    QuantumGroup.UnrolledSl2.WeightModuleB.hasDegree r (g ρ) (Λ.colouring.ribbon ρ) := by
  obtain ⟨μ, hμ, hval⟩ := exists_isMeridian_sphereGraph_of_isInducedColouring h ρ
  have h1 := hc _ _ ((sphereDrawing Λ).isEdge ρ) μ hμ
  rwa [hval] at h1

end CGP.InducedColouringSanity
