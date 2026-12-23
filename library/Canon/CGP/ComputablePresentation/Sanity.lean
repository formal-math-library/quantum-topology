/-
Tests for computable surgery presentations of compatible triples.
-/
import Canon.CGP.ComputablePresentation
import Canon.Lemmas.CGP.ColouringUnique
import Canon.Lemmas.CGP.RoundLinkClass
import Canon.Lemmas.CGP.PresentationMeridian
import Canon.Lemmas.CGP.SpherePresentation
import Canon.Lemmas.CGP.SphereCompatible
import Canon.Lemmas.RibbonGraph.DrawingFigure
import Canon.Lemmas.QuantumGroup.TypicalDegree
import Canon.Lemmas.QuantumGroup.UnrolledProjective

/-!
# Tests for `CGP.IsComputableSurgeryPresentation`

* For a compatible triple the notion is `CGP.IsComputablePresentation`; it asks compatibility, a
  surgery presentation with its induced colouring, and one of the two conditions of the source.
* The unknot of the 3-sphere coloured by a weight module `X`, presented by the empty link, with
  the class of value `a` on the loops winding once around it and a colouring `g`: the
  presentation is computable exactly when `X` is homogeneous of degree `±a`, `g` is the induced
  colouring `±a`, and `X` is projective.  For the typical module `V_α`, `α` not an integer or a
  multiple of `r`, and `a = α + r - 1`, it is computable, by the second condition; with the zero
  class at `r = 2` it is not, unless `α` is an odd integer, whatever the colouring: the triple is
  not compatible.
* The empty graph of the manifold of the surgery on the unknot framed by its vertical push-offs,
  presented by the round annulus as surgery link, with a class that gives the component the
  colour `a`: the presentation is computable exactly when `a` is not the class of an integer;
  so it is for `a = 1/2` and it is not for `a = 0`.
* A drawing without edges is never a computable presentation.  With the zero class a
  presentation is computable exactly when the link is empty, the triple is compatible, the
  colouring is zero and some edge has a projective colour.  The colouring of a computable
  presentation is determined by the rest.
-/

namespace CGP.ComputablePresentationSanity

universe u

open CategoryTheory MonoidalCategory Set Metric AlgebraicTopology RibbonGraphB
open QuantumGroup UnrolledSl2
open scoped Manifold ContDiff Topology

/-! ### The unknot of the 3-sphere and the empty link -/

/-- Value. The empty presentation of the unknot of the 3-sphere coloured by `X`, with the class
that takes the value `a` on the loops winding once around it and a colouring `g` of the annulus,
is computable exactly when `X` is homogeneous of degree `a`, or `-a` for the annulus directed
against its parametrization, `g` is the induced colouring, and `X` is projective. -/
theorem isComputableSurgeryPresentation_roundAnnulus_iff {r : ℕ} [NeZero r]
    (X : WeightModuleB r) (d : Bool) (a : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (κ : Fin 0 → Fin (Diagram.roundAnnulus X d).graph.ribbons)
    (g : Fin (Diagram.roundAnnulus X d).graph.ribbons → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    IsComputableSurgeryPresentation r (sphereGraph (Diagram.roundAnnulus X d))
        (sphereRoundClass X d _ a) emptyTube id (Diagram.roundAnnulus X d) κ g ↔
      WeightModuleB.hasDegree r (roundSign d • a) X ∧ (∀ ρ, g ρ = roundSign d • a) ∧
        Projective X := by
  constructor
  · rintro ⟨hc, h, ⟨h0, -⟩ | ⟨-, ρ, hρ⟩⟩
    · exact absurd rfl h0
    · exact ⟨(isCompatible_sphereRoundClass_iff X d a).1 hc,
        (isPresentationColouring_sphereRoundClass_iff X d a κ g).1 ((h g).2 rfl), hρ⟩
  · rintro ⟨hc, h, hX⟩
    exact ⟨(isCompatible_sphereRoundClass_iff X d a).2 hc,
      ((isPresentationColouring_sphereRoundClass_iff X d a κ g).2 h).iff_eq, Or.inr ⟨rfl, (0 : Fin 1), hX⟩⟩

/-- Example, that of the source. For `α` not an integer or an integer multiple of `r`, the
unknot of the 3-sphere coloured by the typical module `V_α`, with the class that takes the value
`α + r - 1` modulo `2` on the loops winding once around it, is a compatible triple, and its
presentation by the empty link is computable, by the second condition: its edge is coloured by a
projective module. -/
theorem isComputableSurgeryPresentation_unknot {r : ℕ} [NeZero r] {α : ℂ}
    (hα : (∀ a : ℤ, α ≠ a) ∨ ∃ a : ℤ, α = a * r)
    (κ : Fin 0 → Fin (Diagram.roundAnnulus (typicalModule r α) true).graph.ribbons) :
    IsComputableSurgeryPresentation r
      (sphereGraph (Diagram.roundAnnulus (typicalModule r α) true))
      (sphereRoundClass (typicalModule r α) true _
        ((α + r - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) emptyTube id
      (Diagram.roundAnnulus (typicalModule r α) true) κ
      (fun _ => ((α + r - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) :=
  (isComputableSurgeryPresentation_roundAnnulus_iff _ true _ κ _).2
    ⟨(hasDegree_typicalModule_iff r α _).2 (by simp [roundSign]), fun _ => by simp [roundSign],
      WeightModuleB.projective_typicalModule hα⟩

/-- Non-example. At `r = 2` the empty presentation of the unknot coloured by `V_α`, with the zero
class, is not computable unless `α` is an odd integer, whatever the colouring, also when `V_α` is
projective: the triple is not compatible, the degree of `V_α` being the class of `α + 1`. -/
theorem not_isComputableSurgeryPresentation_unknot_zero (α : ℂ) (hα : ∀ k : ℤ, α ≠ 2 * k + 1)
    (d : Bool) (κ : Fin 0 → Fin (Diagram.roundAnnulus (typicalModule 2 α) d).graph.ribbons)
    (g : Fin (Diagram.roundAnnulus (typicalModule 2 α) d).graph.ribbons →
      ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    ¬ IsComputableSurgeryPresentation 2
      (sphereGraph (Diagram.roundAnnulus (typicalModule 2 α) d))
      (sphereRoundClass (typicalModule 2 α) d _ 0) emptyTube id
      (Diagram.roundAnnulus (typicalModule 2 α) d) κ g := by
  rw [isComputableSurgeryPresentation_roundAnnulus_iff, smul_zero]
  rintro ⟨h, -, -⟩
  have h1 := (hasDegree_typicalModule_iff 2 α _).1 h
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 ((QuotientAddGroup.eq_zero_iff _).1 h1.symm)
  refine hα (k - 1) ?_
  rw [zsmul_eq_mul] at hk
  push_cast at hk ⊢
  linear_combination -hk

/-- Non-example. The empty presentation of the unknot is not computable with a colouring other
than the induced one. -/
theorem not_isComputableSurgeryPresentation_unknot_colouring {r : ℕ} [NeZero r] {α : ℂ}
    (κ : Fin 0 → Fin (Diagram.roundAnnulus (typicalModule r α) true).graph.ribbons)
    {b : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (hb : b ≠ ((α + r - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) :
    ¬ IsComputableSurgeryPresentation r
      (sphereGraph (Diagram.roundAnnulus (typicalModule r α) true))
      (sphereRoundClass (typicalModule r α) true _
        ((α + r - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) emptyTube id
      (Diagram.roundAnnulus (typicalModule r α) true) κ (fun _ => b) := by
  rw [isComputableSurgeryPresentation_roundAnnulus_iff]
  rintro ⟨-, h, -⟩
  refine hb ?_
  have h0 := h (0 : Fin 1)
  simpa [roundSign] using h0

/-! ### A surgery link -/

/-- Value, with a link. On the presentation of the empty graph by the round annulus of the cube
as surgery link, every element `a` of `ℂ/2ℤ` is the colour that some class induces on the
component of the link; the triple is compatible, and the presentation is computable exactly when
`a` is not the class of an integer, by the first condition. -/
theorem exists_isComputableSurgeryPresentation_roundAnnulus_link_iff {r : ℕ} [NeZero r]
    (X : WeightModuleB r) (a : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) ∞ M) (o : Manifold.Orientation (𝓡 3) M)
      (φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M) (T : InManifold (WeightModuleB r) o)
      (w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1),
      T.support = ∅ ∧
        (IsComputableSurgeryPresentation r T w roundLinkTube φ (Diagram.roundAnnulus X true)
            (fun _ => (0 : Fin 1)) (fun _ => a) ↔
          ∀ k : ℤ, a ≠ ((k : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) := by
  obtain ⟨M, _, _, _, o, φ, T, w, hT, h0, hP, hw⟩ :=
    exists_isSurgeryPresentation_roundLinkTube_evalLoop X a
  refine ⟨M, inferInstance, inferInstance, inferInstance, o, φ, T, w, hT, ?_, fun h =>
    ⟨fun e _ _ μ hμ => absurd hμ (InManifold.not_isMeridian_of_strands_eq_empty h0 e μ),
      IsPresentationColouring.iff_eq ⟨hP, hw⟩, Or.inl ⟨one_ne_zero, fun _ k => h k⟩⟩⟩
  rintro ⟨-, -, ⟨-, hk⟩ | ⟨hn, -⟩⟩ k
  · exact hk (0 : Fin 1) k
  · exact absurd hn one_ne_zero

/-- Example, with a link. For the weight modules of the unrolled quantum group, the round
annulus of the cube as surgery link, with a class that takes the value `1/2` modulo `2` on its
meridians, is a computable presentation of a compatible triple, the empty graph of the surgered
manifold: the link is not empty and the colour `1/2` of its component is not the class of an
integer. -/
theorem exists_isComputableSurgeryPresentation_roundAnnulus_link {r : ℕ} [NeZero r]
    (X : WeightModuleB r) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) ∞ M) (o : Manifold.Orientation (𝓡 3) M)
      (φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M) (T : InManifold (WeightModuleB r) o)
      (w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1),
      IsComputableSurgeryPresentation r T w roundLinkTube φ (Diagram.roundAnnulus X true)
        (fun _ => (0 : Fin 1)) (fun _ => ((1 / 2 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) := by
  obtain ⟨M, _, _, _, o, φ, T, w, -, h⟩ :=
    exists_isComputableSurgeryPresentation_roundAnnulus_link_iff X
      ((1 / 2 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
  exact ⟨M, inferInstance, inferInstance, inferInstance, o, φ, T, w, h.2 half_ne_intCast⟩

/-! ### General presentations -/

section General

variable {r : ℕ} [NeZero r] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {o : Manifold.Orientation I M} {n : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {T : InManifold (WeightModuleB r) o}
  {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
  {Tb : Knot.Tube L} {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
  {Λ : Diagram (Boundary.empty : Boundary (WeightModuleB r)) Boundary.empty}
  {κ : Fin n → Fin Λ.graph.ribbons}
  {g : Fin Λ.graph.ribbons → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}

/-- Link. For a compatible triple, a computable surgery presentation is one in the sense of
`CGP.IsComputablePresentation`, which does not ask compatibility. -/
theorem isComputableSurgeryPresentation_iff_of_isCompatible (hc : IsCompatible r T w) :
    IsComputableSurgeryPresentation r T w Tb φ Λ κ g ↔
      IsComputablePresentation T w Tb φ Λ κ g :=
  ⟨fun h => ⟨(h.2.1 g).2 rfl, h.2.2⟩, fun h => ⟨hc, h.1.iff_eq, h.2⟩⟩

/-- Property. The triple of a computable surgery presentation is compatible. -/
theorem isCompatible_of_isComputableSurgeryPresentation
    (h : IsComputableSurgeryPresentation r T w Tb φ Λ κ g) : IsCompatible r T w :=
  h.1

/-- Property. The colouring of a computable presentation is determined by the rest: the triple,
the link with its tube, the surgery map and the drawing admit at most one colouring. -/
theorem colouring_unique_of_isComputableSurgeryPresentation
    {g' : Fin Λ.graph.ribbons → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (h : IsComputableSurgeryPresentation r T w Tb φ Λ κ g)
    (h' : IsComputableSurgeryPresentation r T w Tb φ Λ κ g') : g = g' := by
  exact (h'.2.1 g).1 ((h.2.1 g).2 rfl)

/-- Non-example. A presentation is not computable when the colouring takes the class of an
integer on a component of the link. -/
theorem not_isComputableSurgeryPresentation_of_integral (i : Fin n) (k : ℤ)
    (hk : g (κ i) = ((k : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) :
    ¬ IsComputableSurgeryPresentation r T w Tb φ Λ κ g := by
  rintro ⟨-, -, ⟨-, h⟩ | ⟨hn, -⟩⟩
  · exact h i k hk
  · exact (Fin.cast hn i).elim0

/-- Non-example. A drawing without edges is not a computable presentation, whatever the class:
there is neither a component of the link nor an edge with a projective colour. -/
theorem not_isComputableSurgeryPresentation_of_ribbons_eq_zero (h0 : Λ.graph.ribbons = 0) :
    ¬ IsComputableSurgeryPresentation r T w Tb φ Λ κ g := by
  rintro ⟨-, -, ⟨hn, -⟩ | ⟨-, ρ, -⟩⟩
  · exact (Fin.cast h0 (κ ⟨0, Nat.pos_of_ne_zero hn⟩)).elim0
  · exact (Fin.cast h0 ρ).elim0

/-- Value. With the zero class a presentation is computable exactly when the link is empty, the
triple is compatible, the drawing is a surgery presentation, the colouring is zero and some edge
has a projective colour: the zero class gives every component of a link the colour `0`, the
class of an integer. -/
theorem isComputableSurgeryPresentation_zero_iff :
    IsComputableSurgeryPresentation r T 0 Tb φ Λ κ g ↔
      n = 0 ∧ IsCompatible r T 0 ∧ IsSurgeryPresentation Tb φ Λ κ T ∧ g = 0 ∧
        ∃ ρ, Projective (Λ.colouring.ribbon ρ) := by
  constructor
  · intro h
    have hg : g = 0 := by
      funext ρ
      have hc := (h.2.1 g).2 rfl
      obtain ⟨p, u, v, μ, hd, hμ⟩ := hc.1.exists_meridian ρ
      rw [← hc.2 ρ p u v hd μ hμ, map_zero]
      rfl
    have hn : n = 0 := by
      by_contra hn
      refine not_isComputableSurgeryPresentation_of_integral ⟨0, Nat.pos_of_ne_zero hn⟩ 0 ?_ h
      rw [hg, Pi.zero_apply, Int.cast_zero, QuotientAddGroup.mk_zero]
    exact ⟨hn, h.1, ((h.2.1 g).2 rfl).1, hg, (h.2.2.resolve_left fun h' => h'.1 hn).2⟩
  · rintro ⟨hn, hc, hP, rfl, hρ⟩
    exact ⟨hc, (isPresentationColouring_zero hP).iff_eq, Or.inr ⟨hn, hρ⟩⟩

end General

end CGP.ComputablePresentationSanity
