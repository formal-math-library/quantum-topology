/-
The left-handed Dehn twist along a curve or a boundary circle of a surface.
-/
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.BoundaryTwists

/-!
# Twists along circles

A twist along a boundary circle is a twist about a curve parallel to it.  There is only one
left-handed Dehn twist along each circle, and the twist moves of a marking are those along its
curves and the boundary circles.

## Main definitions

* `AdditionalLemmas.Lego.IsTwistAlong X C φ`: `φ` is the left-handed Dehn twist along `C`.

## Main results

* `AdditionalLemmas.Lego.IsTwistAlong.unique`, `AdditionalLemmas.Lego.isTwistAlong_of_coboundAnnulus`.
-/

open scoped Manifold ContDiff
open Set Surface BordismPresentation BordismPresentation.Markings

noncomputable section

namespace AdditionalLemmas.Lego

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]

/-- The class is that of a left-handed Dehn twist about the curve `C`, or about a curve parallel to
the boundary circle `C`. -/
def IsTwistAlong (X : ESurface I S) (C : Set S) (φ : HomeoMod X.orientation (∅ : Set S)) : Prop :=
  IsLeftDehnTwist X.orientation C φ ∨
    IsBoundaryCircle I C ∧ ∃ c, CoboundAnnulus c C ∧ IsLeftDehnTwist X.orientation c φ

variable {X : ESurface I S} {M N : Marking X} {C : Set S}

/-- A twist about a curve parallel to a circle is one along the circle. -/
theorem isTwistAlong_of_coboundAnnulus {c : Set S} {φ : HomeoMod X.orientation (∅ : Set S)}
    (hC : C ∈ M.curves ∨ IsBoundaryCircle I C) (hc : CoboundAnnulus c C)
    (h : IsLeftDehnTwist X.orientation c φ) : IsTwistAlong X C φ :=
  hC.imp (fun hC => isLeftDehnTwist_of_coboundAnnulus h hc (M.disjoint_boundary C hC))
    fun hC => ⟨hC, c, hc, h⟩

/-- The twist moves are those along the curves of the marking and the boundary circles. -/
theorem Marking.IsTwistMove.exists_isTwistAlong (h : M.IsTwistMove N) :
    ∃ (C : Set S) (t : homeoGroup X.orientation (∅ : Set S)),
      (C ∈ M.curves ∨ IsBoundaryCircle I C) ∧ IsTwistAlong X C (HomeoMod.mk t) ∧
        N = imageMarking t M := by
  obtain ⟨c, t, hc, ht, hi⟩ := h
  have hN := eq_imageMarking t hi
  rcases hc with hc | ⟨d, hd, hcd⟩
  · exact ⟨c, t, .inl hc, .inl ht, hN⟩
  · exact ⟨d, t, .inr hd, .inr ⟨hd, c, hcd, ht⟩, hN⟩

section Unique

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] {X : ESurface (𝓡∂ 2) S} {C : Set S} {g n : ℕ}
  {φ φ' : HomeoMod X.orientation (∅ : Set S)}

/-- **Uniqueness of twists.** -/
theorem IsTwistAlong.unique (hS : IsOfType S g (n + 1) 0) (h : IsTwistAlong X C φ)
    (h' : IsTwistAlong X C φ') : φ = φ' := by
  have key : ∀ {φ : HomeoMod X.orientation (∅ : Set S)}, IsLeftDehnTwist X.orientation C φ →
      ¬ IsBoundaryCircle (𝓡∂ 2) C := by
    rintro φ h ⟨x, hx, rfl⟩
    have hd := FurtherTheorems.MaximalMarkings.OneHoledTorus.disjoint_boundary_of_isLeftDehnTwist
      X.finrank_eq_two h
    exact disjoint_left.1 hd (mem_connectedComponentIn hx) hx
  rcases h with h | ⟨hC, c, hc, h⟩ <;> rcases h' with h' | ⟨hC', c', hc', h'⟩
  · exact eq_of_isLeftDehnTwist hS h h'
  · exact absurd hC' (key h)
  · exact absurd hC (key h')
  · exact eq_of_isBoundaryCircle hS hC hc hc' h h'

/-- The twists along one circle act in one way on the classes of markings. -/
theorem IsTwistAlong.toClass_eq (hS : IsOfType S g (n + 1) 0)
    {t t' : homeoGroup X.orientation (∅ : Set S)} (h : IsTwistAlong X C (HomeoMod.mk t))
    (h' : IsTwistAlong X C (HomeoMod.mk t')) (M : Marking X) :
    (imageMarking t M).toClass = (imageMarking t' M).toClass :=
  toClass_imageMarking_of_mk_eq (h.unique hS h') M

end Unique

end AdditionalLemmas.Lego
