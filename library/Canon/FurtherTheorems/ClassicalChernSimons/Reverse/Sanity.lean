/-
Tests of the reversed three-manifold.
-/
import Canon.ChernSimons.Classical.Operations.Sanity
import Canon.FurtherTheorems.ClassicalChernSimons.Reverse

/-!
# Tests of the reversed three-manifold

* Reversing twice gives the field back. The manifold, the bundle and the connection stay, and the
  orientation changes as soon as there is a point.
* The boundary of `-X` is `-∂X`, and a nonempty `∂X` is no boundary of `-X`: the ball.
* Isomorphisms of fields are those of the reversed fields.
* For every universal data the holonomy of a closed field is inverted, while isomorphic fields have
  the same. So the flat field of `(ℤ / 4) ^ 3` on the torus, of holonomy `exp (2πi / 4)`, is not
  isomorphic to its reverse.
-/

namespace ChernSimons.ReverseSanity

noncomputable section

open ChernSimons.OperationsSanity
open scoped Manifold ContDiff

section General

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]

/-- Reversing the orientation twice gives the field back. -/
theorem reverse_reverse (W : ThreeManifoldField I G) : W.reverse.reverse = W := by
  have key : ∀ (o : Manifold.Orientation (𝓡∂ 3) W.carrier)
      (o' : Manifold.Orientation (𝓡 2) W.boundary.surface.carrier) (h : o'.IsBoundary W.incl o),
      o = W.orientation → o' = W.boundary.surface.orientation →
      ({ W with
          orientation := o
          boundary :=
            { W.boundary with surface := { W.boundary.surface with orientation := o' } }
          isBoundary := h } : ThreeManifoldField I G) = W := by
    rintro _ _ h rfl rfl
    rfl
  exact key _ _ _ (Manifold.Orientation.neg_neg _) (Manifold.Orientation.neg_neg _)

/-- The connection is the same, on the same bundle over the same manifold. -/
theorem connection_reverse (W : ThreeManifoldField I G) :
    W.reverse.carrier = W.carrier ∧ HEq W.reverse.bundle W.bundle ∧
      HEq W.reverse.connection W.connection :=
  ⟨rfl, HEq.rfl, HEq.rfl⟩

/-- The identity reverses orientation, and does not preserve it if there is a point. -/
theorem reverses_id (W : ThreeManifoldField I G) :
    W.orientation.Reverses W.reverse.orientation id ∧
      (Nonempty W.carrier → ¬ W.orientation.Preserves W.reverse.orientation id) := by
  have h : W.orientation.Reverses W.reverse.orientation id :=
    Manifold.Orientation.reverses_neg_iff.2 (Manifold.Orientation.preserves_id_self _)
  exact ⟨h, fun _ h' => Manifold.Orientation.not_preserves_and_reverses _ _ _ ⟨h', h⟩⟩

/-- The boundary of `-X` is `-∂X`. If it is not empty, then `∂X` is not the boundary of `-X`. -/
theorem isBoundary_reverse (W : ThreeManifoldField I G) :
    W.boundary.reverse.surface.orientation.IsBoundary W.incl W.reverse.orientation ∧
      (Nonempty W.boundary.surface.carrier →
        ¬ W.boundary.surface.orientation.IsBoundary W.incl W.reverse.orientation) :=
  ⟨W.reverse.isBoundary, fun _ h => W.isBoundary.not_neg
    ((Manifold.Orientation.neg_neg W.orientation) ▸ h.neg)⟩

/-- The isomorphisms of the reversed fields are those of the fields, with the same maps. -/
theorem exists_iso_reverse {W' W : ThreeManifoldField I G} (φ : W'.Iso W) :
    ∃ ψ : W'.reverse.Iso W.reverse, ψ.base = φ.base ∧ ψ.map = φ.map :=
  ⟨{ base := φ.base
     preserves := Manifold.Orientation.preserves_neg_neg_iff.2 φ.preserves
     map := φ.map
     mem_connectionMaps := φ.mem_connectionMaps
     proj_map := φ.proj_map
     boundary := φ.boundary.reverse
     incl_boundary := φ.incl_boundary
     restriction_boundary := φ.restriction_boundary }, rfl, rfl⟩

end General

section Holonomy

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} (D : UniversalData I G ξ lam)

/-- The holonomy of a closed field is inverted. -/
theorem isHolonomy_reverse {W : ThreeManifoldField I G} {z : Circle} (hz : IsHolonomy D W z) :
    IsHolonomy D W.reverse z⁻¹ :=
  isHolonomy_reverseField D hz

/-- Isomorphic closed fields have the same holonomy. -/
theorem eq_of_iso {W' W : ThreeManifoldField I G} (φ : W'.Iso W) {z' z : Circle}
    (hz' : IsHolonomy D W' z') (hz : IsHolonomy D W z) : z' = z := by
  obtain ⟨s', hs', -⟩ := exists_isActionOf D W'
  obtain ⟨s, hs, -⟩ := exists_isActionOf D W
  obtain ⟨Ψ, hΨ, -⟩ := existsUnique_isPushforwardOf D φ.boundary
  obtain ⟨⟨F⟩, ⟨y⟩⟩ := exists_classifying_cycle D W.boundary
  obtain ⟨y', -, hy⟩ := y.exists_eq_push φ.boundary.base φ.boundary.preserves
  have h := apply_eq_of_isHolonomy D hz hs F y
  rw [← apply_action_of_isPushforwardOf D φ hΨ hs' hs,
    hΨ.apply_eq φ.boundary.mem_connectionMaps s' F hy, apply_eq_of_isHolonomy D hz' hs'] at h
  exact Subtype.ext h

end Holonomy

attribute [local instance] FiniteLevel.charts FiniteLevel.lieGroup

/-- The flat field on the torus is not isomorphic to its reverse. -/
theorem isEmpty_iso_torusField :
    IsEmpty (FiniteLevel.torusField.Iso FiniteLevel.torusField.reverse) := by
  refine ⟨fun φ => not_isHolonomy_torusField_conj.1 ?_⟩
  have h := isHolonomy_reverse FiniteLevel.data isHolonomy_torusField
  rw [AddCircle.coe_neg, AddCircle.toCircle_neg,
    ← eq_of_iso FiniteLevel.data φ isHolonomy_torusField h]
  exact isHolonomy_torusField

end

end ChernSimons.ReverseSanity
