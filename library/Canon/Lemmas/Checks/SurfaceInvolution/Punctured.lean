/-
Involutions of surfaces with two punctures.
-/
import Canon.Lemmas.Manifold.Orientation.HomeomorphOpens
import Canon.Lemmas.Surface.ComplFinset
import Canon.Lemmas.Surface.TypeCompact
import Canon.Surface.Homeotopy
import Mathlib.Data.Set.Card
import Mathlib.Dynamics.FixedPoints.Basic

/-!
# Involutions of surfaces with two punctures

An involution of a closed surface restricts to the complement of two points that it exchanges.
The restriction has the same fixed points, but the surface is no longer closed.

## Main results

* `Checks.SurfaceInvolution.exists_involution_punctured`
-/

open TopologicalSpace

namespace Checks.SurfaceInvolution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I 1 S]

/-- An orientation-preserving involution of a closed surface that moves a point gives one of a
surface with two punctures, of the same genus and with as many fixed points. -/
theorem exists_involution_punctured [BoundarylessManifold I S] {o : Manifold.Orientation I S}
    {g : ℕ} {τ : Surface.homeoGroup o (∅ : Set S)}
    (h2 : ∀ y, (τ : S ≃ₜ S) ((τ : S ≃ₜ S) y) = y) (hS : Surface.IsOfType S g 0 0) {x : S}
    (hx : (τ : S ≃ₜ S) x ≠ x) :
    ∃ (U : Opens S) (σ : Surface.homeoGroup (o.restrictOpens U) (∅ : Set U)),
      (∀ y, (σ : U ≃ₜ U) ((σ : U ≃ₜ U) y) = y) ∧
        (Function.fixedPoints (σ : U ≃ₜ U)).ncard = (Function.fixedPoints (τ : S ≃ₜ S)).ncard ∧
          Surface.IsOfType U g 0 2 ∧ ¬ CompactSpace U := by
  classical
  have := hS.t2Space
  have := hS.connectedSpace
  let t : S ≃ₜ S := τ
  let V : Finset S := {x, t x}
  let U : Opens S := ⟨(V : Set S)ᶜ, V.finite_toSet.isClosed.isOpen_compl⟩
  have hU : ∀ y, y ∈ U ↔ y ≠ x ∧ y ≠ t x := fun y => by simp [U, V]
  have hmem : ∀ y, y ∈ U ↔ t y ∈ U := fun y => by
    rw [hU, hU, and_comm]
    refine and_congr (not_congr ⟨fun h => ?_, fun h => ?_⟩) (not_congr t.injective.eq_iff.symm)
    · exact h ▸ h2 x
    · exact ((h2 y).symm.trans (congrArg t h))
  have htype : Surface.IsOfType U g 0 2 := by
    have := hS.compl_finset_opens V
    rwa [zero_add, Finset.card_pair hx.symm] at this
  let s : U ≃ₜ U := t.subtype hmem
  have hs : ∀ y, (s y : S) = t y := fun y => rfl
  refine ⟨U, ⟨s, τ.2.1.restrictOpens hs, fun y hy => ?_, Set.image_empty _⟩,
    fun y => Subtype.ext (h2 y), ?_, htype, fun hc => ?_⟩
  · rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hy
    exact hy.elim
  · have hfix : Function.fixedPoints t = Subtype.val '' Function.fixedPoints s := by
      ext y
      refine ⟨fun hy => ⟨⟨y, (hU y).2 ⟨?_, ?_⟩⟩, Subtype.ext hy, rfl⟩, ?_⟩
      · rintro rfl
        exact hx hy
      · rintro rfl
        exact hx (t.injective hy)
      · rintro ⟨z, hz, rfl⟩
        exact congrArg Subtype.val hz
    change (Function.fixedPoints s).ncard = (Function.fixedPoints t).ncard
    rw [hfix, Set.ncard_image_of_injective _ Subtype.val_injective]
  · have hclosed : IsClopen (U : Set S) :=
      ⟨(isCompact_iff_compactSpace.2 hc).isClosed, U.isOpen⟩
    rcases isClopen_iff.1 hclosed with h | h
    · have := htype.infinite
      exact (Set.isEmpty_coe_sort.2 h).false (Classical.arbitrary U)
    · exact ((hU x).1 (h.ge trivial)).1 rfl

end Checks.SurfaceInvolution
