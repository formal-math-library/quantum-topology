/-
The genus in the type of a surface is the genus of a surface with boundary.
-/
import Canon.Lemmas.FloerApplications.Contact.BandedDisc.Type
import Canon.Lemmas.StableMappingClass.HomSpaces.SurfaceEuler
import Canon.Surface.Basic.Witnesses.AllTypes
import Canon.Surface.Basic.Witnesses.TypeUnique

/-!
# The genus of a surface with boundary

For a compact connected oriented surface `S` with `n` boundary circles, the genus is that of the
closed surface obtained by sewing a disc into each boundary circle; equivalently it is the number
`g` with `χ(S) + n = 2 - 2 g`.  The predicate `Surface.IsOfType S g n 0` says exactly this.

## Main statements

* `Checks.SurfaceGenus.isOfType_iff_eulerCharacteristic`
* `Checks.SurfaceGenus.isOfType_iff_of_discs`
-/

open AlgebraicTopology
open scoped Manifold ContDiff

namespace Checks.SurfaceGenus

/-- A compact connected oriented surface has type `(g, n, 0)` exactly when it has `n` boundary
circles and its Euler characteristic satisfies `χ(S) + n = 2 - 2 g`. -/
theorem isOfType_iff_eulerCharacteristic {S : Type} [TopologicalSpace S] [T2Space S]
    [CompactSpace S] [ConnectedSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S) (g n : ℕ) :
    Surface.IsOfType S g n 0 ↔
      Nat.card (ConnectedComponents ((𝓡∂ 2).boundary S)) = n ∧
        eulerCharacteristic S + n = 2 - 2 * g := by
  obtain ⟨g₀, h₀⟩ := FarFloer.Contact.exists_isOfType_of_orientation o
  have hχ := StableMappingClass.HomSpaces.eulerCharacteristic_eq_of_isOfType h₀
  constructor
  · intro h
    obtain ⟨rfl, rfl, -⟩ := h.type_unique h₀
    exact ⟨rfl, by omega⟩
  · rintro ⟨rfl, h⟩
    obtain rfl : g = g₀ := by omega
    exact h₀

/-- Let the surface `S` be what is left of a closed oriented surface `M` after removing `n` open
discs with disjoint closures, so that `M` is `S` with a disc sewn into each boundary circle.  Then
`S` has type `(g, n, 0)` exactly when `M` is a closed surface of genus `g`. -/
theorem isOfType_iff_of_discs {S M : Type*} [TopologicalSpace S] [TopologicalSpace M] {n : ℕ}
    (hM : ∃ h, Surface.IsOfType M h 0 0) (D : Fin n → EuclideanSpace ℝ (Fin 2) → M)
    (hD : ∀ j, Topology.IsOpenEmbedding (D j))
    (hdisj : Pairwise fun i j =>
      Disjoint (D i '' Metric.closedBall 0 1) (D j '' Metric.closedBall 0 1))
    (e : S ≃ₜ ↥(⋃ j, D j '' Metric.ball 0 1)ᶜ) (g : ℕ) :
    Surface.IsOfType S g n 0 ↔ Surface.IsOfType M g 0 0 := by
  obtain ⟨h, hM⟩ := hM
  have key : ∀ {k : ℕ}, Surface.IsOfType M k 0 0 → Surface.IsOfType S k n 0 := fun hk => by
    have h' := hk.compl_discs D hD hdisj ∅ (by simp)
    rw [Finset.coe_empty, Set.union_empty, Finset.card_empty] at h'
    exact h'.of_homeomorph e.symm
  refine ⟨fun hS => ?_, key⟩
  obtain ⟨rfl, -, -⟩ := hS.type_unique (key hM)
  exact hM

end Checks.SurfaceGenus
