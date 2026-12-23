import Canon.FactorizationHomology.PuncturedSurface
import Canon.Lemmas.CassonGordon.Filling.OrbitSurface
import Canon.Lemmas.FactorizationHomology.SurfaceEmbedding
import Canon.Lemmas.Manifold.OverVectorSpace
import Canon.Lemmas.Surface.PuncturedBasis.Basic

/-!
# The fundamental group of a punctured surface

Ben-Zvi, Brochier and Jordan, *Integrating quantum groups over surfaces*, Section 7.1, use of a
surface of genus `g` with `n > 0` points removed that its fundamental group is free of rank
`2 g + n - 1`. The punctured surfaces of `FactorizationHomology.Surface.IsPunctured` have this
property: the compact surface of the definition has a genus, and the rank is the number above.

## Main results

* `Checks.PuncturedGroup.exists_isOfType`: the genus of the compact surface.
* `Checks.PuncturedGroup.exists_mulEquiv_freeGroup`: the fundamental group.
-/

open FactorizationHomology Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace Checks.PuncturedGroup

/-- A compact connected oriented surface without boundary is a closed surface of some genus. -/
theorem exists_isOfType (N : FactorizationHomology.Surface.{0} false) [CompactSpace N]
    [ConnectedSpace N] [BoundarylessManifold N.corners N] :
    ∃ g : ℕ, Surface.IsOfType N g 0 0 := by
  let Φ := Manifold.OverVectorSpace.diffeomorph N.corners N ∞
  have : T2Space (Manifold.OverVectorSpace N.corners N) := Φ.toHomeomorph.t2Space
  have : CompactSpace (Manifold.OverVectorSpace N.corners N) := Φ.toHomeomorph.compactSpace
  have : ConnectedSpace (Manifold.OverVectorSpace N.corners N) :=
    Φ.toHomeomorph.surjective.connectedSpace Φ.toHomeomorph.continuous
  obtain ⟨x⟩ : Nonempty (Manifold.OverVectorSpace N.corners N) := inferInstance
  obtain ⟨g, hg⟩ := Knot.CassonGordon.exists_isOfType_connectedComponent
    (Manifold.OverVectorSpace.orientation (M := N) N.tangential) x
  exact ⟨g, hg.of_homeomorph ((Homeomorph.setCongr
    (PreconnectedSpace.connectedComponent_eq_univ x)).trans
      ((Homeomorph.Set.univ _).trans Φ.toHomeomorph.symm))⟩

/-- **The fundamental group of a punctured surface.** A punctured surface is a closed surface of
some genus `g` without `n > 0` points, and its fundamental group is free on `2 g + n - 1`
generators. -/
theorem exists_mulEquiv_freeGroup {S : FactorizationHomology.Surface.{0} false}
    (h : S.IsPunctured) (x : S) :
    ∃ (N : FactorizationHomology.Surface.{0} false) (e : S → N) (g n : ℕ), 0 < n ∧
      Surface.IsPuncturedSurface e g n ∧
        Nonempty (FundamentalGroup S x ≃* FreeGroup (Fin (2 * g + n - 1))) := by
  obtain ⟨N, F, e, _, _, _, hF, he⟩ := h
  obtain ⟨g, hg⟩ := exists_isOfType N
  have hS : Surface.IsPuncturedSurface e.1 g F.card := by
    refine ⟨hg, e.2.1.isOpenEmbedding, ?_, ?_⟩
    · rw [he, compl_compl]
      exact F.finite_toSet
    · rw [he, compl_compl, ncard_coe_finset]
  refine ⟨N, e.1, g, F.card, Finset.card_pos.2 hF, hS, ?_⟩
  obtain ⟨m, hm⟩ : ∃ m, F.card = m + 1 := ⟨F.card - 1, by have := Finset.card_pos.2 hF; omega⟩
  rw [hm] at hS ⊢
  obtain ⟨D, hD, hdisj, hrange⟩ := hS.exists_centred_discs
  obtain ⟨ψ, -⟩ := Surface.exists_mulEquiv_freeGroup_punctured hS.1 hS.2.1.isEmbedding hD
    (fun i j hij => (hdisj hij).mono (image_subset_range _ _) (image_subset_range _ _)) hrange x
  exact ⟨ψ.trans (FreeGroup.freeGroupCongr (Fintype.equivFinOfCardEq (by simp; omega)))⟩

end Checks.PuncturedGroup
