/-
Surfaces off the torus separate when the first Betti number is one.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.NotFibred

/-!
# Surfaces off the torus separate

Let a torus bound a compact oriented manifold of first Betti number one.  A connected two-sided
surface off the torus separates: otherwise the class dual to it would kill the loops of the torus,
while by half lives no class onto the integers does.

## Main results

* `Manifold3.CyclicSurgery.not_isPreconnected_compl_component_of_disjoint`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Manifold3.CyclicSurgery

/-- **A component off the torus separates**, if the first Betti number is one. -/
theorem not_isPreconnected_compl_component_of_disjoint {M : Type} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    (hM : Manifold.IsOrientableB (𝓡∂ 3) M) (T : BoundaryTori M 1)
    (hrank : ∀ a b : FundamentalGroup M (T.torus 0 (1, 1)), ∃ m n : ℤ, (m ≠ 0 ∨ n ≠ 0) ∧
      a ^ m * b ^ n ∈ commutator (FundamentalGroup M (T.torus 0 (1, 1))))
    {G : Set M} (hG : Canon.IsSmoothTwoSidedSurface G) {q : M} (hq : q ∈ G)
    (hd : Disjoint (connectedComponentIn G q) (range (T.torus 0))) :
    ¬ IsPreconnected (connectedComponentIn G q)ᶜ := by
  intro hcompl
  obtain ⟨o⟩ := hM
  have : LocallyPathConnectedSpace M := Canon.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3)
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hG' := hG.component q
  obtain ⟨E, hE⟩ := hG'.isTwoSided.exists_twoSidedCut hG'.1.isCompact
  rw [← hE] at hcompl hd
  obtain ⟨χ, hχ, hkills⟩ := E.exists_surjective_killsSetLoops
    (hE ▸ ⟨q, mem_connectedComponentIn hq⟩) hcompl (T.torus 0 (1, 1))
  obtain ⟨i, ψ, δ, hδ⟩ := T.exists_class_ne_one_on_torus o one_ne_zero
  obtain rfl : i = 0 := Subsingleton.elim _ _
  obtain ⟨ψ', hψ', hker⟩ := ψ.exists_surjective_int fun h => hδ (by rw [h]; rfl)
  refine hδ ?_
  rw [← MonoidHom.mem_ker, ← hker, ker_eq_ker_of_rank_le_one hrank hψ' hχ]
  let τ' : C(Circle × Circle, ↥E.surfaceᶜ) :=
    ⟨fun z => ⟨T.torus 0 z, fun h => disjoint_left.1 hd h ⟨z, rfl⟩⟩,
      (T.isEmbedding 0).continuous.subtype_mk _⟩
  refine hkills (τ' (1, 1)) (Path.refl _) ⟨FundamentalGroup.map τ' (1, 1) δ, ?_⟩
  simp only [MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe]
  rw [MulEquiv.symm_apply_eq, FundamentalGroup.fundamentalGroupMulEquivOfPath_refl,
    ← MonoidHom.comp_apply]
  refine Quotient.inductionOn δ fun γ => ?_
  rfl

end Manifold3.CyclicSurgery

end
