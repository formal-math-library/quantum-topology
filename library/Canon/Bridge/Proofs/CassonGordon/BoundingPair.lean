/-
Every zero surgery of a character has a bounding pair.
-/
import Canon.Bridge.Proofs.CassonGordon.ThreeManifoldBounds
import Canon.Knot.CassonGordonSignature
import Canon.Lemmas.CassonGordon.Bordism.BoundingCopies
import Canon.Lemmas.CassonGordon.Bordism.CharacterCocycle
import Canon.Lemmas.CassonGordon.Bordism.Torsion
import Canon.Lemmas.CassonGordon.ZeroSurgery.Homology

/-!
# Bounding pairs exist

The character of a cyclic branched cover and the degree of the meridian give a cocycle with values
in `ℤ/m × ℤ` on the zero surgery of the cover along the lift of the knot.  It is killed by `m` in
bordism, so `m` copies of the surgery bound a 4-manifold over which it extends.

## Main results

* `Knot.IsSmoothCyclicBranchedCover.exists_boundingPair`.
-/

open CategoryTheory Simplicial AlgebraicTopology Metric Topology
open scoped Manifold ContDiff
open Knot.IsZeroSurgeryOfLift Knot.CassonGordon SingularHomology

noncomputable section

namespace Knot.IsSmoothCyclicBranchedCover

variable {n m : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {o : Manifold.Orientation (𝓡 3) M} {p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {oN : Manifold.Orientation (𝓡 3) N}
  {f : C(↥((p ⁻¹' K.carrier)ᶜ), N)} {μ : integralH1 N}

/-- **A bounding pair of a character**, on `m` copies of a given zero surgery. -/
theorem exists_boundingPair (hm : 0 < m) (h : IsSmoothCyclicBranchedCover n K o p)
    (χ : integralH1 M →+ ZMod m) (hN : IsLiftMeridian K o p oN f μ) :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanHalfSpace 4) W)
      (_ : IsManifold (𝓡∂ 4) ∞ W) (oW : Manifold.Orientation (𝓡∂ 4) W) (z : singularChain W 4)
      (a : singularCochain W (ZMod m × ℤ) 1), IsCassonGordonBoundingPair K o p χ oW m z a := by
  obtain ⟨Φ, hΦμ, hΦ₁, -⟩ := h.exists_addEquiv_zeroSurgery_degree hN
  obtain ⟨-, ν, ψ, γ, -, hψ, -⟩ := id hN
  have : T2Space N := hψ.1
  have : CompactSpace N := hψ.2.1
  let N₀ : BordismB.ClosedOrientedManifold 3 := { carrier := N, orientation := oN }
  let d : integralH1 N →+ ℤ := (AddMonoidHom.snd _ _).comp Φ.toAddMonoidHom
  obtain ⟨a, ha, hval⟩ := exists_cocycle_chainClass
    ((χ.comp ((AddMonoidHom.fst _ _).comp Φ.toAddMonoidHom)).prod d)
  obtain ⟨Y, _, aY, F, haY, hFa, hF0⟩ := exists_cocycleMap_nsmul_mk_eq_zero N₀ hm a ha
    BordismB.SingularBordismGroup.mk_const_punit_eq_zero
  obtain ⟨W, tW, cW, mW, oW, G, g, z, zN, b, hT, hK, hinj, hrange, hsm, hz, hzN, hb, hdz, hGg⟩ :=
    exists_boundingCopies N₀ F hF0
  refine ⟨W, tW, cW, mW, oW, z, singularCochainMap ℤ (ZMod m × ℤ) 1 G aY, hm, hm, hT, hK,
    (singularCocycleMap ℤ (ZMod m × ℤ) 1 G ⟨aY, haY⟩).2, N, inferInstance, inferInstance,
    inferInstance, oN, f, μ, d, g, zN, b, hN, congrArg Prod.snd hΦμ, hinj, hrange, hsm, hz, hzN,
    hb, hdz, fun j c hc => ?_⟩
  have hfc : singularChainBoundary N 1 (chainImage f c) = 0 := by
    show singularChainBoundary N 1 (singularChainPush 1 f c) = 0
    rw [singularChainBoundary_singularChainPush, hc, map_zero]
  have hcomp : G.comp (g j) = F := ContinuousMap.ext (hGg j)
  have hpull : Finsupp.linearCombination ℤ (singularCochainMap ℤ (ZMod m × ℤ) 1 G aY)
      (chainImage ((g j).comp f) c) =
      Finsupp.linearCombination ℤ aY (chainImage F (chainImage f c)) := by
    simp only [chainImage, ← hcomp, Finsupp.linearCombination_mapDomain]
    rfl
  rw [hpull]
  refine (hFa _ hfc).trans ((hval _ hfc).trans ?_)
  refine Prod.ext ?_ rfl
  show χ (Φ (chainClass (chainImage f c))).1 = χ _
  rw [← map_chainClass_eq f hc, hΦ₁, map_chainClass_eq _ hc]

end Knot.IsSmoothCyclicBranchedCover
