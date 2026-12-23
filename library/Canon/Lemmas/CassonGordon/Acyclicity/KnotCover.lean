import Canon.Lemmas.Alexander.LinkAbelianization
import Canon.Lemmas.CassonGordon.Acyclicity.Evaluation
import Canon.Lemmas.CassonGordon.Acyclicity.Lift
import Canon.Lemmas.CassonGordon.CyclicCoverBound.ModFiniteness
import Canon.Lemmas.CassonGordon.Twisted.ConvexModel
import Canon.Lemmas.CassonGordon.ZeroSurgery.BranchSet
import Canon.Lemmas.CyclicCover.FiniteChart
import Canon.Lemmas.TopManifold.SmoothLink
import Canon.Lemmas.TopManifold.SubmanifoldBasic

/-!
# The infinite cyclic cover of a knot complement

The complement of a knot in the 3-sphere has a path connected covering whose loops are the loops
of the complement with null class, and whose first homology is finite modulo every prime: there
the deck transformation minus one is onto.

## Main results

* `Knot.Link.exists_knotCover`: this covering.
-/

open scoped Manifold ContDiff Topology
open CategoryTheory AlgebraicTopology SingularSimplex Metric Set
open SingularHomology (integralH1)
open Knot.CassonGordon

noncomputable section

namespace Knot.Link

/-- The image of a smooth knot in the sphere is locally flat. -/
theorem hasFlatChartAt_carrier (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hx : x ∈ K.carrier) :
    TopManifold.HasFlatChartAt 3 1 K.carrier x := by
  have h := TopManifold.IsLocallyFlatKnot.isKnotImage_range K.isLocallyFlatKnot_toCircle
  rw [K.range_toCircle_comp_homeomorphEuclideanSphere_symm] at h
  exact h.hasFlatChartAt hx

/-- **The infinite cyclic cover of a knot complement**: it is path connected, its loops are the
loops downstairs with null class, and its first homology is finite modulo every prime. -/
theorem exists_knotCover (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ (E : Type) (_ : TopologicalSpace E) (_ : PathConnectedSpace E)
      (_ : LocallyPathConnectedSpace E) (q : C(E, ↥K.carrierᶜ)),
      IsCoveringMap q ∧
      (∀ (e : E) (Γ : Path e e), Hurewicz.loopClass (coeffEquiv.{0} ℤ) (q e) (Additive.ofMul
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Γ.map q.continuous)))) = 0) ∧
      (∀ (e : E) (γ : Path (q e) (q e)), Hurewicz.loopClass (coeffEquiv.{0} ℤ) (q e)
          (Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) = 0 →
        ∃ Γ : Path e e, ∀ t, q (Γ t) = γ t) ∧
      ∀ p : ℕ, p.Prime → ∃ s : Finset (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ ℤ)).obj (TopCat.of E)), ∀ x, ∃ y ∈ s, ∃ v, x = y + p • v := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have : PathConnectedSpace ↥K.carrierᶜ := K.pathConnectedSpace_complement_sphere
  have : LocallyPathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) _
  have : LocallyPathConnectedSpace ↥K.carrierᶜ :=
    K.isClosed_carrier.isOpen_compl.locallyPathConnectedSpace
  obtain ⟨x₀⟩ : Nonempty ↥K.carrierᶜ := PathConnectedSpace.nonempty
  obtain ⟨φ⟩ := K.nonempty_mulEquiv_abelianization x₀
  let l : integralH1 ↥K.carrierᶜ ≃+ ℤ :=
    (Hurewicz.hurewiczAddEquiv (coeffEquiv.{0} ℤ) x₀).symm.trans φ.toAdditive
  obtain ⟨a, ha, hal⟩ := exists_cocycle_apply_ofPath
    { toFun := l, map_add' := l.map_add, map_smul' := fun k c => map_intCast_smul l ℤ ℤ k c }
  obtain ⟨E, tE, actE, q, b, hq, hb, -⟩ := exists_isCocycleCover ha (exists_primitive_near
    (F := EuclideanSpace ℝ (Fin 3)) (fun x => ⟨univ, convex_univ,
      (chartAt (H := EuclideanSpace ℝ (Fin 3)) (show ↥K.complement from x)).transHomeomorph
        (Homeomorph.Set.univ _).symm,
      mem_chart_source (EuclideanSpace ℝ (Fin 3)) (show ↥K.complement from x)⟩) ha)
  have hcov : IsCoveringMap q := hq.isCoveringMap
  have : LocallyPathConnectedSpace E := hcov.locallyPathConnectedSpace
  have hsurj : ∀ g, ∃ γ : Path x₀ x₀, a (ofPath γ) = g := fun g => by
    obtain ⟨c, hc⟩ := Hurewicz.loopClass_surjective (ψ := coeffEquiv.{0} ℤ) x₀ (l.symm g)
    induction c using Additive.rec with | ofMul c =>
    induction c using Quotient.inductionOn with | h γ =>
    refine ⟨γ, (hal x₀ γ).trans ?_⟩
    exact (congrArg l hc).trans (l.apply_symm_apply g)
  have : PathConnectedSpace E := hb.pathConnectedSpace hcov ha x₀ hsurj
  refine ⟨E, tE, inferInstance, inferInstance, q, hcov, fun e Γ => ?_, fun e γ hγ => ?_, ?_⟩
  · apply l.injective
    rw [map_zero]
    exact (hal _ _).symm.trans (add_left_cancel ((hb.value_add Γ).trans (add_zero _).symm))
  · obtain ⟨e', he', hbe', Γ, hΓ⟩ := hb.exists_pathLift hcov e γ
    have h0 : a (ofPath γ) = 0 := (hal _ γ).trans ((congrArg l hγ).trans l.map_zero)
    rw [h0, add_zero] at hbe'
    obtain rfl := hb.eq_of_eq he' hbe'
    exact ⟨Γ, hΓ⟩
  · intro p hp
    have : Fact p.Prime := ⟨hp⟩
    have hfg := CyclicCovering.isShiftFG_top_of_hasFlatChartAt (n := 3) (m := 1) K.isClosed_carrier
      (fun x => ⟨chartAt (EuclideanSpace ℝ (Fin 3)) x, mem_chart_source _ x⟩)
      (fun x hx => K.hasFlatChartAt_carrier hx) hq 1
    refine (hfg.finite_torsion_and_quotient p
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).mapIso
        (Alexander.deckIso hq 1)).toLinearEquiv.bijective fun x =>
      CyclicCovering.exists_vadd_sub_eq_of_addEquiv_int hq ?_ x).2
    exact ⟨((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).mapIso
      (ULift.moduleEquiv (R := ℤ) (M := ℤ)).toModuleIso).app
        (TopCat.of ↥K.carrierᶜ)).toLinearEquiv.symm.toAddEquiv).trans l⟩

end Knot.Link
