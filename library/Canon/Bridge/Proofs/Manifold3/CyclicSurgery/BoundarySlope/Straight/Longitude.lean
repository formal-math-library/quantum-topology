/-
A surface of a slope that no class onto the integers kills separates.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Straight.Separates
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Toroidal.SlopeClass
import Canon.Lemmas.TopManifold.SubmanifoldBasic

/-!
# Surfaces of a slope other than the longitude separate

A two-sided surface that does not separate gives a class onto the integers which kills the loops
on it, so the slope of its circles on the torus.  If no class onto the integers kills the slope,
every surface of this slope separates.

## Main results

* `CyclicSurgery.exists_circleFamily_of_isProperSubmanifold`
* `CyclicSurgery.exists_circle_of_meets`
* `Canon.TwoSidedCut.exists_surjective_slopeClass_eq_one`
* `CyclicSurgery.not_isPreconnected_compl_of_hasSlope`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff
open Manifold3 (circlesCurve)
open Manifold3.CyclicSurgery (slopeClass)
open Path.Homotopic.Quotient renaming mk → qmk

namespace Canon.TwoSidedCut

variable {M : Type*} [TopologicalSpace M] [T2Space M] [PathConnectedSpace M]
  [LocallyPathConnectedSpace M] (E : TwoSidedCut M)

/-- A collared set that does not separate gives a class onto the integers which kills each slope
of the circles of a torus in it. -/
theorem exists_surjective_slopeClass_eq_one (τ : C(Circle × Circle, M))
    (hcompl : IsPreconnected E.surfaceᶜ) {f : C(Circle, Circle × Circle)}
    (hf : ∀ z, τ (f z) ∈ E.surface) {a b : ℤ}
    (hab : f.Homotopic ⟨fun z => (z ^ a, z ^ b), by fun_prop⟩ ∨
      f.Homotopic ⟨fun z => (z ^ (-a), z ^ (-b)), by fun_prop⟩) :
    ∃ φ : FundamentalGroup M (τ (1, 1)) →* Multiplicative ℤ, Surjective φ ∧
      φ (FundamentalGroup.map τ (1, 1) (slopeClass (a, b))) = 1 := by
  obtain ⟨φ, hφ, hkills⟩ :=
    E.exists_surjective_killsSetLoops ⟨_, hf 1⟩ hcompl (τ (1, 1))
  have hS := E.killsSetLoops_surface hkills
  have hthrough : KillsLoopsThrough φ (τ.comp f) := fun y c l => MonoidHom.mem_ker.1 <|
    hS ⟨τ (f y), hf y⟩ c ⟨FundamentalGroup.fromPath (qmk
      (l.map (f := fun u => (⟨τ (f u), hf u⟩ : E.surface)) (by fun_prop))), by
        show qmk _ = qmk _
        simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
          Path.Homotopic.Quotient.trans_assoc]
        rfl⟩
  have key : ∀ t : ℤ × ℤ, f.Homotopic (circlesCurve t.1 t.2) →
      φ (FundamentalGroup.map τ (1, 1) (slopeClass t)) = 1 := fun t ht => by
    obtain ⟨p⟩ : Nonempty (Path (τ (1, 1)) (τ.comp (circlesCurve t.1 t.2) (Circle.exp 0))) :=
      PathConnectedSpace.joined _ _
    have h := (hthrough.of_homotopic ((ContinuousMap.Homotopic.refl τ).comp ht.symm))
      (Circle.exp 0) p (Circle.loop 0 1)
    rw [Manifold3.CyclicSurgery.map_conj_loop_eq τ t (Path.refl _) φ p, Path.refl_symm,
      FundamentalGroup.fundamentalGroupMulEquivOfPath_refl] at h
    exact h
  refine ⟨φ, hφ, hab.elim (key (a, b)) fun h => ?_⟩
  have h' := key (-a, -b) h
  rwa [show ((-a, -b) : ℤ × ℤ) = (-1 : ℤ) • (a, b) by simp,
    Manifold3.CyclicSurgery.slopeClass_zsmul, map_zpow, map_zpow, zpow_neg_one, inv_eq_one] at h'

end Canon.TwoSidedCut

namespace CyclicSurgery

variable {M : Type} [TopologicalSpace M] [T2Space M]

/-- A proper surface meets the boundary torus in a finite family of disjoint circles. -/
theorem exists_circleFamily_of_isProperSubmanifold {τ : Circle × Circle → M} (hτ : IsEmbedding τ)
    (hbd : range τ = TopManifold.boundary 3 M) {G : Set M}
    (hG : TopManifold.IsProperSubmanifold 3 2 G) :
    ∃ (ι : Type) (_ : Finite ι) (γ : ι → C(Circle, Circle × Circle)),
      (∀ i, Injective (γ i)) ∧ Pairwise (fun i j => Disjoint (range (γ i)) (range (γ j))) ∧
      (⋃ i, range (γ i)) = τ ⁻¹' G :=
  exists_circleFamily hτ hbd hG.2.1 fun x hx hxT => by
    obtain ⟨-, Φ, hxΦ, h0, hΦ⟩ := (hG.hasBoundaryChartAt_iff_mem_boundary hx).2 (hbd ▸ hxT)
    refine ⟨Φ, hxΦ, h0, fun y hy => ?_⟩
    have hmem : (y ∈ G) ↔ (Φ y).1 ∈ TopManifold.coordPlane 3 2 := by
      refine ⟨fun h => (hΦ.subset ⟨y, ⟨hy, h⟩, rfl⟩).2, fun h => ?_⟩
      obtain ⟨z, ⟨hz, hzG⟩, hzy⟩ := hΦ.symm.subset ⟨Φ.map_source hy, h⟩
      exact Φ.injOn hz hy hzy ▸ hzG
    refine hmem.trans ⟨fun h => h 2 le_rfl, fun h i hi => ?_⟩
    obtain rfl : i = 2 := Fin.ext (show (i : ℕ) = 2 by omega)
    exact h

/-- A proper surface that meets the boundary torus holds a circle of it. -/
theorem exists_circle_of_meets {τ : Circle × Circle → M} (hτ : IsEmbedding τ)
    (hbd : range τ = TopManifold.boundary 3 M) {G : Set M}
    (hG : TopManifold.IsProperSubmanifold 3 2 G) (hne : (G ∩ range τ).Nonempty) :
    ∃ f : C(Circle, Circle × Circle), Injective f ∧ ∀ z, τ (f z) ∈ G := by
  obtain ⟨ι, -, γ, hγ, -, hU⟩ := exists_circleFamily_of_isProperSubmanifold hτ hbd hG
  obtain ⟨_, hxG, q, rfl⟩ := hne
  obtain ⟨i, -⟩ := mem_iUnion.1 (hU.symm.subset (show q ∈ τ ⁻¹' G from hxG))
  exact ⟨γ i, hγ i, fun z => hU.subset (mem_iUnion.2 ⟨i, z, rfl⟩)⟩

variable [SecondCountableTopology M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

omit [SecondCountableTopology M] in
/-- **Surfaces of a slope other than the longitude separate.** If no class onto the integers kills
the slope, a two-sided proper surface which meets the boundary torus in this slope separates. -/
theorem not_isPreconnected_compl_of_hasSlope (τ : C(Circle × Circle, M)) (hτ : IsEmbedding τ)
    (hbd : range τ = TopManifold.boundary 3 M) {a b : ℤ}
    (hno : ∀ φ : FundamentalGroup M (τ (1, 1)) →* Multiplicative ℤ, Surjective φ →
      φ (FundamentalGroup.map τ (1, 1) (slopeClass (a, b))) ≠ 1)
    {G : Set M} (hG : Canon.IsSmoothTwoSidedSurface G) (hne : (G ∩ range τ).Nonempty)
    (hslope : HasSlope τ a b G) : ¬ IsPreconnected Gᶜ := by
  have : LocallyPathConnectedSpace M := Canon.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3)
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  intro hcompl
  obtain ⟨f, hf, hfG⟩ :=
    exists_circle_of_meets hτ hbd hG.isProperlyEmbeddedSurface.isProperSubmanifold hne
  obtain ⟨E, rfl⟩ := hG.isTwoSided.exists_twoSidedCut hG.1.isCompact
  obtain ⟨φ, hφ, h1⟩ := E.exists_surjective_slopeClass_eq_one τ hcompl hfG (hslope f hf hfG)
  exact hno φ hφ h1

end CyclicSurgery

end
