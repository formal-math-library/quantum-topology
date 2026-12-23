/-
The shape of smooth curves in the disc and of smooth surfaces in the cylinder.
-/
import Canon.Lemmas.BarNatan.Reading.Basic
import Canon.Lemmas.BarNatan.Underlying.Curve
import Canon.Lemmas.BarNatan.Underlying.Genus
import Canon.Lemmas.Manifold.CircleProdEuler
import Canon.Lemmas.SimplicialComplex.EulerCharacteristicSpace

/-!
# Smooth curves and surfaces

A smooth curve in the disc consists of arcs and of closed loops, and every component of a smooth
surface in the cylinder has a genus.

## Main results

* `BarNatan.Underlying.isCurve_of_isSmoothing`
* `BarNatan.Underlying.isSurface_of_isCobordism`
-/

open Set Metric Topology Function FurtherNotions AlgebraicTopology

namespace BarNatan.Underlying

open CylinderCobordism

variable {k : ℕ} {b : Fin k → ℂ} {S S' : Set ℂ} {C : Set (ℂ × ℝ)}

/-- **A smooth curve in the disc** is made of arcs and of closed loops. -/
theorem isCurve_of_isSmoothing (hb : Injective b) (hS : IsSmoothing (range b) S) :
    Reading.IsCurve b S := by
  have hloc := locallyConnectedSpace_of_isNeatCurve hS.2.2.2.1 hS.2.1.isClosed hS.2.2.1
  have hp : ∀ K ∈ pieces S, IsNeatCurve K ∧ IsCompact K ∧ IsConnected K ∧ K ⊆ closedBall 0 1 :=
    fun K hK => by
      have hsub := subset_of_mem_pieces hK
      refine ⟨isNeatCurve_of_isClosed_sdiff hS.2.2.2.1 hsub
          (isClosed_sdiff_of_mem_pieces hS.2.1.isClosed hK),
        hS.2.1.of_isClosed_subset (isClosed_of_mem_pieces hS.2.1.isClosed hK) hsub, ?_,
        hsub.trans hS.2.2.1⟩
      obtain ⟨x, hx, rfl⟩ := hK
      exact isConnected_connectedComponentIn_iff.2 hx
  have harc : ∀ K ∈ pieces S, ¬ Disjoint K (sphere 0 1) →
      (∃ p q, p ≠ q ∧ K ∩ sphere 0 1 = {p, q}) ∧ ContractibleSpace K := fun K hK h => by
    obtain ⟨hn, hc, hcon, hsub⟩ := hp K hK
    exact exists_ends hn hc hcon hsub (hS.1.subset (hS.2.2.2.2 ▸
      inter_subset_inter_left _ (subset_of_mem_pieces hK))) (not_disjoint_iff_nonempty_inter.1 h)
  have hloop : ∀ K ∈ pieces S, Disjoint K (sphere 0 1) →
      IsPathConnected K ∧ eulerCharacteristic K = 0 := fun K hK h => by
    obtain ⟨hn, hc, hcon, hsub⟩ := hp K hK
    obtain ⟨e⟩ := nonempty_homeomorph_circle_of_disjoint hn hc hcon hsub h
    refine ⟨?_, ?_⟩
    · have h1 := isPathConnected_range (f := fun z : Circle => shrink (e z))
        (contDiff_shrink.continuous.comp (continuous_subtype_val.comp e.continuous))
      convert h1 using 1
      refine Subset.antisymm (fun y hy => ?_) (range_subset_iff.2 fun z => (e z).2)
      obtain ⟨z, rfl⟩ := range_shrink.symm.subset (hsub hy)
      exact ⟨e.symm ⟨z, hy⟩, by simp only [e.apply_symm_apply]⟩
    · obtain ⟨f, -⟩ := isCollapse_shrink.exists_homotopyEquiv (range_shrink ▸ hsub)
      rw [← eulerCharacteristic_eq_of_homotopyEquiv f, ← eulerCharacteristic_eq_of_homeomorph e,
        ← eulerCharacteristic_eq_of_homeomorph (Homeomorph.prodPUnit Circle),
        (Manifold.eulerCharacteristic_circle_prod_eq_zero
          (isHomologyFinite_of_contractibleSpace (X := PUnit))).2]
  refine ⟨hb, hS.2.1, hloc, hS.2.2.1, hS.2.2.2.2, fun K hK => ?_, fun K hK h => (harc K hK h).1,
    fun K hK => ?_, fun K hK h => ?_, fun K hK h => (hloop K hK h).2⟩
  · by_cases h : Disjoint K (sphere 0 1)
    · exact (hloop K hK h).1
    · have := (harc K hK h).2
      exact isPathConnected_iff_pathConnectedSpace.2 inferInstance
  · obtain ⟨hn, hc, -, hsub⟩ := hp K hK
    exact exists_isHomologyFinite_of_isNeatCurve hn hc hsub
  · have := (harc K hK h).2
    exact Geometry.SimplicialComplex.eulerCharacteristic_eq_one_of_contractibleSpace K

/-- **The components of a smooth surface in the cylinder** have a genus. -/
theorem isSurface_of_isCobordism (hC : IsCobordism (range b) S' S C) :
    Reading.IsSurface b S S' C := by
  obtain ⟨-, -, hc, hsub, hn, h0, h1, hw⟩ := hC
  have hloc := locallyConnectedSpace_of_isNeatSurface hn hc.isClosed hsub
  have hP : ∀ P ∈ pieces C, IsNeatSurface P ∧ IsCompact P ∧ IsConnected P ∧ P ⊆ solidCylinder :=
    fun P hP => by
      have hPC := subset_of_mem_pieces hP
      refine ⟨isNeatSurface_of_isClosed_sdiff hn hPC (isClosed_sdiff_of_mem_pieces hc.isClosed hP),
        hc.of_isClosed_subset (isClosed_of_mem_pieces hc.isClosed hP) hPC, ?_, hPC.trans hsub⟩
      obtain ⟨x, hx, rfl⟩ := hP
      exact isConnected_connectedComponentIn_iff.2 hx
  refine ⟨hc, hloc, hsub, h1, h0, hw, fun P h => ?_, fun P h => ?_⟩
  · obtain ⟨hPn, hPc, -, hPs⟩ := hP P h
    exact exists_isHomologyFinite_of_isNeatSurface hPn hPc hPs
  · obtain ⟨hPn, hPc, hPk, hPs⟩ := hP P h
    exact exists_genus hPn hPc hPk hPs

end BarNatan.Underlying
