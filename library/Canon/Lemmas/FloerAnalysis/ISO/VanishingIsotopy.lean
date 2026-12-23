/-
The vanishing of a multiplicity on periodic domains is kept by isotopies of one family.
-/
import Canon.FloerAnalysis.HatComplex
import Canon.Lemmas.FloerAnalysis.ISO.WitnessedSegments

/-!
# Filtering points along an isotopy

Periodic lifts follow an isotopy of one family with their values at the points that stay fixed.
So a finite set of points that the isotopy avoids filters the hat complex before it exactly when
it does after it.

## Main results

* `FloerAnalysis.Isotopy.vanishesOnPeriodic_iff_of_isotopy`: the statement.
-/

open Set Manifold3
open scoped Manifold ContDiff

namespace FloerAnalysis.Isotopy

variable {D : PointedDiagram} {z : Finset D.Surface} {a c c' : Fin D.d → Circle → D.Surface}
  (ha : IsDiagramFamily D a) (hc : IsDiagramFamily D c) (hx : HeegaardFloer.CurveFamily.Crosses a c)
  (hc' : IsDiagramFamily D c') (hx' : HeegaardFloer.CurveFamily.Crosses a c')

/-- One direction. -/
theorem vanishesOnPeriodic_of_isotopy (hz : ∀ p ∈ z, p ∉ circleSet a)
    (hiso : IsSmoothCircleIsotopy (range D.w ∪ z) c c')
    (hv : (withCircles ha hc hx).VanishesOnPeriodic z) :
    (withCircles ha hc' hx').VanishesOnPeriodic z := by
  intro P hP
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  obtain ⟨F, hF⟩ := exists_cutFamily_of_circles ha.isSmoothEmbedding ha.disjoint
  obtain ⟨G, hG⟩ := exists_cutFamily_of_circles hc.isSmoothEmbedding hc.disjoint
  obtain ⟨e, he, he0, hfix, hrange⟩ := exists_homeomorphs_of_isotopy
    ((finite_range D.w).union z.finite_toSet).isClosed hiso
  have hFu : F.union = circleSet a := iUnion_congr hF
  have hGu : G.union = circleSet c := iUnion_congr hG
  have hGu' : (G.comap (e 1)).union = circleSet c' := by
    rw [CutFamily.union_comap, hGu]
    show e 1 ⁻¹' (⋃ i, range (c i)) = ⋃ i, range (c' i)
    rw [preimage_iUnion]
    simpa only [sUnion_range, Function.comp_apply] using congrArg sUnion hrange
  have hX : ∀ p ∈ F.union ∩ (G.comap (e 1)).union,
      ∃ ch, IsCrossingChart univ F.union (G.comap (e 1)).union p ch := by
    rw [hFu, hGu']
    exact fun p hp => (withCircles ha hc' hx').exists_isCrossingChart hp
  have hb : range D.w ⊆ (F.union ∪ (G.comap (e 1)).union)ᶜ := by
    rw [hFu, hGu']
    rintro _ ⟨m, rfl⟩
    exact fun h => h.elim (ha.w_notMem m) (hc'.w_notMem m)
  have hP' : IsPeriodicDomain univ F.union (G.comap (e 1)).union (range D.w) P := by
    rw [hFu, hGu']
    exact hP
  obtain ⟨n, m, L, hL, hLv⟩ := exists_periodicLift_of_isPeriodicDomain hb hP' hX
  have hL1 : IsPeriodicLift (F.comap (Homeomorph.refl D.Surface)) (G.comap (e 1)) (range D.w)
      n m L := by rwa [CutFamily.comap_eq_self F fun _ => rfl]
  obtain ⟨L₀, hL₀, hv₀⟩ := exists_periodicLift_move (e := fun _ => Homeomorph.refl D.Surface)
    continuous_snd he (fun y hy t => ⟨rfl, hfix y (Or.inl hy) t⟩) 1 0 hL1
  rw [CutFamily.comap_eq_self F fun _ => rfl, CutFamily.comap_eq_self G he0] at hL₀
  obtain ⟨ψ, hψ, hψv⟩ := hL₀.exists_isPeriodicDomain
  rw [hFu, hGu] at hψ
  rw [← hv ψ hψ]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hpc' : p ∉ circleSet c' :=
    disjoint_left.1 (disjoint_of_isotopy hiso) (Or.inr hp)
  have hval := hv₀ p fun t => ⟨rfl, hfix p (Or.inr hp) t⟩
  rw [CutFamily.comap_eq_self F fun _ => rfl, CutFamily.comap_eq_self G he0, hψv,
    hLv p (by rw [hFu, hGu']; exact fun h => h.elim (hz p hp) hpc')] at hval
  exact_mod_cast hval.symm

/-- **Filtering is kept by isotopies** of the second family that avoid the basepoints and the
points. -/
theorem vanishesOnPeriodic_iff_of_isotopy (hz : ∀ p ∈ z, p ∉ circleSet a)
    (hiso : IsSmoothCircleIsotopy (range D.w ∪ z) c c') :
    (withCircles ha hc hx).VanishesOnPeriodic z ↔ (withCircles ha hc' hx').VanishesOnPeriodic z :=
  ⟨vanishesOnPeriodic_of_isotopy ha hc hx hc' hx' hz hiso,
    vanishesOnPeriodic_of_isotopy ha hc' hx' hc hx hz (MOV.isSmoothCircleIsotopy_symm hiso)⟩

end FloerAnalysis.Isotopy
