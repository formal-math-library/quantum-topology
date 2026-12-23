import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.KeepSquareCorners
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.KeepSquareLabels
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.FingerRegions

/-!
# Reading darts off any chart with the axes

A chart at a crossing in which the curves are the axes names the four darts there, together with
their regions and the beginnings of their edges.  A connected piece of a circle between two
crossings tells where an edge leads.  An open connected set off the curves which is closed among
the points off the curves is a region.

## Main results

* `Canon.Floer.Heegaard.CurveSystem.CurveFrame.exists_cornerDarts`.
* `Canon.Floer.Heegaard.CurveSystem.CurveFrame.edgeStep_eq_of_mem_edgeArc`.
* `Canon.Floer.Heegaard.CurveSystem.regionSet_eq_of_isOpen`.
* `Canon.Floer.Heegaard.CurveSystem.CurveFrame.exists_dartAt_walk`.
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Floer.Heegaard.CurveSystem

open _root_.Canon.Floer.Heegaard.Examples (E2)

/-- An open preconnected set off the curves which contains the points off the curves in its
closure is the region of each of its points. -/
theorem regionSet_eq_of_isOpen {S : Type*} [TopologicalSpace S] {m k : ℕ} {H : CurveSystem S m k}
    {P : Set S} (ho : IsOpen P) (hc : IsPreconnected P) (hsub : P ⊆ H.complement)
    (hcl : closure P ∩ H.complement ⊆ P) {z : S} (hz : z ∈ P) {R : H.Region}
    (hR : z ∈ H.regionSet R) : H.regionSet R = P := by
  refine Subset.antisymm ?_ (subset_regionSet_of_isPreconnected hc hsub hz hR)
  rw [regionSet_eq_connectedComponentIn hR]
  set C := connectedComponentIn H.complement z
  have hC : C ⊆ H.complement := connectedComponentIn_subset _ _
  have hcov : C ⊆ P ∪ (closure P)ᶜ := fun y hy => by
    by_cases h : y ∈ closure P
    exacts [Or.inl (hcl ⟨h, hC hy⟩), Or.inr h]
  exact isPreconnected_connectedComponentIn.subset_left_of_subset_union ho
    isClosed_closure.isOpen_compl (disjoint_compl_right.mono_left subset_closure) hcov
    ⟨z, mem_connectedComponentIn (hsub hz), hz⟩

namespace CurveFrame

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] {m k : ℕ} {H : CurveSystem S m k}
  {o : ManifoldOrientation (𝓡 2) S}

/-- A chart with the axes at a crossing names the four darts there, the regions of their
quadrants and the beginnings of their edges. -/
theorem exists_cornerDarts (F : H.CurveFrame o) {c : OpenPartialHomeomorph S E2} {p : S}
    (hc : H.IsAxesChart c p) (hp : p ∈ H.crossings) :
    ∃ D : Fin 4 → H.Dart, Injective D ∧ (∀ d : H.Dart, (d.1 : S) = p ↔ d ∈ range D) ∧
      (∀ a q, D (flipSide a q) = H.flipDart a (D q)) ∧
      (∀ q, ∀ᶠ z in 𝓝 p, c z ∈ openQuadrant q →
        z ∈ H.regionSet (dartRegion F.isTransverse (D q))) ∧
      ∀ a q, ∀ᶠ z in 𝓝 p, c z ∈ halfAxis a q → z ∈ F.edgeArc a (D q) := by
  set K := dartChart F.isTransverse ⟨p, hp⟩
  obtain ⟨σ, hq, hflip, hax⟩ := exists_quadrantPerm hc (F.isAxesChart_dartChart ⟨p, hp⟩)
  refine ⟨fun q => (⟨p, hp⟩, σ q), fun q q' h => σ.injective (congrArg Prod.snd h),
    fun d => ⟨fun h => ?_, ?_⟩, fun a q => Prod.ext rfl (hflip a q), fun q => ?_, fun a q => ?_⟩
  · obtain ⟨⟨p', hp'⟩, r⟩ := d
    obtain rfl : p' = p := h
    exact ⟨σ.symm r, Prod.ext rfl (σ.apply_symm_apply r)⟩
  · rintro ⟨q, rfl⟩
    rfl
  · filter_upwards [hq q, K.chart.open_source.mem_nhds K.mem_source] with z h hz hzq
    exact mem_regionSet_dartRegion F.isTransverse _ hz (h hzq)
  · filter_upwards [hax a q, K.chart.open_source.mem_nhds K.mem_source] with z h hz hzq
    exact image_halfAxis_subset_edgeArc (F := F) (⟨p, hp⟩, σ q)
      ⟨K.chart z, h hzq, K.chart.left_inv hz⟩

variable {F : H.CurveFrame o} {a : Bool} {d d' : H.Dart}

/-- A connected piece of a circle off the crossings which meets the edges at two darts at
different crossings: one of them leads to the other, on one side or the other. -/
theorem edgeStep_eq_or_eq_flipDart {L : Set S} (hL : IsPreconnected L)
    (hsub : L ⊆ H.circleUnion a) (hc : ∀ p ∈ L, p ∉ H.crossings)
    (h : (L ∩ F.edgeArc a d).Nonempty) (h' : (L ∩ F.edgeArc a d').Nonempty) (hne : d'.1 ≠ d.1) :
    F.edgeStep a d = d' ∨ F.edgeStep a d = H.flipDart a d' := by
  obtain ⟨p, hpL, hp'⟩ := h'
  rcases eq_or_eq_of_mem_edgeArc_edgeArc (hc p hpL)
      (subset_edgeArc_of_isPreconnected hL hsub hc h hpL) hp' with rfl | rfl | rfl | rfl
  · exact absurd rfl hne
  · exact absurd rfl hne
  · exact Or.inl rfl
  · exact Or.inr (Prod.ext rfl (flipSide_flipSide a _).symm)

/-- The region decides the side on which the edge leads to the other dart. -/
theorem edgeStep_eq_of_mem_edgeArc {L : Set S} (hL : IsPreconnected L)
    (hsub : L ⊆ H.circleUnion a) (hc : ∀ p ∈ L, p ∉ H.crossings)
    (h : (L ∩ F.edgeArc a d).Nonempty) (h' : (L ∩ F.edgeArc a d').Nonempty) (hne : d'.1 ≠ d.1)
    (hR : dartRegion F.isTransverse d ≠ dartRegion F.isTransverse (H.flipDart a d')) :
    F.edgeStep a d = d' :=
  (edgeStep_eq_or_eq_flipDart hL hsub hc h h' hne).resolve_right fun e =>
    hR (e ▸ (dartRegion_edgeStep a d).symm)

attribute [local implicit_reducible] CurveFrame.toSquareMap

/-- The walk along an alpha circle keeps circle, direction and side. -/
theorem exists_dartAt_walk {i : Fin m} {t : ℝ} {σ w : Bool} {x : H.Dart}
    (hx : F.DartAt true i t σ w x) (n : ℕ) :
    ∃ t', F.DartAt true i t' σ w (F.toSquareMap.walk^[n] x) := by
  induction n with
  | zero => exact ⟨t, hx⟩
  | succ n ih =>
    obtain ⟨s, hs⟩ := ih
    obtain ⟨j, r, r', τ, v, -, -, hd₁, hd₂⟩ :=
      joined_edgeStep (F := F) true (F.toSquareMap.walk^[n] x)
    obtain ⟨rfl, rfl, rfl, l, rfl⟩ := hd₁.rep_eq hs
    refine ⟨r', ?_⟩
    rw [iterate_succ_apply']
    have := hd₂.flip_direction
    rwa [Bool.not_not] at this

end CurveFrame

end Canon.Floer.Heegaard.CurveSystem

end
