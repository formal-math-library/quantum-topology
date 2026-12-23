/-
A point of an outer region pushed into a given open set.
-/
import Canon.Lemmas.FloerAnalysis.HS.PairData
import Canon.Lemmas.FloerAnalysis.ISO.PathDrag
import Canon.Lemmas.Sutured.Moves.IsotopedDiagram
import Canon.Lemmas.Sutured.Moves.Transport

/-!
# Outer points in any open set

The upper circles of an admissible balanced diagram can be moved, by an isotopy of the surface
that fixes the lower circles, so that a given open set of the surface meets an outer region: a
point off the lower circles is joined to the boundary without crossing them, and is dragged from
a point next to the boundary.  The height is kept and so is admissibility.

## Main results

* `FarFloer.Sutured.exists_isotopy_mem_outerRegions`: the moved diagram.
-/

open scoped Manifold ContDiff Topology
open Set Sutured Sutured.BalancedDiagram
open Manifold3 (circleSet IsAdmissibleDiagram circleSet_comp)

noncomputable section

namespace FarFloer.Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

/-- **An outer point in a given open set.**  An admissible diagram is isotopic, with the same
surface and height, to an admissible one with a point of an outer region in a given nonempty open
set of the surface. -/
theorem exists_isotopy_mem_outerRegions (D : BalancedDiagram γ) (hD : D.IsAdmissible)
    {U : Set D.Surface} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ E : BalancedDiagram γ, E.IsAdmissible ∧ D.IsIsotopy E ∧
      range E.inclusion = range D.inclusion ∧ E.height = D.height ∧
      ∃ y ∈ E.outerRegions, E.inclusion y ∈ D.inclusion '' U := by
  have : T2Space D.Surface := D.t2Space_surface
  have : SecondCountableTopology D.Surface := D.secondCountableTopology_surface
  have : LocallyCompactSpace D.Surface := ChartedSpace.locallyCompactSpace ℂ D.Surface
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  have : LocallyPathConnectedSpace D.Surface := ChartedSpace.locallyPathConnectedSpace ℂ D.Surface
  have : IsManifold 𝓘(ℝ, ℂ) ∞ D.Surface := HeegaardFloer.SmoothEmbedding.isManifold_real _
  set α := circleSet D.lower
  set A := circleSet D.lower ∪ circleSet D.upper
  have hαc : IsCompact α := isCompact_iUnion fun i =>
    isCompact_range (D.isCurveFamily_lower.continuous i)
  have hAc : IsCompact A := hαc.union (isCompact_iUnion fun i =>
    isCompact_range (D.isCurveFamily_upper.continuous i))
  obtain ⟨p, hpU, hpα⟩ := (FloerAnalysis.dense_compl_iUnion_range
    D.isCurveFamily_lower).inter_open_nonempty U hU hne
  replace hpα : p ∈ αᶜ := hpα
  -- a point next to the boundary on the same side of the lower circles
  obtain ⟨Z, b, -, -, -, hZA, -, hmeet, hreach⟩ := D.exists_slits hAc isCompact_empty
    isPreconnected_empty (fun W _ hW _ => by simpa using hW) (empty_disjoint _)
  obtain ⟨q, hqb, hqC⟩ := hmeet α subset_union_left p (D.lower_reaches p hpα)
  have hq : q ∈ D.reachingPoints A := hreach A hZA hqb
  -- drag it to the point
  have hCo : IsOpen (connectedComponentIn αᶜ p) :=
    hαc.isClosed.isOpen_compl.connectedComponentIn
  have hjoin : JoinedIn (connectedComponentIn αᶜ p) q p :=
    (hCo.isConnected_iff_isPathConnected.1 (isConnected_connectedComponentIn_iff.2 hpα)).joinedIn
      q hqC p (mem_connectedComponentIn hpα)
  obtain ⟨L, hL, hsub⟩ := exists_compact_superset (isCompact_range hjoin.somePath.continuous)
  obtain ⟨Δ⟩ := FloerAnalysis.Isotopy.exists_drag (I := 𝓘(ℝ, ℂ))
    (hCo.inter isOpen_interior) hjoin.somePath
    (W := connectedComponentIn αᶜ p ∩ interior L)
    fun t => ⟨hjoin.somePath_mem t, hsub (mem_range_self t)⟩
  let Φ : FloerAnalysis.Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) Lᶜ :=
    { map := Δ.map
      contMDiff_map := Δ.contMDiff_map
      contMDiff_symm := Δ.contMDiff_symm
      map_zero := Δ.map_zero
      map_eq_self := fun t z hz => Δ.map_of_notMem t z fun h => hz (interior_subset h.2) }
  have hfix : ∀ z ∈ α, Φ.map 1 z = z := fun z hz =>
    Δ.map_of_notMem 1 z fun h => connectedComponentIn_subset _ _ h.1 hz
  have hΦq : Φ.map 1 q = p := Δ.map_one
  have hlow : (fun i => Φ.map 1 ∘ D.lower i) = D.lower := funext fun i => funext fun u =>
    hfix _ (mem_iUnion.2 ⟨i, u, rfl⟩)
  have hcr : HeegaardFloer.CurveFamily.Crosses D.lower (fun j => Φ.map 1 ∘ D.upper j) := by
    have h := FloerAnalysis.MOV.crosses_comp (Φ.map 1)
      (fun i => (D.lower_isSmoothEmbedding i).contMDiff)
      (fun i => (D.upper_isSmoothEmbedding i).contMDiff) D.transverse
    rwa [hlow] at h
  have himg : Φ.map 1 '' D.reachingPoints A =
      D.reachingPoints (α ∪ circleSet fun j => Φ.map 1 ∘ D.upper j) := by
    rw [D.image_reachingPoints hL Φ, image_union, ← circleSet_comp, ← circleSet_comp, hlow]
  have hadm : IsAdmissibleDiagram univ D.lower (fun j => Φ.map 1 ∘ D.upper j)
      (D.reachingPoints (α ∪ circleSet fun j => Φ.map 1 ∘ D.upper j)) := by
    have h := Manifold3.IsAdmissibleDiagram.image (Φ.map 1).toHomeomorph.isEmbedding
      (hD : IsAdmissibleDiagram univ D.lower D.upper (D.reachingPoints A))
    simp only [Diffeomorph.coe_toHomeomorph] at h
    rwa [image_univ, Function.Surjective.range_eq (f := ⇑(Φ.map 1)) (Φ.map 1).surjective, hlow,
      show D.outerRegions = D.reachingPoints A from rfl, himg] at h
  obtain ⟨w', hgl, hlw, hA, hB⟩ := D.isGradientLike.exists_push D.tori_eq_empty
    (fun _ hz => D.isGradientLike.abs_lt_one_of_zero hz) D.contMDiff D.isEmbedding
    D.range_inclusion
    (fun z => Manifold.exists_localRetraction D.contMDiff (D.injective_mfderiv z)) hL Φ
  obtain ⟨E, hiso, h, hr, hl, hu, ha, hh, -⟩ :=
    D.exists_diagram_of_pushedField hL Φ hcr hgl hlw hA hB
  refine ⟨E, ha hadm, hiso, hr, hh, ?_⟩
  -- the moved point in the new diagram
  have : T2Space E.Surface := E.t2Space_surface
  have : SecondCountableTopology E.Surface := E.secondCountableTopology_surface
  have : IsManifold 𝓘(ℝ, ℂ) ∞ E.Surface := HeegaardFloer.SmoothEmbedding.isManifold_real _
  obtain ⟨e, he⟩ := Manifold.exists_diffeomorph_of_range_eq D.contMDiff E.contMDiff
    D.isEmbedding E.isEmbedding D.injective_mfderiv E.injective_mfderiv hr.symm
  have hlE : circleSet E.lower = e '' α := by
    rw [← circleSet_comp]
    refine circleSet_eq_of_equiv (finCongr h) fun i => E.isEmbedding.injective.image_injective ?_
    rw [← range_comp, ← range_comp]
    refine (hl i).trans (congrArg range ?_)
    exact funext fun u => (he _).symm
  have huE : circleSet E.upper = e '' circleSet (fun j => Φ.map 1 ∘ D.upper j) := by
    rw [← circleSet_comp]
    refine circleSet_eq_of_equiv (finCongr h) fun i => E.isEmbedding.injective.image_injective ?_
    rw [← range_comp, ← range_comp]
    refine (hu i).trans ?_
    rw [← range_comp, ← range_comp]
    exact congrArg range (funext fun u => (he _).symm)
  refine ⟨e p, ?_, p, hpU, (he p).symm⟩
  show e p ∈ E.reachingPoints (circleSet E.lower ∪ circleSet E.upper)
  rw [hlE, huE, ← image_union, show (e : D.Surface → E.Surface) = e.toHomeomorph from rfl,
    ← image_reachingPoints_of_inclusion e.toHomeomorph he]
  exact mem_image_of_mem _ (himg ▸ hΦq ▸ mem_image_of_mem _ hq)

end FarFloer.Sutured

end
