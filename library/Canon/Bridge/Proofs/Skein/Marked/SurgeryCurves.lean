/-
Surgery at a crossing, for curves given by their framed points.
-/
import Canon.Bridge.Proofs.Skein.CrossingModels
import Canon.Bridge.Proofs.Skein.Marked.FaceUp
import Canon.Bridge.Proofs.Skein.Marked.Models
import Canon.Bridge.Proofs.Skein.Marked.Surgery
import Canon.Lemmas.Skein.CrossingChange
import Canon.Lemmas.Skein.VerticalBandFamily

/-!
# Surgery on curves

Curves which agree with the axis of a crossing of good bands outside its oriented ball and are a
vertically framed smoothing inside are the axis of the good bands obtained by surgery in the ball.

## Main results

* `Skein.MarkedBridge.isBallCrossing_of_orientedBall`: crossings in oriented balls.
* `Skein.MarkedBridge.IsBallCrossing.exists_surgery`: surgery on curves.
-/

noncomputable section

open Set Function Canon Canon.Skein
open Skein.OtherBridge (smoothingCores)
open scoped Manifold ContDiff

namespace Skein.MarkedBridge

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {B : Set F} {n m : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ}
  {a : Fin m → ℝ × ℝ → F × ℝ} {φ : EuclideanSpace ℝ (Fin 3) → F × ℝ}

/-- Good bands crossing exactly in an oriented ball. -/
theorem isBallCrossing_of_orientedBall {o : Manifold.Orientation (𝓡∂ 2) F}
    (hφ : IsOrientedBall (thickenedOrientation o) φ) (hemb : Topology.IsOpenEmbedding φ)
    (hg : IsGoodParam B c a)
    (hover : IsCrossStrip c φ overStrip ∨ IsArcCrossStrip a φ overStrip)
    (hunder : IsCrossStrip c φ underStrip ∨ IsArcCrossStrip a φ underStrip)
    (hcr : bandSystemSet c a ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall)) :
    IsBallCrossing c a φ where
  bands := hg.1.1
  emb := hemb
  smooth := hφ.1
  bijective p := IsOrientedBall.bijective_mfderiv hφ p
  interior p := isInteriorPoint_prod_real_iff.1 ((hφ.1.mdifferentiableAt (x := p) (by simp))
    |>.isInteriorPoint_of_surjective_mfderiv (IsOrientedBall.bijective_mfderiv hφ p).2
      BoundarylessManifold.isInteriorPoint)
  strip w := by
    fin_cases w
    exacts [hover, hunder]
  inter := hcr

/-- The middle lines of the two smoothings are their cores. -/
theorem smoothingCores_eq {κ : ℝ} (hκ : κ = 1 ∨ κ = -1) :
    smoothingCores κ = smoothingAxisCores (decide (κ = -1)) := by
  rcases hκ with rfl | rfl
  · simp [smoothingAxisCores, show ¬ (1 : ℝ) = -1 by norm_num, OtherBridge.zeroArcs_eq]
  · simp [smoothingAxisCores, OtherBridge.inftyArcs_eq]

/-- **Surgery on curves.**  Curves with the framed points of the axis of a crossing outside the
ball, and the cores of a smoothing framed along the verticals of the ball inside, are the axis of
good bands: the bands of the crossing outside the ball and the smoothing inside. -/
theorem IsBallCrossing.exists_surgery [T2Space F] [CompactSpace F]
    (o : Manifold.Orientation (𝓡∂ 2) F) {T T' : MarkedCurves F B}
    {c : Fin T.numLoops → ℝ × ℝ → F × ℝ} {a : Fin T.numArcs → ℝ × ℝ → F × ℝ}
    (H : IsBallCrossing c a φ) (hg : IsGoodParam B c a) (hT : IsAxis B c a T.loop T.arc)
    (hend : ∀ j b, (a j (endTime b, 0)).1 ∈ B) {κ : ℝ} (hκ : κ = 1 ∨ κ = -1)
    (hout : T.support \ Bundle.TotalSpace.proj ⁻¹' (φ '' standardBall) =
      T'.support \ Bundle.TotalSpace.proj ⁻¹' (φ '' standardBall))
    (hcore : ∀ p ∈ standardBall, (∃ y ∈ T'.support, y.proj = φ p) ↔ p ∈ smoothingCores κ)
    (hvert : ∀ y ∈ T'.support, ∀ p ∈ standardBall, y.proj = φ p → ∃ d : ℝ, d ≠ 0 ∧
      (y.vector : Vec3) = d • (mfderiv (𝓡 3) thickeningModel φ p Canon.Skein.vertical : Vec3)) :
    ∃ (c' : Fin T'.numLoops → ℝ × ℝ → F × ℝ) (a' : Fin T'.numArcs → ℝ × ℝ → F × ℝ),
      IsGoodParam B c' a' ∧ IsAxis B c' a' T'.loop T'.arc ∧
        (∀ j b, (a' j (endTime b, 0)).1 ∈ B) ∧
        bandSystemSet c' a' = bandSystemSet c a \ φ '' standardBall ∪
          φ '' ((if κ = 1 then zeroSmoothing else inftySmoothing) ∩ standardBall) := by
  set η : Bool := decide (κ = -1)
  have hmid : Bundle.TotalSpace.proj '' T.support = middleSet c a := by
    have hl : ∀ j, coreLevel B (a j) = fun _ => 0 := fun j =>
      coreLevel_eq_zero (hg.1.2.2.1 j) (hend j)
    ext y
    constructor
    · rintro ⟨z, hz | hz, rfl⟩
      · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hz
        exact ⟨.inl i, t, mem_univ _, (hT.2.1 i t).symm⟩
      · obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.1 hz
        exact ⟨.inr j, t, ht, by rw [hT.2.2.2.1 j t ht, hl j]; rfl⟩
    · rintro ⟨i | j, t, ht, rfl⟩
      · exact ⟨T.loop i t, .inl (mem_iUnion.2 ⟨i, mem_range_self t⟩), hT.2.1 i t⟩
      · exact ⟨T.arc j t, .inr (mem_iUnion.2 ⟨j, mem_image_of_mem _ ht⟩),
          by rw [hT.2.2.2.1 j t ht, hl j]; rfl⟩
  have hset : Bundle.TotalSpace.proj '' T'.support = smoothedCores c a φ η := by
    rw [smoothedCores, ← smoothingCores_eq hκ, ← hmid]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      by_cases hb : z.proj ∈ φ '' standardBall
      · obtain ⟨p, hp, e⟩ := hb
        exact .inr ⟨p, ⟨(hcore p hp).1 ⟨z, hz, e.symm⟩, hp⟩, e⟩
      · exact .inl ⟨mem_image_of_mem _ (hout.ge ⟨hz, hb⟩).1, hb⟩
    · rintro _ (⟨⟨z, hz, rfl⟩, hb⟩ | ⟨p, ⟨hp, hpb⟩, rfl⟩)
      · exact mem_image_of_mem _ (hout.le ⟨hz, hb⟩).1
      · obtain ⟨z, hz, e⟩ := (hcore p hpb).2 hp
        exact ⟨z, hz, e⟩
  obtain ⟨c', a', hg', hT', he', hs⟩ := H.exists_smoothedLink o.toOther hg hend hT η
    T'.isMarkedCurves hset
    (fun z hz p hp e => by
      obtain ⟨d, hd, hv⟩ := hvert z hz p hp e
      have hv' : z.vector = (d • (mfderiv (𝓡 3) thickeningModel φ p (axisVec 2) : Vec3) : Vec3) :=
        hv
      rw [hv']
      exact ne_of_eq_of_ne (vol_smul_right o.toOther ..)
        (mul_ne_zero hd (faceVol_axis_ne_zero o.toOther (fun q => (H.bijective q).1) p)))
    (fun z hz hb => ⟨z, (hout.ge ⟨hz, hb⟩).1, rfl, 1, one_ne_zero, (one_smul ℝ _).symm⟩)
  refine ⟨c', a', hg', hT', he', hs.trans ?_⟩
  rw [smoothedSet, smoothingPicture]
  rcases hκ with rfl | rfl
  · norm_num [η]
  · norm_num [η]

end Skein.MarkedBridge
