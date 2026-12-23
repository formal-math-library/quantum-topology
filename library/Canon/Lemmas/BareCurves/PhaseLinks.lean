/-
Framed links in the zero section and in the shifted conormal of a knot.
-/
import Canon.Lemmas.BareCurves.PhaseProduct

/-!
# Links in the zero section and in the shifted conormal

A framed link in the threefold consists of a link in space and of a link in the ring.

## Main results

* `BareCurves.exists_points_eq_pushUnion`: the two parts.
* `BareCurves.points_eq_pushUnion_empty`: the links in the ring.
-/

open Homfly hiding thickening
open Set SkeinCount
open scoped ContDiff Manifold

noncomputable section

namespace BareCurves

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Framed points are moved by a composition in two steps. -/
private theorem pushPoints_comp {g h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)}
    (hg : DifferentiableAt ℝ g (h q.1)) (hh : DifferentiableAt ℝ h q.1) :
    pushPoints (g ∘ h) q = pushPoints g (pushPoints h q) := by
  simp [pushPoints, _root_.fderiv_comp q.1 hg hh]

/-- Maps that agree on an open set move the framed points over it alike. -/
private theorem pushPoints_congr {g h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U) (e : EqOn g h U)
    {q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)}
    (hq : q.1 ∈ U) : pushPoints g q = pushPoints h q := by
  have he : g =ᶠ[nhds q.1] h := e.eventuallyEq_of_mem (hU.mem_nhds hq)
  simp [pushPoints, he.fderiv_eq, he.eq_of_nhds]

/-- Pushing points by the identity changes nothing. -/
private theorem pushPoints_id :
    pushPoints (id : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) = id := by
  funext q
  simp [pushPoints]

/-- The framed points of a link in space and of a link in the ring, as a link in the threefold. -/
theorem points_pushUnion_phaseInclude (D₀ : ClosedLink (univ : Set ℂ))
    (D₁ : ClosedLink Annulus.region) : (pushUnion phaseInclude ![D₀.1, D₁.1]).points =
      pushPoints discInverse '' D₀.1.points ∪ D₁.1.points := by
  have h1 : (pushUnion phaseInclude ![D₀.1, D₁.1]).points =
      ⋃ i, pushPoints (phaseInclude i) '' (![D₀.1, D₁.1] i).points :=
    isEmbeddingFamily_phaseInclude.points_pushUnion fun i => by fin_cases i; exacts [D₀.2, D₁.2]
  have h2 : pushPoints (phaseInclude 1) '' D₁.1.points = D₁.1.points :=
    (congrArg (· '' D₁.1.points) pushPoints_id).trans (image_id _)
  rw [h1]
  ext q
  simp only [mem_iUnion, mem_union, Fin.exists_fin_two]
  exact or_congr Iff.rfl (Set.ext_iff.1 h2 q)

/-- A link in the ring, as a link in the threefold. -/
theorem points_eq_pushUnion_empty {D : ClosedLink Annulus.region} {L : ClosedLink phaseRegion}
    (h : L.1.points = D.1.points) :
    L.1.points = (pushUnion phaseInclude ![(ClosedLink.empty univ).1, D.1]).points := by
  have h1 : (ClosedLink.empty (univ : Set ℂ)).1.points = ∅ := by
    simp [ClosedLink.empty, FramedCurves.points]
  rw [points_pushUnion_phaseInclude, h1, image_empty, empty_union, h]

/-- A link in the threefold consists of a link in space and of a link in the ring. -/
theorem exists_points_eq_pushUnion (L : ClosedLink phaseRegion) :
    ∃ (D₀ : ClosedLink (univ : Set ℂ)) (D₁ : ClosedLink Annulus.region),
      L.1.points = (pushUnion phaseInclude ![D₀.1, D₁.1]).points := by
  have hF : IsOpen {w : ℂ | ‖w‖ < 1 / 2} := isOpen_lt continuous_norm continuous_const
  have hF' : IsOpen {w : ℂ | ‖w‖ ∈ Ioo 1 2} := isOpen_Ioo.preimage continuous_norm
  have hd : Disjoint {w : ℂ | ‖w‖ < 1 / 2} {w : ℂ | ‖w‖ ∈ Ioo 1 2} :=
    disjoint_left.2 fun w (h : ‖w‖ < 1 / 2) h' => by linarith [h'.1]
  obtain ⟨D, hD⟩ := exists_over hF hF' hd subset_rfl L
  obtain ⟨D', hD'⟩ := exists_over hF' hF hd.symm (union_comm _ _).subset L
  have hr : interior {w : ℂ | ‖w‖ ∈ Ioo 1 2} = interior Annulus.region := by
    rw [hF'.interior_eq]
    exact Set.ext fun w => Annulus.mem_interior_region.symm
  have hψ := isEmbeddingFamily_discPoint
  refine ⟨hψ.push fun _ => D, ⟨D'.1, ?_⟩, ?_⟩
  · have h := D'.2
    unfold IsSurfaceTangle Homfly.thickening at h ⊢
    rwa [← hr]
  · have h1 : (hψ.push fun _ => D).1.points = pushPoints discPoint '' D.1.points :=
      (hψ.points_pushUnion fun _ => D.2).trans (iUnion_const _)
    rw [points_pushUnion_phaseInclude, h1, ← image_comp]
    have h2 : (pushPoints discInverse ∘ pushPoints discPoint) '' D.1.points = D.1.points := by
      refine (image_congr fun q hq => ?_).trans (image_id _)
      have h3 : ‖shadow q.1‖ < 1 / 2 := shadow_mem hq
      refine (pushPoints_comp (contDiff_discInverse.differentiable (by simp) _)
        ((contDiffAt_discPoint h3).differentiableAt (by simp))).symm.trans ?_
      exact (pushPoints_congr (hF.preimage (contDiff_shadow (n := 0)).continuous)
        (fun p hp => discInverse_discPoint hp) h3).trans (congrFun pushPoints_id q)
    have h3 : L.1.points ⊆ {q | shadow q.1 ∈ phaseRegion} := fun q hq => shadow_mem hq
    refine Eq.trans ?_ (congrArg (· ∪ D'.1.points) h2.symm)
    rw [hD, hD', ← inter_union_distrib_left]
    exact (inter_eq_left.2 h3).symm

end BareCurves
