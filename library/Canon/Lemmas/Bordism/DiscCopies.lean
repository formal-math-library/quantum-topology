/-
Copies of a surface bounded by a circle, and families of closed discs.
-/
import Canon.Lemmas.Bordism.OutEndBoundary
import Canon.Lemmas.Bordism.PlanarElementary
import Canon.Lemmas.TopologicalFour.Lasagna.Movie.Circles
import Canon.Lemmas.UniversalPairing.Union

/-!
# Closed discs as a surface bounded by circles

Copies of a surface bounded by one circle form a surface bounded by several circles.  For the closed
unit disc of the plane this gives the surface which closes the boundary of another one.

## Main results

* `BordismB.exists_copies`: the copies.
* `BordismB.exists_discs`: the closed discs, with their parameters.
-/

open Filter Function Metric Set Topology
open TopologicalFour.Lasagna
open scoped Manifold ContDiff

noncomputable section

namespace BordismB

/-- **Copies of a surface bounded by a circle** as a surface bounded by `n` circles. -/
theorem exists_copies (D : BordismB (ClosedOrientedManifold.empty 1) circle) (n : ℕ) :
    ∃ (W : BordismB (ClosedOrientedManifold.empty 1) (circles n))
      (ι : W.carrier ≃ₜ Fin n × D.carrier),
      IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ (fun x => (ι x).2) ∧
      W.orientation.Preserves D.orientation (fun x => (ι x).2) ∧
      ∀ p, ι (W.outEnd p) = (circleIndex p, D.outEnd (circleAngle p)) := by
  let cs := Manifold.copiesChartedSpace (Fin n) (EuclideanHalfSpace 2) D.carrier
  have : IsManifold (𝓡∂ 2) ∞ (Fin n × D.carrier) := Manifold.isManifold_copies
  have hsnd : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ (Prod.snd : Fin n × D.carrier → D.carrier) :=
    fun p => Manifold.isLocalDiffeomorphAt_snd_copies p
  let o : Manifold.Orientation (𝓡∂ 2) (Fin n × D.carrier) :=
    D.orientation.comap Prod.snd Manifold.contMDiff_snd_copies fun p =>
      (hsnd p).bijective_mfderiv (by simp)
  have ho : o.Preserves D.orientation Prod.snd := Manifold.Orientation.preserves_comap _ _ _ _
  let a : EuclideanHalfSpace 1 × (circles n).carrier → EuclideanHalfSpace 1 × circle.carrier :=
    fun q => (q.1, circleAngle q.2)
  have hang : IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ (circleAngle (n := n)) := fun p =>
    Manifold.isLocalDiffeomorphAt_snd_copies (ι := Fin n) (M := Circle) p
  have ha : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) ((𝓡∂ 1).prod (𝓡 1)) ∞ a := fun q =>
    IsLocalDiffeomorphAt.prodMap ((Diffeomorph.refl (𝓡∂ 1) _ ∞).isLocalDiffeomorph q.1) (hang q.2)
  have hao : (halfLine.prod (circles n).orientation).Preserves (halfLine.prod circle.orientation)
      a := Manifold.Orientation.Preserves.prodMap halfLine.preservesAt_id preserves_circleAngle
        mdifferentiable_id fun p => (hang p).mdifferentiableAt (by simp)
  let c : EuclideanHalfSpace 1 × (circles n).carrier → Fin n × D.carrier := fun q =>
    (circleIndex q.2, D.outCollar (a q))
  have hc2 : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ fun q => (c q).2 := fun q =>
    IsLocalDiffeomorphAt.comp (𝓡∂ 2) D.carrier (ha q) (D.isLocalDiffeomorph_outCollar (a q))
  have hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ c := fun q => by
    refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (IsLocalDiffeomorphAt.comp (𝓡∂ 2) _
      (hc2 q) (Manifold.isLocalDiffeomorphAt_copy (circleIndex q.2) _)) ?_
    filter_upwards [(continuous_circleIndex.comp continuous_snd).continuousAt.eventually_mem
      ((isOpen_discrete {circleIndex q.2}).mem_nhds rfl)] with r hr
    exact Prod.ext (show circleIndex q.2 = circleIndex r.2 from hr.symm) rfl
  have hr : (halfLine.prod (circles n).orientation).Reverses o c := fun q => by
    have h1 : (halfLine.prod (circles n).orientation).PreservesAt (-D.orientation)
        (Prod.snd ∘ c) q :=
      Manifold.Orientation.PreservesAt.comp (g := D.outCollar) (D.reverses_outCollar (a q)) (hao q)
        ((D.isLocalDiffeomorph_outCollar _).mdifferentiableAt (by simp))
        ((ha q).mdifferentiableAt (by simp))
    exact Manifold.Orientation.PreservesAt.of_comp_left (g := Prod.snd)
      (Manifold.Orientation.preservesAt_neg_neg_iff.2 (ho (c q))) h1
      ((hsnd _).mdifferentiableAt (by simp)) ((hc q).mdifferentiableAt (by simp))
  have hi : Injective c := by
    rintro ⟨t, i, z⟩ ⟨s, j, w⟩ h
    have h1 : i = j := congrArg Prod.fst h
    have h2 := D.injective_outCollar (congrArg Prod.snd h)
    have h3 : z = w := congrArg Prod.snd h2
    rw [h1, h3, show t = s from congrArg Prod.fst h2]
  have hb : (𝓡∂ 2).boundary (Fin n × D.carrier) = c '' {p | p.1.1 0 = 0} := by
    rw [← IsLocalDiffeomorph.preimage_boundary (by simp) hsnd, D.boundary_eq]
    ext ⟨i, x⟩
    constructor
    · rintro (⟨p, -⟩ | ⟨p, hp, hx⟩)
      · exact isEmptyElim p.2
      · exact ⟨(p.1, circlePoint i p.2), hp, Prod.ext rfl hx⟩
    · rintro ⟨p, hp, hx⟩
      exact Or.inr ⟨(p.1, circleAngle p.2), hp, congrArg Prod.snd hx⟩
  let W : BordismB (ClosedOrientedManifold.empty 1) (circles n) :=
    { carrier := Fin n × D.carrier
      orientation := o
      inCollar p := isEmptyElim p.2
      outCollar := c
      isLocalDiffeomorph_inCollar p := isEmptyElim p.2
      injective_inCollar p := isEmptyElim p.2
      preserves_inCollar p := isEmptyElim p.2
      isLocalDiffeomorph_outCollar := hc
      injective_outCollar := hi
      reverses_outCollar := hr
      disjoint_range := disjoint_left.2 (by rintro _ ⟨p, -⟩; exact isEmptyElim p.2)
      boundary_eq := hb.trans (by
        rw [union_eq_self_of_subset_left]
        rintro _ ⟨p, -⟩
        exact isEmptyElim p.2) }
  exact ⟨W, Homeomorph.refl _, hsnd, ho, fun p => rfl⟩

/-- Closed discs as a surface bounded by `n` circles. -/
theorem exists_discs (n : ℕ) :
    ∃ (B : SigmaManifold (circles n)) (δ : Fin n → ℂ → B.carrier),
      (∀ k, ContinuousOn (δ k) (closedBall 0 1)) ∧
      (∀ k l, ∀ z ∈ closedBall (0 : ℂ) 1, ∀ w ∈ closedBall (0 : ℂ) 1,
        δ k z = δ l w → k = l ∧ z = w) ∧
      (∀ x, ∃ k, ∃ z ∈ closedBall (0 : ℂ) 1, δ k z = x) ∧
      (∀ k (w : Circle), B.boundaryMap (circlePoint k w) = δ k w) ∧
      ∀ k, ∀ z ∈ ball (0 : ℂ) 1, ContMDiffAt 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ (δ k) z ∧
        PlanarDomain.planeOrientation.PreservesAt B.orientation (δ k) z := by
  obtain ⟨W, ι, hι, hιo, hιb⟩ := exists_copies planarDisc n
  let B : SigmaManifold (circles n) :=
    { carrier := W.carrier
      orientation := W.orientation
      boundaryMap := W.outEnd
      contMDiff_boundaryMap := W.contMDiff_outEnd
      isBoundary_boundaryMap := W.isBoundary_outEnd }
  have hv : ∀ z ∈ closedBall (0 : ℂ) 1, ∃ x, planarDiscVal x = z := fun z hz =>
    range_planarDiscVal.ge hz
  have : Nonempty planarDisc.carrier := ⟨(hv 0 (by simp)).choose⟩
  choose! u hu using hv
  have huc : ContinuousOn u (closedBall 0 1) :=
    (contMDiff_planarDiscVal.continuous.isClosedEmbedding injective_planarDiscVal).isInducing
      |>.continuousOn_iff.2 (continuousOn_id.congr hu)
  have hus : ∀ z ∈ ball (0 : ℂ) 1, ContMDiffAt 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ u z := fun z hz =>
    contMDiffAt_of_planarDiscVal_comp 𝓘(ℝ, ℂ) u z (contMDiffAt_id.congr_of_eventuallyEq (by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      exact hu w (ball_subset_closedBall hw)))
  refine ⟨B, fun k z => ι.symm (k, u z), fun k => ?_, fun k l z hz w hw h => ?_, fun x => ?_,
    fun k w => ?_, fun k z hz => ?_⟩
  · exact ι.symm.continuous.comp_continuousOn (continuousOn_const.prodMk huc)
  · have h1 := ι.symm.injective h
    refine ⟨congrArg Prod.fst h1, ?_⟩
    rw [← hu z hz, ← hu w hw, show u z = u w from congrArg Prod.snd h1]
  · refine ⟨(ι x).1, planarDiscVal (ι x).2, range_planarDiscVal.le (mem_range_self _), ?_⟩
    rw [ι.symm_apply_eq]
    refine Prod.ext rfl (injective_planarDiscVal ?_)
    exact hu _ (range_planarDiscVal.le (mem_range_self _))
  · rw [ι.eq_symm_apply]
    refine (hιb _).trans (Prod.ext rfl (injective_planarDiscVal ?_))
    rw [hu _ (mem_closedBall_zero_iff.2 w.norm_coe.le)]
    refine (planarDiscVal_outCollar _).trans ?_
    simp [Manifold.halfLineMk]
  · have h1 : ContinuousAt (fun z => ι.symm (k, u z)) z :=
      ι.symm.continuous.continuousAt.comp (continuousAt_const.prodMk (hus z hz).continuousAt)
    have h2 : (fun x => (ι x).2) ∘ (fun z => ι.symm (k, u z)) = u := funext fun z => by simp
    have h3 : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ (fun z => ι.symm (k, u z)) z :=
      ((hι _).contMDiffAt_comp_iff_left h1).1 (by
        rw [h2]
        exact hus z hz)
    refine ⟨h3, Manifold.Orientation.PreservesAt.of_comp_left (g := fun x => (ι x).2) (hιo _) ?_
      ((hι _).mdifferentiableAt (by simp)) (h3.mdifferentiableAt (by simp))⟩
    rw [h2]
    refine Manifold.Orientation.PreservesAt.of_comp_left (g := planarDiscVal)
      (preserves_planarDiscVal _) ?_ (contMDiff_planarDiscVal.mdifferentiableAt (by simp))
      ((hus z hz).mdifferentiableAt (by simp))
    refine (PlanarDomain.planeOrientation.preservesAt_id z).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      using (hu w (ball_subset_closedBall hw)).symm

end BordismB
