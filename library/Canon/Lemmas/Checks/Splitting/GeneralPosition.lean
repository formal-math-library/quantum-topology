/-
General position of the vertical lines over the crossings of two diagrams of one link.
-/
import Canon.Lemmas.Diagram.OfLink
import Canon.Lemmas.Knot.SmoothIsotopyExtension
import Canon.Lemmas.Knot.SumPrinciple.SidePush
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# General position of vertical segments

An orientation preserving diffeomorphism of `ℝ³` carries a link over one plane diagram to a link
over another.  After a small change off the link it carries no point of bounded height over finitely
many given points of the plane to a point over finitely many others.

## Main results

* `Checks.SplittingNumber.exists_push`: small smooth pushes in a fixed direction.
* `Checks.SplittingNumber.exists_separating_diffeo`: general position.
-/

open scoped Manifold ContDiff Topology
open Diagram Knot

namespace Checks.SplittingNumber

variable {n : ℕ}

/-- **Small pushes.**  Moving the points of `ℝ³` by small multiples of a smooth function with
compact support in a fixed direction is an orientation preserving diffeomorphism. -/
theorem exists_push {η : EuclideanSpace ℝ (Fin 3) → ℝ} (hη : ContDiff ℝ ∞ η)
    (hc : HasCompactSupport η) : ∃ ε > 0, ∀ w : EuclideanSpace ℝ (Fin 3), ‖w‖ < ε →
      ∃ Ψ : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)),
        𝓘(ℝ, EuclideanSpace ℝ (Fin 3))⟯ EuclideanSpace ℝ (Fin 3),
        (∀ x, 0 < (fderiv ℝ Ψ x).det) ∧ ∀ y, Ψ y = y + η y • w := by
  obtain ⟨C, hC⟩ := hη.lipschitzWith_of_hasCompactSupport hc (by simp)
  refine ⟨1 / (2 * (C + 1)), by positivity, fun w hw => ?_⟩
  have hL : ∀ s : ℝ, LipschitzWith (1 / 2) fun y => (Real.smoothTransition s * η y) • w := by
    intro s
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have h1 := hC.dist_le_mul x y
    rw [dist_eq_norm, ← sub_smul, ← mul_sub, norm_smul, norm_mul, Real.norm_eq_abs,
      abs_of_nonneg (Real.smoothTransition.nonneg s)]
    rw [Real.dist_eq] at h1
    have h2 := Real.smoothTransition.le_one s
    have h3 : ‖w‖ * (2 * (C + 1)) ≤ 1 := by
      rw [lt_div_iff₀ (by positivity)] at hw
      exact hw.le
    have h4 : Real.smoothTransition s * ‖η x - η y‖ ≤ C * dist x y :=
      (mul_le_of_le_one_left (norm_nonneg _) h2).trans h1
    calc Real.smoothTransition s * ‖η x - η y‖ * ‖w‖ ≤ C * dist x y * ‖w‖ :=
          mul_le_mul_of_nonneg_right h4 (norm_nonneg _)
      _ ≤ ((1 / 2 : NNReal) : ℝ) * dist x y := by
          have h5 : (C : ℝ) * ‖w‖ ≤ 1 / 2 := by nlinarith [norm_nonneg w, C.coe_nonneg]
          have h6 := mul_le_mul_of_nonneg_right h5 (dist_nonneg (x := x) (y := y))
          push_cast
          linarith
  have hg : ∀ s : ℝ, ContDiff ℝ ∞ fun y => (Real.smoothTransition s * η y) • w := fun s =>
    (contDiff_const.mul hη).smul contDiff_const
  let ψ : ℝ → EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3))⟯ EuclideanSpace ℝ (Fin 3) := fun s =>
    SmoothPerturbation.diffeomorph _ (hL s) (by norm_num) (hg s)
  have happ : ∀ s y, ψ s y = y + (Real.smoothTransition s * η y) • w := fun s y =>
    SmoothPerturbation.diffeomorph_apply _ _ _ _ y
  refine ⟨ψ 1, SmoothPerturbation.det_fderiv_pos_of_family (ψ := ψ) ?_ ?_ 1, fun y => ?_⟩
  · simp only [happ]
    exact contDiff_snd.add (((Real.smoothTransition.contDiff.comp contDiff_fst).mul
      (hη.comp contDiff_snd)).smul contDiff_const)
  · refine Diffeomorph.ext fun y => ?_
    rw [happ, Real.smoothTransition.zero, zero_mul, zero_smul, add_zero]
    rfl
  · rw [happ, Real.smoothTransition.one, one_mul]

/-- The point of height `z` over the point `p` of the plane. -/
noncomputable def above (p : EuclideanSpace ℝ (Fin 2)) (z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p 0, p 1, z]

/-- A point of `ℝ³` is given by the point of the plane below it and its height. -/
theorem above_vertProj (y : EuclideanSpace ℝ (Fin 3)) : above (vertProj y) (y 2) = y := by
  ext i
  fin_cases i <;> simp [above, vertProj]

/-- The vertical line over a point of the plane is a smooth curve. -/
theorem contDiff_above (p : EuclideanSpace ℝ (Fin 2)) : ContDiff ℝ ∞ (above p) := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact contDiff_const (c := p 0)
  · exact contDiff_const (c := p 1)
  · exact contDiff_id

/-- **General position of vertical segments.**  An orientation preserving diffeomorphism `Φ₀`
carries a link over a plane diagram `D` to a link over a plane diagram `E`.  It can be changed off
the link so that it carries no point of height at most `R` over a finite set `P` to a point over a
finite set `Q`, if this holds for the points of the link. -/
theorem exists_separating_diffeo {D E : PlaneDiagram n}
    {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hD : D.IsProjectionOf L)
    (Φ₀ : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)),
        𝓘(ℝ, EuclideanSpace ℝ (Fin 3))⟯ EuclideanSpace ℝ (Fin 3))
    (hΦ₀ : ∀ x, 0 < (fderiv ℝ Φ₀ x).det) (hE : E.IsProjectionOf (L.mapDiffeo Φ₀))
    {P Q : Set (EuclideanSpace ℝ (Fin 2))} (hP : P.Finite) (hQ : Q.Finite)
    (hPQ : ∀ i t, D i t ∈ P → E i t ∉ Q) (R : ℝ) :
    ∃ Φ : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)),
        𝓘(ℝ, EuclideanSpace ℝ (Fin 3))⟯ EuclideanSpace ℝ (Fin 3),
      (∀ x, 0 < (fderiv ℝ Φ x).det) ∧ (∀ i t, Φ (L i t) = Φ₀ (L i t)) ∧
      ∀ y : EuclideanSpace ℝ (Fin 3), |y 2| ≤ R → vertProj y ∈ P → vertProj (Φ y) ∉ Q := by
  have hΦs : ContDiff ℝ ∞ Φ₀ := contMDiff_iff_contDiff.1 Φ₀.contMDiff
  -- the segments over `P` are carried into a ball
  have hcomp : IsCompact (⋃ p ∈ P, (fun z => Φ₀ (above p z)) '' Set.Icc (-R) R) :=
    hP.isCompact_biUnion fun p _ =>
      isCompact_Icc.image (hΦs.continuous.comp (contDiff_above p).continuous)
  obtain ⟨R₃, hR₃⟩ := hcomp.isBounded.subset_ball (0 : EuclideanSpace ℝ (Fin 3))
  have hclosed : IsClosed (L.mapDiffeo Φ₀).carrier :=
    (isCompact_iUnion_range_of_periodic (fun i => ((L.mapDiffeo Φ₀).contDiff i).continuous)
      (L.mapDiffeo Φ₀).periodic).isClosed
  obtain ⟨η, hη1, hη2, hη3⟩ := IsOpen.exists_contDiff_support_eq (n := ⊤)
    (Metric.isOpen_ball.sdiff hclosed :
      IsOpen (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R₃ \ (L.mapDiffeo Φ₀).carrier))
  have hηc : HasCompactSupport η := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) R₃) ?_
    rw [hη1]
    exact Set.sdiff_subset.trans Metric.ball_subset_closedBall
  obtain ⟨ε, hε, H⟩ := exists_push hη2 hηc
  -- the pushes that carry a segment over `Q`
  let h : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun p q z => (η (Φ₀ (above p z)))⁻¹ • (q - vertProj (Φ₀ (above p z)))
  have hbad : dimH (⋃ p ∈ P, ⋃ q ∈ Q, h p q '' {z | η (Φ₀ (above p z)) ≠ 0}) < 2 := by
    refine lt_of_le_of_lt ?_ ENNReal.one_lt_two
    rw [dimH_bUnion hP.countable]
    refine iSup₂_le fun p _ => ?_
    rw [dimH_bUnion hQ.countable]
    refine iSup₂_le fun q _ => ?_
    have h1 : ContDiff ℝ ∞ fun z => Φ₀ (above p z) := hΦs.comp (contDiff_above p)
    refine (dimH_image_le_of_locally_lipschitzOn fun z hz => ?_).trans
      ((dimH_mono (Set.subset_univ _)).trans Real.dimH_univ.le)
    have h2 : ContDiffAt ℝ ∞ (h p q) z := ((hη2.comp h1).contDiffAt.inv hz).smul
      (contDiff_const.sub (vertProjL.contDiff.comp h1)).contDiffAt
    obtain ⟨K, t, ht, hK⟩ := (h2.of_le (by simp)).exists_lipschitzOnWith
    exact ⟨K, t, mem_nhdsWithin_of_mem_nhds ht, hK⟩
  obtain ⟨w, hw, hwε⟩ := (dense_compl_of_dimH_lt_finrank (E := EuclideanSpace ℝ (Fin 2))
    (by simpa using hbad)).exists_mem_open (Metric.isOpen_ball (x := 0) (ε := ε))
      ⟨0, Metric.mem_ball_self hε⟩
  let w' := above w 0
  have hw' : ‖w'‖ < ε := by
    have h1 : ‖w'‖ = ‖w‖ := by
      simp [w', above, EuclideanSpace.norm_eq, Fin.sum_univ_three, Fin.sum_univ_two]
    rwa [h1, ← mem_ball_zero_iff]
  obtain ⟨Ψ, hΨ, hΨη⟩ := H w' hw'
  have hΨs : ContDiff ℝ ∞ Ψ := contMDiff_iff_contDiff.1 Ψ.contMDiff
  have hη0 : ∀ x ∈ (L.mapDiffeo Φ₀).carrier, η x = 0 := fun x hx => by
    by_contra h1
    have h2 : x ∈ Function.support η := h1
    rw [hη1] at h2
    exact h2.2 hx
  refine ⟨Φ₀.trans Ψ, det_fderiv_comp_pos (Ψ₁ := Φ₀) (Ψ₂ := Ψ) hΦs hΨs hΦ₀ hΨ, fun i t => ?_,
    fun y hy hyP hyQ => ?_⟩
  · have h1 : Φ₀ (L i t) ∈ (L.mapDiffeo Φ₀).carrier := Set.mem_iUnion.2 ⟨i, t, rfl⟩
    show Ψ (Φ₀ (L i t)) = Φ₀ (L i t)
    rw [hΨη, hη0 _ h1, zero_smul, add_zero]
  · have h1 : (Φ₀.trans Ψ) y = Φ₀ y + η (Φ₀ y) • w' := hΨη (Φ₀ y)
    by_cases h2 : Φ₀ y ∈ (L.mapDiffeo Φ₀).carrier
    · rw [h1, hη0 _ h2, zero_smul, add_zero] at hyQ
      obtain ⟨i, t, hit⟩ := Set.mem_iUnion.1 h2
      have h3 : L i t = y := Φ₀.injective hit
      refine hPQ i t ?_ ?_
      · rw [hD.1, h3]
        exact hyP
      · rw [hE.1]
        exact hit ▸ hyQ
    · have h3 := above_vertProj y
      have h4 : Φ₀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R₃ := hR₃ <|
        Set.mem_biUnion hyP ⟨y 2, abs_le.1 hy, congrArg Φ₀ h3⟩
      have h5 : η (Φ₀ y) ≠ 0 := by
        have h6 : Φ₀ y ∈ Function.support η := by
          rw [hη1]
          exact ⟨h4, h2⟩
        exact h6
      refine hw (Set.mem_biUnion hyP (Set.mem_biUnion hyQ ⟨y 2, ?_, ?_⟩))
      · rwa [Set.mem_ofPred_eq, h3]
      · have h6 : vertProj w' = w := by
          ext i
          fin_cases i <;> simp [w', above, vertProj]
        have h7 : vertProj (Φ₀ y + η (Φ₀ y) • w') = vertProj (Φ₀ y) + η (Φ₀ y) • w := by
          rw [← h6]
          exact (map_add vertProjL _ _).trans (congrArg _ (map_smul vertProjL _ _))
        simp only [h]
        rw [h3, h1, h7, add_sub_cancel_left, inv_smul_smul₀ h5]

end Checks.SplittingNumber
