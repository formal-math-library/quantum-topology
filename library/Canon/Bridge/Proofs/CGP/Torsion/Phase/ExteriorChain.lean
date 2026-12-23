/-
Spanning chains in the exterior of a tube read in space.
-/
import Canon.Bridge.Proofs.CGP.Torsion.Phase.ExteriorReading
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.CollarFields
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubeBoundaryChain

/-!
# Spanning chains in the exterior

The complement of a link retracts onto the part outside the open tubes of a radius, moving only
the points inside, along the radii.  So the longitudes with the meridians of the linking matrix
bound in the exterior of a tube read in space.

## Main results

* `Canon.FieldDegree.exists_radialRetraction`
* `Knot.Tube.SpaceReading.exists_exteriorChain`
-/

noncomputable section

open scoped Manifold ContDiff Real Topology
open Set Function Metric Canon

namespace Canon.FieldDegree

variable {L : Canon.Link} {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}

/-- The complement of the link retracts onto the points outside the open tubes of radius `r`. -/
theorem exists_radialRetraction (hτ : L.IsOpenTubeFamily τ) {r : ℝ} (hr : 0 < r) :
    ∃ F : C(↥L.complement, EuclideanSpace ℝ (Fin 3)),
      (∀ x i (p : ℝ × ℂ), ‖p.2‖ < r → τ i p ≠ F x) ∧
      ∀ x : L.complement, (∀ i (p : ℝ × ℂ), ‖p.2‖ < r → τ i p ≠ x.1) → F x = x.1 := by
  let A : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3) :=
    fun i p => τ i (p.1, max (r / ‖p.2‖) 1 • p.2) - τ i p
  have hA : ∀ i t z, A i (t + 1, z) = A i (t, z) := fun i t z => by simp [A, hτ.periodic]
  have hAR : ∀ i (p : ℝ × ℂ), r ≤ ‖p.2‖ → A i p = 0 := fun i p hp => by
    simp [A, max_eq_right ((div_le_one (hr.trans_le hp)).2 hp)]
  let F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun x => x + Link.tubeExtend τ A 0 x
  have hz : ∀ i (p : ℝ × ℂ), τ i p ∈ L.complement → p.2 ≠ 0 := fun i p hp h0 =>
    hp (mem_iUnion.2 ⟨i, p.1, by rw [← hτ.core, show p = (p.1, 0) from Prod.ext rfl h0]⟩)
  have hFτ : ∀ i p, F (τ i p) = τ i (p.1, max (r / ‖p.2‖) 1 • p.2) := fun i p => by
    simp only [F, hτ.tubeExtend_apply hA, A, add_sub_cancel]
  have hcont : ∀ x : L.complement, ContinuousAt F x.1 := fun x => by
    refine continuousAt_id.add ?_
    by_cases hx : ∃ i p, τ i p = x.1
    · obtain ⟨i, p, hp⟩ := hx
      have h0 : p.2 ≠ 0 := hz i p (by rw [hp]; exact x.2)
      rw [← hp]
      have hm : ContinuousAt (fun q : ℝ × ℂ => max (r / ‖q.2‖) 1) p :=
        (continuousAt_const.div continuousAt_snd.norm (norm_ne_zero_iff.2 h0)).max
          continuousAt_const
      exact hτ.continuousAt_tubeExtend hA (((hτ.smooth i).continuous.continuousAt.comp
        (f := fun q : ℝ × ℂ => (q.1, max (r / ‖q.2‖) 1 • q.2))
        (continuousAt_fst.prodMk (hm.smul continuousAt_snd))).sub
          (hτ.smooth i).continuous.continuousAt)
    · push Not at hx
      exact continuousAt_const.congr ((hτ.eventually_tubeExtend_eq hA hAR fun i p _ => hx i p).mono
        fun y hy => hy.symm)
  refine ⟨⟨fun x => F x, continuous_iff_continuousAt.2 fun x =>
    (hcont x).comp continuousAt_subtype_val⟩, fun x j q hq => ?_, fun x hx => ?_⟩
  · show τ j q ≠ F x.1
    by_cases hx : ∃ i p, τ i p = x.1
    · obtain ⟨i, p, hp⟩ := hx
      have h0 : 0 < ‖p.2‖ := norm_pos_iff.2 (hz i p (by rw [hp]; exact x.2))
      rw [← hp, hFτ]
      intro e
      obtain ⟨-, h2, -⟩ := hτ.eq_imp j i _ _ e
      rw [h2, norm_smul, Real.norm_of_nonneg (zero_le_one.trans (le_max_right _ _))] at hq
      have := mul_le_mul_of_nonneg_right (le_max_left (r / ‖p.2‖) 1) h0.le
      rw [div_mul_cancel₀ _ h0.ne'] at this
      linarith
    · push Not at hx
      simp only [F, Link.tubeExtend_of_notMem hx, add_zero]
      exact hx j q
  · show F x.1 = x.1
    by_cases hx' : ∃ i p, τ i p = x.1
    · obtain ⟨i, p, hp⟩ := hx'
      have h0 : r ≤ ‖p.2‖ := le_of_not_gt fun h => hx i p h hp
      rw [← hp, hFτ, max_eq_right ((div_le_one (hr.trans_le h0)).2 h0), one_smul]
    · push Not at hx'
      simp only [F, Link.tubeExtend_of_notMem hx', add_zero]

end Canon.FieldDegree

namespace Knot.Tube

open Canon.FieldDegree

/-- The compression maps the disc of radius `1 / 8` onto the unit disc. -/
theorem exists_compressDisc_eq {w : ℂ} (hw : ‖w‖ < 1) :
    ∃ z : ℂ, ‖z‖ < 1 / 8 ∧ compressDisc z = w := by
  rcases eq_or_ne w 0 with rfl | hw0
  · exact ⟨0, by norm_num, compressDisc_zero⟩
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw0
  obtain ⟨ρ, ⟨hρ0, hρ1⟩, hρ⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 1 / 8 by norm_num)
    (show ContinuousOn compressRadius (Icc (0 : ℝ) (1 / 8)) by
      unfold compressRadius
      exact (continuous_const.mul continuous_id).continuousOn.div
        (Continuous.continuousOn (by fun_prop)) fun r _ =>
        (Real.sqrt_pos.2 (by positivity)).ne')
    (show ‖w‖ ∈ Icc (compressRadius 0) (compressRadius (1 / 8)) by
      rw [compressRadius_eighth, show compressRadius 0 = 0 by simp [compressRadius]]
      exact ⟨hn.le, hw.le⟩)
  have hu : ‖w / (‖w‖ : ℂ)‖ = 1 := by
    rw [norm_div, Complex.norm_real, norm_norm, div_self hn.ne']
  refine ⟨(ρ : ℂ) * (w / (‖w‖ : ℂ)), ?_, ?_⟩
  · rw [norm_mul, hu, mul_one, Complex.norm_real, Real.norm_of_nonneg hρ0]
    refine hρ1.lt_of_ne fun e => hw.ne ?_
    rw [← hρ, e, compressRadius_eighth]
  · rw [compressDisc_mul hu hρ0, hρ]
    field_simp [Complex.ofReal_ne_zero.2 hn.ne']

namespace SpaceReading

variable {n : ℕ} {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {T : Tube L}
  (S : T.SpaceReading)

/-- Outside the open tubes of radius `1 / 8` a point of space is in the exterior. -/
theorem mem_spaceExterior {y : EuclideanSpace ℝ (Fin 3)}
    (h : ∀ i (p : ℝ × ℂ), ‖p.2‖ < 1 / 8 → S.tube i p ≠ y) : y ∈ S.spaceExterior := by
  intro hm
  obtain ⟨j, ⟨b, w⟩, ⟨-, hw⟩, e⟩ := mem_iUnion.1 hm
  obtain ⟨z, hz, rfl⟩ := exists_compressDisc_eq (mem_ball_zero_iff.1 hw)
  refine h (S.index j) ((2 * π)⁻¹ * b, z) hz (Canon.toSphereThree_injective ?_)
  rw [Knot.toSphereThree_eq_stereoInv, S.stereoInv_tube, mul_inv_cancel_left₀ (by positivity),
    ← Knot.toSphereThree_eq_stereoInv, e]
  exact S.toDiffeo.apply_symm_apply _

/-- The longitudes of radius `1 / 8` with the multiples of the meridians given by the linking
matrix bound in the exterior. -/
theorem exists_exteriorChain :
    ∃ ε : Fin S.link.numComponents → ℤ, ∀ i, ∃ Sc ∈ chainsWithin S.spaceExterior 2,
      singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 Sc = tubeBoundary S.hasTubeFramings.1 i
        (fun j => ε j * S.link.linkingMatrix i j) (1 / 8) := by
  obtain ⟨ε, -, hε⟩ := S.link.exists_chain_boundary_eq_tubeBoundary S.hasTubeFramings
  refine ⟨ε, fun i => ?_⟩
  obtain ⟨Sc, hSc, hb⟩ := hε i (show (0 : ℝ) < 1 / 8 by norm_num)
  set c : Fin S.link.numComponents → ℤ := fun j => ε j * S.link.linkingMatrix i j
  have hτ := S.hasTubeFramings.1
  obtain ⟨F, hF, hFid⟩ := exists_radialRetraction hτ (show (0 : ℝ) < 1 / 8 by norm_num)
  refine ⟨pushChain F 2 (chainRestriction S.link.toLink.complement 2 Sc),
    pushChain_mem F (fun x => S.mem_spaceExterior (hF x)) _, ?_⟩
  let K : Set (EuclideanSpace ℝ (Fin 3)) :=
    {x | x ∈ S.link.toLink.complement ∧ ∀ j (p : ℝ × ℂ), ‖p.2‖ < 1 / 8 → S.tube j p ≠ x}
  have hK : ∀ j t (z : ℂ), ‖z‖ = 1 / 8 → S.tube j (t, z) ∈ K := fun j t z hz =>
    ⟨mem_complement_of_tube hτ j t (norm_pos_iff.1 (by rw [hz]; norm_num)), fun k q hq e => by
      rw [(hτ.eq_imp k j _ _ e).2.1, hz] at hq
      exact lt_irrefl _ hq⟩
  have hl : tubeBoundary hτ i c (1 / 8) ∈ chainsWithin K 1 :=
    add_mem (chainsWithin_mono (range_subset_iff.2 fun t => hK i t _ (by
        rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num)])) (curveEdge_mem _))
      (sum_mem fun j _ => zsmul_mem (chainsWithin_mono (range_subset_iff.2 fun t => hK j 0 _ (by
        rw [norm_mul, unitPoint, Circle.norm_coe, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (by norm_num)])) (curveEdge_mem _)) _)
  obtain ⟨z, hz⟩ := exists_pushChain_eq hl
  let incl : C(↥K, ↥S.link.toLink.complement) :=
    ⟨fun x => ⟨x.1, x.2.1⟩, continuous_subtype_val.subtype_mk _⟩
  rw [← pushChain_singularBoundary, singularBoundary_chainRestriction hSc, hb, ← hz,
    show subtypeInclusion K = (subtypeInclusion S.link.toLink.complement).comp incl from rfl,
    pushChain_comp, chainRestriction_pushChain, ← pushChain_comp, ← pushChain_comp]
  exact congrArg (fun f => pushChain f 1 z) (ContinuousMap.ext fun x => hFid _ x.2.2)

end SpaceReading

end Knot.Tube
