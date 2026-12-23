/-
The boundary of a cone as the sphere of the plane of its bottom.
-/
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.ArchWindow
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# The plane of a cone

With thousandths for unit, the plane of the bottom of a cone covers its whole boundary but the
apex, which is the point at infinity: the bottom keeps its place and the rest is inverted onto
the side of the cone.

## Main definitions

* `Canon.CraneYetter.planeCone`, `coneCoord`: the coordinates;
* `Canon.CraneYetter.coneSphere`: the boundary as a sphere;
* `Canon.CraneYetter.planeLift`: a homeomorphism of the plane on the boundary.

## Main results

* `Canon.CraneYetter.continuous_planeLift`: families that keep infinity apart lift to families.
-/

open Set Function Filter Topology OnePoint

noncomputable section

namespace Canon.CraneYetter

private abbrev Shell : Type := ↥(coneBoundaryModel false)

/-- The scale at a point of the plane: `1` on the bottom. -/
def planeScale (w : ℂ) : ℝ := max 1 (2 / 75 * ‖w‖)

/-- The point of the boundary of the cone at a point of the plane, in thousandths. -/
def planeCone (w : ℂ) : ℂ × ℝ :=
  ((1 / (75 * planeScale w ^ 2) : ℝ) • w, -1 / 2 - 1 / (2 * planeScale w))

/-- The point of the plane under a point of the boundary other than the apex. -/
def coneCoord (x : ℂ × ℝ) : ℂ := (75 * ((-2 * x.2 - 1)⁻¹) ^ 2 : ℝ) • x.1

/-- The apex. -/
def coneTip : ℂ × ℝ := (0, -1 / 2)

theorem one_le_planeScale (w : ℂ) : 1 ≤ planeScale w := le_max_left _ _

theorem planeScale_pos (w : ℂ) : 0 < planeScale w := one_pos.trans_le (one_le_planeScale w)

theorem planeScale_of_le {w : ℂ} (h : ‖w‖ ≤ 75 / 2) : planeScale w = 1 :=
  max_eq_left (by linarith)

theorem planeScale_of_ge {w : ℂ} (h : 75 / 2 ≤ ‖w‖) : planeScale w = 2 / 75 * ‖w‖ :=
  max_eq_right (by linarith)

/-- On the bottom the coordinates are scaled. -/
theorem planeCone_of_le {w : ℂ} (h : ‖w‖ ≤ 75 / 2) : planeCone w = (w / 75, -1) := by
  refine Prod.ext ?_ ?_
  · simp [planeCone, planeScale_of_le h, Complex.real_smul]; ring
  · simp [planeCone, planeScale_of_le h]; norm_num

theorem norm_planeCone_fst (w : ℂ) : ‖(planeCone w).1‖ = ‖w‖ / (75 * planeScale w ^ 2) := by
  rw [planeCone, norm_smul, Real.norm_eq_abs,
    abs_of_pos (div_pos one_pos (mul_pos (by norm_num) (pow_pos (planeScale_pos w) 2)))]
  ring

theorem planeCone_mem (w : ℂ) : planeCone w ∈ coneBoundaryModel false := by
  simp only [coneBoundaryModel, sideSign, cond_false, mem_ofPred_eq, norm_planeCone_fst]
  show _ ≤ -1 * (-1 / 2 - 1 / (2 * planeScale w)) - 1 / 2 ∧
    -1 * (-1 / 2 - 1 / (2 * planeScale w)) ≤ 1 ∧ (_ = _ ∨ _ = (1 : ℝ))
  rcases le_total ‖w‖ (75 / 2) with h | h
  · rw [planeScale_of_le h]
    exact ⟨by linarith, by norm_num, .inr (by rw [planeCone, planeScale_of_le h]; norm_num)⟩
  · have hp : 0 < ‖w‖ := by linarith
    have e : ‖w‖ / (75 * planeScale w ^ 2) = 1 / (2 * planeScale w) := by
      rw [planeScale_of_ge h]
      field_simp
    rw [e]
    have : 1 / (2 * planeScale w) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith [planeScale_pos w]) two_pos]
      linarith [one_le_planeScale w]
    exact ⟨by linarith, by linarith, .inl (by rw [planeCone]; ring)⟩

theorem planeCone_snd_lt (w : ℂ) : (planeCone w).2 < -1 / 2 := by
  have := planeScale_pos w
  have : 0 < 1 / (2 * planeScale w) := by positivity
  simp only [planeCone]
  linarith

theorem coneCoord_planeCone (w : ℂ) : coneCoord (planeCone w) = w := by
  have := planeScale_pos w
  rw [coneCoord, planeCone, smul_smul]
  convert one_smul ℝ w
  field_simp
  ring

theorem planeCone_coneCoord {x : ℂ × ℝ} (hx : x ∈ coneBoundaryModel false) (h : x ≠ coneTip) :
    planeCone (coneCoord x) = x := by
  simp only [coneBoundaryModel, sideSign, cond_false, mem_ofPred_eq] at hx
  obtain ⟨h1, h2, h3⟩ := hx
  have hh : 0 < -2 * x.2 - 1 := by
    by_contra! hle
    have hn : ‖x.1‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
    rcases h3 with h3 | h3
    · exact h (Prod.ext (norm_eq_zero.1 hn) (by simp only [coneTip]; linarith))
    · linarith [norm_nonneg x.1]
  set m := (-2 * x.2 - 1)⁻¹ with hm
  have hm0 : 0 < m := inv_pos.2 hh
  have hm1 : 1 ≤ m := (one_le_inv₀ hh).2 (by linarith)
  have hscale : planeScale (coneCoord x) = m := by
    rw [planeScale, coneCoord, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), ← hm]
    rcases h3 with h3 | h3
    · rw [h3, show (2 / 75 : ℝ) * (75 * m ^ 2 * (-1 * x.2 - 1 / 2)) = m ^ 2 * m⁻¹ by
        rw [hm, inv_inv]; ring, pow_two, mul_assoc, mul_inv_cancel₀ hm0.ne', mul_one]
      exact max_eq_right hm1
    · have e : m = 1 := by rw [hm, show -2 * x.2 - 1 = (1 : ℝ) by linarith, inv_one]
      rw [e, max_eq_left]
      nlinarith
  refine Prod.ext ?_ ?_
  · show (1 / (75 * planeScale (coneCoord x) ^ 2) : ℝ) • coneCoord x = x.1
    rw [hscale, coneCoord, ← hm, smul_smul]
    convert one_smul ℝ x.1
    field_simp
  · show -1 / 2 - 1 / (2 * planeScale (coneCoord x)) = x.2
    rw [hscale, hm]
    field_simp
    ring

theorem coneTip_mem : coneTip ∈ coneBoundaryModel false := by
  simp only [coneBoundaryModel, coneTip, sideSign, cond_false, mem_ofPred_eq, norm_zero]
  norm_num

theorem continuous_planeCone : Continuous planeCone := by
  have hs : Continuous planeScale := by unfold planeScale; fun_prop
  have h0 : ∀ w, planeScale w ≠ 0 := fun w => (planeScale_pos w).ne'
  unfold planeCone
  fun_prop (disch := intro w; simpa using h0 w)

theorem tendsto_planeCone : Tendsto planeCone (cocompact ℂ) (𝓝 coneTip) := by
  have hs : Tendsto (fun w => 1 / (2 * planeScale w)) (cocompact ℂ) (𝓝 0) := by
    refine tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop two_pos ?_)
    exact tendsto_atTop_mono (fun w => le_max_right _ _)
      ((tendsto_norm_cocompact_atTop).const_mul_atTop (by norm_num))
  refine Tendsto.prodMk_nhds (tendsto_zero_iff_norm_tendsto_zero.2 ?_)
    (by simpa using hs.const_sub (-1 / 2 : ℝ))
  refine squeeze_zero (fun w => norm_nonneg _) (fun w => ?_) hs
  have h := planeCone_mem w
  simp only [coneBoundaryModel, sideSign, cond_false, mem_ofPred_eq] at h
  have e : (planeCone w).2 = -1 / 2 - 1 / (2 * planeScale w) := rfl
  show ‖(planeCone w).1‖ ≤ _
  linarith [h.1]

/-- A point of the plane, or the apex. -/
def sphereCone : OnePoint ℂ → Shell
  | ∞ => ⟨coneTip, coneTip_mem⟩
  | (w : ℂ) => ⟨planeCone w, planeCone_mem w⟩

theorem bijective_sphereCone : Bijective sphereCone := by
  have hne : ∀ w, planeCone w ≠ coneTip := fun w e => by
    have := planeCone_snd_lt w
    rw [e, coneTip] at this
    exact lt_irrefl _ this
  refine ⟨fun a b e => ?_, fun x => ?_⟩
  · have e' := congrArg Subtype.val e
    induction a using OnePoint.rec <;> induction b using OnePoint.rec
    · rfl
    · exact (hne _ e'.symm).elim
    · exact (hne _ e').elim
    · rename_i u v
      rw [← coneCoord_planeCone u, ← coneCoord_planeCone v]
      exact congrArg (fun p => ((coneCoord p : ℂ) : OnePoint ℂ)) e'
  · rcases eq_or_ne (x : ℂ × ℝ) coneTip with h | h
    · exact ⟨∞, Subtype.ext h.symm⟩
    · exact ⟨((coneCoord (x : ℂ × ℝ) : ℂ) : OnePoint ℂ),
        Subtype.ext (planeCone_coneCoord x.2 h)⟩

theorem continuous_sphereCone : Continuous sphereCone := by
  refine continuous_induced_rng.2 ((OnePoint.continuous_iff _).2 ⟨?_, continuous_planeCone⟩)
  rw [coclosedCompact_eq_cocompact]
  exact tendsto_planeCone

/-- **The boundary of the cone as a sphere.** -/
def coneSphere : OnePoint ℂ ≃ₜ Shell :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ bijective_sphereCone)
    continuous_sphereCone

theorem coneSphere_infty : (coneSphere ∞ : ℂ × ℝ) = coneTip := rfl

/-- A homeomorphism of the plane on the boundary of the cone, fixing the apex. -/
def planeLift (g : ℂ ≃ₜ ℂ) : Shell ≃ₜ Shell :=
  coneSphere.symm.trans (g.onePointCongr.trans coneSphere)

theorem planeLift_coe (g : ℂ ≃ₜ ℂ) (w : ℂ) :
    planeLift g (coneSphere (w : OnePoint ℂ)) = coneSphere (g w : OnePoint ℂ) := by
  show coneSphere (g.onePointCongr (coneSphere.symm (coneSphere (w : OnePoint ℂ)))) = _
  rw [coneSphere.symm_apply_apply]
  rfl

theorem planeLift_infty (g : ℂ ≃ₜ ℂ) : planeLift g (coneSphere ∞) = coneSphere ∞ := by
  show coneSphere (g.onePointCongr (coneSphere.symm (coneSphere ∞))) = _
  rw [coneSphere.symm_apply_apply]
  rfl

theorem planeLift_one : planeLift 1 = 1 := by
  ext1 x
  obtain ⟨p, rfl⟩ := coneSphere.surjective x
  induction p using OnePoint.rec
  · exact planeLift_infty 1
  · exact planeLift_coe 1 _

theorem planeLift_mul (g h : ℂ ≃ₜ ℂ) : planeLift (g * h) = planeLift g * planeLift h := by
  ext1 x
  obtain ⟨p, rfl⟩ := coneSphere.surjective x
  induction p using OnePoint.rec
  · simp only [Homeomorph.mul_apply, planeLift_infty]
  · simp only [Homeomorph.mul_apply, planeLift_coe]

theorem planeLift_inv (g : ℂ ≃ₜ ℂ) : planeLift g⁻¹ = (planeLift g)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← planeLift_mul, inv_mul_cancel, planeLift_one]

/-- A family that brings no point much nearer to the origin lifts to a family. -/
theorem continuous_planeLift {T : Type*} [TopologicalSpace T] {g : T → ℂ ≃ₜ ℂ}
    (hg : Continuous fun q : T × ℂ => g q.1 q.2) {C : ℝ} (hC : ∀ t w, ‖w‖ ≤ ‖g t w‖ + C) :
    Continuous fun q : T × Shell => planeLift (g q.1) q.2 := by
  suffices h : Continuous fun q : T × OnePoint ℂ => OnePoint.map (fun z => g q.1 z) q.2 from
    coneSphere.continuous.comp
      (h.comp (continuous_fst.prodMk (coneSphere.symm.continuous.comp continuous_snd)))
  refine continuous_iff_continuousAt.2 fun q => ?_
  obtain ⟨t₀, x⟩ := q
  induction x using OnePoint.rec with
  | coe z =>
    exact ((IsOpenEmbedding.id.prodMap isOpenEmbedding_coe).continuousAt_iff (x := (t₀, z))).1
      (OnePoint.continuous_coe.comp hg).continuousAt
  | infty =>
    refine (hasBasis_nhds_infty.tendsto_right_iff).2 fun s hs => ?_
    obtain ⟨R, hR⟩ := hs.2.isBounded.subset_closedBall (0 : ℂ)
    have hV : ((↑) '' (Metric.closedBall (0 : ℂ) (R + C))ᶜ ∪ {∞} : Set (OnePoint ℂ)) ∈ 𝓝 ∞ :=
      hasBasis_nhds_infty.mem_of_mem ⟨Metric.isClosed_closedBall, isCompact_closedBall _ _⟩
    refine Filter.Eventually.mono
      ((continuous_snd (X := T) (Y := OnePoint ℂ)).tendsto (t₀, ∞) hV) fun q hq => ?_
    obtain ⟨t, y⟩ := q
    induction y using OnePoint.rec with
    | infty => exact .inr rfl
    | coe z =>
      refine .inl ⟨g t z, fun hz => ?_, rfl⟩
      rcases hq with ⟨u, hu, e⟩ | hq
      · rw [OnePoint.coe_injective e] at hu
        have h1 := hR hz
        simp only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hu h1
        linarith [hC t z]
      · exact OnePoint.coe_ne_infty z hq

end Canon.CraneYetter

end
