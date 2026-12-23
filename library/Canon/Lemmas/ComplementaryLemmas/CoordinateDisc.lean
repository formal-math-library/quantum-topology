/-
The boundaries of coordinate discs of the plane and round circles.
-/
import Canon.Lemmas.Links2.PuncturedPlane.Circles
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# The boundaries of coordinate discs of the plane

The boundary of the closed unit disc of a holomorphic coordinate of the plane is freely homotopic to
a small round circle about the centre of the disc, run counterclockwise, and the homotopy misses any
given finite set of points of which only the centre lies in the disc.

## Main definitions

* `ComplementaryLemmas.CoordinateDisc.round c hw`: the coordinate whose closed unit disc is the round disc
  about `c` with `c + w` on its boundary.

## Main results

* `ComplementaryLemmas.CoordinateDisc.exists_homotopic_circle`
-/

open Metric Set Topology
open scoped Manifold ContDiff

namespace ComplementaryLemmas.CoordinateDisc

/-- The inverse of a holomorphic coordinate of the plane has at `0` a derivative that is not
zero. -/
theorem exists_hasDerivAt_symm {e : OpenPartialHomeomorph ℂ ℂ}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω ℂ) (h0 : (0 : ℂ) ∈ e.target) :
    ∃ a : ℂ, a ≠ 0 ∧ HasDerivAt e.symm a 0 := by
  have h1 : DifferentiableAt ℂ e.symm 0 :=
    ((contMDiffOn_iff_contDiffOn.1 (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffAt
      (e.open_target.mem_nhds h0)).differentiableAt (by simp)
  have h2 : DifferentiableAt ℂ e (e.symm 0) :=
    ((contMDiffOn_iff_contDiffOn.1 (contMDiffOn_of_mem_maximalAtlas he)).contDiffAt
      (e.open_source.mem_nhds (e.map_target h0))).differentiableAt (by simp)
  refine ⟨deriv e.symm 0, fun ha => ?_, h1.hasDerivAt⟩
  have h3 := h2.hasDerivAt.comp (0 : ℂ) h1.hasDerivAt
  rw [ha, mul_zero] at h3
  have h4 : HasDerivAt (e ∘ e.symm) 1 0 := (hasDerivAt_id (0 : ℂ)).congr_of_eventuallyEq (by
    filter_upwards [e.open_target.mem_nhds h0] with z hz
    exact e.right_inv hz)
  exact zero_ne_one (h3.unique h4)

variable {V : Set ℂ} {f : ℂ → ℂ}

/-- The boundary of a disc may be shrunk. -/
theorem homotopic_shrink (hf : ContinuousOn f (closedBall 0 1))
    (hdisc : ∀ z ∈ closedBall (0 : ℂ) 1, f z ∈ V → z = 0) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    {γ γ₁ : C(Circle, ↥Vᶜ)} (hγ : ∀ z, (γ z : ℂ) = f z) (hγ₁ : ∀ z, (γ₁ z : ℂ) = f (t * z)) :
    γ.Homotopic γ₁ := by
  have hmem : ∀ (s : unitInterval) (z : Circle),
      (((1 - s) + s * t : ℝ) : ℂ) * z ∈ closedBall (0 : ℂ) 1 ∧ (((1 - s) + s * t : ℝ) : ℂ) * z ≠ 0 :=
    fun s z => by
      have hs0 := s.2.1
      have hs1 := s.2.2
      have h1 : 0 < (1 - (s : ℝ)) + s * t := by
        rcases hs0.eq_or_lt with h | h
        · rw [← h]; norm_num
        · nlinarith [mul_pos h ht0]
      have h2 : (1 - (s : ℝ)) + s * t ≤ 1 := by nlinarith
      refine ⟨?_, mul_ne_zero (by exact_mod_cast h1.ne') z.coe_ne_zero⟩
      rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg h1.le]
      exact h2
  let u : unitInterval × Circle → ℂ := fun q => (((1 - (q.1 : ℝ)) + q.1 * t : ℝ) : ℂ) * q.2
  have hu : Continuous u := by fun_prop
  have hfu : Continuous (f ∘ u) := hf.comp_continuous hu fun q => (hmem q.1 q.2).1
  exact ⟨{
    toFun := fun q => ⟨(f ∘ u) q, fun hv => (hmem q.1 q.2).2 (hdisc _ (hmem q.1 q.2).1 hv)⟩
    continuous_toFun := hfu.subtype_mk _
    map_zero_left := fun z => Subtype.ext (by simp [hγ, u])
    map_one_left := fun z => Subtype.ext (by simp [hγ₁, u]) }⟩

/-- A closed curve which stays close to a round circle is freely homotopic to it. -/
theorem homotopic_of_norm_sub_lt {p w : ℂ} (hV : ∀ v ∈ V, dist v p < 2 * ‖w‖ → v = p)
    {γ₁ γ₂ : C(Circle, ↥Vᶜ)} (h : ∀ z, ‖(γ₁ z : ℂ) - (γ₂ z : ℂ)‖ < ‖w‖)
    (hγ₂ : ∀ z, (γ₂ z : ℂ) = p + z * w) : γ₁.Homotopic γ₂ := by
  have hmem : ∀ (s : unitInterval) (z : Circle),
      (γ₂ z : ℂ) + (1 - (s : ℝ) : ℝ) * ((γ₁ z : ℂ) - γ₂ z) ∈ Vᶜ := fun s z hv => by
    have hs0 := s.2.1
    have hs1 := s.2.2
    have h2 : ‖((1 - (s : ℝ) : ℝ) : ℂ) * ((γ₁ z : ℂ) - γ₂ z)‖ < ‖w‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith)).trans_lt (h z)
    have h1 : ‖(z : ℂ) * w‖ = ‖w‖ := by rw [norm_mul, Circle.norm_coe, one_mul]
    have hd : dist ((γ₂ z : ℂ) + (1 - (s : ℝ) : ℝ) * ((γ₁ z : ℂ) - γ₂ z)) p < 2 * ‖w‖ := by
      rw [hγ₂ z, dist_eq_norm, add_assoc, add_sub_cancel_left, ← hγ₂ z]
      refine (norm_add_le _ _).trans_lt ?_
      linarith
    have heq := hV _ hv hd
    rw [hγ₂ z, add_assoc, add_eq_left, ← hγ₂ z, add_eq_zero_iff_eq_neg] at heq
    have h4 := congrArg norm heq
    rw [norm_neg, h1] at h4
    exact h2.ne h4.symm
  exact ⟨{
    toFun := fun q => ⟨_, hmem q.1 q.2⟩
    continuous_toFun := by
      have h₁ : Continuous fun q : unitInterval × Circle => (γ₁ q.2 : ℂ) := by fun_prop
      have h₂ : Continuous fun q : unitInterval × Circle => (γ₂ q.2 : ℂ) := by fun_prop
      exact Continuous.subtype_mk (by fun_prop) _
    map_zero_left := fun z => Subtype.ext (by simp)
    map_one_left := fun z => Subtype.ext (by simp) }⟩

/-- The boundary of the closed unit disc of a holomorphic coordinate of the plane is freely
homotopic to a small round circle about the centre of the disc, run counterclockwise, in the plane
without a finite set `V` of which only the centre lies in the disc. -/
theorem exists_homotopic_circle (hV : V.Finite) {e : OpenPartialHomeomorph ℂ ℂ}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω ℂ) (hball : closedBall 0 1 ⊆ e.target)
    (h0 : e.symm 0 ∈ V) (hdisc : ∀ z ∈ closedBall (0 : ℂ) 1, e.symm z ∈ V → z = 0)
    {γ : C(Circle, ↥Vᶜ)} (hγ : ∀ z, (γ z : ℂ) = e.symm z) :
    ∃ (r : ℝ) (γ' : C(Circle, ↥Vᶜ)), closedBall (e.symm 0) r ∩ V = {e.symm 0} ∧
      (∀ z, (γ' z : ℂ) = e.symm 0 + r * z) ∧ γ.Homotopic γ' := by
  obtain ⟨a, ha, hd⟩ := exists_hasDerivAt_symm he (hball (mem_closedBall_self zero_le_one))
  have hcont : ContinuousOn e.symm (closedBall 0 1) := e.symm.continuousOn.mono hball
  generalize hp : e.symm 0 = p at h0 ⊢
  have hna : 0 < ‖a‖ := norm_pos_iff.2 ha
  obtain ⟨δ, hδ, hδV⟩ : ∃ δ > 0, ∀ v ∈ V, dist v p < δ → v = p := by
    have hfin : (V \ {p}).Finite := hV.subset sdiff_subset
    obtain ⟨δ, hδ, h⟩ := Metric.isOpen_iff.1 hfin.isClosed.isOpen_compl p (by simp)
    exact ⟨δ, hδ, fun v hv hvp => by_contra fun hne => h (mem_ball.2 hvp) ⟨hv, hne⟩⟩
  obtain ⟨ε, hε, hlin⟩ : ∃ ε > 0, ∀ z : ℂ, ‖z‖ < ε → ‖e.symm z - p - a * z‖ ≤ ‖a‖ / 2 * ‖z‖ := by
    have := (hasDerivAt_iff_isLittleO_nhds_zero.1 hd).def (half_pos hna)
    obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 this
    exact ⟨ε, hε, fun z hz => by simpa [mul_comm, hp] using h (by simpa using hz)⟩
  obtain ⟨t, ht0, ht1, htε, htδ⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ t < ε ∧ 2 * (t * ‖a‖) < δ := by
    refine ⟨min 1 (min (ε / 2) (δ / (4 * ‖a‖))), by positivity, min_le_left _ _, ?_, ?_⟩
    · exact ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hε)
    · calc 2 * (min 1 (min (ε / 2) (δ / (4 * ‖a‖))) * ‖a‖) ≤ 2 * ((δ / (4 * ‖a‖)) * ‖a‖) := by
            gcongr
            exact (min_le_right _ _).trans (min_le_right _ _)
        _ = δ / 2 := by field_simp; ring
        _ < δ := half_lt_self hδ
  have hnorm : ∀ z : Circle, ‖(t : ℂ) * z‖ = t := fun z => by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg ht0.le]
  have hw : ‖(t : ℂ) * a‖ = t * ‖a‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le]
  have hr : 0 < t * ‖a‖ := mul_pos ht0 hna
  have hball' : ∀ z : Circle, (t : ℂ) * z ∈ closedBall (0 : ℂ) 1 := fun z => by
    rw [mem_closedBall_zero_iff, hnorm]
    exact ht1
  have hcircle : ∀ (w : ℂ), ‖w‖ = t * ‖a‖ → ∀ z : Circle, p + z * w ∉ V := fun w hw z hv => by
    have h1 : ‖(z : ℂ) * w‖ = t * ‖a‖ := by rw [norm_mul, Circle.norm_coe, one_mul, hw]
    have h := hδV _ hv (by rw [dist_eq_norm, add_sub_cancel_left, h1]; linarith)
    rw [add_eq_left] at h
    rw [h, norm_zero] at h1
    exact hr.ne h1
  have hr' : ‖((t * ‖a‖ : ℝ) : ℂ)‖ = t * ‖a‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg hr.le]
  let γ₁ : C(Circle, ↥Vᶜ) := ⟨fun z => ⟨e.symm (t * z), fun hv =>
      mul_ne_zero (by exact_mod_cast ht0.ne') z.coe_ne_zero (hdisc _ (hball' z) hv)⟩,
    Continuous.subtype_mk (hcont.comp_continuous (by fun_prop) hball') _⟩
  let γ₂ : C(Circle, ↥Vᶜ) := ⟨fun z => ⟨p + z * (t * a), hcircle _ hw z⟩, by fun_prop⟩
  let γ₃ : C(Circle, ↥Vᶜ) := ⟨fun z => ⟨p + z * (t * ‖a‖ : ℝ), hcircle _ hr' z⟩, by fun_prop⟩
  have e₁ : γ.Homotopic γ₁ := homotopic_shrink hcont hdisc ht0 ht1 hγ fun _ => rfl
  have e₂ : γ₁.Homotopic γ₂ := by
    refine homotopic_of_norm_sub_lt (p := p) (w := t * a) (fun v hv h => hδV v hv ?_) (fun z => ?_)
      fun _ => rfl
    · rw [hw] at h
      exact h.trans htδ
    · have h := hlin (t * z) ((hnorm z).trans_lt htε)
      rw [hnorm] at h
      have h' : (γ₁ z : ℂ) - (γ₂ z : ℂ) = e.symm (t * z) - p - a * (t * z) := by
        simp only [γ₁, γ₂, ContinuousMap.coe_mk]
        ring
      rw [h', hw]
      nlinarith
  have e₃ : γ₂.Homotopic γ₃ := by
    refine Published2.PuncturedPlane.homotopic_of_concentric (z₀ := p) (w₀ := t * a)
      (w₁ := (t * ‖a‖ : ℝ)) (mul_ne_zero (by exact_mod_cast ht0.ne') ha) (by exact_mod_cast hr.ne')
      (fun v hv hd => ?_) (fun _ => rfl) fun _ => rfl
    rw [hw, hr', uIcc_self, mem_singleton_iff] at hd
    have := hδV v hv (by rw [hd]; linarith)
    rw [this, dist_self] at hd
    exact hr.ne hd
  refine ⟨t * ‖a‖, γ₃, ?_, fun z => congrArg (p + ·) (mul_comm _ _), e₁.trans (e₂.trans e₃)⟩
  ext v
  constructor
  · exact fun ⟨h, hv⟩ => hδV v hv ((mem_closedBall.1 h).trans_lt (by linarith))
  · rintro rfl
    exact ⟨mem_closedBall_self hr.le, h0⟩

/-- The holomorphic coordinate of the plane whose inverse is `z ↦ c + z w`; its closed unit disc is
the round disc about `c` of radius `‖w‖`. -/
noncomputable def round (c : ℂ) {w : ℂ} (hw : w ≠ 0) : OpenPartialHomeomorph ℂ ℂ :=
  ((Homeomorph.mulRight₀ w hw).trans (Homeomorph.addLeft c)).symm.toOpenPartialHomeomorph

theorem round_symm (c : ℂ) {w : ℂ} (hw : w ≠ 0) (z : ℂ) : (round c hw).symm z = c + z * w := rfl

/-- The coordinate is holomorphic. -/
theorem round_mem_maximalAtlas (c : ℂ) {w : ℂ} (hw : w ≠ 0) :
    round c hw ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω ℂ := by
  refine StructureGroupoid.mem_maximalAtlas_of_mem_groupoid _ ?_
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
  simp only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    Set.range_id, Set.preimage_id_eq, Set.inter_univ, Function.id_comp, Function.comp_id]
  have h : (round c hw : ℂ → ℂ) = fun z => (-c + z) * w⁻¹ := rfl
  have h' : ((round c hw).symm : ℂ → ℂ) = fun z => c + z * w := rfl
  rw [h, h']
  exact ⟨(by fun_prop : ContDiff ℂ ω fun z : ℂ => (-c + z) * w⁻¹).contDiffOn,
    (by fun_prop : ContDiff ℂ ω fun z : ℂ => c + z * w).contDiffOn⟩

/-- The closed unit disc of the coordinate is a round disc. -/
theorem image_round (c : ℂ) {w : ℂ} (hw : w ≠ 0) :
    (round c hw).symm '' closedBall 0 1 = closedBall c ‖w‖ := by
  ext z
  simp only [mem_image, round_symm, mem_closedBall, dist_eq_norm, sub_zero]
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [add_sub_cancel_left, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hu
  · intro h
    refine ⟨(z - c) / w, ?_, by field_simp; ring⟩
    rw [norm_div]
    exact div_le_one_of_le₀ h (norm_nonneg _)

end ComplementaryLemmas.CoordinateDisc
