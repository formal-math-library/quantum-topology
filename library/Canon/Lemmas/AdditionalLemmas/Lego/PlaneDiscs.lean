/-
Homeomorphisms of the plane and the outer circle of the model.
-/
import Canon.Lemmas.BordismPresentation.GenusZero.ModelHomeo
import Canon.Lemmas.BordismPresentation.GenusZero.TreeGeometry

/-!
# The outer circle

A homeomorphism of the plane which carries the open model into a disc carries the disc of the model
into it, so homeomorphisms which agree on the model as a set agree on its outer circle as a set.

## Main results

* `AdditionalLemmas.Lego.mapsTo_ball`, `AdditionalLemmas.Lego.image_sphere_eq`: discs and circles.
* `AdditionalLemmas.Lego.image_ne_root`: the part next to the outer circle.
-/

open Metric Set BordismPresentation.GenusZero

namespace AdditionalLemmas.Lego

variable {m : ℕ} {e e' : ℂ ≃ₜ ℂ} {R : ℝ}

/-- **Discs.**  If the model with its holes goes into a disc, then the holes do, too. -/
theorem mapsTo_ball (hm : 2 ≤ m) (hR : 0 < R) (he : MapsTo e (modelRegion m) (ball 0 R)) :
    MapsTo e (ball 0 (nodeRadius m)) (ball 0 R) := by
  intro z hz
  by_contra h
  rw [mem_ball_zero_iff] at hz
  rw [mem_ball_zero_iff, not_lt] at h
  set L : Set ℂ := (fun r : ℝ => e.symm (r * e z)) '' Ici 1 with hL
  have hout : ∀ w ∈ L, w ∉ modelRegion m := by
    rintro _ ⟨r, hr, rfl⟩ hw
    have h1 := mem_ball_zero_iff.1 (he hw)
    rw [e.apply_symm_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans hr)]
      at h1
    nlinarith [show (1 : ℝ) ≤ r from hr, norm_nonneg (e z)]
  have hin : ∀ w, w ∉ modelRegion m → ‖w‖ < nodeRadius m → ‖w‖ < m - 3 / 8 := fun w hw hw' => by
    rw [mem_modelRegion, not_and, not_forall] at hw
    obtain ⟨i, hi⟩ := hw hw'
    simp only [not_forall, not_lt] at hi
    obtain ⟨hi, hiw⟩ := hi
    have h1 := norm_holeCentre_le hi
    have h2 := norm_le_norm_add_norm_sub' w (holeCentre m i)
    linarith
  have hzL : z ∈ L := ⟨1, self_mem_Ici, by simp⟩
  have hsub : L ⊆ ball 0 (m - 3 / 8) := by
    refine IsPreconnected.subset_left_of_subset_union isOpen_ball
      (isOpen_lt continuous_const continuous_norm : IsOpen {w : ℂ | (m : ℝ) - 3 / 8 < ‖w‖})
      (disjoint_left.2 fun w hw hw' => ?_) (fun w hw => ?_) ⟨z, hzL, ?_⟩
      (isPreconnected_Ici.image _ (by fun_prop))
    · exact absurd (mem_ball_zero_iff.1 hw) (not_lt.2 (le_of_lt hw'))
    · by_cases h : ‖w‖ < nodeRadius m
      · exact .inl (mem_ball_zero_iff.2 (hin w (hout w hw) h))
      · refine .inr ?_
        have := sub_le_nodeRadius hm
        show (m : ℝ) - 3 / 8 < ‖w‖
        linarith
    · exact mem_ball_zero_iff.2 (hin z (hout z hzL) hz)
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : ℂ) (m - 3 / 8)).image e.continuous).isBounded.exists_norm_le
  have hez : 0 < ‖e z‖ := hR.trans_le h
  set r : ℝ := max 1 ((C + 1) / ‖e z‖) with hr
  have h1 : e.symm (r * e z) ∈ L := ⟨r, mem_Ici.2 (le_max_left _ _), rfl⟩
  have h2 := hC _ (mem_image_of_mem e (ball_subset_closedBall (hsub h1)))
  rw [e.apply_symm_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans
    (le_max_left _ _))] at h2
  have h3 : (C + 1) / ‖e z‖ * ‖e z‖ ≤ r * ‖e z‖ :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) hez.le
  rw [div_mul_cancel₀ _ hez.ne'] at h3
  linarith

/-- **Roots.**  The part of the model next to its outer circle comes from no bounded part of another
model. -/
theorem image_ne_root {k : ℕ} (hm : 2 ≤ m) (he : MapsTo e (modelRegion m) (ball 0 (nodeRadius k)))
    {A K : Set ℂ} (hK : IsCompact K) (hAK : A ⊆ K) (hKm : K ⊆ ball 0 (nodeRadius m)) {x : ℕ × ℕ × ℕ}
    (hp : 1 ≤ x.2.1) (hq : 1 ≤ x.2.2) (hx : x.1 = 0) (hk : x.2.1 + x.2.2 = k) :
    e '' A ≠ nodeRegion k x := by
  obtain ⟨s, p, q⟩ := x
  simp only at hp hq hx hk
  subst hx hk
  intro h
  have hR : 0 < nodeRadius (p + q) := nodeRadius_pos (by omega)
  set z : ℂ := ((nodeRadius (p + q) : ℝ) : ℂ) with hz
  have hzn : ‖z‖ = nodeRadius (p + q) := by rw [hz, Complex.norm_real, Real.norm_of_nonneg hR.le]
  have hzb (s' m' : ℕ) (h1 : 1 ≤ m') (h2 : m' < p + q) (h3 : s' + m' ≤ p + q) :
      z ∉ closedBall (nodeCentre (p + q) s' m') (nodeRadius m') := fun hz' => by
    have := closedBall_node_subset_ball (k := p + q) h1 h2 (Nat.zero_le s') (by omega) hz'
    rw [nodeCentre_self, mem_ball_zero_iff] at this
    exact this.ne hzn
  have hcl : z ∈ closure (nodeRegion (p + q) (0, p, q)) := by
    rw [nodeRegion, sdiff_eq, inter_comm]
    refine IsOpen.inter_closure (isClosed_closedBall.union isClosed_closedBall).isOpen_compl
      ⟨fun h => h.elim (hzb 0 p hp (by omega) (by omega)) (hzb (0 + p) q hq (by omega) (by omega)), ?_⟩
    simp only
    rw [nodeCentre_self, closure_ball _ hR.ne', mem_closedBall_zero_iff]
    exact hzn.le
  rw [← h] at hcl
  obtain ⟨w, hw, hwz⟩ := closure_minimal (image_mono hAK) (hK.image e.continuous).isClosed hcl
  have := mapsTo_ball hm hR he (hKm hw)
  rw [hwz, mem_ball_zero_iff] at this
  exact this.ne hzn

/-- **Circles.**  Homeomorphisms of the plane which carry the open model onto the same set carry
its outer circle onto the same circle. -/
theorem image_sphere_eq (hm : 2 ≤ m) (h : e '' modelRegion m = e' '' modelRegion m) :
    e '' sphere 0 (nodeRadius m) = e' '' sphere 0 (nodeRadius m) := by
  have hR : 0 < nodeRadius m := nodeRadius_pos (by omega)
  have key : ∀ {a b : ℂ ≃ₜ ℂ}, a '' modelRegion m = b '' modelRegion m →
      a '' ball 0 (nodeRadius m) ⊆ b '' ball 0 (nodeRadius m) := by
    rintro a b hab _ ⟨z, hz, rfl⟩
    refine ⟨b.symm (a z), mapsTo_ball (e := a.trans b.symm) hm hR (fun w hw => ?_) hz,
      b.apply_symm_apply _⟩
    obtain ⟨v, hv, hvw⟩ := hab.subset (mem_image_of_mem a hw)
    rw [Homeomorph.trans_apply, ← hvw, b.symm_apply_apply]
    exact mem_ball_zero_iff.2 (mem_modelRegion.1 hv).1
  have hb := (key h).antisymm (key h.symm)
  rw [← frontier_ball 0 hR.ne', e.image_frontier, e'.image_frontier, hb]

end AdditionalLemmas.Lego
