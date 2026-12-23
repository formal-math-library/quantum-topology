/-
Radial projection of the graph of a convex function.
-/
import Mathlib.Analysis.Convex.Gauge

/-!
# Radial projection of the graph of a convex function

The graph of a convex function that grows faster than linearly meets every ray from a point above it
exactly once, except the vertical ray. So radial projection carries the graph to the unit sphere
without a point, and this holds inside every union of rays.

## Main results

* `KirbySiebenmann.exists_homeomorph_of_graph_inter_cone`
-/

open Set Topology Bornology

namespace KirbySiebenmann

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup X]
  [NormedSpace ℝ X] {B Z : Set E}

/-- Radial projection from the boundary of a convex neighbourhood of the origin to the unit
sphere. -/
noncomputable def frontierInterHomeomorph (hB : Convex ℝ B) (h0 : B ∈ 𝓝 0)
    (hZ : ∀ u ∈ Z, ∀ t : ℝ, 0 < t → t • u ∈ Z) :
    {x // x ∈ frontier B ∧ x ∈ Z} ≃ₜ {u : {u // u ∈ Z ∧ ‖u‖ = 1} // gauge B u ≠ 0} where
  toFun x :=
    have h : gauge B x.1 = 1 := (gauge_eq_one_iff_mem_frontier hB h0).2 x.2.1
    have h' : 0 < ‖x.1‖ := norm_pos_iff.2 fun h' => by simp [h'] at h
    ⟨⟨‖x.1‖⁻¹ • x.1, hZ _ x.2.2 _ (inv_pos.2 h'), by simp [norm_smul, h'.ne']⟩, by
      simp [gauge_smul_of_nonneg, h, h'.ne']⟩
  invFun u := ⟨(gauge B u.1.1)⁻¹ • u.1.1, (gauge_eq_one_iff_mem_frontier hB h0).1 (by
      rw [gauge_smul_of_nonneg (inv_nonneg.2 (gauge_nonneg _)), smul_eq_mul,
        inv_mul_cancel₀ u.2]), hZ _ u.1.2.1 _ (inv_pos.2 ((gauge_nonneg _).lt_of_ne' u.2))⟩
  left_inv x := by
    have h : gauge B x.1 = 1 := (gauge_eq_one_iff_mem_frontier hB h0).2 x.2.1
    have h' : 0 < ‖x.1‖ := norm_pos_iff.2 fun h' => by simp [h'] at h
    exact Subtype.ext (by simp [gauge_smul_of_nonneg, h, smul_smul, h'.ne'])
  right_inv u := by
    have h : 0 < gauge B u.1.1 := (gauge_nonneg _).lt_of_ne' u.2
    exact Subtype.ext (Subtype.ext (by
      simp [norm_smul, u.1.2.2, abs_of_pos h, smul_smul, h.ne']))
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    refine (continuous_subtype_val.norm.inv₀ fun x h => ?_).smul continuous_subtype_val
    have h' := (gauge_eq_one_iff_mem_frontier hB h0).2 x.2.1
    simp [norm_eq_zero.1 h] at h'
  continuous_invFun := by
    have h : Continuous (gauge B) := continuous_gauge hB h0
    refine Continuous.subtype_mk ?_ _
    exact ((h.comp (continuous_subtype_val.comp continuous_subtype_val)).inv₀ fun u => u.2).smul
      (continuous_subtype_val.comp continuous_subtype_val)

variable {s : X → ℝ} {e : (X × ℝ) ≃L[ℝ] E} {w : E}

/-- What lies above the graph of a convex function that grows faster than linearly contains the
vertical ray only. -/
theorem gauge_epigraph_eq_zero_iff (hB : Convex ℝ B) (h0 : B ∈ 𝓝 0)
    (hmem : ∀ u, u ∈ B ↔ s (e.symm (u - w)).1 < (e.symm (u - w)).2)
    (hgrow : ∀ C : ℝ, ∃ R : ℝ, ∀ x, R ≤ ‖x‖ → C * ‖x‖ ≤ s x) (u : E) :
    gauge B u = 0 ↔ ∃ t : ℝ, 0 ≤ t ∧ u = t • e (0, 1) := by
  have hw : s (-(e.symm w).1) < -(e.symm w).2 := by
    simpa [map_neg] using (hmem 0).1 (mem_of_mem_nhds h0)
  constructor
  · intro h
    have h1 (t : ℝ) (ht : 0 < t) :
        s (t • (e.symm u).1 - (e.symm w).1) < t * (e.symm u).2 - (e.symm w).2 := by
      have h2 : gauge B (t • u) < 1 := by simp [gauge_smul_of_nonneg ht.le, h]
      have h3 := (hmem _).1 (interior_subset ((gauge_lt_one_iff_mem_interior hB h0).1 h2))
      simpa [map_sub, map_smul] using h3
    generalize e.symm w = z at h1 hw
    have h2 : (e.symm u).1 = 0 := by
      by_contra hx
      have hx := norm_pos_iff.2 hx
      set a := ‖(e.symm u).1‖ with ha
      set b := (e.symm u).2 with hb
      obtain ⟨R, hR⟩ := hgrow ((|b| + 1) / a)
      set t : ℝ := max 1 (max ((R + ‖z.1‖) / a) ((|b| + 1) / a * ‖z.1‖ - z.2)) with ht
      have ht1 : 1 ≤ t := le_max_left _ _
      have ht2 : (R + ‖z.1‖) / a ≤ t := (le_max_left _ _).trans (le_max_right _ _)
      have ht3 : (|b| + 1) / a * ‖z.1‖ - z.2 ≤ t := (le_max_right _ _).trans (le_max_right _ _)
      have ht0 : 0 < t := zero_lt_one.trans_le ht1
      have h3 : t * a - ‖z.1‖ ≤ ‖t • (e.symm u).1 - z.1‖ := by
        have := norm_sub_norm_le (t • (e.symm u).1) z.1
        rwa [norm_smul, Real.norm_of_nonneg ht0.le] at this
      have h4 := hR _ ((by rw [div_le_iff₀ hx] at ht2; linarith : R ≤ t * a - ‖z.1‖).trans h3)
      have h5 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ (|b| + 1) / a)
      have h6 : (|b| + 1) / a * (t * a - ‖z.1‖) = (|b| + 1) * t - (|b| + 1) / a * ‖z.1‖ := by
        field_simp
      have h7 := h1 t ht0
      have h8 : t * b ≤ t * |b| := mul_le_mul_of_nonneg_left (le_abs_self b) ht0.le
      linarith
    refine ⟨(e.symm u).2, ?_, ?_⟩
    · by_contra hb
      have hb := neg_pos.2 (not_le.1 hb)
      simp only [h2, smul_zero, zero_sub] at h1
      have h3 := h1 (1 + |s (-z.1) + z.2| / -(e.symm u).2) (by positivity)
      have h4 : (1 + |s (-z.1) + z.2| / -(e.symm u).2) * (e.symm u).2 =
          (e.symm u).2 - |s (-z.1) + z.2| := by
        have := hb.ne'
        have : (e.symm u).2 ≠ 0 := fun h => this (by simp [h])
        field_simp
        ring
      have h5 := neg_abs_le (s (-z.1) + z.2)
      linarith
    · rw [← map_smul, ← e.symm_apply_eq]
      exact Prod.ext (by simp [h2]) (by simp)
  · rintro ⟨t, ht, rfl⟩
    rw [gauge_smul_of_nonneg ht, smul_eq_zero]
    refine .inr (le_antisymm (le_of_forall_pos_le_add fun r hr => ?_) (gauge_nonneg _))
    rw [zero_add]
    refine gauge_le_of_mem hr.le ((mem_smul_set_iff_inv_smul_mem₀ hr.ne' _ _).2 ((hmem _).2 ?_))
    have := inv_pos.2 hr
    simp only [map_sub, map_smul, e.symm_apply_apply, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst,
      Prod.smul_snd, smul_zero, zero_sub, smul_eq_mul, mul_one]
    linarith

/-- The graph of a convex function that grows faster than linearly, in a union of rays, is the part
of the unit sphere in it, without a point. -/
theorem exists_homeomorph_of_graph_inter_cone {M : Type*} [TopologicalSpace M]
    (hs : ConvexOn ℝ univ s) (hs' : Continuous s)
    (hgrow : ∀ C : ℝ, ∃ R : ℝ, ∀ x, R ≤ ‖x‖ → C * ‖x‖ ≤ s x)
    (hw : s (e.symm (-w)).1 < (e.symm (-w)).2)
    (hZ : ∀ u ∈ Z, ∀ t : ℝ, 0 < t → t • u ∈ Z) (he : e (0, 1) ∈ Z)
    (h : {u // u ∈ Z ∧ ‖u‖ = 1} ≃ₜ M) :
    ∃ y : M, Nonempty ({x // e (x, s x) + w ∈ Z} ≃ₜ ({y}ᶜ : Set M)) := by
  set B : Set E := {u | s (e.symm (u - w)).1 < (e.symm (u - w)).2} with hB'
  have hc : Continuous fun u => e.symm (u - w) := e.symm.continuous.comp (continuous_sub_right w)
  have hopen : IsOpen B := isOpen_lt (hs'.comp (continuous_fst.comp hc)) (continuous_snd.comp hc)
  have h0 : B ∈ 𝓝 0 := hopen.mem_nhds (by simpa [hB'] using hw)
  have hB : Convex ℝ B := fun u hu v hv a b ha hb hab => by
    have h1 : e.symm (a • u + b • v - w) = a • e.symm (u - w) + b • e.symm (v - w) := by
      rw [← map_smul, ← map_smul, ← map_add, smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab,
        one_smul]
    have h2 := hs.convex_strict_epigraph (x := e.symm (u - w)) ⟨mem_univ _, hu⟩
      (y := e.symm (v - w)) ⟨mem_univ _, hv⟩ ha hb hab
    rw [← h1] at h2
    exact h2.2
  have hf (u : E) : u ∈ frontier B ↔ s (e.symm (u - w)).1 = (e.symm (u - w)).2 := by
    refine ⟨fun hu => frontier_lt_subset_eq (hs'.comp (continuous_fst.comp hc))
      (continuous_snd.comp hc) hu, fun hu => hopen.frontier_eq ▸ ⟨?_, fun h => h.ne hu⟩⟩
    have h1 : Filter.Tendsto (fun r : ℝ => u + r • e (0, 1)) (𝓝[>] 0) (𝓝 u) := by
      have : Continuous fun r : ℝ => u + r • e (0, 1) := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto h1 (eventually_mem_nhdsWithin.mono fun r hr => ?_)
    have h2 : e.symm (u + r • e (0, 1) - w) = e.symm (u - w) + r • (0, 1) := by
      rw [add_sub_right_comm, map_add, map_smul, e.symm_apply_apply]
    show s (e.symm (u + r • e (0, 1) - w)).1 < (e.symm (u + r • e (0, 1) - w)).2
    rw [h2]
    simpa [-map_sub, hu] using hr
  have hg := gauge_epigraph_eq_zero_iff (e := e) hB h0 (fun _ => .rfl) hgrow
  let k : {x // e (x, s x) + w ∈ Z} ≃ₜ {u // u ∈ frontier B ∧ u ∈ Z} :=
    { toFun x := ⟨e (x, s x) + w, (hf _).2 (by simp), x.2⟩
      invFun u := ⟨(e.symm (u - w)).1, by
        rw [(hf _).1 u.2.1, Prod.mk.eta, e.apply_symm_apply, sub_add_cancel]
        exact u.2.2⟩
      left_inv x := Subtype.ext (by simp)
      right_inv u := Subtype.ext (by
        simp only [(hf _).1 u.2.1, Prod.mk.eta, e.apply_symm_apply, sub_add_cancel])
      continuous_toFun := by
        have : Continuous fun x => e (x, s x) + w := by fun_prop
        exact (this.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        exact (continuous_fst.comp hc).comp continuous_subtype_val }
  have hp : 0 < ‖e (0, 1)‖ := norm_pos_iff.2 (by simp)
  let z : {u // u ∈ Z ∧ ‖u‖ = 1} :=
    ⟨‖e (0, 1)‖⁻¹ • e (0, 1), hZ _ he _ (inv_pos.2 hp), by simp [norm_smul, hp.ne']⟩
  refine ⟨h z, ⟨(k.trans (frontierInterHomeomorph hB h0 hZ)).trans (h.subtype fun u => ?_)⟩⟩
  rw [mem_compl_iff, mem_singleton_iff, h.injective.eq_iff, not_iff_not, hg]
  refine ⟨fun ⟨t, ht, hu⟩ => Subtype.ext ?_, fun hu => ⟨_, (inv_pos.2 hp).le, congrArg _ hu⟩⟩
  have h1 := u.2.2
  rw [hu, norm_smul, Real.norm_of_nonneg ht] at h1
  exact hu.trans (congrArg (· • _) (eq_inv_of_mul_eq_one_left h1))

end KirbySiebenmann
