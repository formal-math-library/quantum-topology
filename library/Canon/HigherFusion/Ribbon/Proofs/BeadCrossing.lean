import Canon.HigherFusion.Ribbon.Proofs.BeadUpward

/-!
# Crossings read by any form positive on upward vectors

Near a point of a tangle two functions whose derivatives have positive product on the tangent
line grow or fall together.  So passing a middle upwards can be read by every linear form which
is positive on an upward vector, and it is the same condition after a change of coordinates.

## Main results

* `HigherFusion.Bead.eventually_mul_pos`: functions growing together along a tangle.
* `HigherFusion.Bead.IsPassingUp.eventually_of_pos`: crossings read by a form.
-/

open Set Filter Canon.Bordism HigherBord
open CobordismLow (totalSet)
open TangleGeneral TangleGeneral.Continuous
open TangleGeneral.Labels (PathSpace)
open scoped Topology unitInterval RealInnerProductSpace

noncomputable section

namespace HigherFusion.Bead

/-- Two functions whose derivatives have positive product on the tangent directions of a set at a
point grow or fall together near it on the set. -/
theorem eventually_mul_pos_of_tangentCone {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {U : Set E} {e : E} {h₁ h₂ : E → ℝ} {φ ψ : E →L[ℝ] ℝ}
    (h1 : HasFDerivAt h₁ φ e) (h2 : HasFDerivAt h₂ ψ e)
    (hpos : ∀ x ∈ tangentConeAt ℝ U e, x ≠ 0 → 0 < φ x * ψ x) :
    ∀ᶠ y in 𝓝[U] e, y ≠ e → 0 < (h₁ y - h₁ e) * (h₂ y - h₂ e) := by
  by_contra hnot
  rw [Filter.not_eventually] at hnot
  obtain ⟨y, hy, hbad⟩ := exists_seq_forall_of_frequently hnot
  obtain ⟨hy', hyU⟩ := tendsto_nhdsWithin_iff.1 hy
  have hne : ∀ n, y n ≠ e := fun n h ↦ hbad n fun h' ↦ absurd h h'
  have hle : ∀ n, (h₁ (y n) - h₁ e) * (h₂ (y n) - h₂ e) ≤ 0 :=
    fun n ↦ not_lt.1 fun h ↦ hbad n fun _ ↦ h
  let d : ℕ → E := fun n ↦ y n - e
  have hd0 : ∀ n, d n ≠ 0 := fun n h ↦ hne n (sub_eq_zero.1 h)
  have hmem : ∀ n, ‖d n‖⁻¹ • d n ∈ Metric.sphere (0 : E) 1 := fun n ↦
    mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (𝕜 := ℝ) (hd0 n))
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨x, hx, f, hf, hlim⟩ := (isCompact_sphere (0 : E) 1).tendsto_subseq hmem
  have hd : Tendsto (d ∘ f) atTop (𝓝 0) := by
    have h := ((hy'.comp hf.tendsto_atTop).sub_const e)
    rw [sub_self] at h
    exact h
  have hds : ∀ᶠ n in atTop, e + (d ∘ f) n ∈ U :=
    (hf.tendsto_atTop.eventually hyU).mono fun n hn ↦ by simpa [d] using hn
  have hxc : x ∈ tangentConeAt ℝ U e :=
    mem_tangentConeAt_of_seq atTop (fun n ↦ ‖d (f n)‖⁻¹) (d ∘ f) hd hds hlim
  have hl := fun {g : E → ℝ} {g' : E →L[ℝ] ℝ} (h : HasFDerivAt g g' e) ↦
    (h.hasFDerivWithinAt (s := U)).lim (c := fun n ↦ ‖d (f n)‖⁻¹) hd hds hlim
  have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hx
  refine (hpos x hxc hx0).not_ge (le_of_tendsto ((hl h1).mul (hl h2))
    (Eventually.of_forall fun n ↦ ?_))
  simp only [Function.comp_apply, d, add_sub_cancel, smul_eq_mul]
  rw [mul_mul_mul_comm]
  exact mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg _) (hle _)

/-- The middles form a closed set. -/
theorem isClosed_setOf_isMiddle (c : ℕ) : IsClosed ({x | IsMiddle c x} : Set ℝ) := by
  have h : ({x | IsMiddle c x} : Set ℝ) = (fun j : ℕ ↦ (j : ℝ) + 1 / 2) '' Iio c := by
    ext x
    exact ⟨fun ⟨j, hj, hx⟩ ↦ ⟨j, hj, hx.symm⟩, fun ⟨j, hj, hx⟩ ↦ ⟨j, hj, hx.symm⟩⟩
  rw [h]
  exact ((finite_Iio c).image _).isClosed

variable {S : Type} [TopologicalSpace S] {K : Fin (2 + 1) → ℕ} {c : ℕ} {P : Type}
  [TopologicalSpace P] {v : P → TangMember (beadPlane S) K}

/-- The tangent directions of the times of a tangle at a labelled point are multiples of an
upward vector. -/
theorem exists_smul_eq_of_mem_tangentCone (hv : IsTangFamily v) {s : P}
    {e : Canon.Bordism.Ambient (2 + 1)} {z : PathSpace (beadPlane S)}
    (hz : (v s).label e = some z) {w : TimeSpace} (hw : IsUpwardVector z.1.2 w) {x : TimeSpace}
    (hx : x ∈ tangentConeAt ℝ (toEuclid (2 + 1) '' (v s).base.union) (toEuclid (2 + 1) e)) :
    ∃ a : ℝ, a • w = x := by
  obtain ⟨u, -, huv⟩ := hv.exists_label
  have he : e ∈ (v s).base.union := hv.mem_union hz
  obtain ⟨hlab, hadm⟩ := huv ⟨(e, s), he⟩
  obtain rfl := Option.some_injective _ (hz.symm.trans hlab)
  have hmaps : MapsTo (ofEuclid (2 + 1)) (toEuclid (2 + 1) '' (v s).base.union)
      (v s).base.union := by
    rintro _ ⟨e', he', rfl⟩
    rwa [ofEuclid_toEuclid (hv.fst_eq_zero s e' he')]
  have hcone := mapsTo_tangentConeAt (ofEuclid (2 + 1)) hmaps (toEuclid (2 + 1) e) hx
  rw [ofEuclid_toEuclid (hv.fst_eq_zero s e he)] at hcone
  refine exists_smul_eq_of_plane_apply_eq_zero _ hw.ne_zero.2 hw.ne_zero.1
    (hadm.start_apply_eq_zero.2 ⟨_, Submodule.subset_span hcone, ?_⟩)
  exact toEuclid_ofEuclid x

/-- **Functions growing together along a tangle**: near a labelled point two functions of the
times whose derivatives have positive product on an upward vector. -/
theorem eventually_mul_pos (hv : IsTangFamily v) {s : P} {e : Canon.Bordism.Ambient (2 + 1)}
    {z : PathSpace (beadPlane S)} (hz : (v s).label e = some z) {w : TimeSpace}
    (hw : IsUpwardVector z.1.2 w) {h₁ h₂ : TimeSpace → ℝ} {φ ψ : TimeSpace →L[ℝ] ℝ}
    (h1 : HasFDerivAt h₁ φ (toEuclid (2 + 1) e)) (h2 : HasFDerivAt h₂ ψ (toEuclid (2 + 1) e))
    (hpos : 0 < φ w * ψ w) :
    ∀ᶠ e' in 𝓝[(v s).base.union] e, e' ≠ e →
      0 < (h₁ (toEuclid (2 + 1) e') - h₁ (toEuclid (2 + 1) e)) *
        (h₂ (toEuclid (2 + 1) e') - h₂ (toEuclid (2 + 1) e)) := by
  have h := eventually_mul_pos_of_tangentCone h1 h2
    (U := toEuclid (2 + 1) '' (v s).base.union) fun x hx hx0 ↦ by
      obtain ⟨a, rfl⟩ := exists_smul_eq_of_mem_tangentCone hv hz hw hx
      rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_mul_mul_comm]
      exact mul_pos (mul_self_pos.2 fun h ↦ hx0 (by rw [h, zero_smul])) hpos
  have ht : Tendsto (toEuclid (2 + 1)) (𝓝[(v s).base.union] e)
      (𝓝[toEuclid (2 + 1) '' (v s).base.union] (toEuclid (2 + 1) e)) :=
    (toEuclid (2 + 1)).continuous.continuousWithinAt.tendsto_nhdsWithin (mapsTo_image _ _)
  filter_upwards [ht.eventually h, self_mem_nhdsWithin] with e' he' hmem hne
  refine he' fun heq ↦ hne ?_
  rw [← ofEuclid_toEuclid (hv.fst_eq_zero s e' hmem), heq,
    ofEuclid_toEuclid (hv.fst_eq_zero s e (hv.mem_union hz))]

/-- **Crossings read by a form** positive on an upward vector. -/
theorem IsPassingUp.eventually_of_pos (hp : ∀ s, IsPassingUp c (v s)) (hv : IsTangFamily v) {s : P}
    {e : Canon.Bordism.Ambient (2 + 1)} {z : PathSpace (beadPlane S)}
    (hz : (v s).label e = some z) (hm : IsMiddle c z.1.1.2) {w : TimeSpace}
    (hw : IsUpwardVector z.1.2 w) {φ : TimeSpace →L[ℝ] ℝ} (hφ : 0 < φ w) :
    ∀ᶠ e' in 𝓝[(v s).base.union] e, ∀ z', (v s).label e' = some z' →
      (φ (toEuclid (2 + 1) e') < φ (toEuclid (2 + 1) e) → z'.1.1.2 < z.1.1.2) ∧
        (φ (toEuclid (2 + 1) e) < φ (toEuclid (2 + 1) e') → z.1.1.2 < z'.1.1.2) := by
  have hψ : 0 < (innerSL ℝ w) w := by
    rw [innerSL_apply_apply, real_inner_self_eq_norm_sq]
    exact pow_pos (norm_pos_iff.2 hw.ne_zero.1) 2
  filter_upwards [hp s e z hz hm w hw, eventually_mul_pos hv hz hw φ.hasFDerivAt
    (innerSL ℝ w).hasFDerivAt (mul_pos hφ hψ)] with e' he' hsign z' hz'
  have hi : (innerSL ℝ w) (toEuclid (2 + 1) e') - (innerSL ℝ w) (toEuclid (2 + 1) e) =
      ⟪toEuclid (2 + 1) (e' - e), w⟫ := by
    rw [← map_sub, ← map_sub, innerSL_apply_apply, real_inner_comm]
  rw [hi] at hsign
  refine ⟨fun hlt ↦ (he' z' hz').1 ?_, fun hlt ↦ (he' z' hz').2 ?_⟩
  · have := hsign fun h ↦ hlt.ne (by rw [h])
    exact neg_of_mul_pos_right this (sub_neg.2 hlt).le
  · have := hsign fun h ↦ hlt.ne (by rw [h])
    exact pos_of_mul_pos_right this (sub_pos.2 hlt).le

end HigherFusion.Bead

end
