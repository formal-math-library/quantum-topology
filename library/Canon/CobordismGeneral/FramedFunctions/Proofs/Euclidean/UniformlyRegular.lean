import Canon.CobordismGeneral.FramedFunctions.Proofs.Euclidean.FibreCalculus
import Canon.CobordismGeneral.FramedFunctions.Proofs.Euclidean.Setting
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Basic

/-!
# Uniformly regular blocks

The block of the first coordinates of the Hessian is uniformly regular on a set when every vector
of the block pairs positively with one vector of the block at all points of the set.  Every point
with a regular block has such a neighbourhood, on a compact set the property survives changes with
small second derivatives in the block, and on a convex set it makes the critical points along the
block unique over the other coordinates.  So a cell carries a graph of these points for every
family near enough, not only for the one for which it was chosen.

## Main definitions

* `CobordismGeneral.FramedFunctions.Euclidean.IsUniformlyRegular`.

## Main results

* `CobordismGeneral.FramedFunctions.Euclidean.exists_isUniformlyRegular`.
* `CobordismGeneral.FramedFunctions.Euclidean.IsUniformlyRegular.exists_stable`.
* `CobordismGeneral.FramedFunctions.Euclidean.IsUniformlyRegular.eq_of_sub_mem_flag`.
-/

open Set Filter Metric Canon.Bordism
open scoped Topology

noncomputable section

namespace CobordismGeneral.FramedFunctions.Euclidean

variable {n m l : ℕ} {f h : Point n l → ℝ} {U S : Set (Point n l)}

/-- Each nonzero vector of the first `m` coordinates pairs positively under the Hessian with one
of them at all points of a set. -/
def IsUniformlyRegular (f : Point n l → ℝ) (m : ℕ) (S : Set (Point n l)) : Prop :=
  ∀ y ∈ flag n m, y ≠ 0 → ∃ v ∈ flag n m, ∀ q ∈ S, 0 < fibreDeriv (fibreDeriv f) q y v

/-- A part of a uniformly regular set. -/
theorem IsUniformlyRegular.mono (hS : IsUniformlyRegular f m S) {S' : Set (Point n l)}
    (h : S' ⊆ S) : IsUniformlyRegular f m S' := fun y hy hne ↦
  let ⟨v, hv, hpos⟩ := hS y hy hne
  ⟨v, hv, fun q hq ↦ hpos q (h hq)⟩

/-- At the points of a uniformly regular set the block is regular. -/
theorem IsUniformlyRegular.regular (hS : IsUniformlyRegular f m S) {q : Point n l} (hq : q ∈ S) :
    ∀ y ∈ flag n m, (∀ v ∈ flag n m, fibreDeriv (fibreDeriv f) q y v = 0) → y = 0 := by
  intro y hy h0
  by_contra hne
  obtain ⟨v, hv, hpos⟩ := hS y hy hne
  exact (hpos q hq).ne' (h0 v hv)

/-- The unit vectors of a block form a compact set. -/
theorem isCompact_flag_inter_sphere :
    IsCompact ((flag n m : Set (Fin n → ℝ)) ∩ sphere 0 1) :=
  (isCompact_sphere (0 : Fin n → ℝ) 1).inter_left
    (Submodule.closed_of_finiteDimensional (flag n m))

/-- The unit vector along a nonzero vector of a block. -/
theorem unit_mem_flag_inter_sphere {y : Fin n → ℝ} (hy : y ∈ flag n m) (hne : y ≠ 0) :
    ‖y‖⁻¹ • y ∈ (flag n m : Set (Fin n → ℝ)) ∩ sphere 0 1 :=
  ⟨(flag n m).smul_mem _ hy, by simp [norm_smul, hne]⟩

/-- The second derivative is continuous on the domain. -/
theorem continuousOn_hessian (hU : IsOpen U) (hf : IsSmoothAlongFibres f U) :
    ContinuousOn (fibreDeriv (fibreDeriv f)) U :=
  ((hf.fibreDeriv hU).fibreDeriv hU).continuousOn

/-- The Hessian on a varying vector and a fixed one is continuous. -/
theorem continuousAt_hessian_apply (hU : IsOpen U) (hf : IsSmoothAlongFibres f U) {q : Point n l}
    (hq : q ∈ U) (y v : Fin n → ℝ) : ContinuousAt
      (fun p : (Fin n → ℝ) × Point n l ↦ fibreDeriv (fibreDeriv f) p.2 p.1 v) (y, q) :=
  ((ContinuousAt.comp (x := ((y, q) : (Fin n → ℝ) × Point n l)) (f := Prod.snd)
    ((continuousOn_hessian hU hf).continuousAt (hU.mem_nhds hq)) continuousAt_snd).clm_apply
      continuousAt_fst).clm_apply continuousAt_const

/-- **Uniformly regular neighbourhoods.** A point with regular block has one. -/
theorem exists_isUniformlyRegular (hU : IsOpen U) (hf : IsSmoothAlongFibres f U) {q : Point n l}
    (hq : q ∈ U)
    (hreg : ∀ y ∈ flag n m, (∀ v ∈ flag n m, fibreDeriv (fibreDeriv f) q y v = 0) → y = 0) :
    ∃ W ∈ 𝓝 q, IsUniformlyRegular f m W := by
  have hloc : ∀ y ∈ (flag n m : Set (Fin n → ℝ)) ∩ sphere 0 1, ∃ v ∈ flag n m,
      ∀ᶠ p in 𝓝 (y, q), 0 < fibreDeriv (fibreDeriv f) p.2 p.1 v := by
    intro y hy
    obtain ⟨v, hv, hne⟩ : ∃ v ∈ flag n m, fibreDeriv (fibreDeriv f) q y v ≠ 0 := by
      by_contra hc
      push Not at hc
      have h0 := hy.2
      rw [hreg y hy.1 hc] at h0
      simp at h0
    refine ⟨fibreDeriv (fibreDeriv f) q y v • v, (flag n m).smul_mem _ hv, ?_⟩
    have hc := continuousAt_hessian_apply hU hf hq y (fibreDeriv (fibreDeriv f) q y v • v)
    refine hc.eventually (lt_mem_nhds ?_)
    simpa [smul_eq_mul] using mul_self_pos.2 hne
  choose! v hv hev using hloc
  have hev' : ∀ y ∈ (flag n m : Set (Fin n → ℝ)) ∩ sphere 0 1, ∃ A ∈ 𝓝 y, ∃ W ∈ 𝓝 q,
      ∀ y' ∈ A, ∀ p ∈ W, 0 < fibreDeriv (fibreDeriv f) p y' (v y) := by
    intro y hy
    have h := hev y hy
    rw [nhds_prod_eq] at h
    obtain ⟨pa, ha, pb, hb, hab⟩ := eventually_prod_iff.1 h
    exact ⟨_, ha, _, hb, fun y' hy' p hp ↦ hab hy' hp⟩
  choose! A hA W hW hpos using hev'
  obtain ⟨t, htS, ht⟩ := (isCompact_flag_inter_sphere (n := n) (m := m)).elim_nhds_subcover A hA
  refine ⟨⋂ y ∈ t, W y, t.iInter_mem_sets.2 fun y hy ↦ hW y (htS y hy), fun y hy hne ↦ ?_⟩
  obtain ⟨y₀, hy₀, hyA⟩ := mem_iUnion₂.1 (ht (unit_mem_flag_inter_sphere hy hne))
  refine ⟨v y₀, hv y₀ (htS y₀ hy₀), fun p hp ↦ ?_⟩
  have := hpos y₀ (htS y₀ hy₀) _ hyA p (mem_iInter₂.1 hp y₀ hy₀)
  rw [map_smul, smul_apply, smul_eq_mul] at this
  exact (mul_pos_iff_of_pos_left (inv_pos.2 (norm_pos_iff.2 hne))).1 this

/-- **Stability.** On a compact set uniform regularity survives changes with small second
derivatives in the block. -/
theorem IsUniformlyRegular.exists_stable (hreg : IsUniformlyRegular f m S) (hU : IsOpen U)
    (hf : IsSmoothAlongFibres f U) (hS : IsCompact S) (hSU : S ⊆ U) :
    ∃ δ > 0, ∀ h : Point n l → ℝ, IsSmoothAlongFibres h U →
      (∀ q ∈ S, ∀ y ∈ flag n m, ∀ v ∈ flag n m,
        |fibreDeriv (fibreDeriv h) q y v| ≤ δ * ‖y‖ * ‖v‖) →
      IsUniformlyRegular (f + h) m S := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, fun _ _ _ y _ _ ↦ ⟨0, zero_mem _, fun q hq ↦ hq.elim⟩⟩
  have hloc : ∀ y ∈ (flag n m : Set (Fin n → ℝ)) ∩ sphere 0 1, ∃ v ∈ flag n m, ∃ c > 0,
      ∀ᶠ y' in 𝓝 y, ∀ q ∈ S, c < fibreDeriv (fibreDeriv f) q y' v := by
    intro y hy
    obtain ⟨v, hv, hpos⟩ := hreg y hy.1 fun h0 ↦ by simpa [h0] using hy.2
    have hc : ContinuousOn (fun q ↦ fibreDeriv (fibreDeriv f) q y v) S :=
      (((continuousOn_hessian hU hf).mono hSU).clm_apply continuousOn_const).clm_apply
        continuousOn_const
    obtain ⟨q₀, hq₀, hmin⟩ := hS.exists_isMinOn hne hc
    refine ⟨v, hv, _, half_pos (hpos q₀ hq₀),
      hS.eventually_forall_of_forall_eventually fun q hq ↦ ?_⟩
    have hcq := continuousAt_hessian_apply hU hf (hSU hq) y v
    exact hcq.eventually (lt_mem_nhds ((half_lt_self (hpos q₀ hq₀)).trans_le (hmin hq)))
  choose! v hv c hc hev using hloc
  obtain ⟨t, htS, ht⟩ := (isCompact_flag_inter_sphere (n := n) (m := m)).elim_nhds_subcover
    (fun y ↦ {y' | ∀ q ∈ S, c y < fibreDeriv (fibreDeriv f) q y' (v y)}) hev
  obtain ⟨δ, hδ, hδt⟩ : ∃ δ > 0, ∀ y ∈ t, δ * ‖v y‖ ≤ c y := by
    rcases t.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, by simp⟩
    · refine ⟨t.inf' hne fun y ↦ c y / (‖v y‖ + 1), (Finset.lt_inf'_iff hne).2 fun y hy ↦
        div_pos (hc y (htS y hy)) (by positivity), fun y hy ↦ ?_⟩
      refine (mul_le_mul_of_nonneg_right (Finset.inf'_le _ hy) (norm_nonneg _)).trans ?_
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [hc y (htS y hy), norm_nonneg (v y)]
  refine ⟨δ, hδ, fun h hh hsmall y hy hne' ↦ ?_⟩
  have hu := unit_mem_flag_inter_sphere hy hne'
  obtain ⟨y₀, hy₀, hyA⟩ := mem_iUnion₂.1 (ht hu)
  refine ⟨v y₀, hv y₀ (htS y₀ hy₀), fun q hq ↦ ?_⟩
  have h₁ := hyA q hq
  have h₂ := (abs_le.1 (hsmall q hq _ hu.1 (v y₀) (hv y₀ (htS y₀ hy₀)))).1
  have hu1 : ‖‖y‖⁻¹ • y‖ = 1 := by simp [norm_smul, hne']
  rw [hu1, mul_one] at h₂
  have h₃ : 0 < fibreDeriv (fibreDeriv (f + h)) q (‖y‖⁻¹ • y) (v y₀) := by
    rw [show fibreDeriv (fibreDeriv (f + h)) q = _ from
      fibreDeriv_two_add_eqOn hU hf hh (hSU hq), add_apply, add_apply]
    linarith [hδt y₀ hy₀]
  rw [map_smul, smul_apply, smul_eq_mul] at h₃
  exact (mul_pos_iff_of_pos_left (inv_pos.2 (norm_pos_iff.2 hne'))).1 h₃

/-- **Uniqueness.** On a convex set of a fibre with uniformly regular block two points critical
along the block whose other coordinates agree coincide. -/
theorem IsUniformlyRegular.eq_of_sub_mem_flag (hU : IsOpen U) (hf : IsSmoothAlongFibres f U)
    {C : Set (Fin n → ℝ)} (hC : Convex ℝ C) {p : stdSimplex ℝ (Fin (l + 1))}
    (hsub : ∀ x ∈ C, (x, p) ∈ U) (hreg : IsUniformlyRegular f m (C ×ˢ {p}))
    {a b : Fin n → ℝ} (ha : a ∈ C) (hb : b ∈ C) (hab : b - a ∈ flag n m)
    (hda : ∀ v ∈ flag n m, fibreDeriv f (a, p) v = 0)
    (hdb : ∀ v ∈ flag n m, fibreDeriv f (b, p) v = 0) : a = b := by
  by_contra hne
  obtain ⟨v, hv, hpos⟩ := hreg (b - a) hab (sub_ne_zero.2 (Ne.symm hne))
  let φ : ℝ → ℝ := fun t ↦ fibreDeriv f (a + t • (b - a), p) v
  have hd : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt φ (fibreDeriv (fibreDeriv f) (a + t • (b - a), p) (b - a) v) t := by
    intro t ht
    have hx := hC.add_smul_sub_mem ha hb ht
    have hline : HasDerivAt (fun t : ℝ ↦ a + t • (b - a)) (b - a) t := by
      simpa using ((hasDerivAt_id t).smul_const (b - a)).const_add a
    have h := HasFDerivAt.comp_hasDerivAt (l := fun e ↦ fibreDeriv f (e, p))
      (f := fun t : ℝ ↦ a + t • (b - a)) t
      ((hf.fibreDeriv hU).hasFDerivAt (q := (a + t • (b - a), p)) (hsub _ hx)) hline
    simpa [φ] using h.clm_apply (hasDerivAt_const t v)
  have hmono : StrictMonoOn φ (Icc 0 1) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 1)
      (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt) fun t ht ↦ by
        rw [interior_Icc] at ht
        rw [(hd t (Ioo_subset_Icc_self ht)).deriv]
        exact hpos _ ⟨hC.add_smul_sub_mem ha hb (Ioo_subset_Icc_self ht), rfl⟩
  have := hmono (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) one_pos
  simp only [φ, zero_smul, add_zero, one_smul, add_sub_cancel] at this
  rw [hda v hv, hdb v hv] at this
  exact lt_irrefl _ this

end CobordismGeneral.FramedFunctions.Euclidean
