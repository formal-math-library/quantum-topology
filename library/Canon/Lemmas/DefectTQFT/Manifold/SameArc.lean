/-
Velocities of two arcs with one image.
-/
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Two arcs with one image

Two injective regular arcs in a manifold with one image and one start run through it in one
direction: at equal points their velocities differ by a positive factor.

## Main results

* `Manifold.exists_pos_smul_of_image_eq`: the factor.
-/

open Set Filter Function
open scoped Manifold Topology

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A curve read in the chart at its point has the velocity as derivative. -/
theorem hasDerivWithinAt_extChartAt_comp {g : ℝ → M} {S : Set ℝ} {s : ℝ} {x : M}
    (hg : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I g S s) (hx : x = g s) :
    HasDerivWithinAt (extChartAt I x ∘ g) (mfderivWithin 𝓘(ℝ, ℝ) I g S s (1 : ℝ) : E) S s := by
  subst hx
  have h := hg.hasMFDerivWithinAt.2
  simp only [writtenInExtChartAt, mfld_simps] at h
  refine HasFDerivWithinAt.hasDerivWithinAt (F := E) ?_
  exact h

/-- **Arcs with one image and one start have velocities of one sign.** -/
theorem exists_pos_smul_of_image_eq [T2Space M] {g h : ℝ → M} {a b c d : ℝ} (hab : a < b)
    (hcd : c ≤ d) (hg : ∀ s ∈ Icc a b, MDifferentiableWithinAt 𝓘(ℝ, ℝ) I g (Icc a b) s)
    (hg' : ∀ s ∈ Icc a b, (mfderivWithin 𝓘(ℝ, ℝ) I g (Icc a b) s (1 : ℝ) : E) ≠ 0)
    (hgi : InjOn g (Icc a b))
    (hh : ∀ t ∈ Icc c d, MDifferentiableWithinAt 𝓘(ℝ, ℝ) I h (Icc c d) t)
    (hh' : ∀ t ∈ Icc c d, (mfderivWithin 𝓘(ℝ, ℝ) I h (Icc c d) t (1 : ℝ) : E) ≠ 0)
    (hhi : InjOn h (Icc c d)) (himg : g '' Icc a b = h '' Icc c d) (hstart : g a = h c) {s : ℝ}
    (hs : s ∈ Icc a b) :
    ∃ t ∈ Icc c d, h t = g s ∧ ∃ x > (0 : ℝ),
      (mfderivWithin 𝓘(ℝ, ℝ) I g (Icc a b) s (1 : ℝ) : E) =
        x • (mfderivWithin 𝓘(ℝ, ℝ) I h (Icc c d) t (1 : ℝ) : E) := by
  set ρ : ℝ → ℝ := fun u => invFunOn h (Icc c d) (g u)
  have hρ : ∀ u ∈ Icc a b, ρ u ∈ Icc c d ∧ h (ρ u) = g u := fun u hu =>
    have hm : g u ∈ h '' Icc c d := himg ▸ mem_image_of_mem g hu
    ⟨invFunOn_mem hm, invFunOn_eq hm⟩
  have hgc : ContinuousOn g (Icc a b) := fun u hu => (hg u hu).continuousWithinAt
  have hhc : ContinuousOn h (Icc c d) := fun u hu => (hh u hu).continuousWithinAt
  have hρc : ContinuousOn ρ (Icc a b) := by
    refine continuousOn_iff_isClosed.2 fun Q hQ => ⟨g ⁻¹' (h '' (Q ∩ Icc c d)) ∩ Icc a b,
      inter_comm (Icc a b) _ ▸ hgc.preimage_isClosed_of_isClosed isClosed_Icc ?_, ?_⟩
    · exact ((isCompact_Icc.inter_left hQ).image_of_continuousOn
        (hhc.mono inter_subset_right)).isClosed
    · refine Set.ext fun u => ⟨fun ⟨hQu, hu⟩ => ⟨⟨⟨ρ u, ⟨hQu, (hρ u hu).1⟩, (hρ u hu).2⟩, hu⟩,
        hu⟩, fun ⟨⟨⟨t, ⟨htQ, ht⟩, hte⟩, _⟩, hu⟩ => ⟨?_, hu⟩⟩
      rwa [mem_preimage, ← hhi ht (hρ u hu).1 (hte.trans (hρ u hu).2.symm)]
  have hρi : InjOn ρ (Icc a b) := fun u hu v hv e =>
    hgi hu hv ((hρ u hu).2.symm.trans ((congrArg h e).trans (hρ v hv).2))
  have hρa : ρ a = c := hhi (hρ a (left_mem_Icc.2 hab.le)).1 (left_mem_Icc.2 hcd)
    ((hρ a (left_mem_Icc.2 hab.le)).2.trans hstart)
  have hmono : StrictMonoOn ρ (Icc a b) := hρc.strictMonoOn_of_injOn_Icc hab.le
    (hρa.trans_le (hρ b (right_mem_Icc.2 hab.le)).1.1) hρi
  obtain ⟨ht, hval⟩ := hρ s hs
  refine ⟨ρ s, ht, hval, ?_⟩
  set v : E := mfderivWithin 𝓘(ℝ, ℝ) I h (Icc c d) (ρ s) (1 : ℝ)
  set w : E := mfderivWithin 𝓘(ℝ, ℝ) I g (Icc a b) s (1 : ℝ)
  set G := extChartAt I (g s) ∘ g
  set K := extChartAt I (g s) ∘ h
  have hG := hasDerivWithinAt_iff_tendsto_slope.1
    (hasDerivWithinAt_extChartAt_comp (hg s hs) rfl)
  have hK := hasDerivWithinAt_iff_tendsto_slope.1
    (hasDerivWithinAt_extChartAt_comp (hh _ ht) hval.symm)
  have hne : (𝓝[Icc a b \ {s}] s).NeBot :=
    accPt_principal_iff_nhdsWithin.1 ((uniqueDiffOn_Icc hab) s hs).accPt
  have hto : Tendsto ρ (𝓝[Icc a b \ {s}] s) (𝓝[Icc c d \ {ρ s}] (ρ s)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(hρc s hs).tendsto.mono_left (nhdsWithin_mono _ sdiff_subset),
      eventually_nhdsWithin_of_forall fun u hu => ⟨(hρ u hu.1).1, fun e => hu.2 ?_⟩⟩
    exact hρi hu.1 hs e
  have hv0 : v ≠ (0 : E) := hh' _ ht
  obtain ⟨L, hL⟩ : ∃ L : StrongDual ℝ E, L v = 1 := SeparatingDual.exists_eq_one hv0
  have hLK := (L.continuous.tendsto v).comp (hK.comp hto)
  have hLG := (L.continuous.tendsto w).comp hG
  rw [hL] at hLK
  have heq : ∀ᶠ u in 𝓝[Icc a b \ {s}] s,
      slope G s u = ((ρ u - ρ s) / (u - s)) • slope K (ρ s) (ρ u) := by
    refine eventually_nhdsWithin_of_forall fun u hu => ?_
    have h0 : ρ u - ρ s ≠ 0 := sub_ne_zero.2 fun e => hu.2 (hρi hu.1 hs e)
    have e : K (ρ u) - K (ρ s) = G u - G s := by
      simp only [K, G, comp_apply, (hρ u hu.1).2, hval]
    simp only [slope, vsub_eq_sub, smul_smul, e]
    congr 1
    field_simp
  have hlam : Tendsto (fun u => (ρ u - ρ s) / (u - s)) (𝓝[Icc a b \ {s}] s) (𝓝 (L w)) := by
    have hq := hLG.div hLK one_ne_zero
    rw [div_one] at hq
    refine hq.congr' ?_
    filter_upwards [heq, hLK.eventually_ne one_ne_zero] with u hu h0
    show L (slope G s u) / L (slope K (ρ s) (ρ u)) = _
    rw [hu, map_smul]
    exact mul_div_cancel_right₀ _ h0
  have hw : w = L w • v :=
    tendsto_nhds_unique hG ((hlam.smul (hK.comp hto)).congr' (heq.mono fun u h => h.symm))
  refine ⟨L w, lt_of_le_of_ne (ge_of_tendsto hlam ?_) fun h0 => hg' s hs ?_, hw⟩
  · refine eventually_nhdsWithin_of_forall fun u hu => ?_
    rcases lt_trichotomy u s with hus | hus | hus
    · exact div_nonneg_of_nonpos (sub_nonpos.2 (hmono.monotoneOn hu.1 hs hus.le))
        (sub_nonpos.2 hus.le)
    · exact absurd hus hu.2
    · exact div_nonneg (sub_nonneg.2 (hmono.monotoneOn hs hu.1 hus.le)) (sub_nonneg.2 hus.le)
  · exact hw.trans (by rw [← h0, zero_smul]; rfl)

end Manifold

end
