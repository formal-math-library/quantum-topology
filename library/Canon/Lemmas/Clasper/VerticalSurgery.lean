/-
The result of surgery on a string link in vertical position.
-/
import Canon.Lemmas.Clasper.HalfSqueeze
import Canon.Lemmas.Clasper.SurgeryLink
import Canon.Lemmas.Clasper.VerticalStringLinkLink
import Canon.Manifold.Orientation.Interval
import Canon.Manifold.Orientation.Prod

/-!
# Surgery keeps the vertical position

A surgery map of a graph clasper in a thickened manifold is the identity near the two faces.  So
it carries the link of a string link in vertical position, arc by arc and with the parameters, to
the link of a string link in vertical position.

## Main result

* `Clasper.VerticalStringLink.exists_isSurgery_of_isSurgeryMap`
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Clasper.VerticalStringLink

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [T2Space S] [ChartedSpace H S] [IsManifold I ∞ S] {n : ℕ} {x : Fin n ↪ I.interior S}
  {o : Manifold.Orientation I S}

/-- A surgery map carries the link of a string link in vertical position to the link of a string
link in vertical position, with the parameters of the arcs. -/
theorem exists_isSurgery_of_isSurgeryMap (γ : VerticalStringLink I x)
    {G : GraphClasper (o.prod (Manifold.Orientation.icc 0 1)) γ.toStringLink.carrier}
    {f : S × unitInterval → S × unitInterval} (hf : G.IsSurgeryMap f) :
    ∃ γ' : VerticalStringLink I x, γ.toStringLink.IsSurgery G γ'.toStringLink ∧
      ∀ i t, γ'.toStringLink.arc i t = f (γ.toStringLink.arc i t) := by
  classical
  obtain ⟨η, -, harc, -⟩ := Link.exists_isSurgery_of_isSurgeryMap hf
  let P : ℝ → unitInterval := projIcc 0 1 zero_le_one
  let σ : Fin n → ℝ → S := fun i t =>
    if t ∈ Ioo (0 : ℝ) 1 then (η.arc i (P t)).1 else γ.strand i t
  let k : Fin n → ℝ → ℝ := fun i t =>
    if t ∈ Ioo (0 : ℝ) 1 then ((η.arc i (P t)).2 : ℝ) else γ.height i t
  have hPc : ∀ t ∈ Icc (0 : ℝ) 1, (P t : ℝ) = t := fun t ht => coe_projIcc_of_mem ht
  -- near the two ends the arcs are not moved
  have hend : ∀ t : ℝ, t = 0 ∨ t = 1 →
      ∀ᶠ s in 𝓝 t, ∀ i, η.arc i (P s) = γ.toStringLink.arc i (P s) := by
    intro t ht
    refine eventually_all.2 fun i => ?_
    have hb : γ.toStringLink.arc i (P t) ∈ (I.prod (𝓡∂ 1)).boundary (S × unitInterval) := by
      refine (γ.toStringLink.arc_mem_boundary_iff i _).2 ?_
      rcases ht with rfl | rfl
      · exact Or.inl (hPc 0 (left_mem_Icc.2 zero_le_one))
      · exact Or.inr (hPc 1 (right_mem_Icc.2 zero_le_one))
    have hc : Continuous fun s => γ.toStringLink.arc i (P s) :=
      (γ.toStringLink.arc_contMDiff i).continuous.comp continuous_projIcc
    filter_upwards [hc.continuousAt.eventually (hf.eventually_apply_eq_of_mem_boundary hb)]
      with s hs
    rw [harc, hs]
  have hloc : ∀ i t, t ∉ Ioo (0 : ℝ) 1 →
      σ i =ᶠ[𝓝 t] γ.strand i ∧ k i =ᶠ[𝓝 t] γ.height i := by
    intro i t ht
    have key : ∀ᶠ s in 𝓝 t, s ∈ Ioo (0 : ℝ) 1 →
        η.arc i (P s) = γ.toStringLink.arc i (P s) := by
      rcases lt_trichotomy t 0 with h | h | h
      · filter_upwards [gt_mem_nhds h] with s hs hs' using absurd hs'.1 (not_lt.2 hs.le)
      · filter_upwards [hend t (Or.inl h)] with s hs _ using hs i
      · rcases (not_lt.1 fun h1 => ht ⟨h, h1⟩).lt_or_eq with h1 | h1
        · filter_upwards [lt_mem_nhds h1] with s hs hs' using absurd hs'.2 (not_lt.2 hs.le)
        · filter_upwards [hend t (Or.inr h1.symm)] with s hs _ using hs i
    constructor
    · filter_upwards [key] with s hs
      by_cases h : s ∈ Ioo (0 : ℝ) 1
      · simp only [σ, if_pos h, hs h]
        rw [toStringLink_arc]
        show γ.strand i (P s) = γ.strand i s
        rw [hPc s (Ioo_subset_Icc_self h)]
      · simp only [σ, if_neg h]
    · filter_upwards [key] with s hs
      by_cases h : s ∈ Ioo (0 : ℝ) 1
      · simp only [k, if_pos h, hs h]
        rw [coe_toStringLink_arc_snd, hPc s (Ioo_subset_Icc_self h)]
      · simp only [k, if_neg h]
  have hin : ∀ i t, t ∈ Ioo (0 : ℝ) 1 →
      σ i =ᶠ[𝓝 t] (fun s => (η.arc i (P s)).1) ∧
        k i =ᶠ[𝓝 t] fun s => ((η.arc i (P s)).2 : ℝ) := by
    intro i t ht
    constructor <;> filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    · exact if_pos hs
    · exact if_pos hs
  have hint : ∀ i t, t ∈ Ioo (0 : ℝ) 1 →
      η.arc i (P t) ∈ (I.prod (𝓡∂ 1)).interior (S × unitInterval) := by
    intro i t ht
    rw [← ModelWithCorners.compl_boundary]
    intro hb
    have h := (η.arc_mem_boundary_iff i _).1 hb
    rw [hPc t (Ioo_subset_Icc_self ht)] at h
    rcases h with h | h
    exacts [ht.1.ne' h, ht.2.ne h]
  have hsmP : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ i, ContMDiffAt 𝓘(ℝ, ℝ) (I.prod (𝓡∂ 1)) ∞
      (fun s => η.arc i (P s)) t := fun t ht i =>
    (η.arc_contMDiff i (P t)).comp t ((contMDiffOn_projIcc (x := (0 : ℝ)) (y := 1) (n := ∞) t
      (Ioo_subset_Icc_self ht)).contMDiffAt (Icc_mem_nhds ht.1 ht.2))
  have hσ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (σ i) := fun i t => by
    by_cases ht : t ∈ Ioo (0 : ℝ) 1
    · exact (contMDiffAt_fst.comp t (hsmP t ht i)).congr_of_eventuallyEq (hin i t ht).1
    · exact (γ.contMDiff_strand i t).congr_of_eventuallyEq (hloc i t ht).1
  have hk : ∀ i, ContDiff ℝ ∞ (k i) := fun i => contMDiff_iff_contDiff.1 fun t => by
    by_cases ht : t ∈ Ioo (0 : ℝ) 1
    · exact ((contMDiff_subtypeVal_Icc (n := ∞)).contMDiffAt.comp t
        (contMDiffAt_snd.comp t (hsmP t ht i))).congr_of_eventuallyEq (hin i t ht).2
    · exact ((γ.contDiff_height i).contMDiff t).congr_of_eventuallyEq (hloc i t ht).2
  have hk01 : ∀ i t, t ∈ Ioo (0 : ℝ) 1 → k i t ∈ Ioo (0 : ℝ) 1 := fun i t ht => by
    simp only [k, if_pos ht]
    exact snd_mem_Ioo_of_mem_interior (hint i t ht)
  obtain ⟨ε, hε, hε2, hcol⟩ := γ.exists_collar
  have hv : IsVerticalStringLink I x σ k := by
    refine ⟨hσ, hk, ?_, fun i t => ?_, fun i t h0 h1 => hk01 i t ⟨h0, h1⟩, fun i t => ?_,
      fun i j t t' hs hh => ?_⟩
    · obtain ⟨δ₀, hδ₀, h0⟩ := Metric.eventually_nhds_iff.1 (hend 0 (Or.inl rfl))
      obtain ⟨δ₁, hδ₁, h1⟩ := Metric.eventually_nhds_iff.1 (hend 1 (Or.inr rfl))
      refine ⟨min ε (min δ₀ δ₁ / 2), lt_min hε (half_pos (lt_min hδ₀ hδ₁)), fun i t ht => ?_⟩
      have m1 := min_le_left ε (min δ₀ δ₁ / 2)
      have m2 := min_le_right ε (min δ₀ δ₁ / 2)
      have m3 := min_le_left δ₀ δ₁
      have m4 := min_le_right δ₀ δ₁
      by_cases h : t ∈ Ioo (0 : ℝ) 1
      · have he : η.arc i (P t) = γ.toStringLink.arc i (P t) := by
          rcases ht with ht | ht
          · exact h0 (by rw [Real.dist_eq, sub_zero, abs_of_pos h.1]; linarith) i
          · exact h1 (by rw [Real.dist_eq, abs_of_nonpos (by linarith [h.2])]; linarith) i
        simp only [σ, k, if_pos h, he, coe_toStringLink_arc_snd]
        rw [toStringLink_arc]
        simp only [hPc t (Ioo_subset_Icc_self h)]
        exact hcol i t (ht.imp (fun ht => ht.trans m1) fun ht => by linarith)
      · simp only [σ, k, if_neg h]
        exact hcol i t (ht.imp (fun ht => ht.trans m1) fun ht => by linarith)
    · by_cases ht : t ∈ Ioo (0 : ℝ) 1
      · simp only [σ, if_pos ht]
        have h := hint i t ht
        rw [ModelWithCorners.interior_prod] at h
        exact h.1
      · simp only [σ, if_neg ht]
        exact γ.strand_mem_interior i t
    · by_cases ht : t ∈ Ioo (0 : ℝ) 1
      · by_contra hv
        push Not at hv
        apply η.arc_mfderiv_ne_zero i (P t)
        have he : η.arc i =ᶠ[𝓝 (P t)]
            (fun r : ℝ => ((σ i r, P (k i r)) : S × unitInterval)) ∘ Subtype.val := by
          have hPt : ((P t : unitInterval) : ℝ) ∈ Ioo (0 : ℝ) 1 := by
            rwa [hPc t (Ioo_subset_Icc_self ht)]
          filter_upwards [continuous_subtype_val.continuousAt.eventually
            (Ioo_mem_nhds hPt.1 hPt.2)] with s hs
          simp only [Function.comp_apply, σ, k]
          rw [show P (s : ℝ) = s from projIcc_val _ s]
          exact Prod.ext (if_pos hs).symm ((congrArg P (if_pos hs)).trans (projIcc_val _ _)).symm
        have hPk : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞ P (k i t) :=
          (contMDiffOn_projIcc (x := (0 : ℝ)) (y := 1) (n := ∞) _
            (Ioo_subset_Icc_self (hk01 i t ht))).contMDiffAt
            (Icc_mem_nhds (hk01 i t ht).1 (hk01 i t ht).2)
        have hPk' : mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 1) (P ∘ k i) t = 0 := by
          rw [mfderiv_comp t (hPk.mdifferentiableAt (by simp))
            ((hk i).contMDiff.mdifferentiableAt (by simp))]
          have h0 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (k i) t = 0 := by
            rw [mfderiv_eq_fderiv]
            exact ContinuousLinearMap.ext_ring hv.2
          rw [h0]
          exact ContinuousLinearMap.comp_zero _
        have hF : mfderiv 𝓘(ℝ, ℝ) (I.prod (𝓡∂ 1))
            (fun r : ℝ => ((σ i r, (P ∘ k i) r) : S × unitInterval)) t = 0 := by
          rw [mfderiv_prodMk ((hσ i).mdifferentiableAt (by simp))
            ((hPk.comp t ((hk i).contMDiff t)).mdifferentiableAt (by simp)), hv.1, hPk']
          rfl
        rw [he.mfderiv_eq]
        have hval : ((P t : unitInterval) : ℝ) = t := hPc t (Ioo_subset_Icc_self ht)
        rw [mfderiv_comp (P t) (g := fun r : ℝ => ((σ i r, P (k i r)) : S × unitInterval))
          (by rw [hval]; exact (((hσ i).mdifferentiableAt (by simp)).prodMk
            ((hPk.comp t ((hk i).contMDiff t)).mdifferentiableAt (by simp))))
          ((contMDiff_subtypeVal_Icc (n := ∞)).mdifferentiableAt (by simp)), hval]
        rw [show mfderiv 𝓘(ℝ, ℝ) (I.prod (𝓡∂ 1))
          (fun r : ℝ => ((σ i r, P (k i r)) : S × unitInterval)) t = 0 from hF]
        exact ContinuousLinearMap.zero_comp _
      · rw [(hloc i t ht).1.mfderiv_eq, (hloc i t ht).2.deriv_eq]
        exact γ.velocity_ne_zero i t
    · have hkt : ∀ (i : Fin n) t, t ∉ Ioo (0 : ℝ) 1 → k i t = t := fun i t ht => by
        simp only [k, if_neg ht]
        rcases le_or_gt t 0 with h | h
        · exact γ.height_of_nonpos i h
        · exact γ.height_of_one_le i (not_lt.1 fun h1 => ht ⟨h, h1⟩)
      by_cases ht : t ∈ Ioo (0 : ℝ) 1 <;> by_cases ht' : t' ∈ Ioo (0 : ℝ) 1
      · simp only [σ, if_pos ht, if_pos ht'] at hs
        simp only [k, if_pos ht, if_pos ht'] at hh
        obtain ⟨hij, hP⟩ := η.arc_injective (Prod.ext hs (Subtype.ext hh))
        refine ⟨hij, ?_⟩
        rw [← hPc t (Ioo_subset_Icc_self ht), ← hPc t' (Ioo_subset_Icc_self ht'), hP]
      · exact absurd (hkt j t' ht' ▸ hh ▸ hk01 i t ht) ht'
      · exact absurd (hkt i t ht ▸ hh.symm ▸ hk01 j t' ht') ht
      · simp only [σ, if_neg ht, if_neg ht'] at hs
        simp only [k, if_neg ht, if_neg ht'] at hh
        exact γ.eq_of_eq hs hh
  let γ' : VerticalStringLink I x := ⟨(σ, k), hv⟩
  have harc' : ∀ i t, γ'.toStringLink.arc i t = f (γ.toStringLink.arc i t) := fun i t => by
    rcases t.2.1.eq_or_lt with h | h
    · obtain rfl : t = 0 := Subtype.ext h.symm
      rw [γ'.toStringLink.arc_zero, ← harc, η.arc_zero]
    rcases t.2.2.eq_or_lt with h1 | h1
    · obtain rfl : t = 1 := Subtype.ext h1
      rw [γ'.toStringLink.arc_one, ← harc, η.arc_one]
    refine Eq.trans (Prod.ext ?_ (Subtype.ext ?_)) (harc i t)
    · show σ i t = (η.arc i t).1
      simp only [σ]
      rw [show P (t : ℝ) = t from projIcc_val _ t]
      exact if_pos ⟨h, h1⟩
    · rw [coe_toStringLink_arc_snd]
      show k i t = ((η.arc i t).2 : ℝ)
      simp only [k]
      rw [show P (t : ℝ) = t from projIcc_val _ t]
      exact if_pos ⟨h, h1⟩
  exact ⟨γ', ⟨f, hf, harc', fun j => j.elim0⟩, harc'⟩

end Clasper.VerticalStringLink
