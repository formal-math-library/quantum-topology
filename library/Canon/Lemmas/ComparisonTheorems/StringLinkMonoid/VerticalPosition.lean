/-
String links in a thickened surface that are vertical near their ends.
-/
import Canon.Lemmas.Clasper.Link
import Canon.Lemmas.Clasper.VerticalStringLinkLink

/-!
# String links that are vertical near their ends

The string links in vertical position of `Clasper.VerticalStringLink` are given by curves on the
whole real line, those of `Clasper.StringLink` by arcs on `[0, 1]`.  A string link of the second
kind whose arcs are vertical near both ends is the link of exactly one string link in vertical
position: its curves continue the arcs by vertical lines.

## Main results

* `ComparisonTheorems.StringLinkMonoid.existsUnique_toStringLink_eq`
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace ComparisonTheorems.StringLinkMonoid

open Clasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {n : ℕ}
  {x : Fin n ↪ I.interior S}

/-- The arcs of a string link, continued by vertical lines, form a string link in vertical position
if they are vertical near both ends. -/
theorem isVerticalStringLink_continued (γ : StringLink I fun i => (x i : S)) {ε : ℝ} (hε : 0 < ε)
    (hv : ∀ i (t : unitInterval), (t : ℝ) ≤ ε ∨ 1 - ε ≤ t → γ.arc i t = ((x i : S), t)) :
    IsVerticalStringLink I x (fun i t => (γ.arc i (projIcc 0 1 zero_le_one t)).1) fun i t =>
      ((γ.arc i (projIcc 0 1 zero_le_one t)).2 : ℝ) + (t - projIcc (0 : ℝ) 1 zero_le_one t) := by
  set P : ℝ → unitInterval := projIcc 0 1 zero_le_one with hP
  have hPv : ∀ s : unitInterval, P s = s := projIcc_val zero_le_one
  have hcol : ∀ i t, t ≤ ε ∨ 1 - ε ≤ t →
      (γ.arc i (P t)).1 = x i ∧ ((γ.arc i (P t)).2 : ℝ) + (t - P t) = t := fun i t ht => by
    have h : (P t : ℝ) ≤ ε ∨ 1 - ε ≤ P t := by
      rw [hP, coe_projIcc]
      exact ht.imp (fun h => max_le hε.le ((min_le_right _ _).trans h))
        fun h => (le_min (by linarith) h).trans (le_max_right _ _)
    rw [hv i _ h]
    exact ⟨rfl, add_sub_cancel _ _⟩
  -- near every parameter the curves are vertical or restrict to the arcs
  have hnear : ∀ t : ℝ, (∀ᶠ s in 𝓝 t, s ≤ ε ∨ 1 - ε ≤ s) ∨ t ∈ Ioo (0 : ℝ) 1 := fun t => by
    rcases lt_or_ge t ε with h | h
    · exact .inl ((gt_mem_nhds h).mono fun s hs => .inl (le_of_lt hs))
    rcases lt_or_ge (1 - ε) t with h' | h'
    · exact .inl ((lt_mem_nhds h').mono fun s hs => .inr (le_of_lt hs))
    · exact .inr ⟨by linarith, by linarith⟩
  have hPs : ∀ t ∈ Ioo (0 : ℝ) 1, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞ P t := fun t ht =>
    (contMDiffOn_projIcc t (Ioo_subset_Icc_self ht)).contMDiffAt (Icc_mem_nhds ht.1 ht.2)
  have hval : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ (Subtype.val : unitInterval → ℝ) :=
    contMDiff_subtypeVal_Icc
  have hσ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ fun t => (γ.arc i (P t)).1 := fun i t => by
    rcases hnear t with ht | ht
    · exact contMDiffAt_const.congr_of_eventuallyEq (ht.mono fun s hs => (hcol i s hs).1)
    · exact contMDiffAt_fst.comp t ((γ.arc_contMDiff i).contMDiffAt.comp t (hPs t ht))
  have hk : ∀ i, ContDiff ℝ ∞ fun t => ((γ.arc i (P t)).2 : ℝ) + (t - P t) := fun i => by
    refine contMDiff_iff_contDiff.1 fun t => ?_
    rcases hnear t with ht | ht
    · exact contMDiffAt_id.congr_of_eventuallyEq (ht.mono fun s hs => (hcol i s hs).2)
    · exact (hval.contMDiffAt.comp t (contMDiffAt_snd.comp t
        ((γ.arc_contMDiff i).contMDiffAt.comp t (hPs t ht)))).add
        (contMDiffAt_id.sub (hval.contMDiffAt.comp t (hPs t ht)))
  have hint : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, (γ.arc i (P t)).1 ∈ I.interior S ∧
      0 < ((γ.arc i (P t)).2 : ℝ) ∧ ((γ.arc i (P t)).2 : ℝ) < 1 := fun i t ht => by
    have h := (γ.arc_mem_interior_iff i (P t)).2 (by rwa [coe_projIcc_of_mem ⟨ht.1.le, ht.2.le⟩])
    rw [ModelWithCorners.interior_prod] at h
    have h2 := h.2
    rw [← ModelWithCorners.compl_boundary, mem_compl_iff, mem_boundary_unitInterval_iff,
      not_or] at h2
    exact ⟨h.1, (γ.arc i (P t)).2.2.1.lt_of_ne' h2.1, (γ.arc i (P t)).2.2.2.lt_of_ne h2.2⟩
  refine ⟨hσ, hk, ⟨ε, hε, hcol⟩, fun i t => ?_, fun i t h0 h1 => ?_, fun i t => ?_,
    fun i j t t' hs hh => ?_⟩
  · rcases hnear t with ht | ht
    · exact mem_of_eq_of_mem (hcol i t ht.self_of_nhds).1 (x i).2
    · exact (hint i t ht).1
  · simp only [hP, coe_projIcc_of_mem ⟨h0.le, h1.le⟩, sub_self, add_zero]
    exact (hint i t ⟨h0, h1⟩).2
  · by_contra! hz
    obtain ⟨hz, hz'⟩ := hz
    rcases hnear t with ht | ht
    · have h : (fun t => ((γ.arc i (P t)).2 : ℝ) + (t - P t)) =ᶠ[𝓝 t] fun s => s :=
        ht.mono fun s hs => (hcol i s hs).2
      rw [h.deriv_eq, deriv_id''] at hz'
      exact one_ne_zero hz'
    · have hPt : (P t : ℝ) = t := coe_projIcc_of_mem ⟨ht.1.le, ht.2.le⟩
      have harc := (γ.arc_contMDiff i).mdifferentiableAt (x := P t) (by simp)
      refine γ.arc_mfderiv_ne_zero i (P t) ?_
      have h1 : mfderiv (𝓡∂ 1) I (fun s => (γ.arc i s).1) (P t) = 0 := by
        have h : (fun s => (γ.arc i s).1) = (fun t => (γ.arc i (P t)).1) ∘ Subtype.val :=
          funext fun s => by rw [Function.comp_apply, hPv]
        rw [h, mfderiv_comp (P t) ((hσ i).mdifferentiableAt (by simp))
          (hval.mdifferentiableAt (by simp)), hPt, hz]
        exact ContinuousLinearMap.zero_comp _
      have h2 : mfderiv (𝓡∂ 1) (𝓡∂ 1) (fun s => (γ.arc i s).2) (P t) = 0 := by
        refine mfderiv_Icc_eq_zero_of_deriv_eq_zero harc.snd
          (g := fun t => ((γ.arc i (P t)).2 : ℝ) + (t - P t)) (fun s => ?_)
          ((hk i).differentiable (by simp) _) (by rw [hPt]; exact hz')
        rw [hPv, sub_self, add_zero]
      have h3 := mfderiv_prodMk harc.fst harc.snd
      rw [h1, h2] at h3
      exact h3
  · have key : ∀ (k : Fin n) (t : ℝ),
        (t < 0 ∧ (P t : ℝ) = 0 ∧ ((γ.arc k (P t)).2 : ℝ) = 0) ∨ (P t : ℝ) = t ∨
        (1 < t ∧ (P t : ℝ) = 1 ∧ ((γ.arc k (P t)).2 : ℝ) = 1) := fun k t => by
      rcases lt_or_ge t 0 with h | h
      · have h0 : P t = 0 := projIcc_of_le_left _ h.le
        exact .inl ⟨h, by rw [h0, Icc.coe_zero], by rw [h0, γ.arc_zero]; simp⟩
      rcases lt_or_ge 1 t with h' | h'
      · have h1 : P t = 1 := projIcc_of_right_le _ h'.le
        exact .inr (.inr ⟨h', by rw [h1, Icc.coe_one], by rw [h1, γ.arc_one]; simp⟩)
      · exact .inr (.inl (coe_projIcc_of_mem ⟨h, h'⟩))
    have hi := (γ.arc i (P t)).2.2
    have hj := (γ.arc j (P t')).2.2
    have hd : t - P t = t' - P t' := by
      rcases key i t with ⟨a1, a2, a3⟩ | a1 | ⟨a1, a2, a3⟩ <;>
        rcases key j t' with ⟨b1, b2, b3⟩ | b1 | ⟨b1, b2, b3⟩ <;>
        linarith [hi.1, hi.2, hj.1, hj.2]
    obtain ⟨rfl, h⟩ := γ.arc_injective (Prod.ext hs (Subtype.ext (by linarith)))
    exact ⟨rfl, by rw [h] at hd; linarith⟩

variable [FiniteDimensional ℝ E] [T2Space S] [IsManifold I ∞ S]

/-- A string link that is vertical near its ends is the link of exactly one string link in vertical
position. -/
theorem existsUnique_toStringLink_eq (γ : StringLink I fun i => (x i : S)) {ε : ℝ} (hε : 0 < ε)
    (hv : ∀ i (t : unitInterval), (t : ℝ) ≤ ε ∨ 1 - ε ≤ t → γ.arc i t = ((x i : S), t)) :
    ∃! v : VerticalStringLink I x, v.toStringLink = γ := by
  refine ⟨⟨(_, _), isVerticalStringLink_continued γ hε hv⟩, Link.ext (fun i t => ?_)
    fun j => j.elim0, ?_⟩
  · refine Prod.ext ?_ (Subtype.ext ?_)
    · exact congrArg (fun s => (γ.arc i s).1) (projIcc_val zero_le_one t)
    · refine (VerticalStringLink.coe_toStringLink_arc_snd _ i t).trans ?_
      show ((γ.arc i (projIcc 0 1 zero_le_one (t : ℝ))).2 : ℝ) + _ = _
      rw [projIcc_val, sub_self, add_zero]
  · rintro v rfl
    have key : ∀ i t, v.strand i t = v.strand i (projIcc (0 : ℝ) 1 zero_le_one t) ∧
        v.height i t = v.height i (projIcc (0 : ℝ) 1 zero_le_one t) +
          (t - projIcc (0 : ℝ) 1 zero_le_one t) := fun i t => by
      rcases lt_or_ge t 0 with h | h
      · simp [projIcc_of_le_left _ h.le, v.strand_of_nonpos i h.le, v.height_of_nonpos i h.le,
          v.strand_of_nonpos i le_rfl, v.height_of_nonpos i le_rfl]
      rcases lt_or_ge 1 t with h' | h'
      · simp [projIcc_of_right_le _ h'.le, v.strand_of_one_le i h'.le, v.height_of_one_le i h'.le,
          v.strand_of_one_le i le_rfl, v.height_of_one_le i le_rfl]
      · simp [projIcc_of_mem _ ⟨h, h'⟩]
    refine VerticalStringLink.ext (fun i t => (key i t).1) fun i t => (key i t).2.trans ?_
    rw [← v.coe_toStringLink_arc_snd i (projIcc 0 1 zero_le_one t)]
    rfl

end ComparisonTheorems.StringLinkMonoid
