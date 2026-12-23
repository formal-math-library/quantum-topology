/-
Stretches of the ribbons of a picture.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Shapes
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.FrontMotion

/-!
# Stretches of ribbons

A path that shows a ribbon runs in one ribbon, along it or against it, and where the ribbons are
pairwise apart a connected path through a ribbon with two ends stays in it.  So pieces that meet
are stretches of one smooth ribbon, which can be parametrised again, by its height where that has
no rest.

## Main results

* `FurtherProofs.Orbifold.exists_timeInverse`: the inverse of a time without rests.
* `FurtherProofs.Orbifold.exists_strand_of_shows`: the ribbon at a point of a shown path.
* `FurtherProofs.Orbifold.showsPath_strand`: a stretch of a ribbon shows it.
* `FurtherProofs.Orbifold.exists_lift`: a path through a ribbon with two ends stays in it.
-/

open CategoryTheory MonoidalCategory Set Filter Function Topology RibbonGraphB
open RibbonGraphB.Diagram FieldTheoryResults.Orbifold
open scoped ContDiff

universe v u

noncomputable section

namespace FurtherProofs.Orbifold

/-- **The inverse of a time without rests** along an interval, smooth at its values. -/
theorem exists_timeInverse {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ t ∈ Icc a b, ContDiffAt ℝ ∞ f t ∧ deriv f t ≠ 0) :
    ∃ ψ : ℝ → ℝ, ∀ t ∈ Icc a b,
      ψ (f t) = t ∧ ContDiffAt ℝ ∞ ψ (f t) ∧ deriv ψ (f t) = (deriv f t)⁻¹ := by
  obtain ⟨δ, hδ, hsub⟩ := isCompact_Icc.exists_thickening_subset_open
    (isOpen_setOfPred_eventually_nhds (p := fun t : ℝ => ContDiffAt ℝ 1 f t ∧ deriv f t ≠ 0))
    (fun t ht => show ∀ᶠ s in 𝓝 t, ContDiffAt ℝ 1 f s ∧ deriv f s ≠ 0 from
      (((h t ht).1.of_le (by simp)).eventually (by simp)).and
        ((((h t ht).1.fderiv_right (m := 0) (by simp)).continuousAt.clm_apply
          continuousAt_const).eventually_ne (h t ht).2))
  set U := Ioo (a - δ) (b + δ) with hU
  have hgood : ∀ t ∈ U, ContDiffAt ℝ 1 f t ∧ deriv f t ≠ 0 := fun t ht => by
    suffices hs : ∀ᶠ s in 𝓝 t, ContDiffAt ℝ 1 f s ∧ deriv f s ≠ 0 from hs.self_of_nhds
    refine hsub (Metric.mem_thickening_iff.2 ?_)
    rcases le_total t a with h₁ | h₁
    · exact ⟨a, left_mem_Icc.2 hab, by rw [Real.dist_eq, abs_lt]; constructor <;>
        linarith [ht.1, hδ]⟩
    rcases le_total b t with h₂ | h₂
    · exact ⟨b, right_mem_Icc.2 hab, by rw [Real.dist_eq, abs_lt]; constructor <;>
        linarith [ht.2, hδ]⟩
    · exact ⟨t, ⟨h₁, h₂⟩, by simpa using hδ⟩
  have hinj : InjOn f U := fun x hx y hy e => by
    by_contra hxy
    wlog hlt : x < y generalizing x y
    · exact this y hy x hx e.symm (Ne.symm hxy) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hxy))
    obtain ⟨c, hc, hc0⟩ := exists_deriv_eq_zero hlt (fun u hu =>
      (hgood u ⟨hx.1.trans_le hu.1, hu.2.trans_lt hy.2⟩).1.continuousAt.continuousWithinAt) e
    exact (hgood c ⟨hx.1.trans hc.1, hc.2.trans hy.2⟩).2 hc0
  refine ⟨invFunOn f U, fun t ht => ?_⟩
  have htU : t ∈ U := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hψ : ∀ x ∈ U, invFunOn f U (f x) = x := fun x hx => hinj.leftInvOn_invFunOn hx
  obtain ⟨hcd, hne⟩ := h t ht
  have hf := (hcd.differentiableAt (by simp)).hasDerivAt
  let e : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hne)
  have hd : HasFDerivAt f (e : ℝ →L[ℝ] ℝ) t := by
    have he : (e : ℝ →L[ℝ] ℝ) = ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv f t) := by
      ext
      simp [e]
    rw [he]
    exact hf.hasFDerivAt
  have hloc := hcd.to_localInverse hd (by simp)
  have hright := (hcd.hasStrictFDerivAt' hd (by simp)).eventually_right_inverse
  have hat := hcd.localInverse_apply_image hd (by simp)
  have hev : invFunOn f U =ᶠ[𝓝 (f t)] hcd.localInverse hd (by simp) := by
    have hmem : ∀ᶠ y in 𝓝 (f t), hcd.localInverse hd (by simp) y ∈ U :=
      hloc.continuousAt.preimage_mem_nhds (by rw [hat]; exact Ioo_mem_nhds htU.1 htU.2)
    filter_upwards [hmem, hright] with y hy hy'
    have h₁ : f (hcd.localInverse hd (by simp) y) = y := hy'
    have h₂ := hψ _ hy
    rwa [h₁] at h₂
  have hC : ContDiffAt ℝ ∞ (invFunOn f U) (f t) := hloc.congr_of_eventuallyEq hev
  refine ⟨hψ t htU, hC, eq_inv_of_mul_eq_one_left ?_⟩
  have hcomp := (hC.differentiableAt (by simp)).hasDerivAt.comp t hf
  exact hcomp.unique ((hasDerivAt_id t).congr_of_eventuallyEq
    (eventually_of_mem (isOpen_Ioo.mem_nhds htU) hψ))

/-! ### What is seen -/

/-- Being seen does not depend on the scales or on a multiple of the velocity in the framing. -/
theorem IsToViewer.combine {τ ν : ℝ × ℝ × ℝ} (h : IsToViewer τ ν) {a b : ℝ} (c : ℝ) (ha : a ≠ 0)
    (hb : 0 < b) : IsToViewer (a • τ) (b • ν + c • τ) := by
  intro e
  simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, smul_eq_mul] at e
  have hseen : ν.2.1 * τ.2.2 = ν.2.2 * τ.2.1 := by
    refine mul_left_cancel₀ (mul_ne_zero ha hb.ne') ?_
    linear_combination e
  have h₁ : viewerPart (a • τ) (b • ν + c • τ) = a ^ 2 * (b * viewerPart τ ν) := by
    simp only [viewerPart, Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, smul_eq_mul]
    ring
  rw [h₁]
  exact mul_pos (by positivity) (mul_pos hb (h hseen))

/-! ### Shown paths and their ribbons -/

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C} {D : Diagram A B} {X : C} {d : Bool} {γ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- A thread on fewer heights. -/
theorem ShowsThread.mono {F : Figure C} {c : C × Bool} {J : Set ℝ} (h : ShowsThread F c γ I)
    (hJ : J ⊆ I) : ShowsThread F c γ J :=
  ⟨fun z hz => h.1 z (hJ hz), fun z hz => h.2 z (hJ hz)⟩

/-- **The ribbon at a point of a shown path**, along it or against it. -/
theorem exists_strand_of_shows (h : ShowsPath D.figure X d γ I) {t : ℝ} (ht : t ∈ I) :
    ∃ r, ∃ s ∈ Icc (0 : ℝ) 1, D.strand r s = γ t ∧ D.colouring.ribbon r = X ∧
      (deriv (D.strand r) s).2 ≠ 0 ∧ IsToViewer (deriv (D.strand r) s) (D.framing r s) ∧
      ∃ κ : ℝ, 0 < outward d * outward (D.graph.dir r) * κ ∧
        deriv (D.strand r) s = κ • deriv γ t := by
  obtain ⟨-, hne, ν, hν, hmem⟩ := h t ht
  obtain ⟨r, s, hs, a, ha, b, hb, c, e⟩ := hmem
  simp only [Prod.mk.injEq] at e
  obtain ⟨e₁, e₂, e₃, e₄⟩ := e
  have hσ : ∀ x : Bool, outward x * outward x = 1 := fun x => by cases x <;> simp [outward]
  set σ := outward d * outward (D.graph.dir r)
  have hσ0 : σ * σ = 1 := by
    simp only [σ]
    linear_combination (outward (D.graph.dir r) * outward (D.graph.dir r)) * hσ d +
      hσ (D.graph.dir r)
  set κ := σ / a with hκ
  have hv : deriv (D.strand r) s = κ • deriv γ t := by
    have h₁ : deriv γ t = outward d • (a * outward (D.graph.dir r)) • deriv (D.strand r) s := by
      rw [← e₂, smul_smul, hσ, one_smul]
    rw [h₁, smul_smul, smul_smul, hκ]
    convert (one_smul ℝ (deriv (D.strand r) s)).symm using 2
    field_simp
    linear_combination hσ0
  have hκ0 : 0 < σ * κ := by
    rw [hκ, ← mul_div_assoc, hσ0]
    exact one_div_pos.2 ha
  have hne0 : κ ≠ 0 := fun h0 => by simp [h0] at hκ0
  refine ⟨r, s, hs, e₁.symm, e₄.symm, ?_, ?_, κ, hκ0, hv⟩
  · rw [hv, Prod.smul_snd, smul_ne_zero_iff]
    exact ⟨hne0, hne⟩
  · have hc := hν.combine (-(c / b) * κ) hne0 (one_div_pos.2 hb)
    rw [← hv] at hc
    convert hc using 1
    rw [e₃, hv]
    simp only [smul_add, smul_smul]
    rw [show 1 / b * b = 1 by field_simp, one_smul, add_assoc, ← add_smul]
    rw [show 1 / b * (c * κ) + -(c / b) * κ = 0 by ring, zero_smul, add_zero]

/-- **A stretch of a ribbon shows it**, in a direction. -/
theorem showsPath_strand {r : Fin D.graph.ribbons} {θ : ℝ → ℝ} {J : Set ℝ}
    (hθ : ∀ t ∈ J, ContDiffAt ℝ ∞ θ t ∧ θ t ∈ Icc (0 : ℝ) 1 ∧
      0 < outward d * outward (D.graph.dir r) * deriv θ t)
    (hv : ∀ t ∈ J, (deriv (D.strand r) (θ t)).2 ≠ 0 ∧
      IsToViewer (deriv (D.strand r) (θ t)) (D.framing r (θ t))) :
    ShowsPath D.figure (D.colouring.ribbon r) d (D.strand r ∘ θ) J := by
  intro t ht
  obtain ⟨hc, hs, hpos⟩ := hθ t ht
  obtain ⟨hne, hview⟩ := hv t ht
  have hd : deriv (D.strand r ∘ θ) t = deriv θ t • deriv (D.strand r) (θ t) :=
    (((D.strand_contDiff r).differentiable (by simp) (θ t)).hasDerivAt.scomp t
      (hc.differentiableAt (by simp)).hasDerivAt).deriv
  have h0 : deriv θ t ≠ 0 := fun h0 => by simp [h0] at hpos
  refine ⟨(D.strand_contDiff r).contDiffAt.comp t hc,
    by rw [hd, Prod.smul_snd, smul_ne_zero_iff]; exact ⟨h0, hne⟩, D.framing r (θ t), ?_,
    r, θ t, hs, _, hpos, 1, one_pos, 0, ?_⟩
  · simpa [hd] using hview.combine 0 h0 one_pos
  · simp only [comp_apply, one_smul, zero_smul, add_zero, hd, smul_smul, Prod.mk.injEq,
      true_and, and_true]
    congr 1
    have hσ : outward (D.graph.dir r) * outward (D.graph.dir r) = 1 := by
      cases D.graph.dir r <;> simp [outward]
    linear_combination -(outward d * deriv θ t) * hσ

/-- A point of a ribbon with two ends is on no other and once on it. -/
theorem strand_eq_of_not_annular {r r₀ : Fin D.graph.ribbons} (hr₀ : D.graph.annular r₀ = false)
    {s s₀ : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hs₀ : s₀ ∈ Icc (0 : ℝ) 1)
    (h : D.strand r s = D.strand r₀ s₀) : r = r₀ ∧ s = s₀ := by
  obtain ⟨rfl, rfl | ⟨ha, -⟩⟩ := D.strand_injective r r₀ s s₀ hs hs₀ h
  · exact ⟨rfl, rfl⟩
  · rw [hr₀] at ha
    exact absurd ha Bool.false_ne_true

/-- **A path through a ribbon with two ends stays in it.** -/
theorem exists_lift {r₀ : Fin D.graph.ribbons} (hr₀ : D.graph.annular r₀ = false) {a b : ℝ}
    (hc : ContinuousOn γ (Icc a b)) (hmem : ∀ t ∈ Icc a b, ∃ r, ∃ s ∈ Icc (0 : ℝ) 1,
      D.strand r s = γ t)
    (h₀ : ∃ t ∈ Icc a b, γ t ∈ D.strand r₀ '' Icc 0 1) :
    ∃ θ : ℝ → ℝ, ContinuousOn θ (Icc a b) ∧
      ∀ t ∈ Icc a b, θ t ∈ Icc (0 : ℝ) 1 ∧ D.strand r₀ (θ t) = γ t := by
  set S : Fin D.graph.ribbons → Set (ℝ × ℝ × ℝ) := fun r => D.strand r '' Icc 0 1
  have hS : ∀ r, IsClosed (S r) := fun r =>
    (isCompact_Icc.image (D.strand_contDiff r).continuous).isClosed
  obtain ⟨P, hP, hPe⟩ := continuousOn_iff_isClosed.1 hc (S r₀) (hS r₀)
  obtain ⟨Q, hQ, hQe⟩ := continuousOn_iff_isClosed.1 hc (⋃ r ∈ ({r₀}ᶜ : Set _), S r)
    ((toFinite _).isClosed_biUnion fun r _ => hS r)
  have hall : ∀ t ∈ Icc a b, t ∈ P := by
    by_contra hn
    push Not at hn
    obtain ⟨t₁, ht₁, hn⟩ := hn
    obtain ⟨t₀, ht₀, hγ₀⟩ := h₀
    have hcover : Icc a b ⊆ P ∪ Q := fun t ht => by
      obtain ⟨r, s, hs, e⟩ := hmem t ht
      by_cases hr : r = r₀
      · exact .inl ((hPe.subset ⟨⟨s, hs, hr ▸ e⟩, ht⟩).1)
      · exact .inr ((hQe.subset ⟨mem_iUnion₂.2 ⟨r, hr, s, hs, e⟩, ht⟩).1)
    have hQ₁ : t₁ ∈ Q := (hcover ht₁).resolve_left hn
    obtain ⟨t, ht, htP, htQ⟩ := isPreconnected_closed_iff.1 isPreconnected_Icc P Q hP hQ hcover
      ⟨t₀, ht₀, (hPe.subset ⟨hγ₀, ht₀⟩).1⟩ ⟨t₁, ht₁, hQ₁⟩
    obtain ⟨⟨s, hs, e⟩, -⟩ := hPe.superset ⟨htP, ht⟩
    obtain ⟨h', -⟩ := hQe.superset ⟨htQ, ht⟩
    obtain ⟨r, hr, s', hs', e'⟩ := mem_iUnion₂.1 h'
    exact hr (strand_eq_of_not_annular hr₀ hs' hs (e'.trans e.symm)).1
  have hex : ∀ t, ∃ s, t ∈ Icc a b → s ∈ Icc (0 : ℝ) 1 ∧ D.strand r₀ s = γ t := fun t => by
    by_cases ht : t ∈ Icc a b
    · obtain ⟨⟨s, hs, e⟩, -⟩ := hPe.superset ⟨hall t ht, ht⟩
      exact ⟨s, fun _ => ⟨hs, e⟩⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose θ hθ using hex
  refine ⟨θ, ?_, hθ⟩
  have he : IsClosedEmbedding fun s : Icc (0 : ℝ) 1 => D.strand r₀ s :=
    ((D.strand_contDiff r₀).continuous.comp continuous_subtype_val).isClosedEmbedding
      fun s s' e => Subtype.ext (strand_eq_of_not_annular hr₀ s.2 s'.2 e).2
  have hθc : Continuous fun t : Icc a b => (⟨θ t, (hθ t t.2).1⟩ : Icc (0 : ℝ) 1) := by
    refine he.isInducing.continuous_iff.2 ?_
    exact (continuousOn_iff_continuous_domRestrict.1 hc).congr fun t => ((hθ t t.2).2).symm
  exact continuousOn_iff_continuous_domRestrict.2 (continuous_subtype_val.comp hθc)

/-- Every point of the ribbon between two lifted ones is one of them, with the velocity there. -/
theorem exists_mem_of_lift {θ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hθ : ContinuousOn θ (Icc a b))
    {u : ℝ} (hu : u ∈ uIcc (θ a) (θ b)) : ∃ t ∈ Icc a b, θ t = u := by
  rw [← uIcc_of_le hab] at hθ ⊢
  exact intermediate_value_uIcc hθ hu

end FurtherProofs.Orbifold

end
