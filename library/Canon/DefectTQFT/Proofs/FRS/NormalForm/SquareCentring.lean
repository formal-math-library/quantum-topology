/-
Moving a point of the axis of a square to its centre and an arc from it to a ray.
-/
import Canon.DefectTQFT.Proofs.FRS.NormalForm.ChordStraighten
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Bulk.LineMap
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.SquareCoords

/-!
# Centring in a square

Diffeomorphisms of the plane which fix what lies above, below and far beside the square `[-1, 1]²`
and keep it and the sides of its vertical axis move a point of the axis to the centre, and an arc
from that point to the bottom side to the radius through its end.

## Main results

* `DefectTQFT.Plane.exists_centring`: the move of the point.
* `DefectTQFT.Plane.exists_centring_arc`: the move of the arc.
-/

open Set Filter Function
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.Plane

open FRS (heightCutoff contDiff_heightCutoff heightCutoff_of_abs_le heightCutoff_of_le_abs)

/-- A diffeomorphism of the plane which fixes what lies above, below and far beside the square
and keeps it and the sides of the vertical axis. -/
structure IsSquareMove (F G : ℝ × ℝ → ℝ × ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ F
  contDiff_inv : ContDiff ℝ ∞ G
  left_inv : LeftInverse G F
  right_inv : RightInverse G F
  fixed : ∀ q : ℝ × ℝ, 2 ≤ |q.1| ∨ 1 ≤ |q.2| → F q = q
  square : ∀ q, F q ∈ closedSquare ↔ q ∈ closedSquare
  axis : ∀ q, (F q).1 = 0 ↔ q.1 = 0
  side : ∀ q, 0 < (F q).1 ↔ 0 < q.1

namespace IsSquareMove

variable {F G F' G' : ℝ × ℝ → ℝ × ℝ}

/-- Square moves compose. -/
theorem comp (h : IsSquareMove F G) (h' : IsSquareMove F' G') :
    IsSquareMove (F ∘ F') (G' ∘ G) where
  contDiff := h.contDiff.comp h'.contDiff
  contDiff_inv := h'.contDiff_inv.comp h.contDiff_inv
  left_inv := h.left_inv.comp h'.left_inv
  right_inv := h.right_inv.comp h'.right_inv
  fixed q hq := by rw [comp_apply, h'.fixed q hq, h.fixed q hq]
  square q := (h.square _).trans (h'.square q)
  axis q := (h.axis _).trans (h'.axis q)
  side q := (h.side _).trans (h'.side q)

/-- Velocities stay nonzero. -/
theorem deriv_ne (h : IsSquareMove F G) {γ : ℝ → ℝ × ℝ} {t : ℝ} (hγ : DifferentiableAt ℝ γ t)
    (hne : deriv γ t ≠ 0) : deriv (F ∘ γ) t ≠ 0 := fun h0 => by
  have h1 : HasDerivAt (F ∘ γ) 0 t :=
    h0 ▸ (((h.contDiff.differentiable (by simp)) _).comp t hγ).hasDerivAt
  have h2 := ((h.contDiff_inv.differentiable (by simp)) ((F ∘ γ) t)).hasFDerivAt.comp_hasDerivAt
    t h1
  rw [map_zero] at h2
  exact hne (h2.congr_of_eventuallyEq (Eventually.of_forall fun x => (h.left_inv (γ x)).symm)).deriv

end IsSquareMove

/-- A displacement along the verticals inside the strip gives a square move. -/
theorem isSquareMove_of_vertical {F G : ℝ × ℝ → ℝ × ℝ} (hF : ContDiff ℝ ∞ F)
    (hG : ContDiff ℝ ∞ G) (hl : LeftInverse G F) (hr : RightInverse G F)
    (h1 : ∀ q, (F q).1 = q.1) (hmono : ∀ a, StrictMono fun b => (F (a, b)).2)
    (hfix : ∀ q : ℝ × ℝ, 2 ≤ |q.1| ∨ 1 ≤ |q.2| → F q = q) : IsSquareMove F G := by
  refine ⟨hF, hG, hl, hr, hfix, ?_, fun q => by rw [h1], fun q => by rw [h1]⟩
  rintro ⟨a, b⟩
  have e1 := congrArg Prod.snd (hfix (a, 1) (Or.inr (by simp)))
  have e2 := congrArg Prod.snd (hfix (a, -1) (Or.inr (by simp)))
  simp only [closedSquare, mem_prod, h1]
  refine and_congr_right fun _ => ?_
  simp only [mem_Icc] at *
  constructor <;> intro h
  · exact ⟨(hmono a).le_iff_le.1 (e2.trans_le h.1), (hmono a).le_iff_le.1 (h.2.trans e1.ge)⟩
  · exact ⟨e2 ▸ (hmono a).monotone h.1, e1 ▸ (hmono a).monotone h.2⟩

/-- **A point of the axis is moved to the centre** along the verticals. -/
theorem exists_centring {v : ℝ} (hv : v ∈ Ioo (-1 : ℝ) 1) :
    ∃ F G, IsSquareMove F G ∧ F (0, v) = 0 ∧ (∀ q, (F q).1 = q.1) ∧
      ∃ ρ < 1, ∀ q : ℝ × ℝ, ρ ≤ |q.2| → F q = q := by
  obtain ⟨g, hg, hgd, -, ⟨S, hS, hSI, hgS⟩, hgv⟩ :=
    FRS.exists_movePointLine hv (show (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 by simp)
  set d : ℝ × ℝ → ℝ := fun q => heightCutoff 1 2 q.1 * g q.2
  have hd : ContDiff ℝ ∞ d := ((contDiff_heightCutoff 1 2).comp contDiff_fst).mul
    (hg.comp contDiff_snd)
  have hout : ∀ q ∉ Icc (-2 : ℝ) 2 ×ˢ S, d q = 0 := fun q hq => by
    by_cases h2 : q.2 ∈ S
    · have h1 : ¬ |q.1| ≤ 2 := fun h => hq ⟨abs_le.1 h, h2⟩
      simp [d, heightCutoff_of_le_abs zero_le_one one_lt_two (le_of_not_ge h1)]
    · simp [d, hgS _ h2]
  have hmono : ∀ a b, -1 < deriv (fun b => d (a, b)) b := fun a b => by
    have h : HasDerivAt (fun b => d (a, b)) (heightCutoff 1 2 a * deriv g b) b :=
      HasDerivAt.const_mul (heightCutoff 1 2 a) ((hg.differentiable (by simp)) b).hasDerivAt
    rw [h.deriv]
    obtain ⟨hc0, hc1⟩ := heightCutoff_mem 1 2 a
    rcases le_or_gt 0 (deriv g b) with hp | hp
    · nlinarith
    · nlinarith [hgd b]
  obtain ⟨ψ, -, hψ, hψm⟩ := FRS.exists_shearY hd (isCompact_Icc.prod hS) hout hmono
  have hψ1 : ∀ q, ψ.toFun 1 q = (q.1, q.2 + d q) := fun q => by
    simp [hψ, Real.smoothTransition.one_of_one_le le_rfl]
  refine ⟨ψ.toFun 1, ψ.invFun 1, isSquareMove_of_vertical (ψ.contMDiff 1).contDiff
    (ψ.contMDiff_inv 1).contDiff (ψ.left_inv 1) (ψ.right_inv 1) (fun q => by rw [hψ1])
    (fun a => by simpa [hψ1, Real.smoothTransition.one_of_one_le le_rfl] using hψm 1 a)
    fun q hq => ?_, ?_, fun q => by rw [hψ1], ?_⟩
  · rw [hψ1, show d q = 0 from ?_, add_zero]
    rcases hq with h | h
    · simp [d, heightCutoff_of_le_abs zero_le_one one_lt_two h]
    · refine mul_eq_zero_of_right _ (hgS _ fun hS' => ?_)
      obtain ⟨h1, h2⟩ := hSI hS'
      exact (abs_lt.2 ⟨h1, h2⟩).not_ge h
  · rw [hψ1]
    simp [d, heightCutoff_of_abs_le zero_le_one one_lt_two, hgv]
  · obtain ⟨δ, hδ, hδS⟩ := hS.exists_thickening_subset_open isOpen_Ioo hSI
    refine ⟨max (1 - δ / 2) 0, max_lt (by linarith) one_pos, fun q hq => ?_⟩
    rw [hψ1, show d q = 0 from mul_eq_zero_of_right _ (hgS _ fun hq' => ?_), add_zero]
    have hq1 := (le_max_left _ _).trans hq
    rcases le_total 0 q.2 with h | h
    · rw [abs_of_nonneg h] at hq1
      linarith [(hδS (Metric.mem_thickening_iff.2 ⟨q.2, hq', by
        rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)]
        linarith⟩ : q.2 + δ / 2 ∈ _)).2]
    · rw [abs_of_nonpos h] at hq1
      linarith [(hδS (Metric.mem_thickening_iff.2 ⟨q.2, hq', by
        rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hδ)]
        linarith⟩ : q.2 - δ / 2 ∈ _)).1]

/-- **An arc from the axis to the bottom side becomes a radius.**  It runs inside the right half of
the square, leaves the axis transversally and arrives along the radius through its end. -/
theorem exists_centring_arc {v x₁ : ℝ} (hv : v ∈ Ioo (-1 : ℝ) 1) (hx₁ : x₁ ∈ Ioo (0 : ℝ) 1)
    {γ : ℝ → ℝ × ℝ} (hs : ContDiffOn ℝ ∞ γ (Icc 0 1))
    (hder : ∀ t ∈ Ioo (0 : ℝ) 1, deriv γ t ≠ 0) (htr : (derivWithin γ (Icc 0 1) 0).1 ≠ 0)
    (hinj : InjOn γ (Icc 0 1))
    (hin : ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) (h0 : γ 0 = (0, v))
    (h1 : γ 1 = (x₁, -1))
    (hend : ∀ᶠ t in 𝓝[Icc 0 1] (1 : ℝ), (γ t).1 = x₁ * -(γ t).2) :
    ∃ F G, IsSquareMove F G ∧ F (0, v) = 0 ∧
      F '' (γ '' Icc 0 1) = (fun s : ℝ => (s * x₁, -s)) '' Icc 0 1 := by
  obtain ⟨F₁, G₁, hm₁, hF₁v, hF₁1, ρ, hρ, hF₁fix⟩ := exists_centring hv
  set γ₁ := F₁ ∘ γ with hγ₁
  have hs₁ : ContDiffOn ℝ ∞ γ₁ (Icc 0 1) := hm₁.contDiff.comp_contDiffOn hs
  have hγ₁0 : γ₁ 0 = 0 := by rw [hγ₁, comp_apply, h0, hF₁v]
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  -- the germ at the centre is a graph over the horizontal
  have hsw : ContDiff ℝ ∞ (Prod.swap : ℝ × ℝ → ℝ × ℝ) := contDiff_snd.prodMk contDiff_fst
  obtain ⟨c₀, hc₀, hc₀0, η₀, hη₀, hc₀γ⟩ := exists_graph (f := Prod.swap ∘ γ₁) zero_lt_one
    (hsw.comp_contDiffOn hs₁) (by
      have hud := uniqueDiffOn_Icc zero_lt_one (0 : ℝ) h01
      have h1' := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt 0
        ((hs.differentiableOn (by simp) 0 h01).hasDerivWithinAt))
      have h2' := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt 0
        (((hsw.comp_contDiffOn hs₁).differentiableOn (by simp) 0 h01).hasDerivWithinAt))
      have h3' : HasDerivWithinAt (fun t => (γ t).1)
          (derivWithin (Prod.swap ∘ γ₁) (Icc 0 1) 0).2 (Icc 0 1) 0 :=
        h2'.congr (fun t _ => by simp [hγ₁, hF₁1]) (by simp [hγ₁, hF₁1])
      exact fun h => htr ((hud.eq_deriv _ h1' h3').trans h))
  simp only [comp_apply, hγ₁0, Prod.swap, Prod.fst_zero, Prod.snd_zero] at hc₀0
  set l : ℝ → ℝ := fun a => -a / x₁ with hl
  have hls : ContDiff ℝ ∞ l := (contDiff_id.neg).div_const _
  set c : ℝ → ℝ := fun a => l a + heightCutoff 1 2 a * (c₀ a - l a) with hcdef
  have hcs : ContDiff ℝ ∞ c := hls.add ((contDiff_heightCutoff 1 2).mul (hc₀.sub hls))
  obtain ⟨H, H', hH, hH', hHl, hHr, hH2, hHm, hHfix, η, hη, hHc⟩ := exists_shear
    (ι := Unit) (e := fun _ => (0 : ℝ)) (x := fun _ => (0 : ℝ)) (c := fun _ => c) (l := fun _ => l)
    (fun _ => hcs) (fun _ => hls) (fun _ => by simp [hcdef, hl, hc₀0]) (fun _ => by simp [hl])
    (ρ := 1 / 2) (by norm_num) fun i j hij => absurd (Subsingleton.elim i j) hij
  set F₂ : ℝ × ℝ → ℝ × ℝ := fun q => (H q.swap).swap with hF₂
  have hm₂ : IsSquareMove F₂ fun q => (H' q.swap).swap := by
    refine isSquareMove_of_vertical (hsw.comp (hH.comp hsw)) (hsw.comp (hH'.comp hsw))
      (fun q => by simp [hF₂, hHl q.swap]) (fun q => by simp [hF₂, hHr q.swap])
      (fun q => hH2 q.swap) (fun a => hHm a) fun q hq => ?_
    show (H q.swap).swap = q
    rw [hHfix q.swap fun _ => ?_, Prod.swap_swap]
    rcases hq with h | h
    · exact Or.inl (by simp [hcdef, heightCutoff_of_le_abs zero_le_one one_lt_two h])
    · exact Or.inr (by simp only [Prod.fst_swap, sub_zero]; linarith)
  set γ₂ := F₂ ∘ γ₁ with hγ₂
  have hm := hm₂.comp hm₁
  have hγ₂e : γ₂ = (F₂ ∘ F₁) ∘ γ := rfl
  have hγ₂0 : γ₂ 0 = 0 := by
    have hb : |(0 : ℝ) - 0| < η := by simpa using hη
    have h := hHc () 0 hb
    rw [hγ₂, comp_apply, hγ₁0, hF₂, ← Prod.mk_zero_zero]
    simpa [hcdef, hl, hc₀0] using congrArg Prod.swap h
  have hγ₂1 : γ₂ 1 = (x₁, -1) := by
    rw [hγ₂e, comp_apply, h1]
    exact hm.fixed _ (Or.inr (by simp))
  have hγ₂in : ∀ t ∈ Ioo (0 : ℝ) 1, γ₂ t ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 := fun t ht => by
    obtain ⟨⟨ha, ha'⟩, hb, hb'⟩ := hin t ht
    have hu : (γ₂ t).1 = (γ t).1 := (hH2 _).trans (hF₁1 _)
    rw [mem_prod, hu]
    refine ⟨⟨ha, ha'⟩, ?_⟩
    by_contra hn
    have hfar : 1 ≤ |(γ₂ t).2| := le_of_not_gt fun h => hn (abs_lt.1 h)
    have hfix := hm.fixed _ (Or.inr hfar)
    have e : γ₂ t = γ t := hm.left_inv.injective hfix
    rw [e] at hn
    exact hn ⟨hb, hb'⟩
  -- near both ends the arc follows the radius
  have hev0 : ∀ᶠ t in 𝓝[Icc 0 1] (0 : ℝ), (γ₂ t).1 = x₁ * -(γ₂ t).2 := by
    have hcont : ContinuousWithinAt (fun t => (γ₁ t).1) (Icc 0 1) 0 :=
      (continuous_fst.comp_continuousOn hs₁.continuousOn) 0 h01
    have hsmall : ∀ᶠ t in 𝓝[Icc 0 1] (0 : ℝ), |(γ₁ t).1| < min η 1 := by
      have h := hcont.abs.tendsto
      simp only [hγ₁0, Prod.fst_zero, abs_zero] at h
      exact h.eventually (gt_mem_nhds (lt_min hη one_pos))
    filter_upwards [hsmall, self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds hη₀.1)] with t ht htI htη
    have hg : (γ₁ t).2 = c₀ (γ₁ t).1 := hc₀γ t ⟨htI.1, le_of_lt htη⟩
    have hcc : c (γ₁ t).1 = c₀ (γ₁ t).1 := by
      simp [hcdef, heightCutoff_of_abs_le zero_le_one one_lt_two
        (ht.le.trans (min_le_right _ _))]
    have h := hHc () (γ₁ t).1 (by simpa using ht.trans_le (min_le_left _ _))
    rw [hcc, ← hg] at h
    have h2 : γ₂ t = ((γ₁ t).1, l (γ₁ t).1) := by
      show (H (γ₁ t).swap).swap = _
      rw [show (γ₁ t).swap = ((γ₁ t).2, (γ₁ t).1) from rfl, h]
      rfl
    rw [h2, hl]
    simp only
    rw [neg_div, neg_neg, mul_div_cancel₀ _ hx₁.1.ne']
  have hev1 : ∀ᶠ t in 𝓝[Icc 0 1] (1 : ℝ), (γ₂ t).1 = x₁ * -(γ₂ t).2 := by
    have hcont : ContinuousWithinAt (fun t => (γ t).2) (Icc 0 1) 1 :=
      (continuous_snd.comp_continuousOn hs.continuousOn) 1 (right_mem_Icc.2 zero_le_one)
    have h := hcont.abs.tendsto
    simp only [h1, abs_neg, abs_one] at h
    filter_upwards [hend, h.eventually (lt_mem_nhds (max_lt hρ one_half_lt_one))] with t ht hfar
    obtain ⟨hf1, hf2⟩ := max_lt_iff.1 hfar
    suffices e : γ₂ t = γ t by rw [e]; exact ht
    show (H (F₁ (γ t)).swap).swap = γ t
    rw [hF₁fix _ hf1.le, hHfix _ fun _ => Or.inr (by simpa using hf2.le), Prod.swap_swap]
  -- the middle is straightened
  obtain ⟨δ, hδ, hδ', hδ0, hδ1⟩ : ∃ δ > (0 : ℝ), δ < 1 / 2 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, t ≤ δ → (γ₂ t).1 = x₁ * -(γ₂ t).2) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, 1 - δ ≤ t → (γ₂ t).1 = x₁ * -(γ₂ t).2 := by
    obtain ⟨e₀, he₀, he₀s⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hev0)
    obtain ⟨e₁, he₁, he₁s⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hev1)
    refine ⟨min (min e₀ e₁) 1 / 3, by positivity, by linarith [min_le_right (min e₀ e₁) 1],
      fun t ht htd => he₀s ?_ ht, fun t ht htd => he₁s ?_ ht⟩ <;>
      rw [Real.dist_eq, abs_lt] <;> constructor <;>
      linarith [ht.1, ht.2, min_le_left (min e₀ e₁) 1, min_le_left e₀ e₁, min_le_right e₀ e₁]
  set A : ℝ × ℝ → ℝ × ℝ := fun q => (2 * q.1 - 1, q.2) with hA
  set B : ℝ × ℝ → ℝ × ℝ := fun q => ((q.1 + 1) / 2, q.2) with hB
  have hAs : ContDiff ℝ ∞ A := by rw [hA]; fun_prop
  have hBs : ContDiff ℝ ∞ B := by rw [hB]; fun_prop
  have hBA : ∀ q, B (A q) = q := fun q => by simp [hA, hB]
  have hAB : ∀ q, A (B q) = q := fun q => by simp [hA, hB, mul_div_cancel₀]
  have hmem : ∀ q, A q ∈ openSquare ↔ q ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 := fun q => by
    simp only [hA, openSquare, mem_prod, mem_Ioo]
    refine and_congr_left fun _ => ⟨fun h => ?_, fun h => ?_⟩ <;> constructor <;>
      linarith [h.1, h.2]
  have hs₂ : ContDiffOn ℝ ∞ γ₂ (Icc 0 1) := hm.contDiff.comp_contDiffOn hs
  obtain ⟨T, T', hT, hT', hTl, hTr, ⟨K, -, hKS, hKfix⟩, hTγ⟩ :=
    exists_straighten_chord (d := 2 * x₁ - 1) (γ := A ∘ γ₂)
      (show 2 * x₁ - 1 ∈ Ioo (-1 : ℝ) 1 by constructor <;> linarith [hx₁.1, hx₁.2])
      (hAs.continuous.comp_continuousOn hs₂.continuousOn)
      (hAs.comp_contDiffOn (hs₂.mono Ioo_subset_Icc_self))
      (fun t ht h => by
        have hd₂ := ((hs₂.mono Ioo_subset_Icc_self).contDiffAt
          (isOpen_Ioo.mem_nhds ht)).differentiableAt (by simp)
        have hd := ((hs.mono Ioo_subset_Icc_self).contDiffAt
          (isOpen_Ioo.mem_nhds ht)).differentiableAt (by simp)
        refine hm.deriv_ne hd (hder t ht) ?_
        have h1' : HasDerivAt (A ∘ γ₂) 0 t :=
          h ▸ (((hAs.differentiable (by simp)) _).comp t hd₂).hasDerivAt
        have h2' := ((hBs.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt t h1'
        rw [map_zero] at h2'
        exact (h2'.congr_of_eventuallyEq (Eventually.of_forall fun x => (hBA (γ₂ x)).symm)).deriv)
      (fun s hs' t ht h => hinj hs' ht (hm.left_inv.injective
        ((hBA _).symm.trans ((congrArg B h).trans (hBA _)))))
      (fun t ht => (hmem _).2 (hγ₂in t ht))
      (by simp [hγ₂0, hA, chord]) (by simp [hγ₂1, hA, chord]; ring) hδ hδ' fun t ht hte => by
        have h := hte.elim (hδ0 t ht) (hδ1 t ht)
        simp only [comp_apply, hA, chord, Prod.mk.injEq, neg_neg, and_true]
        rw [h]
        ring
  set F₃ := B ∘ T ∘ A with hF₃
  have hmoved : ∀ q, F₃ q = q ∨
      (q ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 ∧ F₃ q ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) := fun q => by
    by_cases hq : T (A q) = A q
    · exact Or.inl (by simp only [hF₃, comp_apply, hq, hBA])
    refine Or.inr ⟨(hmem q).1 (hKS (not_not.1 fun h => hq (hKfix _ h))), (hmem _).1 ?_⟩
    simp only [hF₃, comp_apply, hAB]
    exact hKS (not_not.1 fun h => hq (hTl.injective (hKfix _ h)))
  have hsub : Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 ⊆ closedSquare := fun q hq =>
    ⟨⟨by linarith [hq.1.1], hq.1.2.le⟩, hq.2.1.le, hq.2.2.le⟩
  have hm₃ : IsSquareMove F₃ (B ∘ T' ∘ A) := by
    refine ⟨hBs.comp (hT.comp hAs), hBs.comp (hT'.comp hAs),
      fun q => by simp [hF₃, hAB, hTl (A q), hBA], fun q => by simp [hF₃, hAB, hTr (A q), hBA],
      fun q hq => (hmoved q).resolve_right fun h => ?_, fun q => ?_, fun q => ?_, fun q => ?_⟩
    · obtain ⟨⟨ha, ha'⟩, hb⟩ := h.1
      rcases hq with hq | hq
      · rw [abs_of_pos ha] at hq; linarith
      · exact (abs_lt.2 hb).not_ge hq
    all_goals rcases hmoved q with h | ⟨h, h'⟩
    · rw [h]
    · exact iff_of_true (hsub h') (hsub h)
    · rw [h]
    · exact iff_of_false h'.1.1.ne' h.1.1.ne'
    · rw [h]
    · exact iff_of_true h'.1.1 h.1.1
  refine ⟨F₃ ∘ F₂ ∘ F₁, _, hm₃.comp hm, ?_, ?_⟩
  · have h : (F₂ ∘ F₁) (0, v) = 0 := by rw [← h0]; exact hγ₂0
    simp only [comp_apply] at h ⊢
    rw [h, (hmoved 0).resolve_right fun h => by simpa using h.1.1.1]
  · rw [show (F₃ ∘ F₂ ∘ F₁) '' (γ '' Icc 0 1) = B '' (T '' ((A ∘ γ₂) '' Icc 0 1)) by
      rw [image_image, image_image, image_image]
      rfl, hTγ, image_image]
    refine image_congr fun s _ => ?_
    simp only [hB, chord, Prod.mk.injEq, and_true]
    ring

end DefectTQFT.Plane

end
