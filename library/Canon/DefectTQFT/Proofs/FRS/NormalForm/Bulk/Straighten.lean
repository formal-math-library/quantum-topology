/-
Vertical ribbons straightened near the double.
-/
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Bulk.ColumnGraph
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Bulk.LevelMotion
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Bulk.MovedPrepared
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Bulk.ColumnStraighten
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Bulk.FrameGerm
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Bulk.PlaneStraighten

/-!
# Straight starts

A carried prepared network is moved, with the same vectors and in the same frames, to one whose
vertical ribbons near the double stand over their insertions, framed over the directions of given
slopes.

## Main results

* `DefectTQFT.FRS.Network.IsPrepared.exists_straightened`.
-/

open CategoryTheory Set DGGPR
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

section

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {N : Network X}

/-- An assembled network has one vertical ribbon on each side of an insertion. -/
theorem Network.IsAssembled.eq_of_isVertical (h : N.IsAssembled) {b : X.Bulk} {above : Bool}
    {r r' : Fin N.graph.ribbons} (hr : N.IsVertical b above r) (hr' : N.IsVertical b above r') :
    r = r' := by
  obtain ⟨c, hc, hl⟩ := hr
  obtain ⟨c', hc', hl'⟩ := hr'
  obtain rfl : c = c' := (h.2.1 b).unique hc hc'
  exact (Prod.mk_inj.1 (Option.some.inj (hl.symm.trans hl'))).1

/-- A vertical ribbon ends in the slice. -/
theorem Network.IsVertical.end_snd {b : X.Bulk} {above : Bool} {r : Fin N.graph.ribbons}
    (hr : N.IsVertical b above r) : (N.strand r 1).2 = 0 := by
  obtain ⟨c, -, hl⟩ := hr
  obtain ⟨xs, -, -, h⟩ := N.legs_attached c false
  obtain ⟨i, hi, hil⟩ := List.getElem_of_mem (List.mem_of_getElem? hl)
  rw [List.forall₂_iff_get] at h
  obtain ⟨hlen, hget⟩ := h
  obtain ⟨hpt, -⟩ := hget i hi (hlen ▸ hi)
  rw [List.get_eq_getElem, hil] at hpt
  simp only [RibbonGraphB.level, if_true] at hpt
  rw [hpt]

/-- The time change of a straightening: the level, off the middle. -/
def straightenTime (t : ℝ) : ℝ :=
  t * (1 - heightCutoff (1 / 8) (1 / 4) t)

/-- It is smooth, trivial near the middle and the level off it. -/
theorem straightenTime_spec : ContDiff ℝ ∞ straightenTime ∧
    straightenTime =ᶠ[𝓝 0] (fun _ => 0) ∧ (∀ t, 1 / 4 ≤ |t| → straightenTime t = t) ∧
    ∀ t, |straightenTime t| ≤ |t| := by
  refine ⟨contDiff_id.mul (contDiff_const.sub (contDiff_heightCutoff _ _)), ?_, fun t ht => ?_,
    fun t => ?_⟩
  · filter_upwards [heightCutoff_eventuallyEq (a := 1 / 8) (b := 1 / 4) (t := 0) (by norm_num)
      (by norm_num) (by norm_num)] with t ht
    rw [straightenTime, ht, sub_self, mul_zero]
  · rw [straightenTime, heightCutoff_of_le_abs (by norm_num) (by norm_num) ht, sub_zero, mul_one]
  · rw [straightenTime, abs_mul]
    refine mul_le_of_le_one_right (abs_nonneg t) ?_
    have h1 : 0 ≤ heightCutoff (1 / 8) (1 / 4) t := Real.smoothTransition.nonneg _
    have h2 : heightCutoff (1 / 8) (1 / 4) t ≤ 1 := Real.smoothTransition.le_one _
    rw [abs_of_nonneg (by linarith)]
    linarith

/-- Off the level of its side a straightening is trivial. -/
theorem straighten_eq_zero {κ : ℝ} (hκ : 0 < κ) {G e : ℝ → ℝ} {above : Bool} {t : ℝ}
    (ht : 2 * κ ≤ |t - columnSide above|) :
    straightenShift κ G above t = 0 ∧ straightenShear κ e above t = 0 := by
  rw [straightenShift, straightenShear, heightCutoff_of_le_abs hκ.le (by linarith) ht,
    heightCutoff_of_le_abs (by positivity) (by linarith) (by linarith), zero_mul, zero_mul]
  exact ⟨rfl, rfl⟩

end

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {d : k} (Z : RTTheory k θ d)
  {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}

/-- **The vertical ribbons are straightened near the double**, their framings over the given
slopes. -/
theorem Network.IsPrepared.exists_straightened {N : Network X}
    {M : DecoratedCobordism DecoratedSurface.empty D.surface} {depth : X.carrier → ℝ}
    {proj : X.carrier → X.carrier} {F F₀ : ∀ b, BulkFrame X b} {m a : X.Bulk → ℝ}
    (hN : N.IsPrepared D depth proj F) (hM : IsCarried D N M) (h₀ : IsColumnData D F₀ m a) :
    ∃ N' : Network X, N'.IsPrepared D depth proj F ∧ HaveEqualVectors Z.map Z.unit D N N' ∧
      ∀ b above r, N'.IsVertical b above r → ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ s ∈ Icc 0 δ,
        (N'.strand r s).1 = X.bulkPt b ∧ ∃ c : ℝ, 0 < columnSide above * c ∧
          (N'.framing r s).1 = c • (F₀ b).diff (0, 0) (1, a b) := by
  classical
  obtain ⟨rad, μ, hrad, hrad1, hμ, hplane⟩ := exists_straightenPlane
  have hball : Metric.closedBall (0 : ℝ × ℝ) 1 ⊆ frameRect := fun q hq => by
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_le, abs_le] at hq
    exact ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, by linarith [hq.2.1], by linarith [hq.2.2]⟩
  -- level coordinates
  set K : Set X.carrier := ⋃ b, F b '' frameRect with hKdef
  have hKc : IsCompact K := isCompact_iUnion fun b =>
    (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
      ((F b).contMDiffOn.continuousOn.mono (F b).rect_subset)
  have hKpos : ∀ x ∈ K, 0 < D.height x := fun x hx => by
    obtain ⟨b, q, hq, rfl⟩ := mem_iUnion.1 hx
    refine (D.isBoundaryDefining.nonneg _).lt_of_ne' fun h => ?_
    have h1 : F b q ∈ (𝓡∂ 2).boundary X.carrier := (D.isBoundaryDefining.eq_zero_iff _).1 h
    rw [← (𝓡∂ 2).compl_interior] at h1
    exact h1 ((F b).mapsTo_interior ((F b).rect_subset hq))
  obtain ⟨m₀, Φ, hΦ⟩ := exists_levelCoord D.isBoundaryDefining.contMDiff hKc hKpos
  have hKb : ∀ b, F b '' frameRect ⊆ K := fun b => subset_iUnion (fun b => F b '' frameRect) b
  -- the slopes in the frames
  have hsl : ∀ b, ∃ u aF : ℝ, 0 < u ∧
      (F₀ b).diff (0, 0) (1, a b) = u • (F b).diff (0, 0) (1, aF) := fun b => by
    obtain ⟨p, q, e, hp, -, hv⟩ := BulkFrame.exists_germChange (F b) (F₀ b)
    refine ⟨p, (q + e * a b) / p, hp, ?_⟩
    rw [hv, ← map_smul]
    refine congrArg _ (Prod.ext (by simp) ?_)
    simp [mul_div_cancel₀ _ hp.ne']
  choose u aF hu haF using hsl
  -- the data of the columns
  set ν₀ := min μ rad / 8 with hν₀def
  have hν₀ : 0 < ν₀ := by positivity
  have hdata : ∀ b above, ∃ κ₁ > (0 : ℝ), ∃ G e : ℝ → ℝ, ContDiff ℝ ∞ G ∧ ContDiff ℝ ∞ e ∧
      G (columnSide above) = 0 ∧ e (columnSide above) = 0 ∧
      (∀ t, |t - columnSide above| ≤ 2 * κ₁ → |G t| ≤ ν₀ ∧ |e t| ≤ ν₀) ∧
      ∀ r, N.IsVertical b above r → ∃ g τ : ℝ → ℝ, ∃ η ∈ Ioo (0 : ℝ) 1,
        IsColumnCoords (F b) Φ above (N.strand r) (N.framing r) g τ ∧ τ 1 = 0 ∧
        (∀ s ∈ Icc 0 η, g s = G (τ s) ∧
          derivWithin g (Icc 0 1) s = deriv G (τ s) * derivWithin τ (Icc 0 1) s ∧
          columnSide above * derivWithin τ (Icc 0 1) s < 0 ∧
          ∀ α β p : ℝ,
            N.framing r s = levelDiff (F b) Φ (columnPoint above (g s), τ s) ((α, β), p) →
              0 < columnSide above * (α - columnSlot above * (deriv G (τ s) * p)) ∧
              β - deriv G (τ s) * p +
                  e (τ s) * (α - columnSlot above * (deriv G (τ s) * p)) =
                aF b * (α - columnSlot above * (deriv G (τ s) * p))) ∧
        ∀ s ∈ Icc (0 : ℝ) 1, |τ s - columnSide above| ≤ 2 * κ₁ → s ≤ η := by
    intro b above
    by_cases hex : ∃ r, N.IsVertical b above r
    swap
    · exact ⟨1, one_pos, fun _ => 0, fun _ => 0, contDiff_const, contDiff_const, rfl, rfl,
        fun t _ => by simp [hν₀.le], fun r hr => absurd ⟨r, hr⟩ hex⟩
    obtain ⟨r, hr⟩ := hex
    obtain ⟨g, τ, hc⟩ := ((hN.clear b).column above r hr).exists_coords hΦ (hKb b)
      (N.strand_contMDiffOn r)
    obtain ⟨η, hη, G, e, hG, he, hG0, he0, hgraph⟩ :=
      hN.exists_columnGraph hM hΦ (hKb b) (h₀.slope b) (hu b) (haF b) hr hc
    have hτ1 : τ 1 = 0 := by
      have h1 : (Φ (F b (columnPoint above (g 1)), τ 1)).2 = 0 := by
        rw [← hr.end_snd, hc.eq 1 (right_mem_Icc.2 zero_le_one)]
        rfl
      refine (hΦ.mono (F b (columnPoint above (g 1)))).injective (h1.trans ?_)
      show (0 : ℝ) = (Φ (F b (columnPoint above (g 1)), (0 : ℝ))).2
      rw [hΦ.slice _ (by simp)]
      simp
    obtain ⟨ε, hε, hfar⟩ : ∃ ε > (0 : ℝ), ∀ s ∈ Icc η 1, ε ≤ |τ s - columnSide above| := by
      have hsub : Icc η 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hη.1.le le_rfl
      obtain ⟨s₀, hs₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hη.2.le)
        (((hc.level_smooth.continuousOn.mono hsub).sub continuousOn_const).abs)
      refine ⟨|τ s₀ - columnSide above|, abs_pos.2 (sub_ne_zero.2 fun h => ?_), fun s hs => hmin hs⟩
      rcases eq_or_lt_of_le hs₀.2 with h1 | h1
      · rw [h1, hτ1] at h
        exact left_ne_zero_of_mul_eq_one (columnSide_mul_self above) h.symm
      · have := (hc.side s₀ ⟨hη.1.trans_le hs₀.1, h1⟩).2
        rw [h, abs_columnSide] at this
        exact lt_irrefl _ this
    obtain ⟨ε', hε', hsm⟩ : ∃ ε' > (0 : ℝ), ∀ t, |t - columnSide above| < ε' →
        |G t| ≤ ν₀ ∧ |e t| ≤ ν₀ := by
      obtain ⟨ε', hε', h⟩ := Metric.mem_nhds_iff.1
        (((hG.continuous.abs.tendsto _).eventually
          (gt_mem_nhds (show |G (columnSide above)| < ν₀ by simp [hG0, hν₀]))).and
          ((he.continuous.abs.tendsto _).eventually
            (gt_mem_nhds (show |e (columnSide above)| < ν₀ by simp [he0, hν₀]))))
      exact ⟨ε', hε', fun t ht => ⟨(h ht).1.le, (h ht).2.le⟩⟩
    refine ⟨min ε ε' / 4, by positivity, G, e, hG, he, hG0, he0, fun t ht => hsm t ?_,
      fun r' hr' => ?_⟩
    · linarith [min_le_right ε ε']
    obtain rfl := hN.assembled.eq_of_isVertical hr hr'
    refine ⟨g, τ, η, hη, hc, hτ1, hgraph, fun s hs hle => ?_⟩
    by_contra hlt
    linarith [hfar s ⟨(not_le.1 hlt).le, hs.2⟩, min_le_left ε ε']
  choose κ₁ hκ₁ G e hG he hG0 he0 hsmall hcol using hdata
  obtain ⟨κ, hκ, hκ32, hκle⟩ : ∃ κ > (0 : ℝ), κ ≤ 1 / 32 ∧ ∀ b above, κ ≤ κ₁ b above := by
    refine ⟨min (1 / 32)
      (Finset.univ.inf' ⟨(none : Option (X.Bulk × Bool)), Finset.mem_univ _⟩
        fun o => o.elim 1 fun p => κ₁ p.1 p.2), lt_min (by norm_num) ?_, min_le_left _ _,
      fun b above => (min_le_right _ _).trans
        (Finset.inf'_le (fun o => o.elim 1 fun p => κ₁ p.1 p.2)
          (Finset.mem_univ (some (b, above))))⟩
    refine (Finset.lt_inf'_iff _).2 ?_
    rintro (- | ⟨b, above⟩) -
    · exact one_pos
    · exact hκ₁ b above
  -- the motions of the plane
  let W : X.Bulk → Bool → ℝ → ℝ := fun b above => straightenShift κ (G b above) above
  let E : X.Bulk → Bool → ℝ → ℝ := fun b above => straightenShear κ (e b above) above
  have hWs : ∀ b above, ContDiff ℝ ∞ (W b above) := fun b above =>
    ((contDiff_heightCutoff _ _).comp (contDiff_id.sub contDiff_const)).mul (hG b above)
  have hEs : ∀ b above, ContDiff ℝ ∞ (E b above) := fun b above =>
    ((contDiff_heightCutoff _ _).comp (contDiff_id.sub contDiff_const)).mul (he b above)
  have hWE : ∀ b above t, |W b above t| ≤ ν₀ ∧ |E b above t| ≤ ν₀ := fun b above t => by
    by_cases ht : 2 * κ ≤ |t - columnSide above|
    · obtain ⟨h1, h2⟩ := straighten_eq_zero (G := G b above) (e := e b above) hκ ht
      simp [W, E, h1, h2, hν₀.le]
    · obtain ⟨h1, h2⟩ := hsmall b above t (by linarith [hκle b above, not_le.1 ht])
      simp only [W, E, straightenShift, straightenShear, abs_mul]
      constructor
      · refine (mul_le_mul ?_ h1 (abs_nonneg _) zero_le_one).trans_eq (_root_.one_mul _)
        exact (abs_of_nonneg (Real.smoothTransition.nonneg _)).trans_le
          (Real.smoothTransition.le_one _)
      · refine (mul_le_mul ?_ h2 (abs_nonneg _) zero_le_one).trans_eq (_root_.one_mul _)
        exact (abs_of_nonneg (Real.smoothTransition.nonneg _)).trans_le
          (Real.smoothTransition.le_one _)
  let Gv : X.Bulk → ℝ → ℝ × ℝ := fun b t =>
    W b true t • (columnSlot true, (1 : ℝ)) + W b false t • (columnSlot false, (1 : ℝ))
  let Ev : X.Bulk → ℝ → ℝ := fun b t => E b true t + E b false t
  have hsum : ∀ b above t, -(1 / 2) < columnSide above * t →
      Gv b t = W b above t • (columnSlot above, (1 : ℝ)) ∧ Ev b t = E b above t := by
    intro b above t ht
    have hfar : 2 * κ ≤ |t - columnSide (!above)| := by
      cases above <;>
        simp only [columnSide, Bool.not_false, Bool.not_true, if_true, Bool.false_eq_true,
          if_false, sub_neg_eq_add] at ht ⊢
      · linarith [neg_abs_le (t - 1)]
      · linarith [le_abs_self (t + 1)]
    obtain ⟨h1, h2⟩ := straighten_eq_zero (G := G b (!above)) (e := e b (!above)) hκ hfar
    cases above <;> simp only [Bool.not_false, Bool.not_true] at h1 h2 <;>
      simp [Gv, Ev, W, E, h1, h2]
  have hlow : ∀ b t, |t| ≤ 1 / 2 → Gv b t = 0 ∧ Ev b t = 0 := fun b t ht => by
    have hfar : ∀ above, 2 * κ ≤ |t - columnSide above| := fun above => by
      linarith [abs_sub_abs_le_abs_sub (columnSide above) t, abs_sub_comm (columnSide above) t,
        abs_columnSide above]
    obtain ⟨h1, h2⟩ := straighten_eq_zero (G := G b true) (e := e b true) hκ (hfar true)
    obtain ⟨h3, h4⟩ := straighten_eq_zero (G := G b false) (e := e b false) hκ (hfar false)
    simp [Gv, Ev, W, E, h1, h2, h3, h4]
  obtain ⟨hχs, hχ0, hχid, hχle⟩ := straightenTime_spec
  have htime : ∀ b t, Gv b (straightenTime t) = Gv b t ∧ Ev b (straightenTime t) = Ev b t :=
    fun b t => by
      by_cases ht : 1 / 4 ≤ |t|
      · rw [hχid t ht]; exact ⟨rfl, rfl⟩
      · have h1 := hlow b t (by linarith)
        have h2 := hlow b _ ((hχle t).trans (show |t| ≤ 1 / 2 by linarith))
        exact ⟨h2.1.trans h1.1.symm, h2.2.trans h1.2.symm⟩
  have hν₀μ : 6 * ν₀ ≤ μ := by linarith [min_le_left μ rad]
  have hGvb : ∀ b t, ‖Gv b t‖ ≤ μ := fun b t => by
    have hn : ∀ above, ‖((columnSlot above, (1 : ℝ)) : ℝ × ℝ)‖ ≤ 3 := fun above => by
      rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, norm_one,
        abs_of_nonneg (columnSlot_mem above).1]
      exact ⟨(columnSlot_mem above).2, by norm_num⟩
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    linarith [mul_le_mul (hWE b true t).1 (hn true) (norm_nonneg _) hν₀.le,
      mul_le_mul (hWE b false t).1 (hn false) (norm_nonneg _) hν₀.le]
  have hEvb : ∀ b t, |Ev b t| ≤ μ := fun b t => by
    linarith [abs_add_le (E b true t) (E b false t), (hWE b true t).2, (hWE b false t).2]
  have hplanes : ∀ b, ∃ ψ : Clasper.SupportedIsotopy 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ),
      ψ.support = Metric.closedBall 0 1 ∧
      (∀ t y, ‖y‖ < rad →
        ψ.toFun t y = y + (-Gv b t + (0, Ev b t * (y.1 - (Gv b t).1)))) ∧
      ∀ t y, Gv b t = 0 → Ev b t = 0 → ψ.toFun t y = y := fun b =>
    hplane (Gv b) (Ev b) (((hWs b true).smul contDiff_const).add
      ((hWs b false).smul contDiff_const)) ((hEs b true).add (hEs b false))
      (hlow b 0 (by norm_num)).1 (hlow b 0 (by norm_num)).2 (hGvb b) (hEvb b)
  choose ψ hψs hψ hψid using hplanes
  have himp : ∀ b, ∃ Ψ : Clasper.SupportedIsotopy (𝓡∂ 2) X.carrier,
      Ψ.support = F b '' (ψ b).support ∧
      ∀ t, ∀ q ∈ (F b).dom, Ψ.toFun t (F b q) = F b ((ψ b).toFun t q) := fun b =>
    (F b).exists_implant (ψ b) (by rw [hψs]; exact hball.trans (F b).rect_subset)
  choose Ψb hΨs hΨb using himp
  obtain ⟨Ψ, hΨsup, hΨ⟩ := Clasper.SupportedIsotopy.exists_disjointUnion Ψb fun i j hij => by
    show Disjoint _ _
    rw [hΨs, hΨs, hψs, hψs]
    exact (hN.disjoint i j hij).mono (image_mono (hball.trans (F i).rect_subset))
      (image_mono (hball.trans (F j).rect_subset))
  have hon : ∀ b, ∀ q ∈ (F b).dom, ∀ t, Ψ.toFun t (F b q) = F b ((ψ b).toFun t q) := by
    intro b q hq t
    rw [← hΨb b t q hq]
    by_cases h : F b q ∈ (Ψb b).support
    · exact hΨ b _ h t
    rw [(Ψb b).fixed t _ h]
    refine Ψ.fixed t _ fun hU => ?_
    rw [hΨsup] at hU
    obtain ⟨b', hb'⟩ := mem_iUnion.1 hU
    rcases eq_or_ne b' b with rfl | hne
    · exact h hb'
    · rw [hΨs, hψs] at hb'
      exact disjoint_left.1 (hN.disjoint b' b hne)
        (image_mono (hball.trans (F b').rect_subset) hb') ⟨q, hq, rfl⟩
  have hΨK : Ψ.support ⊆ K := by
    rw [hΨsup, iUnion_subset_iff]
    intro b
    rw [hΨs, hψs]
    exact (image_mono hball).trans (hKb b)
  -- trivial at the levels of the double
  have hGvσ : ∀ b above,
    Gv b (columnSide above) = 0 ∧ Ev b (columnSide above) = 0 := fun b above => by
    obtain ⟨h1, h2⟩ := hsum b above (columnSide above) (by rw [columnSide_mul_self]; norm_num)
    rw [h1, h2]
    simp [W, E, straightenShift, straightenShear, hG0, he0]
  have hχσ : ∀ above, straightenTime (columnSide above) = columnSide above := fun above =>
    hχid _ (by rw [abs_columnSide]; norm_num)
  have hend : ∀ above, ∀ x, Ψ.toFun (straightenTime (columnSide above)) x = x := fun above x => by
    rw [hχσ]
    by_cases hx : x ∈ Ψ.support
    · rw [hΨsup] at hx
      obtain ⟨b, hb⟩ := mem_iUnion.1 hx
      rw [hΨs, hψs] at hb
      obtain ⟨q, hq, rfl⟩ := hb
      rw [hon b q ((F b).rect_subset (hball hq)), hψid b _ _ (hGvσ b above).1 (hGvσ b above).2]
    · exact Ψ.fixed _ x hx
  have h1 : ∀ x, Ψ.toFun (straightenTime 1) x = x := hend true
  have hneg : ∀ x, Ψ.toFun (straightenTime (-1)) x = x := hend false
  set Mo := N.levelMotion hΦ Ψ hχs hχ0
  obtain ⟨hreg, hfix⟩ := N.levelMotion_keeps hΦ Ψ hΨK hχs hχ0 h1 hneg
  have hbase : ∀ x, Mo.base x = x := fun x => Ψ.map_zero x
  have hstr : ∀ b above r, N.IsVertical b above r → ∃ g' τ,
      IsColumnCoords (F b) Φ above (Mo.moved.strand r) (Mo.moved.framing r) g' τ ∧
      ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ s ∈ Icc 0 δ, g' s = 0 ∧ ∃ c : ℝ, 0 < columnSide above * c ∧
        (Mo.moved.framing r s).1 = (F b).diff (0, 0) (c, aF b * c) := by
    intro b above r hr
    obtain ⟨g, τ, η, hη, hc, hτ1, hgraph, hzone⟩ := hcol b above r hr
    have hτlow : ∀ s ∈ Icc (0 : ℝ) 1, -(1 / 2) < columnSide above * τ s := fun s hs => by
      rcases eq_or_lt_of_le hs.1 with rfl | h0
      · rw [hc.level_zero, columnSide_mul_self]; norm_num
      rcases eq_or_lt_of_le hs.2 with rfl | h1
      · rw [hτ1, mul_zero]; norm_num
      · linarith [(hc.side s ⟨h0, h1⟩).1]
    obtain ⟨g', hcoords, hδ⟩ := hc.straighten hΦ hη (hG b above) (he b above) hgraph hκ
      (fun s hs hle => hzone s hs (by linarith [hκle b above])) (M := Mo.toDiffeomorph)
      (fun s hs => by
        have hnb : ∀ᶠ z in 𝓝 ((columnPoint above (g s), τ s) : (ℝ × ℝ) × ℝ),
            z.1 ∈ (F b).dom ∧ -(1 / 2) < columnSide above * z.2 :=
          ((continuous_fst.tendsto _).eventually
            ((F b).isOpen_dom.mem_nhds (hc.mem_dom hs))).and
            (((continuous_const.mul continuous_snd).tendsto _).eventually
              (lt_mem_nhds (hτlow s hs)))
        have happ : ∀ z : (ℝ × ℝ) × ℝ, z.1 ∈ (F b).dom →
            Mo.toDiffeomorph (levelChart (F b) Φ z) =
              levelChart (F b) Φ ((ψ b).toFun (straightenTime z.2) z.1, z.2) := fun z hz => by
          show levelLift Ψ hχs Φ 1 (Φ (F b z.1, z.2)) = _
          rw [levelLift_apply_coord, hon b _ hz]
          rfl
        by_cases hin : |τ s - columnSide above| ≤ 2 * κ
        · have hgs : ‖columnPoint above (g s)‖ < rad := by
            have hg := (hsmall b above (τ s) (by linarith [hκle b above])).1
            rw [← (hgraph s ⟨hs.1, hzone s hs (by linarith [hκle b above])⟩).1] at hg
            have hs1 := columnSlot_mem above
            rw [columnPoint, Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_mul, abs_of_nonneg hs1.1]
            constructor <;> nlinarith [min_le_right μ rad, abs_nonneg (g s), hs1.2]
          filter_upwards [hnb, (continuous_fst.norm.tendsto _).eventually (gt_mem_nhds hgs)]
            with z ⟨hz, hzt⟩ hzn
          rw [Function.comp_apply, happ z hz, hψ b _ _ hzn, (htime b z.2).1, (htime b z.2).2,
            (hsum b above z.2 hzt).1, (hsum b above z.2 hzt).2]
          refine congrArg (levelChart (F b) Φ) (Prod.ext (Prod.ext ?_ ?_) rfl) <;>
            simp [straightenMap, W, E] <;> ring
        · filter_upwards [hnb, ((continuous_snd.sub continuous_const).abs.tendsto _).eventually
            (lt_mem_nhds (not_le.1 hin))] with z ⟨hz, hzt⟩ hfar
          obtain ⟨hw0, he0'⟩ :=
            straighten_eq_zero (G := G b above) (e := e b above) hκ (le_of_lt hfar)
          obtain ⟨e1, e2⟩ := hsum b above z.2 hzt
          rw [Function.comp_apply, happ z hz, hψid b _ _
            (by rw [(htime b z.2).1, e1]; simp [W, hw0]) (by rw [(htime b z.2).2, e2]; exact he0')]
          refine congrArg (levelChart (F b) Φ) (Prod.ext (Prod.ext ?_ ?_) rfl) <;>
            simp [straightenMap, hw0, he0'])
    exact ⟨g', τ, hcoords, hδ⟩
  have hprep : Mo.moved.IsPrepared D depth proj F := by
    have h := (N.isFlatOnPlanar_levelMotion hΦ Ψ hχs hχ0 hN.slice).isPrepared_moved hN
      (fun b q _ => hbase (F b q)) hN.disjoint hreg hfix fun b above r hr => by
        obtain ⟨g', τ, hc, -⟩ := hstr b above r hr
        exact hc.isPlainColumn hΦ (hKb b)
    have hsymm : ∀ y, Mo.base.symm y = y := fun y => Ψ.invFun_zero y
    have e1 : (fun y => depth (Mo.base.symm y)) = depth := funext fun y => congrArg depth (hsymm y)
    have e2 : (fun y => Mo.base (proj (Mo.base.symm y))) = proj :=
      funext fun y => (hbase _).trans (congrArg proj (hsymm y))
    exact e1 ▸ e2 ▸ h
  refine ⟨Mo.moved, hprep, N.haveEqualVectors_levelMotion Z hΦ Ψ hΨK hχs hχ0 h1 hneg,
    fun b above r hr => ?_⟩
  obtain ⟨g', τ, hc, δ, hδ, hvert⟩ := hstr b above r hr
  refine ⟨δ, hδ, fun s hs => ?_⟩
  obtain ⟨hg0, c, hcσ, hν⟩ := hvert s hs
  refine ⟨?_, c / u b, ?_, ?_⟩
  · rw [hc.eq s ⟨hs.1, hs.2.trans hδ.2.le⟩, hg0]
    refine (hΦ.fst _).trans ?_
    simp [columnPoint, (F b).map_zero]
  · rw [← mul_div_assoc]
    exact div_pos hcσ (hu b)
  · rw [hν, haF b, smul_smul, div_mul_cancel₀ _ (hu b).ne', ← map_smul]
    exact congrArg _ (Prod.ext (by simp) (by simp [mul_comm]))

end DefectTQFT.FRS

end
