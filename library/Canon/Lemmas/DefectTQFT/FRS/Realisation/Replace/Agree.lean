/-
The figures of a replacement over the disc and elsewhere.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Replace.Points
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Crossing.Leg
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Crossing.Depth

/-!
# Agreement of replacements

## Main results

* `DefectTQFT.FRS.IsReplacement.agreeOn_reach`: over all of the collar and the pushed disc a
  replacement agrees with the network the content is taken from.
* `DefectTQFT.FRS.IsReplacement.agreeOn_compl`: elsewhere with the other.
-/

open CategoryTheory MonoidalCategory Set Filter Metric
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}
  {P : Model D} {G V E G' V' E' : Set X.carrier} {disc disc' : X.carrier → Net.Disc X.carrier}
  {K K' H : Network X} {q : X.carrier} {c : ℝ}

/-- At depth `c` over an open set one is at the frontier of the region over it. -/
theorem Model.mem_closure_openReach_of_depth_eq (P : Model D) {S : Set X.carrier} (hS : IsOpen S)
    {x : X.carrier} (hc0 : 0 < c) (hc1 : c < 1) (hd : P.depth x = c) (hp : P.proj x ∈ S) :
    x ∈ closure (P.openReach c S) := by
  have hint : x ∈ (𝓡∂ 2).interior X.carrier := by
    rw [← ModelWithCorners.compl_boundary]
    intro h
    linarith [(P.isCollar.1.eq_zero_iff _).2 h]
  by_contra hx
  have hmax : ∀ᶠ y in 𝓝 x, P.depth y ≤ c := by
    filter_upwards [(isClosed_closure.isOpen_compl.mem_nhds hx),
      P.continuous_depth.continuousAt.preimage_mem_nhds (Iio_mem_nhds (hd.trans_lt hc1)),
      (P.continuousAt_proj (hd.le.trans hc1.le)).preimage_mem_nhds (hS.mem_nhds hp)]
      with y h1 h2 h3
    exact not_lt.1 fun h => h1 (subset_closure (Or.inr ⟨h, h2, h3⟩))
  refine P.isCollar.mfderiv_ne_zero (hd.le.trans hc1.le) ?_
  have hnhd : range (𝓡∂ 2) ∈ 𝓝 (extChartAt (𝓡∂ 2) x x) := mem_interior_iff_mem_nhds.1 hint
  have hsymm : (extChartAt (𝓡∂ 2) x).symm (extChartAt (𝓡∂ 2) x x) = x :=
    extChartAt_to_inv x
  have hcont : ContinuousAt (extChartAt (𝓡∂ 2) x).symm (extChartAt (𝓡∂ 2) x x) :=
    continuousAt_extChartAt_symm x
  have hloc : IsLocalMax (writtenInExtChartAt (𝓡∂ 2) 𝓘(ℝ, ℝ) x P.depth)
      (extChartAt (𝓡∂ 2) x x) := by
    have := hcont.tendsto
    rw [hsymm] at this
    filter_upwards [this hmax] with y hy
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      Function.comp_def, id_eq, hsymm, hd]
    exact hy
  rw [(P.isCollar.1.contMDiff.contMDiffAt.mdifferentiableAt (by simp)).mfderiv,
    fderivWithin_of_mem_nhds hnhd, hloc.fderiv_eq_zero]
  rfl

namespace IsReplacement

variable (h : IsReplacement P G V E disc K G' V' E' disc' K' q c H)
include h

/-- Off the reach of the open disc the figure is that of the second network. -/
theorem agreeOn_compl :
    Network.AgreeOn D.height H K' (P.reach (disc q).openPart)ᶜ :=
  (h.splice.agreeOn_out h.coupon_right).mono
    (compl_subset_compl.2 (P.openReach_subset_reach h.half_lt.le _))

/-- **Over the reach of the open disc the figure is that of the first network.** -/
theorem agreeOn_reach : Network.AgreeOn D.height H K (P.reach (disc q).openPart) := by
  obtain ⟨U, -, hfr, -, -, hag, -⟩ := h.band
  refine Network.AgreeOn.of_inter_of_sdiff (O := P.openReach c (disc q).openPart)
    ((h.splice.agreeOn_in h.coupon_left).mono inter_subset_right) ?_
  refine ((h.splice.agreeOn_out h.coupon_right).mono fun x hx => hx.2).trans ?_
  refine Network.AgreeOn.of_inter_of_sdiff (O := {x | P.depth x = c}) ?_ ?_
  · refine (hag.symm).mono fun x hx => hfr ?_
    obtain ⟨⟨hx, hxO⟩, hd⟩ := hx
    have hd : P.depth x = c := hd
    rw [(P.isOpen_openReach h.lt_one (disc q).isOpen_openPart).frontier_eq]
    refine ⟨?_, hxO⟩
    rcases hx with ⟨y, -, rfl⟩ | ⟨-, -, hp⟩
    · exact absurd hd (h.lt_one.trans_le (P.one_le_depth_push y)).ne'
    exact P.mem_closure_openReach_of_depth_eq (disc q).isOpen_openPart
      (lt_trans (by norm_num) h.half_lt) h.lt_one hd hp
  -- the rest lies on the lines of the boundary fields
  have hband : ∀ x ∈ (P.reach (disc q).openPart \ P.openReach c (disc q).openPart) \
      {x | P.depth x = c}, P.depth x ∈ Ico (1 / 2) c ∧ P.proj x ∈ (disc q).openPart := by
    rintro x ⟨⟨⟨y, hy, rfl⟩ | ⟨h1, h2, h3⟩, hxO⟩, hd⟩
    · exact absurd (Or.inl ⟨y, hy, rfl⟩) hxO
    · exact ⟨⟨h1, lt_of_le_of_ne (not_lt.1 fun hlt => hxO (Or.inr ⟨hlt, h2, h3⟩)) hd⟩, h3⟩
  have hcoupon : ∀ {N : Network X}, (∀ i,
      N.plaque i '' RibbonGraphB.unitSquare ⊆ P.openReach c (disc q).openPart ∨
        Disjoint (N.plaque i '' RibbonGraphB.unitSquare) (P.reach (disc q).carrier)) →
      ∀ i, Disjoint (N.plaque i '' RibbonGraphB.unitSquare)
        ((P.reach (disc q).openPart \ P.openReach c (disc q).openPart) \
          {x | P.depth x = c}) := fun hN i =>
    (hN i).elim (fun hi => disjoint_left.2 fun x hx hx' => hx'.1.2 (hi hx)) fun hi =>
      hi.mono_right fun x hx => P.reach_mono (disc q).openPart_subset_carrier hx.1.1
  refine Network.agreeOn_of_sameAt (hcoupon h.coupon') (hcoupon h.coupon)
    (fun r s hs hx => ?_) fun r s hs hx => ?_
  · exact h.drawn'.exists_sameAt_leg h.drawn h.mem_union' h.mem_union h.disc_eq.symm h.lt_one
      (by rw [h.disc_eq]; exact h.coupon') (by rw [h.disc_eq]; exact h.coupon) hs (hband _ hx).1
      fun _ => h.disc_eq ▸ (disc q).openPart_subset_carrier (hband _ hx).2
  · exact h.drawn.exists_sameAt_leg h.drawn' h.mem_union h.mem_union' h.disc_eq h.lt_one
      h.coupon h.coupon' hs (hband _ hx).1
      fun _ => (disc q).openPart_subset_carrier (hband _ hx).2

end IsReplacement

end DefectTQFT.FRS

end
