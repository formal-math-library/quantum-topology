/-
The ribbon of the boundary field in a half disc.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Crossing.Leg
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Half.Ball
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Splice.Basic

/-!
# The leg of a half disc

A half disc has at most the insertion at its centre.  Its field coupon has a ribbon which rises
from below the band over this point, and there is no other ribbon in the collar under the half
disc.  Networks nice in the half disc which agree outside it thus agree below their coupons there.

## Main results

* `DefectTQFT.FRS.IsHalfDiscPart.exists_field_leg`: the field and its ribbon.
* `DefectTQFT.FRS.IsHalfDiscPart.field_unique`: one field at most.
* `DefectTQFT.FRS.IsHalfDiscPart.leg_range`: the ribbons under the half ball.
* `DefectTQFT.FRS.agreeOn_compl_of_halfDisc`: the agreement below the coupons.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}
  {P : Model D} {W : Net.Disc X.carrier} {R : ℝ} {N N' : Network X}

/-- A field coupon of its shape has its ribbon at the second place of the bottom base. -/
theorem Network.exists_leg_of_shape {c : Fin N.graph.coupons} {β : X.Bdry}
    (hc : N.kind c = .boundaryField β) (hshape : N.HasShape c) :
    ∃ r, N.IsBoundaryLeg β r ∧ (r, true) ∈ N.graph.legs c false ∧
      N.colouring.ribbon r = X.bdryColour β ∧
      (N.strand r 1).1 ∈ N.plaque c '' unitSquare := by
  obtain ⟨bot, top, ⟨hl, -⟩, hbot, -, -⟩ := hshape
  rw [hc] at hbot
  obtain ⟨m, r, rfl⟩ : ∃ m r, bot = [m, r] :=
    List.length_eq_two.1 (by simpa [CouponKind.bottom] using congrArg List.length hbot)
  have hm : (r, true) ∈ N.graph.legs c false := by simp [hl]
  refine ⟨r, ⟨c, hc, by simp [hl]⟩, hm, ?_, ?_⟩
  · simp [CouponKind.bottom] at hbot
    exact hbot.2
  obtain ⟨xs, -, hxs, hF⟩ := N.legs_attached c false
  obtain ⟨i, hi, hie⟩ := List.getElem_of_mem hm
  obtain ⟨hlen, hget⟩ := List.forall₂_iff_get.1 hF
  have hat := (hget i hi (hlen ▸ hi)).1
  simp only [List.get_eq_getElem, hie] at hat
  exact ⟨_, ⟨Ioo_subset_Icc_self (hxs _ (List.getElem_mem _)), by simp [level]⟩,
    (congrArg Prod.fst hat).symm.trans (by simp [level])⟩

/-- A coupon of a field over the half ball which reaches the depth `1` has its shape and lies
above the band. -/
theorem IsHalfBall.field_shape (hB : IsHalfBall P W R N) {c : Fin N.graph.coupons} {β : X.Bdry}
    (hc : N.kind c = .boundaryField β) {q : ℝ × ℝ} (hq : q ∈ unitSquare)
    (hqW : N.plaque c q ∈ P.reach (halfBall W R)) (hd : P.depth (N.plaque c q) ≤ 1) :
    N.HasShape c ∧ ∀ q' ∈ unitSquare, 1 / 2 < P.depth (N.plaque c q') := by
  rcases hB.planar.coupon c q hq hqW with ⟨-, h⟩ | ⟨hh, -, -, -, -, h⟩
  · exact absurd hd (not_le.2 (h q hq))
  refine ⟨?_, h⟩
  rcases hh with ⟨y, hy, -⟩ | ⟨b, -, hshape⟩
  · simp [hc] at hy
  · exact hshape

/-- The centre is in the half ball. -/
theorem IsHalfBall.centrePt_mem (hB : IsHalfBall P W R N) : W.centrePt ∈ halfBall W R :=
  hB.carrier_subset (W.openPart_subset_carrier W.centrePt_mem_openPart)

/-- Two ribbons over the centre have one point at each depth in the band. -/
theorem IsHalfDiscPart.leg_point_eq (h : IsHalfDiscPart P N W) (hB : IsHalfBall P W R N)
    (h' : IsHalfDiscPart P N' W) (hB' : IsHalfBall P W R N') {b b' : X.Bdry}
    {r : Fin N.graph.ribbons} {r' : Fin N'.graph.ribbons} (hb : N.IsBoundaryLeg b r)
    (hb' : N'.IsBoundaryLeg b' r') (hpt : X.bdryPt b = W.centrePt)
    (hpt' : X.bdryPt b' = W.centrePt) {s u : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1)
    (hd : 1 / 2 ≤ P.depth (N.strand r s).1)
    (he : P.depth (N.strand r s).1 = P.depth (N'.strand r' u).1) :
    N.strand r s = N'.strand r' u := by
  obtain ⟨hlt, hpr⟩ := (h.leg_line b r hb).2.2 s hs
  obtain ⟨hlt', hpr'⟩ := (h'.leg_line b' r' hb').2.2 u hu
  have hfst : (N.strand r s).1 = (N'.strand r' u).1 :=
    P.isCollar.2.2.2.2.injOn hlt.le hlt'.le
      (Prod.ext ((hpr.trans hpt).trans (hpr'.trans hpt').symm) he)
  have hin : (N.strand r s).1 ∈ P.reach (halfBall W R) :=
    Or.inr ⟨hd, hlt, by rw [hpr, hpt]; exact hB.centrePt_mem⟩
  exact Prod.ext hfst ((hB.planar.slice r s hs hin).trans
    (hB'.planar.slice r' u hu (hfst ▸ hin)).symm)

/-- Two ribbons over the centre which cross the band are one. -/
theorem IsHalfDiscPart.leg_eq (h : IsHalfDiscPart P N W) (hB : IsHalfBall P W R N)
    {b b' : X.Bdry} {r r' : Fin N.graph.ribbons} (hb : N.IsBoundaryLeg b r)
    (hb' : N.IsBoundaryLeg b' r') (hpt : X.bdryPt b = W.centrePt)
    (hpt' : X.bdryPt b' = W.centrePt) {s s' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hs' : s' ∈ Icc (0 : ℝ) 1) (hd : 1 / 2 ≤ P.depth (N.strand r s).1)
    (hd' : 1 / 2 ≤ P.depth (N.strand r' s').1) : r = r' := by
  obtain ⟨u, hu, hdu⟩ := intermediate_value_Icc hs.1
    ((P.continuousOn_depth_strand N r).mono (Icc_subset_Icc_right hs.2))
    ⟨(h.leg_line b r hb).1.le, hd⟩
  obtain ⟨u', hu', hdu'⟩ := intermediate_value_Icc hs'.1
    ((P.continuousOn_depth_strand N r').mono (Icc_subset_Icc_right hs'.2))
    ⟨(h.leg_line b' r' hb').1.le, hd'⟩
  have huI : u ∈ Icc (0 : ℝ) 1 := Icc_subset_Icc_right hs.2 hu
  have huI' : u' ∈ Icc (0 : ℝ) 1 := Icc_subset_Icc_right hs'.2 hu'
  exact (N.strand_injective r r' u huI u' huI'
    (h.leg_point_eq hB h hB hb hb' hpt hpt' huI huI' (le_of_eq hdu.symm)
      (hdu.trans hdu'.symm))).1

/-- The insertion at the centre has a field coupon in the half disc, with a ribbon from below. -/
theorem IsHalfDiscPart.exists_field_leg (h : IsHalfDiscPart P N W) (hB : IsHalfBall P W R N)
    {β : X.Bdry} (hβ : X.bdryPt β = W.centrePt) :
    ∃ c r, N.kind c = .boundaryField β ∧ N.IsBoundaryLeg β r ∧
      N.plaque c '' unitSquare ⊆ P.reach W.openPart ∧
      P.push W.centrePt ∈ N.plaque c '' unitSquare ∧
      (N.strand r 1).1 ∈ N.plaque c '' unitSquare ∧ P.depth (N.strand r 0).1 < 1 / 2 := by
  have hW : W.centrePt ∈ W.carrier := W.openPart_subset_carrier W.centrePt_mem_openPart
  obtain ⟨c, hc, hpush⟩ := h.field β (hβ ▸ hW)
  rw [hβ] at hpush
  have hreach : P.push W.centrePt ∈ P.reach W.carrier := P.push_mem_reach_iff.2 hW
  obtain ⟨q, hq, hqe⟩ := id hpush
  have hd : P.depth (N.plaque c q) = 1 := by
    rw [hqe]
    exact (P.push_boundary _ (hβ ▸ X.bdryPt_boundary β)).1
  obtain ⟨hshape, -⟩ := hB.field_shape hc hq
    (hqe ▸ P.push_mem_reach_iff.2 hB.centrePt_mem) hd.le
  obtain ⟨r, hr, -, -, hend⟩ := Network.exists_leg_of_shape hc hshape
  exact ⟨c, r, hc, hr, (h.coupon c).resolve_right fun hdis =>
    hdis.notMem_of_mem_left hpush hreach, hpush, hend, (h.leg_line β r hr).1⟩

/-- In the half disc there is at most one field which reaches the depth `1`, and it is that of the
centre. -/
theorem IsHalfDiscPart.field_unique (h : IsHalfDiscPart P N W) (hB : IsHalfBall P W R N)
    {c : Fin N.graph.coupons} {β : X.Bdry} (hc : N.kind c = .boundaryField β)
    (hcW : N.plaque c '' unitSquare ⊆ P.reach W.openPart)
    (hd : ∃ q ∈ unitSquare, P.depth (N.plaque c q) ≤ 1) :
    X.bdryPt β = W.centrePt ∧ ∀ c' β', N.kind c' = .boundaryField β' →
      N.plaque c' '' unitSquare ⊆ P.reach W.openPart →
      (∃ q ∈ unitSquare, P.depth (N.plaque c' q) ≤ 1) → c' = c := by
  have key : ∀ c β, N.kind c = .boundaryField β → N.plaque c '' unitSquare ⊆ P.reach W.openPart →
      (∃ q ∈ unitSquare, P.depth (N.plaque c q) ≤ 1) →
      X.bdryPt β = W.centrePt ∧ ∃ r, N.IsBoundaryLeg β r ∧ (r, true) ∈ N.graph.legs c false ∧
        1 / 2 ≤ P.depth (N.strand r 1).1 := by
    intro c β hc hcW hd
    obtain ⟨q, hq, hdq⟩ := hd
    obtain ⟨hshape, hhalf⟩ := hB.field_shape hc hq (P.reach_mono
      (W.openPart_subset_carrier.trans hB.carrier_subset) (hcW (mem_image_of_mem _ hq))) hdq
    obtain ⟨r, hr, hm, -, hend⟩ := Network.exists_leg_of_shape hc hshape
    obtain ⟨hlt, hpr⟩ := (h.leg_line β r hr).2.2 1 (right_mem_Icc.2 zero_le_one)
    have hW : X.bdryPt β ∈ W.openPart := by
      rcases hcW hend with ⟨y, -, hy⟩ | hy
      · exact absurd (hy ▸ P.one_le_depth_push y) (not_le.2 hlt)
      · exact hpr ▸ hy.2.2
    refine ⟨hB.marks ⟨Or.inr ⟨β, rfl⟩, hB.carrier_subset (W.openPart_subset_carrier hW)⟩,
      r, hr, hm, ?_⟩
    obtain ⟨q', hq', hqe⟩ := hend
    exact hqe ▸ (hhalf q' hq').le
  obtain ⟨hpt, r, hr, hm, hhalf⟩ := key c β hc hcW hd
  refine ⟨hpt, fun c' β' hc' hcW' hd' => ?_⟩
  obtain ⟨hpt', r', hr', hm', hhalf'⟩ := key c' β' hc' hcW' hd'
  obtain rfl := h.leg_eq hB hr hr' hpt hpt' (right_mem_Icc.2 zero_le_one)
    (right_mem_Icc.2 zero_le_one) hhalf hhalf'
  by_contra hne
  exact N.graph.legs_disjoint c' false c false (fun e => hne (Prod.mk.inj e).1) hm' hm

/-- A ribbon of a boundary field which reaches the half ball rises over the centre from below
into a field coupon in the half disc, and carries the colour of its insertion. -/
theorem IsHalfDiscPart.leg_range (h : IsHalfDiscPart P N W) (hB : IsHalfBall P W R N)
    {b : X.Bdry} {r : Fin N.graph.ribbons} (hb : N.IsBoundaryLeg b r) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hmem : (N.strand r s).1 ∈ P.reach (halfBall W R)) :
    X.bdryPt b = W.centrePt ∧ N.colouring.ribbon r = X.bdryColour b ∧
      ∃ c, N.kind c = .boundaryField b ∧ N.plaque c '' unitSquare ⊆ P.reach W.openPart ∧
        (N.strand r 1).1 ∈ N.plaque c '' unitSquare := by
  obtain ⟨hlt, hpr⟩ := (h.leg_line b r hb).2.2 s hs
  obtain ⟨hd, hproj⟩ : 1 / 2 ≤ P.depth (N.strand r s).1 ∧ X.bdryPt b ∈ halfBall W R := by
    rcases hmem with ⟨y, -, hy⟩ | hy
    · exact absurd (hy ▸ P.one_le_depth_push y) (not_le.2 hlt)
    · exact ⟨hy.1, hpr ▸ hy.2.2⟩
  have hpt : X.bdryPt b = W.centrePt := hB.marks ⟨Or.inr ⟨b, rfl⟩, hproj⟩
  obtain ⟨c, r₀, hc, hr₀, hcW, hpush, -, -⟩ := h.exists_field_leg hB hpt
  obtain ⟨q, hq, hqe⟩ := id hpush
  obtain ⟨hshape, hhalf⟩ := hB.field_shape hc hq (hqe ▸ P.push_mem_reach_iff.2 hB.centrePt_mem)
    (by rw [hqe, (P.push_boundary _ (hpt ▸ X.bdryPt_boundary b)).1])
  obtain ⟨r₁, hr₁, -, hcol, hend⟩ := Network.exists_leg_of_shape hc hshape
  obtain ⟨q', hq', hqe'⟩ := id hend
  obtain rfl := h.leg_eq hB hb hr₁ hpt hpt hs (right_mem_Icc.2 zero_le_one) hd
    (hqe' ▸ (hhalf q' hq').le)
  exact ⟨hpt, hcol, c, hc, hcW, hend⟩

/-- Below the coupons a point of a ribbon under the half disc is one of the second network, run
and coloured alike. -/
theorem exists_sameAt_halfDisc (h : IsHalfDiscPart P N W) (h' : IsHalfDiscPart P N' W)
    (hB : IsHalfBall P W R N) (hB' : IsHalfBall P W R N')
    (hagree : Network.AgreeOn D.height N N' (P.reach W.openPart)ᶜ) {d₀ : ℝ} (hd₀ : d₀ < 1)
    (hcoupon : ∀ M : Network X, M = N ∨ M = N' → ∀ c, ∀ q ∈ unitSquare,
      M.plaque c q ∈ P.reach W.openPart → d₀ < P.depth (M.plaque c q))
    {r : Fin N.graph.ribbons} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hmem : (N.strand r s).1 ∈ P.reach W.openPart)
    (hd : P.depth (N.strand r s).1 < d₀)
    (hh : (N.strand r s).2 ^ 2 < D.height (N.strand r s).1) :
    ∃ ρ, ∃ w ∈ Icc (0 : ℝ) 1,
      SameAt (N.strand r) (N.framing r) s (N'.strand ρ) (N'.framing ρ) w ∧
        N.colouring.ribbon r = N'.colouring.ribbon ρ := by
  have hball : P.reach W.openPart ⊆ P.reach (halfBall W R) :=
    P.reach_mono (W.openPart_subset_carrier.trans hB.carrier_subset)
  obtain ⟨b, hb, -⟩ := hB.planar.outer r s hs (hball hmem) (hd.trans hd₀)
  obtain ⟨hpt, hcol, c, -, hcW, hend⟩ := h.leg_range hB hb hs (hball hmem)
  obtain ⟨h0, hmono, hline⟩ := h.leg_line b r hb
  obtain ⟨c', ρ, -, hρ, hcW', -, hend', h0'⟩ := h'.exists_field_leg hB' hpt
  obtain ⟨-, hmono', hline'⟩ := h'.leg_line b ρ hρ
  have hbound : ∀ {M : Network X}, M = N ∨ M = N' → ∀ {c} {x : X.carrier},
      M.plaque c '' unitSquare ⊆ P.reach W.openPart → x ∈ M.plaque c '' unitSquare →
        d₀ < P.depth x := by
    rintro M hM c x hsub ⟨q, hq, rfl⟩
    exact hcoupon M hM c q hq (hsub (mem_image_of_mem _ hq))
  have h1 : d₀ < P.depth (N.strand r 1).1 := hbound (Or.inl rfl) hcW hend
  have h1' : d₀ < P.depth (N'.strand ρ 1).1 := hbound (Or.inr rfl) hcW' hend'
  have hband : ∀ v ∈ Icc (0 : ℝ) 1, 1 / 2 ≤ P.depth (N.strand r v).1 →
      (N.strand r v).1 ∈ P.reach (halfBall W R) := fun v hv hdv =>
    Or.inr ⟨hdv, (hline v hv).1, by rw [(hline v hv).2, hpt]; exact hB.centrePt_mem⟩
  have hpoint : ∀ v ∈ Icc (0 : ℝ) 1, P.depth (N.strand r v).1 ∈ Ico (1 / 2) d₀ →
      ∃ w ∈ Icc (0 : ℝ) 1, N.strand r v = N'.strand ρ w := fun v hv hdv => by
    obtain ⟨w, hw, e⟩ := intermediate_value_Icc zero_le_one (P.continuousOn_depth_strand N' ρ)
      (show P.depth (N.strand r v).1 ∈ Icc _ _ from
        ⟨(h0'.trans_le hdv.1).le, (hdv.2.trans h1').le⟩)
    exact ⟨w, hw, h.leg_point_eq hB h' hB' hb hρ hpt hpt hv hw hdv.1 e.symm⟩
  have hds : P.depth (N.strand r s).1 ∈ Ico (1 / 2) d₀ := by
    refine ⟨?_, hd⟩
    rcases hmem with ⟨y, -, hy⟩ | hy
    · exact absurd (hy ▸ P.one_le_depth_push y) (not_le.2 (hd.trans hd₀))
    · exact hy.1
  obtain ⟨u, hu, hp⟩ := hpoint s hs hds
  have hdu : P.depth (N'.strand ρ u).1 = P.depth (N.strand r s).1 := by rw [hp]
  have hsI : s ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hs.1 fun e => by rw [← e] at hds; linarith [hds.1],
      lt_of_le_of_ne hs.2 fun e => by rw [e] at hds; linarith [hds.2]⟩
  have huI : u ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hu.1 fun e => by rw [← e] at hdu; linarith [hds.1],
      lt_of_le_of_ne hu.2 fun e => by rw [e] at hdu; linarith [hds.2]⟩
  have hcs := (N.strand_contMDiffOn r).continuousOn.continuousAt (Icc_mem_nhds hsI.1 hsI.2)
  have hev : ∀ᶠ v in 𝓝 s, (N.strand r v).2 ^ 2 < D.height (N.strand r v).1 :=
    ((hcs.snd.pow 2).eventually_lt
      ((D.isBoundaryDefining.contMDiff.continuous.continuousAt).comp hcs.fst) hh)
  have hcover : ∀ᶠ v in 𝓝 s, ∃ ρ', ∃ w ∈ Icc (0 : ℝ) 1, N.strand r v = N'.strand ρ' w := by
    filter_upwards [((P.continuousOn_depth_strand N r).continuousAt
      (Icc_mem_nhds hsI.1 hsI.2)).preimage_mem_nhds (Iio_mem_nhds hds.2),
      Icc_mem_nhds hsI.1 hsI.2, hev] with v hv hvI hvh
    rcases lt_or_ge (P.depth (N.strand r v).1) (1 / 2) with hlow | hlow
    · -- below the band both are the rest
      have hz : (⟨N.strand r v, (1 : ℝ) • curveVelocity (N.strand r) v,
          (1 : ℝ) • N.framing r v + (0 : ℝ) • curveVelocity (N.strand r) v,
          N.colouring.ribbon r⟩ : Σ x : X.carrier × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x ×
            TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C) ∈ N.strandFigure D.height :=
        ⟨r, v, hvI, hvh, 1, one_pos, 1, one_pos, 0, rfl⟩
      obtain ⟨ρ', w, hw, -, a, -, b₀, -, c₀, e⟩ :=
        ((Set.ext_iff.1 hagree.1 _).1 ⟨hz, fun hin => by
          rcases hin with ⟨y, -, hy⟩ | hy
          · have := hy ▸ P.one_le_depth_push y
            linarith
          · linarith [hy.1]⟩).1
      exact ⟨ρ', w, hw, congrArg Sigma.fst e⟩
    · exact ⟨ρ, hpoint v hvI ⟨hlow, hv⟩⟩
  obtain ⟨η, ψ, hη, hI, hψs, hψc, hψ, -⟩ := Network.exists_germ hsI huI hp hcover
  have hψm : StrictMonoOn ψ (Icc (s - η) (s + η)) := fun v hv v' hv' hlt => by
    have hd : ∀ v ∈ Icc (s - η) (s + η),
        P.depth (N'.strand ρ (ψ v)).1 = P.depth (N.strand r v).1 := fun v hv => by
      rw [(hψ v hv).2]
    refine (hmono'.lt_iff_lt (Ioo_subset_Icc_self (hψ v hv).1)
      (Ioo_subset_Icc_self (hψ v' hv').1)).1 ?_
    show P.depth (N'.strand ρ (ψ v)).1 < P.depth (N'.strand ρ (ψ v')).1
    rw [hd v hv, hd v' hv']
    exact hmono (Ioo_subset_Icc_self (hI hv)) (Ioo_subset_Icc_self (hI hv')) hlt
  have hr := hband s hs hds.1
  refine ⟨ρ, u, hu, ⟨hp, ?_, ?_⟩, ?_⟩
  · rw [hB.planar.framing r s hs hr, hB'.planar.framing ρ u hu (hp ▸ hr)]
  · have := Network.exists_velocity_eq_smul hI hψc hψm
      (show s ∈ Ioo (s - η) (s + η) from ⟨by linarith, by linarith⟩) hψ
    rwa [hψs] at this
  · exact hcol.trans (h'.leg_range hB' hρ hu (hp ▸ hr)).2.1.symm

/-- **Agreement off a set which holds the shallow part of the half disc.**  Networks nice in a
half disc which agree outside it agree off every set that holds their points over the half disc,
save points of the collar below all coupons there. -/
theorem agreeOn_compl_of_halfDisc (h : IsHalfDiscPart P N W) (h' : IsHalfDiscPart P N' W)
    (hB : IsHalfBall P W R N) (hB' : IsHalfBall P W R N')
    (hagree : Network.AgreeOn D.height N N' (P.reach W.openPart)ᶜ) {T : Set X.carrier} {d₀ : ℝ}
    (hd₀ : d₀ < 1)
    (hcoupon : ∀ M : Network X, M = N ∨ M = N' → ∀ c, ∀ q ∈ unitSquare,
      M.plaque c q ∈ P.reach W.openPart → M.plaque c q ∈ T ∧ d₀ < P.depth (M.plaque c q))
    (hT : ∀ M : Network X, M = N ∨ M = N' → ∀ x ∈ M.trace, x ∈ P.reach W.openPart → x ∉ T →
      P.depth x < d₀) :
    Network.AgreeOn D.height N N' Tᶜ := by
  have hone : ∀ {N N' : Network X}, IsHalfDiscPart P N W → IsHalfDiscPart P N' W →
      IsHalfBall P W R N → IsHalfBall P W R N' →
      Network.AgreeOn D.height N N' (P.reach W.openPart)ᶜ →
      (∀ M : Network X, M = N ∨ M = N' → ∀ c, ∀ q ∈ unitSquare,
        M.plaque c q ∈ P.reach W.openPart → M.plaque c q ∈ T ∧ d₀ < P.depth (M.plaque c q)) →
      (∀ M : Network X, M = N ∨ M = N' → ∀ x ∈ M.trace, x ∈ P.reach W.openPart → x ∉ T →
        P.depth x < d₀) →
      {z ∈ N.strandFigure D.height | z.1.1 ∈ Tᶜ} ⊆ {z ∈ N'.strandFigure D.height | z.1.1 ∈ Tᶜ} ∧
        {w ∈ N.couponFigure | ∃ q, (w.1 q).1 ∈ Tᶜ} ⊆
          {w ∈ N'.couponFigure | ∃ q, (w.1 q).1 ∈ Tᶜ} := by
    intro N N' h h' hB hB' hagree hcoupon hT
    refine ⟨?_, ?_⟩
    · rintro z ⟨hz, hzT⟩
      refine ⟨?_, hzT⟩
      obtain ⟨r, s, hs, hh, α, hα, β, hβ, γ, rfl⟩ := id hz
      by_cases hin : (N.strand r s).1 ∈ P.reach W.openPart
      · obtain ⟨ρ, w, hw, hsame, hcol⟩ := exists_sameAt_halfDisc h h' hB hB' hagree hd₀
          (fun M hM c q hq hq' => (hcoupon M hM c q hq hq').2) hs hin
          (hT N (Or.inl rfl) _ (Or.inr (mem_iUnion.2 ⟨r, s, hs, rfl⟩)) hin hzT) hh
        exact Network.mem_strandFigure_of_sameAt hw hsame hcol hh hα hβ
      · exact ((Set.ext_iff.1 hagree.1 _).1 ⟨hz, hin⟩).1
    · rintro w ⟨hw, q, hq⟩
      refine ⟨((Set.ext_iff.1 hagree.2 w).1 ⟨hw, q, fun hin => hq ?_⟩).1, q, hq⟩
      obtain ⟨c, hc⟩ := Network.exists_plaque_of_mem_couponFigure hw
      obtain ⟨q', hq', he⟩ := hc q
      rw [he] at hin ⊢
      exact (hcoupon N (Or.inl rfl) c q' hq' hin).1
  obtain ⟨h1, h2⟩ := hone h h' hB hB' hagree hcoupon hT
  obtain ⟨h3, h4⟩ := hone h' h hB' hB hagree.symm (fun M hM => hcoupon M hM.symm)
    (fun M hM => hT M hM.symm)
  exact ⟨Subset.antisymm h1 h3, Subset.antisymm h2 h4⟩

end DefectTQFT.FRS

end
