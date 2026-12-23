/-
The figure of a settled network near the boundary.
-/
import Canon.DefectTQFT.Proofs.FRS.NormalForm.LegLaws
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Agree
import Canon.DefectTQFT.Proofs.FRS.Transport.Cobordism

/-!
# The figure near the boundary

Below the depth `1 / 2` a settled network with straight legs and with deeper boundary coupons shows
only the legs, so two of them with the legs framed alike have one figure there.

## Main results

* `DefectTQFT.FRS.Network.agreeOn_shallow`: legs framed alike give one figure near the boundary.
-/

open CategoryTheory MonoidalCategory Set Filter
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}
  {W : X.Bulk → Net.Disc X.carrier} {depth₀ : X.carrier → ℝ} {proj₀ : X.carrier → X.carrier}

/-- The ribbons of the first network below the depth `1 / 2` are in the figure of the second. -/
theorem Network.strandFigure_shallow {N N' : Network X} (hN : N.IsSettled D depth₀ proj₀ W)
    (hN' : N'.IsSettled D depth₀ proj₀ W) (hl : N.HasStraightLegs depth₀ proj₀)
    (hl' : N'.HasStraightLegs depth₀ proj₀)
    (hd : ∀ c, N.IsLineCoupon c → ∀ q ∈ RibbonGraphB.unitSquare,
      1 / 2 < depth₀ (N.plaque c q))
    (hd' : ∀ c, N'.IsLineCoupon c → ∀ q ∈ RibbonGraphB.unitSquare,
      1 / 2 < depth₀ (N'.plaque c q))
    {ν₀ : X.Bdry → X.carrier → EuclideanSpace ℝ (Fin 2) × ℝ}
    (hν : ∀ b r, N.IsBoundaryLeg b r → ∀ s ∈ Ioc (0 : ℝ) 1,
      depth₀ (N.strand r s).1 < 1 / 2 → N.framing r s = ν₀ b (N.strand r s).1)
    (hν' : ∀ b r, N'.IsBoundaryLeg b r → ∀ s ∈ Ioc (0 : ℝ) 1,
      depth₀ (N'.strand r s).1 < 1 / 2 → N'.framing r s = ν₀ b (N'.strand r s).1) :
    {z ∈ N.strandFigure D.height | z.1.1 ∈ {x | depth₀ x < 1 / 2}} ⊆
      {z ∈ N'.strandFigure D.height | z.1.1 ∈ {x | depth₀ x < 1 / 2}} := by
  rintro z ⟨⟨r, s, hs, hlt, a, ha, β, hβ, c₀, rfl⟩, hz⟩
  have hz' : depth₀ (N.strand r s).1 < 1 / 2 := hz
  refine ⟨?_, hz⟩
  obtain ⟨b, hb⟩ : ∃ b, N.IsBoundaryLeg b r := by
    rcases hN.collar_cases hs (by linarith) with h | h | ⟨c, hc, e, hleg, rfl⟩
    · linarith [hN.shifted.2.1 r h s hs]
    · exact h
    · obtain ⟨x, hx, hp⟩ := N.leg_point hleg
      rw [show (N.strand r (RibbonGraphB.level e)).1 = N.plaque c (x, RibbonGraphB.level (!e)) from
        congrArg Prod.fst hp] at hz'
      linarith [hd c hc _ (mk_level_mem_unitSquare hx (!e))]
  have hs0 : 0 < s := lt_of_le_of_ne hs.1 fun e => by
    rw [← e, (hN.leg b r hb).1, (D.isBoundaryDefining.eq_zero_iff _).2 (X.bdryPt_boundary b)]
      at hlt
    simp at hlt
  obtain ⟨r', hb'⟩ := hN'.exists_boundaryLeg b
  obtain ⟨c, hc, hr'⟩ := hb'
  have hend : 1 / 2 < depth₀ (N'.strand r' 1).1 := by
    obtain ⟨x, hx, hp⟩ := N'.leg_point (List.mem_of_getElem? hr')
    rw [show (N'.strand r' 1).1 = N'.plaque c (x, RibbonGraphB.level false) from
      congrArg Prod.fst hp]
    exact hd' c (Or.inl ⟨b, hc⟩) _ (mk_level_mem_unitSquare hx false)
  have hb' : N'.IsBoundaryLeg b r' := ⟨c, hc, hr'⟩
  obtain ⟨hdef, hsm, hfixb, hinj, hbij⟩ := hN.isCollar
  have hline := fun t ht => ((hl.line b r hb).2 t ht)
  have hline' := fun t ht => ((hl'.line b r' hb').2 t ht)
  obtain ⟨s', hs', he⟩ := intermediate_value_Icc zero_le_one
    (hdef.contMDiff.continuous.comp_continuousOn
      (continuous_fst.comp_continuousOn (N'.strand_contMDiffOn r').continuousOn))
    (show depth₀ (N.strand r s).1 ∈ Icc (depth₀ (N'.strand r' 0).1) (depth₀ (N'.strand r' 1).1) by
      refine ⟨?_, by linarith⟩
      rw [(hN'.leg b r' hb').1, (hdef.eq_zero_iff _).2 (X.bdryPt_boundary b)]
      exact hdef.nonneg _)
  replace he : depth₀ (N'.strand r' s').1 = depth₀ (N.strand r s).1 := he
  have hfst : (N'.strand r' s').1 = (N.strand r s).1 :=
    hbij.injOn (show depth₀ _ ≤ 1 from (hline' s' hs').1.le) (show depth₀ _ ≤ 1 from
      (hline s hs).1.le) (Prod.ext ((hline' s' hs').2.trans (hline s hs).2.symm) he)
  have hpt : N'.strand r' s' = N.strand r s :=
    Prod.ext hfst ((hN'.slice r' hb'.isPlanar s' hs').trans (hN.slice r hb.isPlanar s hs).symm)
  have hs'0 : 0 < s' := lt_of_le_of_ne hs'.1 fun e => by
    rw [← hpt, ← e, (hN'.leg b r' hb').1,
      (D.isBoundaryDefining.eq_zero_iff _).2 (X.bdryPt_boundary b)] at hlt
    simp at hlt
  obtain ⟨hv2, hvπ, hvd⟩ := hN.leg_velocity hb (hl.line b r hb).1
    (fun t ht => ⟨(hline t ht).1.le, (hline t ht).2⟩) hs
  obtain ⟨hw2, hwπ, hwd⟩ := hN'.leg_velocity hb' (hl'.line b r' hb').1
    (fun t ht => ⟨(hline' t ht).1.le, (hline' t ht).2⟩) hs'
  rw [hfst] at hwπ hwd
  set v : EuclideanSpace ℝ (Fin 2) := (curveVelocity (N.strand r) s).1
  set w : EuclideanSpace ℝ (Fin 2) := (curveVelocity (N'.strand r') s').1
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) depth₀ (N.strand r s).1
  let P : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv (𝓡∂ 2) (𝓡∂ 2) proj₀ (N.strand r s).1
  set κ : ℝ := L v / L w
  have hLv : 0 < L v := hvd
  have hLw : 0 < L w := hwd
  have hκ : 0 < κ := div_pos hLv hLw
  have hvw : v = κ • w := by
    refine sub_eq_zero.1 (hinj _ (hline s hs).1.le (v - κ • w) ?_ ?_)
    · show L (v - κ • w) = 0
      rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hLw.ne', sub_self]
    · show P (v - κ • w) = 0
      rw [map_sub, map_smul, show P v = 0 from hvπ, show P w = 0 from hwπ, smul_zero, sub_zero]
  have hvel : curveVelocity (N.strand r) s = κ • curveVelocity (N'.strand r') s' :=
    Prod.ext hvw (by simp [hv2, hw2])
  refine ⟨r', s', hs', by rw [hpt]; exact hlt, a * κ, mul_pos ha hκ, β, hβ, c₀ * κ, ?_⟩
  rw [hN.leg_colour hb, hN'.leg_colour hb', hν b r hb s ⟨hs0, hs.2⟩ hz',
    hν' b r' hb' s' ⟨hs'0, hs'.2⟩ (by rw [hfst]; exact hz'), hfst, hvel, smul_smul, smul_smul]
  exact Network.figurePoint_ext hpt.symm rfl rfl

/-- **Near the boundary there is one figure**: two settled networks with straight legs framed
alike and with boundary coupons deeper than `1 / 2` agree at the smaller depths. -/
theorem Network.agreeOn_shallow {N N' : Network X} (hN : N.IsSettled D depth₀ proj₀ W)
    (hN' : N'.IsSettled D depth₀ proj₀ W) (hl : N.HasStraightLegs depth₀ proj₀)
    (hl' : N'.HasStraightLegs depth₀ proj₀)
    (hd : ∀ c, N.IsLineCoupon c → ∀ q ∈ RibbonGraphB.unitSquare,
      1 / 2 < depth₀ (N.plaque c q))
    (hd' : ∀ c, N'.IsLineCoupon c → ∀ q ∈ RibbonGraphB.unitSquare,
      1 / 2 < depth₀ (N'.plaque c q))
    {ν₀ : X.Bdry → X.carrier → EuclideanSpace ℝ (Fin 2) × ℝ}
    (hν : ∀ b r, N.IsBoundaryLeg b r → ∀ s ∈ Ioc (0 : ℝ) 1,
      depth₀ (N.strand r s).1 < 1 / 2 → N.framing r s = ν₀ b (N.strand r s).1)
    (hν' : ∀ b r, N'.IsBoundaryLeg b r → ∀ s ∈ Ioc (0 : ℝ) 1,
      depth₀ (N'.strand r s).1 < 1 / 2 → N'.framing r s = ν₀ b (N'.strand r s).1) :
    Network.AgreeOn D.height N N' {x | depth₀ x < 1 / 2} := by
  refine ⟨Subset.antisymm (Network.strandFigure_shallow hN hN' hl hl' hd hd' hν hν')
    (Network.strandFigure_shallow hN' hN hl' hl hd' hd hν' hν), ?_⟩
  have h : ∀ {N : Network X}, N.IsSettled D depth₀ proj₀ W →
      (∀ c, N.IsLineCoupon c → ∀ q ∈ RibbonGraphB.unitSquare, 1 / 2 < depth₀ (N.plaque c q)) →
      {w ∈ N.couponFigure | ∃ q, (w.1 q).1 ∈ {x | depth₀ x < 1 / 2}} = ∅ := by
    intro N hN hd
    refine eq_empty_iff_forall_notMem.2 ?_
    rintro w ⟨⟨c, -, ρ, hρ, -⟩, q, hq⟩
    rw [hρ q] at hq
    have hq' : depth₀ (N.plaque c (ρ q)) < 1 / 2 := hq
    have hmem : N.plaque c (ρ q) ∈ collarPart depth₀ N.shadow :=
      ⟨Or.inl (mem_iUnion.2 ⟨c, mem_image_of_mem _ (ρ q).2⟩), by linarith⟩
    rcases hN.shifted.2.2.2.2 _ hmem with (⟨r, hr, s, hs, e⟩ | ⟨c', hc', q', hq'', e⟩) |
      ⟨b, r, hb, s, hs, e⟩
    · have h1 := hN.shifted.2.1 r hr s hs
      rw [show (N.strand r s).1 = N.plaque c (ρ q) from e] at h1
      linarith
    · have h1 := hd c' hc'.symm q' hq''
      rw [e] at h1
      linarith
    · obtain ⟨e', top, hl₀, rfl, -⟩ :=
        Network.exists_level_of_mem_plaque hs (hN.slice r hb.isPlanar s hs) (ρ q).2 e
      obtain ⟨c₁, hc₁, hr₁⟩ := hb
      cases e' with
      | true =>
        obtain ⟨rfl, -⟩ := Network.eq_of_mem_legs hl₀ (List.mem_of_getElem? hr₁)
        linarith [hd c (Or.inl ⟨b, hc₁⟩) _ (ρ q).2]
      | false =>
        exact (hN.free r false).2 ⟨rfl, Or.inr ⟨b, c₁, hc₁, hr₁⟩⟩ |>.2 c top hl₀
  rw [h hN hd, h hN' hd']

end DefectTQFT.FRS

end
