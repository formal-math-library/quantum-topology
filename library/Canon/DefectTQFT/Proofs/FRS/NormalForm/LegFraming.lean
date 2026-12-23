/-
The framings of the legs of boundary fields get one form near the boundary.
-/
import Canon.DefectTQFT.Proofs.FRS.NormalForm.LegTurns
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Reframed

/-!
# Framings of legs

In a carried settled network whose boundary coupons are deeper than `1 / 2` the legs of the
boundary fields are straight; their framings are turned into fixed ones, vertical from the depth
`1 / 2` on, without changing the vectors.

## Main results

* `DefectTQFT.FRS.Network.exists_legFraming`: the turned network.
-/

open CategoryTheory MonoidalCategory Set Filter DGGPR Manifold
open RibbonGraphB (level)
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {d : k} (Z : RTTheory k θ d)
  {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}

/-- **Legs framed alike**: there is one field along the lines over the boundary insertions which
the legs of all settled networks get as their framing. -/
theorem Network.exists_legFraming {W : X.Bulk → Net.Disc X.carrier}
    {depth₀ : X.carrier → ℝ} {proj₀ : X.carrier → X.carrier} (h₀ : IsCollar depth₀ proj₀) :
    ∃ ν₀ : X.Bdry → X.carrier → EuclideanSpace ℝ (Fin 2) × ℝ,
      ∀ (N : Network X) (M : DecoratedCobordism DecoratedSurface.empty D.surface),
        N.IsSettled D depth₀ proj₀ W → IsCarried D N M →
        (∀ c, N.IsLineCoupon c → ∀ q ∈ RibbonGraphB.unitSquare,
          1 / 2 < depth₀ (N.plaque c q)) →
        ∃ N' : Network X, N'.IsSettled D depth₀ proj₀ W ∧ N'.HasStraightLegs depth₀ proj₀ ∧
          HaveEqualVectors Z.map Z.unit D N N' ∧
          Network.AgreeOn D.height N' N (⋃ b, (W b).openPart) ∧
          (∀ r, N.HasSingleExit W r → N'.HasSingleExit W r) ∧
          (∀ c, N'.IsLineCoupon c → ∀ q ∈ RibbonGraphB.unitSquare,
            1 / 2 < depth₀ (N'.plaque c q)) ∧
          ∀ b r, N'.IsBoundaryLeg b r → ∀ s ∈ Ioc (0 : ℝ) 1,
            depth₀ (N'.strand r s).1 < 1 / 2 →
              N'.framing r s = ν₀ b (N'.strand r s).1 := by
  classical
  have F := fun b => LegFrame.nonempty (X := X) h₀ D.isBoundaryDefining b
  refine ⟨fun b x => if b ∈ negativeGerms X then (F b).some.framing x else (0, 1),
    fun N M hN hM hdeep => ?_⟩
  set G : ∀ b, LegFrame X depth₀ proj₀ D.height b := fun b => (F b).some
  let ν : Fin N.graph.ribbons → ℝ → EuclideanSpace ℝ (Fin 2) × ℝ := fun r s =>
    if h : ∃ b, b ∈ negativeGerms X ∧ N.IsBoundaryLeg b r then (G h.choose).framing (N.strand r s).1
    else N.framing r s
  have hleg : ∀ {b r}, b ∈ negativeGerms X → N.IsBoundaryLeg b r →
      ν r = fun s => (G b).framing (N.strand r s).1 := fun {b r} hb hr => by
    have h : ∃ b', b' ∈ negativeGerms X ∧ N.IsBoundaryLeg b' r := ⟨b, hb, hr⟩
    funext s
    simp only [ν, dif_pos h]
    rw [h.choose_spec.2.unique hr]
  have hrest : ∀ {r}, (∀ b ∈ negativeGerms X, ¬ N.IsBoundaryLeg b r) → ν r = N.framing r :=
    fun {r} h => funext fun s => dif_neg fun ⟨b, hb, hr⟩ => h b hb hr
  have hcases : ∀ r, (∀ b ∈ negativeGerms X, ¬ N.IsBoundaryLeg b r) ∨
      ∃ b ∈ negativeGerms X, N.IsBoundaryLeg b r := fun r => by
    by_cases h : ∃ b ∈ negativeGerms X, N.IsBoundaryLeg b r
    exacts [Or.inr h, Or.inl fun b hb hr => h ⟨b, hb, hr⟩]
  have hline := fun {b r} (hr : N.IsBoundaryLeg b r) => hN.leg_line hr
  have hcont : ∀ r, ContinuousOn (fun s => (⟨N.strand r s, ν r s⟩ :
      TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (X.carrier × ℝ))) (Icc 0 1) := fun r => by
    rcases hcases r with h | ⟨b, hb, hr⟩
    · rw [hrest h]
      exact N.framing_continuousOn r
    · rw [hleg hb hr]
      exact (G b).continuousOn_framing h₀ (N.strand_contMDiffOn r).continuousOn (hline hr).2
  have hind : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1,
      LinearIndependent ℝ ![curveVelocity (N.strand r) s, ν r s] := fun r s hs => by
    rcases hcases r with h | ⟨b, hb, hr⟩
    · rw [hrest h]
      exact N.framing_independent r s hs
    obtain ⟨hmono, hl⟩ := hline hr
    obtain ⟨hv2, -, hvd⟩ := hN.leg_velocity hr hmono
      (fun t ht => ⟨(hl t ht).1.le, (hl t ht).2⟩) hs
    rw [hleg hb hr]
    refine LinearIndependent.pair_iff.2 fun x y hxy => ?_
    set φ := legAngle (depth₀ (N.strand r s).1)
    have hy : y = 0 := by
      by_contra hy
      have h2 : Real.cos φ = 0 := by
        have := congrArg Prod.snd hxy
        simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, hv2, mul_zero, zero_add,
          Prod.snd_zero] at this
        exact (mul_eq_zero.1 this).resolve_left hy
      have h1 := congrArg (planePart (G b).coord (N.strand r s).1) hxy
      have hP0 : planePart (G b).coord (N.strand r s).1 (curveVelocity (N.strand r) s) = 0 :=
        hN.planePart_leg_velocity hr hmono hl (G b).chart hs
      rw [map_add, map_smul, map_smul, hP0, smul_zero, zero_add,
        (G b).planePart_framing (h₀.1.nonneg _) (hl s hs).1 (hl s hs).2, map_zero] at h1
      have h3 : Real.sin φ = 0 := by
        have hσ : (G b).sign ≠ 0 := fun h => by simpa [h] using (G b).sign_sq
        have := congrArg Prod.fst h1
        simpa [hy, hσ, φ] using this
      simpa [h2, h3] using Real.sin_sq_add_cos_sq φ
    refine ⟨?_, hy⟩
    rw [hy, zero_smul, add_zero] at hxy
    exact (smul_eq_zero.1 hxy).resolve_right ((N.framing_independent r s hs).ne_zero (0 : Fin 2))
  have hendv : ∀ r e, ¬ N.graph.IsFree (r, e) → ν r (level e) = (0, 1) := fun r e hne => by
    rcases hcases r with h | ⟨b, hb, hr⟩
    · rw [hrest h]
      simp only [RibbonGraphB.IsFree, N.annular_eq, true_and, not_forall, not_not] at hne
      obtain ⟨c, top, hm⟩ := hne
      exact N.framing_of_mem_legs hm
    · rw [hleg hb hr]
      cases e
      · exact absurd ((hN.free r false).2 ⟨rfl, Or.inr ⟨b, hr⟩⟩) hne
      · show (G b).framing (N.strand r (level true)).1 = _
        rw [show level true = (1 : ℝ) by simp [level]]
        exact (G b).framing_of_ge (by linarith [hr.half_lt_depth_end hdeep])
  obtain ⟨Φ, ⟨hΦ, hreg, hlev, hstr, hpl⟩, hΦf⟩ := hN.exists_legTurns hM hdeep G
  have hvec := N.haveEqualVectors_reframed Z hcont hind hendv Φ hΦ hreg hlev hstr hpl
    fun r s hs hin => by
      rcases hcases r with h | ⟨b, hb, hr⟩
      · refine ⟨1, 0, one_pos, ?_⟩
        rw [hrest h, one_smul, zero_smul, add_zero]
        exact (hΦf r s hs).1 h
      · rw [hleg hb hr]
        refine (hΦf r s hs).2 b hb hr (hs.1.lt_of_ne fun h0 => hin.ne ?_)
        rw [← h0, (hN.leg b r hr).1]
        simp [(D.isBoundaryDefining.eq_zero_iff _).2 (X.bdryPt_boundary b)]
  set N' := N.reframed ν hcont hind hendv
  have hpos_of : ∀ {b r s}, N.IsBoundaryLeg b r → s ∈ Ioc (0 : ℝ) 1 →
      0 < depth₀ (N.strand r s).1 := fun {b r s} hr hs => by
    have h := (hline hr).1 ⟨le_rfl, zero_le_one⟩ (Ioc_subset_Icc_self hs) hs.1
    exact (h₀.1.nonneg _).trans_lt h
  -- beyond the collar the framings are unchanged
  have hsame : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, 1 < depth₀ (N.strand r s).1 → ν r s = N.framing r s :=
    fun r s hs hd => by
      rcases hcases r with h | ⟨b, hb, hr⟩
      · rw [hrest h]
      · exact absurd ((hline hr).2 s hs).1 (not_lt.2 hd.le)
  refine ⟨N', { hN with
      region := ⟨hN.region.inner, hN.region.free_end⟩
      framing := fun r hr hpos s hs => ?_
      leg := fun b r hr => ⟨(hN.leg b r hr).1, fun hneg s hs => ?_⟩ },
    ⟨fun b r hr => hline hr, fun b r hr s hs hd => ?_⟩, hvec, ?_, fun r hr => ?_, hdeep,
    fun b r hr s hs hd => ?_⟩
  · show ν r s = (0, 1)
    rw [hrest fun b hb hl => hb (hpos b hl)]
    exact hN.framing r hr hpos s hs
  · show (ν r s).1 = 0 ∨ IsPositivePair X.orientation (N.strand r s).1 (ν r s).1
      (curveVelocity (N.strand r) s).1
    rw [hleg hneg hr]
    obtain ⟨hmono, hl⟩ := hline hr
    have hsI := Ioo_subset_Icc_self hs
    obtain ⟨hv2, -, hvd⟩ := hN.leg_velocity hr hmono
      (fun t ht => ⟨(hl t ht).1.le, (hl t ht).2⟩) hsI
    set φ := legAngle (depth₀ (N.strand r s).1)
    have hφ : 0 ≤ Real.sin φ := sin_legAngle_nonneg _
    rcases hφ.eq_or_lt with h0 | hp
    · exact Or.inl (by show Real.sin φ • (G b).field _ = 0; rw [← h0, zero_smul])
    · obtain ⟨-, hYe, -, hiff⟩ :=
        (G b).side _ (hpos_of hr ⟨hs.1, hs.2.le⟩) (hl s hsI).1 (hl s hsI).2
      let ℓ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
        mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) (G b).coord (N.strand r s).1
      have hℓ : ℓ ((G b).field (N.strand r s).1) = (G b).sign := hYe
      refine Or.inr ((hiff _ _ hvd
        (congrArg Prod.fst (hN.planePart_leg_velocity hr hmono hl (G b).chart hsI))).2 ?_)
      show (0 : ℝ) < (G b).sign * ℓ (Real.sin φ • (G b).field (N.strand r s).1)
      rw [map_smul, hℓ, smul_eq_mul, mul_left_comm, (G b).sign_sq, mul_one]
      exact hp
  · replace hr : N.IsBoundaryLeg b r := hr
    replace hd : 1 / 2 ≤ depth₀ (N.strand r s).1 := hd
    show ν r s = (0, 1)
    by_cases hb : b ∈ negativeGerms X
    · rw [hleg hb hr]
      exact (G b).framing_of_ge (by linarith)
    · rw [hrest fun b' hb' hl => hb (hr.unique hl ▸ hb')]
      rcases eq_or_lt_of_le hs.1 with h0 | h0
      · have : depth₀ (N.strand r s).1 = 0 := by
          rw [← h0, (hN.leg b r hr).1]
          exact (h₀.1.eq_zero_iff _).2 (X.bdryPt_boundary b)
        linarith
      rcases eq_or_lt_of_le hs.2 with h1 | h1
      · rw [h1]; exact hr.framing_one
      exact hN.framing r hr.isPlanar (fun b' hl => not_not.1 (hr.unique hl ▸ hb)) s ⟨h0, h1⟩
  · refine ⟨?_, rfl⟩
    ext z
    refine and_congr_left fun hz => ⟨?_, ?_⟩ <;>
      rintro ⟨r, s, hs, hin, a, ha, b, hb, c, rfl⟩ <;>
      · obtain ⟨j, hj⟩ := mem_iUnion.1 hz
        have e := hsame r s hs (hN.disc_deep j _ ((W j).openPart_subset_carrier hj))
        refine ⟨r, s, hs, hin, a, ha, b, hb, c, ?_⟩
        simp only [N', Network.reframed, e]
  · refine { hr with planar := fun b => { hr.planar b with framing := fun l s hs hm => ?_ } }
    exact (hsame l s hs (hN.disc_deep b _ hm.1)).trans ((hr.planar b).framing l s hs hm)
  · replace hr : N.IsBoundaryLeg b r := hr
    replace hd : depth₀ (N.strand r s).1 < 1 / 2 := hd
    show ν r s = if b ∈ negativeGerms X then (G b).framing (N.strand r s).1 else (0, 1)
    split_ifs with hb
    · rw [hleg hb hr]
    · rw [hrest fun b' hb' hl => hb (hr.unique hl ▸ hb')]
      refine hN.framing r hr.isPlanar (fun b' hl => not_not.1 (hr.unique hl ▸ hb)) s
        ⟨hs.1, hs.2.lt_of_ne fun h1 => ?_⟩
      subst h1
      exact lt_irrefl _ (hd.trans (hr.half_lt_depth_end hdeep))

end DefectTQFT.FRS

end
