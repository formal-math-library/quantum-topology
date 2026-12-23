/-
The strands of an oriented tangle diagram go straight on at the crossings.
-/
import Canon.Lemmas.BarNatan.TanglePicture.Oriented
import Canon.Lemmas.BarNatan.TanglePicture.Renumbering
import Canon.Lemmas.BarNatan.TanglePicture.Turn

/-!
# The strands go straight on at the crossings

Of two opposite darts at a crossing of an oriented tangle diagram one runs towards the crossing and
the other one away from it.

## Main results

* `BarNatan.TangleDiagram.Drawing.tip_opp`
-/

open Set Metric Filter Topology
open scoped Real

noncomputable section

namespace BarNatan

variable {s : List Bool}

/-- A strand arrives at a crossing on one side and leaves it on the other side. -/
theorem OrientedTanglePicture.starts_of_path (D : OrientedTanglePicture s) {γ : ℝ → ℂ}
    (hγ : Continuous γ) (hi : Function.Injective γ) (h0 : γ 0 ∈ D.crossings)
    (hc : ∀ᶠ r in 𝓝 0, γ r ∈ D.curve)
    (ho : (∀ᶠ r in 𝓝[≠] 0, γ r ∈ D.overpasses) ∨ ∀ᶠ r in 𝓝[≠] 0, γ r ∉ D.overpasses) :
    (∀ᶠ r in 𝓝[>] 0, γ r ∈ D.starts) ∧ (∀ᶠ r in 𝓝[<] 0, γ r ∉ D.starts) ∨
      (∀ᶠ r in 𝓝[>] 0, γ r ∉ D.starts) ∧ ∀ᶠ r in 𝓝[<] 0, γ r ∈ D.starts := by
  obtain ⟨e, h1, h2, he⟩ := D.exists_directed_axes _ h0
  have h3 : ∀ᶠ r in 𝓝 0, γ r ∈ e.source := hγ.continuousAt (e.open_source.mem_nhds h1)
  have h4 : (∀ᶠ r in 𝓝 0, (e (γ r)).im = 0) ∨ ∀ᶠ r in 𝓝 0, (e (γ r)).re = 0 := by
    refine ho.imp (fun h => ?_) fun h => ?_
    · filter_upwards [h3, eventually_nhdsWithin_iff.1 h] with r h5 h6
      rcases eq_or_ne r 0 with rfl | hr
      exacts [by rw [h2, Complex.zero_im], (he _ h5).2.1.1 (h6 hr)]
    · filter_upwards [h3, eventually_nhdsWithin_iff.1 h, hc] with r h5 h6 h7
      rcases eq_or_ne r 0 with rfl | hr
      exacts [by rw [h2, Complex.zero_re],
        ((he _ h5).1.1 h7).resolve_left fun h8 => h6 hr ((he _ h5).2.1.2 h8)]
  -- the sum of the two coordinates is a coordinate of the strand
  set F : ℝ → ℝ := fun r => (e (γ r)).re + (e (γ r)).im with hF
  obtain ⟨ε, hε, h5, h6⟩ : ∃ ε > 0, (∀ r ∈ Ioo (-ε) ε, γ r ∈ e.source ∧ γ r ∈ D.curve) ∧
      InjOn F (Ioo (-ε) ε) := by
    rcases h4 with h4 | h4 <;>
    · obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff_ball.1 ((h3.and hc).and h4)
      rw [Real.ball_eq_Ioo, zero_sub, zero_add] at h
      refine ⟨ε, hε, fun r hr => (h r hr).1, fun r hr r' hr' hrr => hi (e.injOn (h r hr).1.1
        (h r' hr').1.1 (Complex.ext ?_ ?_))⟩ <;>
      · simp only [hF] at hrr
        linarith [(h r hr).2, (h r' hr').2]
  have hFc : ContinuousOn F (Ioo (-ε) ε) := by
    have : ContinuousOn (fun r => e (γ r)) (Ioo (-ε) ε) :=
      e.continuousOn.comp hγ.continuousOn fun r hr => (h5 r hr).1
    exact (Complex.continuous_re.comp_continuousOn this).add
      (Complex.continuous_im.comp_continuousOn this)
  have hF0 : F 0 = 0 := by simp [hF, h2]
  have h7 : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨neg_neg_of_pos hε, hε⟩
  have h8 : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioo (-ε) ε := nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds h7)
  have h9 : ∀ᶠ r in 𝓝[<] (0 : ℝ), r ∈ Ioo (-ε) ε := nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds h7)
  have key : ∀ r ∈ Ioo (-ε) ε, γ r ∈ D.starts ↔ 0 < F r := fun r hr =>
    (he _ (h5 r hr).1).2.2.trans (and_iff_right (h5 r hr).2)
  refine (hFc.strictMonoOn_of_injOn_Ioo (neg_lt_self hε) h6).imp (fun h => ⟨?_, ?_⟩)
    fun h => ⟨?_, ?_⟩
  · filter_upwards [h8, self_mem_nhdsWithin] with r hr hr0
    exact (key r hr).2 (hF0 ▸ h h7 hr hr0)
  · filter_upwards [h9, self_mem_nhdsWithin] with r hr hr0
    exact (key r hr).not.2 (hF0 ▸ h hr h7 hr0).not_gt
  · filter_upwards [h8, self_mem_nhdsWithin] with r hr hr0
    exact (key r hr).not.2 (hF0 ▸ h h7 hr hr0).not_gt
  · filter_upwards [h9, self_mem_nhdsWithin] with r hr hr0
    exact (key r hr).2 (hF0 ▸ h hr h7 hr0)

namespace TangleDiagram.Drawing

theorem exp_markAngle_add_two (p : Fin 4) :
    (Circle.exp (markAngle 4 (p + 2)) : ℂ) = -Circle.exp (markAngle 4 p) := by
  have h : (quarter 2 : ℂ) = -1 := by rw [coe_quarter]; simp
  rw [← exp_markAngle_mul_quarter p 2, Circle.coe_mul, h, neg_one_mul, neg_neg]

/-- **The strands go straight on**: of two opposite darts at a crossing one runs away from the
crossing. -/
theorem tip_opp {T : TangleDiagram s.length} {P : T.Drawing} {D : OrientedTanglePicture s}
    (hD : P.picture = D.toTanglePicture) (c : T.Crossing) (p : Fin 4) :
    (∀ᶠ z in P.tip (.inr ⟨c, p⟩), z ∈ D.starts) ∧
        (∀ᶠ z in P.tip (.inr ⟨c, p + 2⟩), z ∉ D.starts) ∨
      (∀ᶠ z in P.tip (.inr ⟨c, p⟩), z ∉ D.starts) ∧
        ∀ᶠ z in P.tip (.inr ⟨c, p + 2⟩), z ∈ D.starts := by
  obtain ⟨δ, h⟩ := P.exists_hasCollar
  have hcurve : D.curve = P.curve := congrArg TanglePicture.curve hD.symm
  have hover : D.overpasses = P.picture.overpasses := congrArg TanglePicture.overpasses hD.symm
  have hcross : D.crossings = range P.centre := congrArg TanglePicture.crossings hD.symm
  set γ : ℝ → ℂ := fun r => P.coord c (r * Circle.exp (markAngle 4 p)) with hγ
  have hn : ∀ r : ℝ, ‖(r * Circle.exp (markAngle 4 p) : ℂ)‖ = |r| := fun r => by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have h1 : ∀ᶠ r : ℝ in 𝓝 0, |r| ≤ 1 := by
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) one_pos] with r hr
    rwa [mem_closedBall_zero_iff] at hr
  have hmem : ∀ r : ℝ, |r| ≤ 1 → r ≠ 0 → ∀ c' b,
      γ r ∈ P.strand c' b ↔ c = c' ∧ b = decide (p = 1 ∨ p = 3) := fun r hr hr0 c' b => by
    rw [← re_exp_markAngle_iff, hγ, coord_mem_strand_iff h (by rw [hn]; linarith [h.pos]),
      and_iff_right ((hn r).trans_le hr), Complex.re_ofReal_mul, Complex.im_ofReal_mul, ← mul_neg,
      ← mul_ite, mul_right_inj' hr0]
  have hc0 : γ 0 = P.centre c := by simp [hγ, HoledDisc.coord]
  have ho : ∀ r : ℝ, |r| ≤ 1 → r ≠ 0 →
      (γ r ∈ P.picture.overpasses ↔ T.oddOver c = decide (p = 1 ∨ p = 3)) := fun r hr hr0 => by
    change _ ∈ ⋃ c, P.strand c (T.oddOver c) ↔ _
    simp only [mem_iUnion, hmem r hr hr0, exists_eq_left']
  have key := D.starts_of_path (γ := γ) (by unfold γ HoledDisc.coord; fun_prop) (fun r r' hrr => by
    exact_mod_cast mul_right_cancel₀ (Circle.coe_ne_zero _) (P.injective_coord c hrr)) ?_ ?_ ?_
  · have h2 : ∀ {S : Set ℂ}, (∀ᶠ r in 𝓝[<] 0, γ r ∈ S) →
        ∀ᶠ z in P.tip (.inr ⟨c, p + 2⟩), z ∈ S := fun {S} h3 => by
      have h4 := (neg_zero (G := ℝ) ▸ tendsto_neg_nhdsGT (a := (0 : ℝ))).eventually h3
      refine eventually_map.2 (h4.mono fun r hr => ?_)
      rw [exp_markAngle_add_two, mul_neg]
      simpa [hγ] using hr
    exact key.imp (And.imp_right (h2 (S := D.startsᶜ))) (And.imp_right h2)
  · rw [hcross, hc0]
    exact mem_range_self c
  · filter_upwards [h1] with r hr
    rw [hcurve]
    rcases eq_or_ne r 0 with rfl | hr0
    · exact .inr (mem_iUnion₂.2 ⟨c, true, 0, by simp, by simp [hγ, HoledDisc.coord]⟩)
    · exact .inr (mem_iUnion₂.2 ⟨c, _, (hmem r hr hr0 c _).2 ⟨rfl, rfl⟩⟩)
  · rw [hover]
    by_cases h2 : T.oddOver c = decide (p = 1 ∨ p = 3)
    · exact .inl (eventually_nhdsWithin_iff.2 (h1.mono fun r hr hr0 => (ho r hr hr0).2 h2))
    · exact .inr (eventually_nhdsWithin_iff.2 (h1.mono fun r hr hr0 => (ho r hr hr0).not.2 h2))

end TangleDiagram.Drawing

end BarNatan
