/-
The maps of round moves have adapted drawings.
-/
import Canon.FoamCategories.Ball.Proofs.RoundMoves.StraightenedPair
import Canon.FoamCategories.Ball.Proofs.StageWindows
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.SaddleEvent

/-!
# Drawings of round moves

Over a column about the disc of a round move the two drawings straightened in a round disc, the
links agreeing outside it, are adapted to the column, which rests outside its disc.

## Main results

* `FloerLinks.LocalMaps.hasRoundMoveDrawings`: the drawings exist.
-/

noncomputable section

open Set GlFoam FoamCat Canon.LinkCobordism
open FloerLinks.Adapted FloerLinks.MorseFlat FloerLinks.RoundMoves

namespace FloerLinks.LocalMaps

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {X Y : DrawnLink} {E : Knot.LinkCobordism X.link Y.link} {U : Set (ℝ × ℝ)}
  {F : GradedChainMap N X.diagram Y.diagram 0} {c : ℝ × ℝ} {r₀ r₁ r a b : ℝ}
  {L₀ L₁ : Canon.Link} {G : Canon.LinkCobordism L₀ L₁}

/-- Over a part of the trace of a round move the surface rests off the disc of the move. -/
theorem mem_iff_of_roundMove (hmove : EventValues.IsRoundMove X Y E U F c r₀ r₁) (hab : a < b)
    (hpart : E.toSlab.IsPart G a b) {t : ℝ} (ht : t ∈ Icc a b)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : (x 0, x 1) ∉ Canon.roundDisc c r₀) :
    (x, t) ∈ G.carrier ↔ x ∈ (MovieUnique.placed X).link.image := by
  have hs : (t - a) / (b - a) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith [ht.1]) (by linarith),
      (div_le_one (by linarith)).2 (by linarith [ht.2])⟩
  have hout : planeProj x ∉ X.chart '' U := fun h => hx (hmove.subset h)
  have hm := hpart.mem_iff hab.ne (x := x) hs
  rw [div_mul_cancel₀ _ (sub_ne_zero.2 hab.ne'), add_sub_cancel] at hm
  refine hm.symm.trans ⟨fun hz => ?_, fun hz => ⟨(hmove.rest _ hs x hout).2 ?_, hs.1, hs.2⟩⟩
  · exact (Knot.Link.image_toPeriodOne X.link).superset ((hmove.rest _ hs x hout).1 hz.1)
  · exact (Knot.Link.image_toPeriodOne X.link).subset hz

/-- The links of a round move agree, with their directions, outside the disc of a column. -/
theorem agreesOn_of_roundMove (hmove : EventValues.IsRoundMove X Y E U F c r₀ r₁)
    (hr : r ∈ Ioo r₀ r₁) (hcol : G.IsColumn c r a b) (hpart : E.toSlab.IsPart G a b) :
    (MovieUnique.placed X).link.AgreesOn (MovieUnique.placed Y).link
      (Canon.openRoundDisc c r)ᶜ := by
  have hab := hcol.lt
  obtain ⟨hX, hY⟩ := EventValues.isSliceAt_ends hab hpart
  have ha := left_mem_Icc.2 hab.le
  have hb := right_mem_Icc.2 hab.le
  have hoff : ∀ {P : ℝ × ℝ}, P ∉ Canon.openRoundDisc c r → P ∉ Canon.roundDisc c r₀ :=
    fun hP h => hP (lt_of_le_of_lt h (pow_lt_pow_left₀ hr.1 hmove.radius_nonneg two_ne_zero))
  refine ⟨fun x hx => ?_, fun i s hs j t he => ?_⟩
  · rw [← mem_iff_of_roundMove hmove hab hpart hb (hoff hx), ← hY.1]
    rfl
  · exact hX.exists_pos_smul_of_resting hY hab
      (O := (Canon.roundDisc c r₀)ᶜ) (isClosed_le (by fun_prop) continuous_const).isOpen_compl
      (fun τ hτ y hy => (mem_iff_of_roundMove hmove hab hpart hτ hy).trans
        (mem_iff_of_roundMove hmove hab hpart ha hy).symm) ha hb (hoff hs) he

/-- **The drawings of round moves exist.** -/
theorem hasRoundMoveDrawings (N : ℕ) : HasRoundMoveDrawings N := by
  intro X Y E U F c r₀ r₁ hmove L₀ L₁ G r a b K hr hcol hpart m hag
  obtain ⟨hX, hY⟩ := EventValues.isSliceAt_ends hcol.lt hpart
  have gX := (MovieUnique.placed X).drawing.generic
  have gY := (MovieUnique.placed Y).drawing.generic
  have hcrX := crossesRim_slice hcol (left_mem_Icc.2 hcol.lt.le) hX
  have hcrY := crossesRim_slice hcol (right_mem_Icc.2 hcol.lt.le) hY
  have hr0 : 0 ≤ r := hmove.radius_nonneg.trans hr.1.le
  have hsmall : ∀ {x : ℝ × ℝ}, x ∈ FoamCat.roundDisc c r → x ∈ Canon.roundDisc c r₁ := fun hx =>
    le_trans hx (pow_le_pow_left₀ hr0 hr.2.le 2)
  obtain ⟨A, B, o, ρ, m₁, hρ, hUo, hAB, hrimA, hrimB, himgA, himgB, hagU, hsameA, hsameB,
      hAX, hBY, heqAB⟩ := exists_straightenedPair hag hmove.chart_eq (fun x hx => by
      rw [← X.chart.preimage_interior, mem_preimage, mem_interior_iff_discFun hcrX.radius_pos.ne']
      have h : (_ - c.1) ^ 2 + (_ - c.2) ^ 2 ≤ r₀ ^ 2 := hmove.subset (mem_image_of_mem _ hx)
      simp only [discFun]
      nlinarith [pow_lt_pow_left₀ hr.1 hmove.radius_nonneg two_ne_zero])
    ⟨fun e he h => hmove.vertex e he (hsmall h),
      fun i p hp hpU h => hmove.crossing i p hp hpU (hsmall h)⟩
    (fun e ⟨q, hq, hqV⟩ => hmove.stub e q hq (hsmall hqV)) (hmove.stub_connected r hr)
    gX gY hcrX hcrY (agreesOn_of_roundMove hmove hr hcol hpart)
  refine ⟨A, B, o, ρ, m₁, ?_, fun z hz => interior_subset (hUo hz), hagU, hsameA, hsameB, hAX,
    hBY, heqAB⟩
  exact StageWindows.sectionsAdapted_of_resting hcol
    (fun τ hτ x hx => mem_iff_of_roundMove hmove hcol.lt hpart hτ fun h =>
      hx (lt_of_le_of_lt h (pow_lt_pow_left₀ hr.1 hmove.radius_nonneg two_ne_zero)))
    K hρ hAB hrimA hrimB himgA himgB (heqAB.mono fun z hz h => hz (interior_mono
      (hUo.trans interior_subset) h))

end FloerLinks.LocalMaps

end
