/-
Small columns about triple points with a crossing that is not positive have equivalences.
-/
import Canon.FoamCategories.Ball.Proofs.AgreeingEquivs
import Canon.FoamCategories.Ball.Proofs.AvoidingShifts
import Canon.FoamCategories.Ball.Proofs.SmallMoves
import Canon.FoamCategories.Ball.Proofs.TwistedSurfaces
import Canon.Lemmas.FloerLinks.MovieDictionary.CyclicThird.Proofs.CyclicStable

/-!
# Small columns about mixed triple points

A small twist about a triple point changes the surface only inside a small column, and a small
shift there makes the new one fine, with one event at a time and no triple point of the avoided
kind.  A column of the new surface then has equivalences if triple points outside the kind have,
and these pass back to the old surface, as the two agree outside the disc.  In two stages every
triple point is reached from those with three positive crossings.

## Main definitions

* `FloerLinks.LocalMaps.HasTripleEquivsOutside`: small columns about the triple points outside
  a kind have equivalences.

## Main results

* `FloerLinks.LocalMaps.exists_equivColumn_of_hasTwistMaps`: **twisting passes equivalences
  back.**
* `FloerLinks.LocalMaps.hasMixedTripleEquivs`: **small columns about mixed triple points have
  equivalences.**
-/

noncomputable section

open Set Filter Real Canon.LinkCobordism
open scoped Topology Manifold ContDiff
open Diagram (coordPairL planeDet vertProj)
open FloerLinks.CyclicThird

namespace FloerLinks.LocalMaps

set_option maxSynthPendingDepth 3

variable (N : ℕ)

/-- About each triple point whose signs are not in `Bad` some small elementary columns have
equivalences for all pairs of cuts. -/
def HasTripleEquivsOutside (Bad : ℝ → ℝ → ℝ → Prop) : Prop :=
  ∀ {L₀ L₁ : Canon.Link} {T : Canon.LinkCobordism L₀ L₁} {t a₀ b₀ s : ℝ}
    {F : Canon.CurveFamily},
    T.IsFine → t ∈ Icc (0 : ℝ) 1 → ¬ T.IsGenericOver t univ → T.IsSliceFamily a₀ b₀ F →
    s ∈ Ioo (0 : ℝ) 1 → a₀ + s * (b₀ - a₀) = t →
    ∀ {x y z : Fin F.numComponents × ℝ}, F.IsTripleAt s x y z →
    ¬ Bad (F.cross s x y) (F.cross s x z) (F.cross s y z) →
    ∀ δ > 0, ∃ (c : ℝ × ℝ) (r a b : ℝ), r < δ ∧ t - δ < a ∧ a < t ∧ t < b ∧ b < t + δ ∧
      ¬ T.IsGenericOver t {c} ∧ T.IsElementaryColumn c r a b 0 ∧
      ∀ {X Y : Canon.DrawnDiagram}, T.IsSliceAt a X.link → T.IsSliceAt b Y.link →
        ∀ K : T.ColumnCut c r a b X.drawing Y.drawing, ∃ φ, IsCutEquiv N K φ

variable {N} {L₀ L₁ : Canon.Link} {T : Canon.LinkCobordism L₀ L₁} {t a₀ b₀ s : ℝ}
  {F : Canon.CurveFamily}

/-- Small columns about the place of an event with the arcs of a move have equivalences. -/
theorem exists_equivColumn_of_hasEventShapes (hM : MovePlacement.HasMoveMaps N)
    (hp : HasMovePowers N) (hC : HasComparisons N) (hP : HasTransport N) (hfine : T.IsFine)
    (ht : t ∈ Icc (0 : ℝ) 1) (hev : ¬ T.IsGenericOver t univ) (hF : T.IsSliceFamily a₀ b₀ F)
    (hs : s ∈ Ioo (0 : ℝ) 1) (hst : a₀ + s * (b₀ - a₀) = t) {y : ℝ × ℝ}
    (hy : ¬ T.IsGenericOver t {y}) (hsh : DiscArcs.HasEventShapes F s y) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (c : ℝ × ℝ) (r a b : ℝ), r < δ ∧ t - δ < a ∧ a < t ∧ t < b ∧ b < t + δ ∧
      ¬ T.IsGenericOver t {c} ∧ T.IsElementaryColumn c r a b 0 ∧
      ∀ {X Y : Canon.DrawnDiagram}, T.IsSliceAt a X.link → T.IsSliceAt b Y.link →
        ∀ K : T.ColumnCut c r a b X.drawing Y.drawing, ∃ φ, IsCutEquiv N K φ :=
  let ⟨r, a, b, h₁, h₂, h₃, h₄, h₅, hel, hshape⟩ :=
    exists_stepShape_column hfine ht hev hF hs hst hy hsh hδ
  ⟨y, r, a, b, h₁, h₂, h₃, h₄, h₅, hy, hel, fun hX hY K =>
    exists_isCutEquiv_of_hasStepShape hM hp hC hP hel.toIsColumn hX hY (hshape hX hY K)⟩

/-- The triple points with three positive crossings have small columns with equivalences. -/
theorem hasTripleEquivsOutside_hasNonpositive (hM : MovePlacement.HasMoveMaps N)
    (hp : HasMovePowers N) (hC : HasComparisons N) (hP : HasTransport N) :
    HasTripleEquivsOutside N HasNonpositive :=
  fun hfine ht hev hF hs hst _ _ _ h hgood _ hδ =>
    exists_equivColumn_of_hasEventShapes hM hp hC hP hfine ht hev hF hs hst
      (hst ▸ not_isGenericOver_triple hF hs h)
      (DiscArcs.hasEventShapes_of_isTripleAt hs h (isPositiveSigns_of_not_hasNonpositive hgood))
      hδ

variable {Bad : ℝ → ℝ → ℝ → Prop} {x y z : Fin F.numComponents × ℝ}
  {Φ : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) F.numComponents}

/-- **Twisting passes equivalences back.**  If small twists about a triple point leave no triple
point of a closed kind and the other triple points have small columns with equivalences, then so
has this one. -/
theorem exists_equivColumn_of_hasTwistMaps (hM : MovePlacement.HasMoveMaps N)
    (hp : HasMovePowers N) (hC : HasComparisons N) (hL : HasLocalComparisons N)
    (hA : HasAdaptedDrawings) (hT : HasTangleAlgebra N) (hR : HasMissedRigidity N)
    (hP : HasTransport N) (hBad : IsClosed {x : ℝ × ℝ × ℝ | Bad x.1 x.2.1 x.2.2})
    (hscale : ∀ k > 0, ∀ x y z, Bad (k * x) (k * y) (k * z) ↔ Bad x y z)
    (hgood : HasTripleEquivsOutside N Bad) (hfine : T.IsFine) (ht : t ∈ Icc (0 : ℝ) 1)
    (hev : ¬ T.IsGenericOver t univ) (hF : T.IsSliceFamily a₀ b₀ F) (hs : s ∈ Ioo (0 : ℝ) 1)
    (hst : a₀ + s * (b₀ - a₀) = t) (h : F.IsTripleAt s x y z)
    (hnear : ∀ᶠ u in 𝓝 s, ∀ hu : u ∈ Icc (0 : ℝ) 1, Φ u = DiscArcs.linkAt F hu)
    (htw : HasTwistMaps Bad Φ s (vertProj (Φ s x.1 (2 * π * x.2)))) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (c : ℝ × ℝ) (r a b : ℝ), r < δ ∧ t - δ < a ∧ a < t ∧ t < b ∧ b < t + δ ∧
      ¬ T.IsGenericOver t {c} ∧ T.IsElementaryColumn c r a b 0 ∧
      ∀ {X Y : Canon.DrawnDiagram}, T.IsSliceAt a X.link → T.IsSliceAt b Y.link →
        ∀ K : T.ColumnCut c r a b X.drawing Y.drawing, ∃ φ, IsCutEquiv N K φ := by
  have hy : ¬ T.IsGenericOver t {F.plane x.1 (s, x.2)} :=
    hst ▸ not_isGenericOver_triple hF hs h
  have hc : coordPairL (vertProj (Φ s x.1 (2 * π * x.2))) = F.plane x.1 (s, x.2) := by
    rw [hnear.self_of_nhds (Ioo_subset_Icc_self hs), DiscArcs.coordPairL_vertProj_linkAt,
      inv_mul_cancel_left₀ (by positivity)]
  obtain ⟨r, r', a, a', b', b, S, G, hrδ, ha, haa, hat, htb, hbb, hb, hr₀, hr, hel, hout, -, hag,
    hG, hav⟩ := exists_twisted_column hscale hfine ht hev hF hs hst hy hnear hc htw hδ
  have hcol := hel.toIsColumn
  obtain ⟨T', G', hfine', hag', hG', hav', hevent⟩ := InsideShift.exists_isFine_avoiding hBad
    hfine hcol hr₀.le hr haa.le hbb.le hout hag hG hav
  have hcol' := hag'.isColumn hcol
  refine ⟨_, r, a, b, hrδ, ha, haa.trans hat, htb.trans hbb, hb, hy, hel,
    fun {X Y} hX hY K => ?_⟩
  have hX' := (hag'.isSliceAt_iff fun hm => lt_irrefl a hm.1).1 hX
  have hY' := (hag'.isSliceAt_iff fun hm => lt_irrefl b hm.2).1 hY
  refine exists_isCutEquiv_of_agreeOff hag'.agreeOff hcol' hX hX'
    (exists_isCutEquiv_of_eventEquivs hC hL hA hT hR hfine' hcol' hX' hY'
      fun τ hτ hn ε hε => ?_) K
  -- the events of the new surface in the column
  have hlen : 0 < b - a := sub_pos.2 hcol.lt
  set σ := (τ - a) / (b - a) with hσdef
  have hστ : a + σ * (b - a) = τ := by rw [hσdef, div_mul_cancel₀ _ hlen.ne']; ring
  have hσ : σ ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨div_pos (sub_pos.2 (hτ.1.lt_of_ne fun e => hn (e ▸ hcol'.generic_start))) hlen, ?_⟩
    rw [div_lt_one hlen]
    linarith [hτ.2.lt_of_ne fun e => hn (e ▸ hcol'.generic_end)]
  rcases hevent σ hσ with hgen | ⟨p, hp'⟩ | ⟨p, q, hpq⟩ | ⟨p, q, w, hpqw⟩
  · exact absurd (hστ ▸ hG'.isGenericOver_of_isGeneric _ hgen) hn
  · exact exists_equivColumn_of_hasEventShapes hM hp hC hP hfine' (hcol.subset hτ) hn hG' hσ hστ
      (hστ ▸ not_isGenericOver_cusp hG' hσ hp') (DiscArcs.hasEventShapes_of_isCuspAt hσ hp') hε
  · exact exists_equivColumn_of_hasEventShapes hM hp hC hP hfine' (hcol.subset hτ) hn hG' hσ hστ
      (hστ ▸ not_isGenericOver_tangency hG' hσ hpq)
      (DiscArcs.hasEventShapes_of_isTangencyAt hσ hpq) hε
  · exact hgood hfine' (hcol.subset hτ) hn hG' hσ hστ hpqw
      ((hav' σ (Ioo_subset_Icc_self hσ)).2 p q w hpqw.isMeeting_top_middle
        hpqw.isMeeting_middle_bottom hpqw.middle_lt_top hpqw.bottom_lt_middle) ε hε

/-- Having a nonpositive crossing is kept by positive factors. -/
theorem hasNonpositive_mul_iff {k : ℝ} (hk : 0 < k) (x y z : ℝ) :
    HasNonpositive (k * x) (k * y) (k * z) ↔ HasNonpositive x y z := by
  simp only [HasNonpositive, mul_nonpos_iff, hk.not_ge, hk.le, true_and, false_and, or_false]

/-- A negative middle is kept by positive factors. -/
theorem hasNegativeMiddle_mul_iff {k : ℝ} (hk : 0 < k) (x y z : ℝ) :
    HasNegativeMiddle (k * x) (k * y) (k * z) ↔ HasNegativeMiddle x y z := by
  simp only [HasNegativeMiddle, mul_nonpos_iff, hk.not_ge, hk.le, true_and, false_and, or_false]

/-- The heights and signs of a triple point, read from the links with period `2π`. -/
theorem signs_of_isTripleAt (hΦ : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => Φ p.1 i p.2)
    (hnear : ∀ᶠ u in 𝓝 s, ∀ hu : u ∈ Icc (0 : ℝ) 1, Φ u = DiscArcs.linkAt F hu)
    (hs : s ∈ Ioo (0 : ℝ) 1) (h : F.IsTripleAt s x y z) :
    Φ s y.1 (2 * π * y.2) 2 < Φ s x.1 (2 * π * x.2) 2 ∧
      Φ s z.1 (2 * π * z.2) 2 < Φ s y.1 (2 * π * y.2) 2 ∧
      ∃ k > 0, ∀ p q : Fin F.numComponents × ℝ,
        planeDet (deriv (fun v => vertProj (Φ s p.1 v)) (2 * π * p.2))
          (deriv (fun v => vertProj (Φ s q.1 v)) (2 * π * q.2)) = k * F.cross s p q := by
  have hz : ∀ p : Fin F.numComponents × ℝ,
      Φ s p.1 (2 * π * p.2) 2 = F.height p.1 (s, p.2) := fun p => by
    rw [hnear.self_of_nhds (Ioo_subset_Icc_self hs), DiscArcs.linkAt_apply_two]
  refine ⟨by rw [hz, hz]; exact h.middle_lt_top, by rw [hz, hz]; exact h.bottom_lt_middle,
    _, by positivity, DiscArcs.planeDet_deriv_vertProj hΦ hnear hs⟩

/-- Where the middle branch crosses another one positively small columns have equivalences. -/
theorem hasTripleEquivsOutside_hasNegativeMiddle (hM : MovePlacement.HasMoveMaps N)
    (hp : HasMovePowers N) (hC : HasComparisons N) (hL : HasLocalComparisons N)
    (hA : HasAdaptedDrawings) (hT : HasTangleAlgebra N) (hR : HasMissedRigidity N)
    (hP : HasTransport N) : HasTripleEquivsOutside N HasNegativeMiddle := by
  intro L₀ L₁ T t a₀ b₀ s F hfine ht hev hF hs hst x y z h hmid δ hδ
  obtain ⟨Φ, hΦ, hnear⟩ := DiscArcs.exists_linksAbout (F := F) hs
  obtain ⟨h₁₂, h₂₃, k, hk, hsigns⟩ := signs_of_isTripleAt hΦ hnear hs h
  exact exists_equivColumn_of_hasTwistMaps hM hp hC hL hA hT hR hP isClosed_hasNonpositive
    (fun k hk => hasNonpositive_mul_iff hk) (hasTripleEquivsOutside_hasNonpositive hM hp hC hP)
    hfine ht hev hF hs hst h hnear
    (hasTwistMaps_positive hΦ (DiscArcs.isTripleTime_of_isTripleAt hΦ hnear hs h) h₁₂ h₂₃
      (by rwa [hsigns, hsigns, hsigns, hasNegativeMiddle_mul_iff hk])) hδ

/-- **Small columns about mixed triple points have equivalences.** -/
theorem hasMixedTripleEquivs (hM : MovePlacement.HasMoveMaps N)
    (hp : HasMovePowers N) (hC : HasComparisons N) (hL : HasLocalComparisons N)
    (hA : HasAdaptedDrawings) (hT : HasTangleAlgebra N) (hR : HasMissedRigidity N)
    (hP : HasTransport N) : HasMixedTripleEquivs N := by
  intro L₀ L₁ T t a₀ b₀ s F hfine ht hev hF hs hst x y z h _ δ hδ
  have hhalf : HasTripleEquivsOutside N HasNegativeMiddle :=
    hasTripleEquivsOutside_hasNegativeMiddle hM hp hC hL hA hT hR hP
  by_cases hmid : HasNegativeMiddle (F.cross s x y) (F.cross s x z) (F.cross s y z)
  · obtain ⟨Φ, hΦ, hnear⟩ := DiscArcs.exists_linksAbout (F := F) hs
    obtain ⟨h₁₂, h₂₃, k, hk, hsigns⟩ := signs_of_isTripleAt hΦ hnear hs h
    exact exists_equivColumn_of_hasTwistMaps hM hp hC hL hA hT hR hP isClosed_hasNegativeMiddle
      (fun k hk => hasNegativeMiddle_mul_iff hk) hhalf hfine ht hev hF hs hst h hnear
      (hasTwistMaps_half hΦ (DiscArcs.isTripleTime_of_isTripleAt hΦ hnear hs h) h₁₂ h₂₃
        (by rw [hsigns]; exact mul_nonpos_of_nonneg_of_nonpos hk.le hmid.1)) hδ
  · exact hhalf hfine ht hev hF hs hst h hmid δ hδ

end FloerLinks.LocalMaps

end
