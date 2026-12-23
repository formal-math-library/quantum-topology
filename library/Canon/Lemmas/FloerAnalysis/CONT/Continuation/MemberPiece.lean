/-
The piece of a regular member of a joining family.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.GluedMember
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.SplicedMember
import Canon.Lemmas.FloerAnalysis.GLUB.JoinedPieces
import Canon.Lemmas.FloerAnalysis.GLUB.PieceOfDisc
import Canon.Lemmas.FloerAnalysis.TR.StripCoeffBridge

/-!
# The piece of a member

The coefficients of a joining family in a chart family, read at the nearest point of a compact
part of the strip and cut outside a ball, see beyond a time only one of the two paths.  So in
joined charts they agree at the common end with the clamped coefficients of that path.  A disc of
the family at which the linearised equation is bijective is with these coefficients a piece
without normalisations, joined with the piece of a disc of the path on either side.

## Main definitions

* `FloerAnalysis.Continuation.IsClampedFamily c Φ K R r`: the clamped coefficients of the family.

## Main results

* `FloerAnalysis.Continuation.exists_isClampedFamily`: they exist.
* `FloerAnalysis.Continuation.isJoined_disc_member`,
  `FloerAnalysis.Continuation.isJoined_member_disc`: joined pieces.
* `FloerAnalysis.Continuation.exists_piece_of_member`: the piece.
-/

open Set Filter Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

open HeegaardFloer (strip EndomorphismPath WhitneyClass)

noncomputable section

namespace FloerAnalysis.Continuation

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {x y z : X} {p : ℝ≥0∞}
  {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {J J₀ J₁ : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {Φ Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ Ψ₁ Ψ₂ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V V₁ V₂ : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W W₁ W₂ : Set ((ℝ × ℝ) × X)} {ρ R R' T₀ r : ℝ}
  {c : GLUB.Coefficients (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) p (Fin d → ℂ)}

/-- `c` are the coefficients of the family `K` in the chart family `Φ` on the ball of radius `r`,
clamped beyond `R` and cut outside the ball, with their derivatives in the value. -/
structure IsClampedFamily
    (c : GLUB.Coefficients (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) p (Fin d → ℂ))
    (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) (K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (R r : ℝ) :
    Prop where
  radius_eq : c.radius = r
  a_eq : c.a = GLUB.clampedCut R r fun q => GLUB.chartA Φ (K q.1.2) q
  b_eq : c.b = GLUB.clampedCut R r fun q => GLUB.chartB Φ (K q.1.2) q
  Da_eq : c.Da = fun q v => fderivWithin ℝ (c.a q) (closedBall 0 r) v
  Db_eq : c.Db = fun q v => fderivWithin ℝ (c.b q) (closedBall 0 r) v

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The clamped coefficients of a path are coefficients of the constant family. -/
theorem isFamilyCoefficients_of_isClampedChart (hD : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hr : r < ρ) (hc : GLUB.IsClampedChart c Φ J R r) :
    IsFamilyCoefficients c Φ (fun _ => J) r :=
  ⟨hc.radius_eq, fun q hq v hv => (hc.eq_chart hD hr q hq v (hc.radius_eq ▸ hv)).1,
    fun q hq v hv => (hc.eq_chart hD hr q hq v (hc.radius_eq ▸ hv)).2⟩

/-- Where the chart and the family do not depend on the time the coefficients do not either. -/
theorem chart_family_eq_clamp (hD : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hK : IsPathJoining K J₀ J₁ T₀) (hT : T₀ ≤ R') (hR : R + 1 ≤ R') {q : ℝ × ℝ}
    (hq : q.1 ∈ Icc (0 : ℝ) 1) {v : Fin d → ℂ} (hv : ‖v‖ < ρ) :
    GLUB.chartA Φ (K q.2) (q, v) =
        GLUB.chartA Φ (K (GLUB.clampTime R' q).2) (GLUB.clampTime R' q, v) ∧
      GLUB.chartB Φ (K q.2) (q, v) =
        GLUB.chartB Φ (K (GLUB.clampTime R' q).2) (GLUB.clampTime R' q, v) := by
  have hR0 := hD.time_nonneg
  have hin : ∀ t : ℝ, ((q.1, t), v) ∈ V := fun t =>
    hD.subset_source (mk_mem_prod (show ((q.1, t) : ℝ × ℝ) ∈ strip from ⟨hq, mem_univ _⟩)
      (mem_ball_zero_iff.2 hv))
  obtain ⟨s, t⟩ := q
  simp only [GLUB.clampTime]
  rcases le_total R' t with ht | ht
  · rw [min_eq_left ht, max_eq_right (by linarith : -R' ≤ R'), hK.eq_top t (hT.trans ht),
      hK.eq_top R' hT]
    have h₁ := GLUB.chart_coefficients_eq_clamp_of_ends (J := J₁) hR0 hD.isOpen_source
      hD.contMDiffOn hD.static_pos hD.static_neg (hin t)
    have h₂ := GLUB.chart_coefficients_eq_clamp_of_ends (J := J₁) hR0 hD.isOpen_source
      hD.contMDiffOn hD.static_pos hD.static_neg (hin R')
    have hc : ∀ a, R + 1 ≤ a → GLUB.clampTime (R + 1) (s, a) = (s, R + 1) := fun a ha => by
      simp only [GLUB.clampTime, min_eq_left ha]
      rw [max_eq_right (by linarith)]
    rw [hc t (hR.trans ht)] at h₁
    rw [hc R' hR] at h₂
    exact ⟨h₁.1.trans h₂.1.symm, h₁.2.trans h₂.2.symm⟩
  rcases le_total t (-R') with ht' | ht'
  · rw [min_eq_right ht, max_eq_left ht', hK.eq_bot t (by linarith),
      hK.eq_bot (-R') (by linarith)]
    have h₁ := GLUB.chart_coefficients_eq_clamp_of_ends (J := J₀) hR0 hD.isOpen_source
      hD.contMDiffOn hD.static_pos hD.static_neg (hin t)
    have h₂ := GLUB.chart_coefficients_eq_clamp_of_ends (J := J₀) hR0 hD.isOpen_source
      hD.contMDiffOn hD.static_pos hD.static_neg (hin (-R'))
    have hc : ∀ a, a ≤ -(R + 1) → GLUB.clampTime (R + 1) (s, a) = (s, -(R + 1)) := fun a ha => by
      simp only [GLUB.clampTime, min_eq_right (by linarith : a ≤ R + 1)]
      rw [max_eq_left ha]
    rw [hc t (by linarith)] at h₁
    rw [hc (-R') (by linarith)] at h₂
    exact ⟨h₁.1.trans h₂.1.symm, h₁.2.trans h₂.2.symm⟩
  · rw [min_eq_right ht, max_eq_right ht']
    exact ⟨rfl, rfl⟩

/-- On the strip and the ball the clamped coefficients are those of the family. -/
theorem IsClampedFamily.isFamilyCoefficients (hc : IsClampedFamily c Φ K R' r)
    (hD : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) (hK : IsPathJoining K J₀ J₁ T₀) (hT : T₀ ≤ R')
    (hR : R + 1 ≤ R') (hr : r < ρ) : IsFamilyCoefficients c Φ K r := by
  have key := fun (q : ℝ × ℝ) (hq : q ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) (v : Fin d → ℂ)
    (hv : v ∈ closedBall (0 : Fin d → ℂ) r) =>
    chart_family_eq_clamp hD hK hT hR hq.1 ((mem_closedBall_zero_iff.1 hv).trans_lt hr)
  refine ⟨hc.radius_eq, fun q hq v hv => ?_, fun q hq v hv => ?_⟩
  · rw [hc.a_eq, GLUB.clampedCut, indicator_of_mem hv, GLUB.clampStrip_of_mem hq.1]
    exact (key q hq v hv).1.symm
  · rw [hc.b_eq, GLUB.clampedCut, indicator_of_mem hv, GLUB.clampStrip_of_mem hq.1]
    exact (key q hq v hv).2.symm

/-- The clamped coefficients of a joining family exist. -/
theorem exists_isClampedFamily (hD : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hK : IsPathJoining K J₀ J₁ T₀) (hT : T₀ ≤ R') (hR : R + 1 ≤ R') {R₂ : ℝ}
    (hab : TR.IsStripCoeff univ ρ R₂ (familyLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => K)
      (familyZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => K))
    (p : ℝ≥0∞) (hr0 : 0 < r) (hr : r < ρ) :
    ∃ c : GLUB.Coefficients (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) p (Fin d → ℂ),
      IsClampedFamily c Φ K R' r := by
  obtain ⟨c₀, hc, ha, hb, -⟩ :=
    TR.exists_coefficients_of_isStripCoeff p hab (c := 0) (mem_univ _) hr0 hr
  subst hc
  obtain ⟨c, h₁, h₂, h₃, h₄, h₅⟩ := GLUB.exists_coefficients_congr c₀
    (GLUB.clampedCut R' c₀.radius fun q => GLUB.chartA Φ (K q.1.2) q)
    (GLUB.clampedCut R' c₀.radius fun q => GLUB.chartB Φ (K q.1.2) q) fun q hq => by
      have key : ∀ v ∈ closedBall (0 : Fin d → ℂ) c₀.radius,
          GLUB.chartA Φ (K q.2) (q, v) =
              GLUB.chartA Φ (K (GLUB.clampTime R' q).2) (GLUB.clampTime R' q, v) ∧
            GLUB.chartB Φ (K q.2) (q, v) =
              GLUB.chartB Φ (K (GLUB.clampTime R' q).2) (GLUB.clampTime R' q, v) := fun v hv =>
        chart_family_eq_clamp hD hK hT hR hq ((mem_closedBall_zero_iff.1 hv).trans_lt hr)
      refine ⟨fun v hv => ?_, fun v hv => ?_⟩
      · rw [GLUB.clampedCut, indicator_of_mem hv, GLUB.clampStrip_of_mem hq, ha]
        exact (key v hv).1.symm
      · rw [GLUB.clampedCut, indicator_of_mem hv, GLUB.clampStrip_of_mem hq, hb]
        exact (key v hv).2.symm
  exact ⟨c, h₁, h₂, h₃, h₄, h₅⟩

/-- Before the time `-R'` the clamped coefficients of the family are those of `J₀`, after `R'`
those of `J₁`. -/
theorem IsClampedFamily.eq_ends (hc : IsClampedFamily c Φ K R' r)
    (hD : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) (hK : IsPathJoining K J₀ J₁ T₀) (hT : T₀ ≤ R')
    (hR : R + 1 ≤ R') (hr : r < ρ) {q : ℝ × ℝ} :
    (q.2 ≤ -R' → c.a q = GLUB.clampedCut (R + 1) r (GLUB.chartA Φ J₀) q ∧
      c.b q = GLUB.clampedCut (R + 1) r (GLUB.chartB Φ J₀) q) ∧
    (R' ≤ q.2 → c.a q = GLUB.clampedCut (R + 1) r (GLUB.chartA Φ J₁) q ∧
      c.b q = GLUB.clampedCut (R + 1) r (GLUB.chartB Φ J₁) q) := by
  have hR0 := hD.time_nonneg
  set s := max 0 (min 1 q.1)
  have hs : s ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have key : ∀ (L : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (t t' : ℝ), K t = L →
      GLUB.clampTime (R + 1) (s, t) = (s, t') → ∀ v ∈ closedBall (0 : Fin d → ℂ) r,
      GLUB.chartA Φ (K t) ((s, t), v) = GLUB.chartA Φ L ((s, t'), v) ∧
        GLUB.chartB Φ (K t) ((s, t), v) = GLUB.chartB Φ L ((s, t'), v) := by
    intro L t t' hL ht v hv
    have h := GLUB.chart_coefficients_eq_clamp_of_ends (J := L) hR0 hD.isOpen_source
      hD.contMDiffOn hD.static_pos hD.static_neg
      (hD.subset_source (mk_mem_prod (show ((s, t) : ℝ × ℝ) ∈ strip from ⟨hs, mem_univ _⟩)
        (closedBall_subset_ball hr hv)))
    rw [ht] at h
    rwa [hL]
  constructor <;> intro hq
  · have e₁ := GLUB.clampStrip_of_le_neg (R := R') (by linarith) hq
    have e₂ := GLUB.clampStrip_of_le_neg (R := R + 1) (q := q) (by linarith) (by linarith)
    have hk := key J₀ (-R') (-(R + 1)) (hK.eq_bot _ (by linarith)) (by
      simp only [GLUB.clampTime, min_eq_right (by linarith : -R' ≤ R + 1)]
      rw [max_eq_left (by linarith)])
    constructor <;> funext v <;> by_cases hv : v ∈ closedBall (0 : Fin d → ℂ) r <;>
      simp only [hc.a_eq, hc.b_eq, GLUB.clampedCut, indicator_of_mem, indicator_of_notMem, hv,
        not_false_iff, e₁, e₂]
    exacts [(hk v hv).1, (hk v hv).2]
  · have e₁ := GLUB.clampStrip_of_le (R := R') (by linarith) hq
    have e₂ := GLUB.clampStrip_of_le (R := R + 1) (q := q) (by linarith) (by linarith)
    have hk := key J₁ R' (R + 1) (hK.eq_top _ hT) (by
      simp only [GLUB.clampTime, min_eq_left hR]
      rw [max_eq_right (by linarith)])
    constructor <;> funext v <;> by_cases hv : v ∈ closedBall (0 : Fin d → ℂ) r <;>
      simp only [hc.a_eq, hc.b_eq, GLUB.clampedCut, indicator_of_mem, indicator_of_notMem, hv,
        not_false_iff, e₁, e₂]
    exacts [(hk v hv).1, (hk v hv).2]

variable [Fact (1 ≤ p)] {Kj : ℝ}
  {hW : GLUA.IsJetSpace (TR.StripSections d p) GLUA.isTimeInvariant_strip Kj}

/-- A piece of `J₀` and a piece of the family after it are joined. -/
theorem isJoined_disc_member (h : GLUB.IsJoinedChart Tα Tβ x y z Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R)
    (hK : IsPathJoining K J₀ J₁ T₀) (hT : T₀ ≤ R') (hR : R + 1 ≤ R') (hr : r < ρ)
    {P₁ P₂ : GLUA.Piece hW} (hc₁ : GLUB.IsClampedChart P₁.coeff Φ₁ J₀ R r)
    (hc₂ : IsClampedFamily P₂.coeff Φ₂ K R' r)
    (hs₁ : ∀ ε > 0, ∃ R₁, ∀ᵐ q ∂volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)),
      R₁ ≤ |q.2| → ‖CR.jet P₁.sol q‖ ≤ ε)
    (hs₂ : ∀ ε > 0, ∃ R₂, ∀ᵐ q ∂volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)),
      R₂ ≤ |q.2| → ‖CR.jet P₂.sol q‖ ≤ ε) :
    GLUA.IsJoined P₁ P₂ R' where
  radius_eq := hc₁.radius_eq.trans hc₂.radius_eq.symm
  agree q q' hqq hq hq' := by
    obtain ⟨ea, eb⟩ := GLUB.clampedCut_agree (J := J₀) h hr hqq (hR.trans hq)
      (hq'.trans (neg_le_neg hR))
    obtain ⟨fa, fb⟩ := (hc₂.eq_ends h.snd hK hT hR hr (q := q')).1 hq'
    have ha : P₁.coeff.a q = P₂.coeff.a q' := by rw [hc₁.a_eq, fa]; exact ea
    have hb : P₁.coeff.b q = P₂.coeff.b q' := by rw [hc₁.b_eq, fb]; exact eb
    exact ⟨ha, hb, by rw [hc₁.Da_eq, hc₂.Da_eq]; funext v; simp only [ha],
      by rw [hc₁.Db_eq, hc₂.Db_eq]; funext v; simp only [hb]⟩
  zero_end q hq := by
    rw [hc₁.b_eq]
    exact GLUB.clampedCut_chartB_zero h.fst (hc₁.radius_eq ▸ P₁.coeff.radius_pos.le)
      (hR.trans hq)
  small₁ ε hε := (hs₁ ε hε).imp fun _ hR₁ =>
    hR₁.mono fun _ hq h => hq (h.trans (le_abs_self _))
  small₂ ε hε := (hs₂ ε hε).imp fun _ hR₂ =>
    hR₂.mono fun q hq h => hq (by linarith [neg_le_abs q.2])

/-- A piece of the family and a piece of `J₁` after it are joined. -/
theorem isJoined_member_disc (h : GLUB.IsJoinedChart Tα Tβ x y z Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R)
    (hK : IsPathJoining K J₀ J₁ T₀) (hT : T₀ ≤ R') (hR : R + 1 ≤ R') (hr : r < ρ)
    {P₁ P₂ : GLUA.Piece hW} (hc₁ : IsClampedFamily P₁.coeff Φ₁ K R' r)
    (hc₂ : GLUB.IsClampedChart P₂.coeff Φ₂ J₁ R r)
    (hs₁ : ∀ ε > 0, ∃ R₁, ∀ᵐ q ∂volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)),
      R₁ ≤ |q.2| → ‖CR.jet P₁.sol q‖ ≤ ε)
    (hs₂ : ∀ ε > 0, ∃ R₂, ∀ᵐ q ∂volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)),
      R₂ ≤ |q.2| → ‖CR.jet P₂.sol q‖ ≤ ε) :
    GLUA.IsJoined P₁ P₂ R' where
  radius_eq := hc₁.radius_eq.trans hc₂.radius_eq.symm
  agree q q' hqq hq hq' := by
    obtain ⟨ea, eb⟩ := GLUB.clampedCut_agree (J := J₁) h hr hqq (hR.trans hq)
      (hq'.trans (neg_le_neg hR))
    obtain ⟨fa, fb⟩ := (hc₁.eq_ends h.fst hK hT hR hr (q := q)).2 hq
    have ha : P₁.coeff.a q = P₂.coeff.a q' := by rw [hc₂.a_eq, fa]; exact ea
    have hb : P₁.coeff.b q = P₂.coeff.b q' := by rw [hc₂.b_eq, fb]; exact eb
    exact ⟨ha, hb, by rw [hc₁.Da_eq, hc₂.Da_eq]; funext v; simp only [ha],
      by rw [hc₁.Db_eq, hc₂.Db_eq]; funext v; simp only [hb]⟩
  zero_end q hq := by
    rw [((hc₁.eq_ends h.fst hK hT hR hr (q := q)).2 hq).2]
    exact GLUB.clampedCut_chartB_zero h.fst (hc₁.radius_eq ▸ P₁.coeff.radius_pos.le)
      (hR.trans hq)
  small₁ ε hε := (hs₁ ε hε).imp fun _ hR₁ =>
    hR₁.mono fun _ hq h => hq (h.trans (le_abs_self _))
  small₂ ε hε := (hs₂ ε hε).imp fun _ hR₂ =>
    hR₂.mono fun q hq h => hq (by linarith [neg_le_abs q.2])

/-- **The piece of a member.**  A disc of the family inside a chart family, smooth up to the
boundary and with exponential ends, at whose section the linearised equation is bijective, is a
piece without normalisations, and its jet tends to zero at both ends. -/
theorem exists_piece_of_member (hp : 2 < p) (hp' : p ≠ ⊤)
    (hD : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) (hK : IsPathJoining K J₀ J₁ T₀)
    (hc : IsFamilyCoefficients c Φ K r) (hr : r < ρ)
    {φ : WhitneyClass Tα Tβ x y} {v : C(closedBall (0 : ℂ) 1, X)}
    (hv : v ∈ discs K Tα Tβ x y φ) (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) v)
    (hends : HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) v x y)
    (hnear : ∀ q ∈ strip, (q, stripForm v q) ∈ W ∧ ‖Ψ (q, stripForm v q)‖ ≤ r / 2)
    (hbij : ∀ ξ : TR.StripSections d p, TR.IsSectionOf Φ ρ ξ v →
      Function.Bijective (fderiv ℝ (equation Φ K) ξ)) :
    ∃ P : GLUA.Piece hW, P.coeff = c ∧ P.rank = 0 ∧ TR.IsSectionOf Φ ρ P.sol v ∧
      (∀ q ∈ strip, CR.rep P.sol q = Ψ (q, stripForm v q)) ∧
      ∀ ε > 0, ∃ R₁, ∀ᵐ q ∂volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)),
        R₁ ≤ |q.2| → ‖CR.jet P.sol q‖ ≤ ε := by
  have hr0 : 0 < r := hc.radius_eq ▸ c.radius_pos
  obtain ⟨hvW, -, -, -⟩ := (mem_discs_iff hK).1 hv
  have hsv := TR.contMDiffOn_stripForm_of_smooth hsm
  set g : ℝ × ℝ → Fin d → ℂ := fun q => Ψ (q, stripForm v q)
  have hgS : ContDiffOn ℝ ∞ g strip := contMDiffOn_iff_contDiffOn.1
    (hD.contMDiffOn_inverse.comp (contMDiffOn_id.prodMk hsv) fun q hq => (hnear q hq).1)
  have hdec := GLUB.hasDecayingJet_chart_section hD hsv (fun q hq => (hnear q hq).1) hends.1
    hends.2
  have hΦg : ∀ q ∈ strip, Φ (q, g q) = stripForm v q := fun q hq =>
    (hD.right_inv _ (hnear q hq).1).2
  have hball : ∀ q ∈ strip, g q ∈ ball (0 : Fin d → ℂ) ρ := fun q hq =>
    mem_ball_zero_iff.2 ((hnear q hq).2.trans_lt (by linarith))
  have hedge : ∀ t : ℝ, g (0, t) ∈ CR.realSubspace d ∧ g (1, t) ∈ CR.realSubspace d := fun t => by
    have h0 : ((0 : ℝ), t) ∈ strip := ⟨by norm_num, mem_univ _⟩
    have h1 : ((1 : ℝ), t) ∈ strip := ⟨by norm_num, mem_univ _⟩
    exact ⟨(hD.edge_zero t _ (hball _ h0)).1
        ((hΦg _ h0).symm ▸ StripDisc.stripForm_mem_of_zero hvW t),
      (hD.edge_one t _ (hball _ h1)).1
        ((hΦg _ h1).symm ▸ StripDisc.stripForm_mem_of_one hvW t)⟩
  obtain ⟨sol, hs⟩ := GLUB.exists_section_of_hasDecayingJet (p := p)
    (F₀ := fun _ => CR.realSubspace d) (F₁ := fun _ => CR.realSubspace d) hdec hedge
  have hrep : EqOn (CR.rep sol) g strip :=
    CR.rep_eqOn sol hgS.continuousOn (hs.mono fun _ hq => congrArg Prod.fst hq)
  have hsup : ∀ q, ‖CR.rep sol q‖ ≤ r / 2 := fun q => by
    by_cases hq : q ∈ strip
    · rw [hrep hq]
      exact (hnear q hq).2
    · rw [CR.rep_of_notMem sol hq, norm_zero]
      positivity
  have hsec : TR.IsSectionOf Φ ρ sol v :=
    ⟨⟨r / 2, by linarith, hsup⟩, fun q hq => by rw [hrep hq]; exact (hΦg q hq).symm⟩
  have hval : ∀ᵐ q ∂volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)),
      ‖hW.jets.val sol q‖ + r / 2 ≤ c.radius := by
    filter_upwards [hW.coeFn_jets sol, CR.rep_ae_eq sol] with q h h'
    have h'' : ‖hW.jets.val sol q‖ = ‖CR.rep sol q‖ := congrArg norm (h.1.trans h')
    rw [hc.radius_eq, h'']
    linarith [hsup q]
  have hin : c.InBall hW.jets sol := hval.mono fun q hq =>
    mem_closedBall_zero_iff.2 (by linarith)
  let F : TR.StripSections d p →
      Lp (Fin d → ℂ) p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) := equation Φ K
  have hd : HasFDerivAt F (c.deriv hW.jets hin) sol := by
    refine (hasFDerivAt_op hW.jets c hin (half_pos hr0) hval).congr_of_eventuallyEq ?_
    have hsmall : ∀ᶠ η : TR.StripSections d p in 𝓝 sol,
        hW.jets.supConst * ‖η - sol‖ ≤ r / 2 := by
      have : Tendsto (fun η => hW.jets.supConst * ‖η - sol‖) (𝓝 sol) (𝓝 0) :=
        ((continuous_id.sub continuous_const).norm.const_mul hW.jets.supConst).tendsto' sol 0
          (by simp)
      exact this.eventually_le_const (half_pos hr0)
    filter_upwards [hsmall] with η hη
    refine (hc.op_eq_equation ?_).symm
    filter_upwards [hval, hW.jets.ae_norm_val_le (η - sol),
      (hW.jets.val.map_add sol (η - sol)) ▸
        Lp.coeFn_add (hW.jets.val sol) (hW.jets.val (η - sol))] with q h₁ h₂ h₃
    rw [add_sub_cancel] at h₃
    rw [mem_closedBall_zero_iff, h₃, Pi.add_apply]
    exact (norm_add_le _ _).trans (by linarith)
  have hb : Function.Bijective (c.deriv hW.jets hin) := hd.fderiv ▸ hbij sol hsec
  obtain ⟨-, C, δ, hδ, hC⟩ := hdec
  have hjet : ∀ᵐ q ∂volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)),
      ‖CR.jet sol q‖ ≤ C * Real.exp (-δ * |q.2|) := by
    filter_upwards [hs, ae_restrict_mem CR.measurableSet_strip] with q hq hqS
    have hD' : ∀ w : ℝ × ℝ, ‖w‖ ≤ 1 →
        ‖fderivWithin ℝ g (Icc (0 : ℝ) 1 ×ˢ univ) q w‖ ≤ C * Real.exp (-δ * |q.2|) := fun w hw =>
      ((ContinuousLinearMap.le_opNorm _ w).trans
        (mul_le_of_le_one_right (norm_nonneg _) hw)).trans (hC q hqS).2
    rw [hq]
    exact max_le (hC q hqS).1
      (max_le (hD' _ (by simp [Prod.norm_def])) (hD' _ (by simp [Prod.norm_def])))
  have hC0 : 0 ≤ C := nonneg_of_mul_nonneg_left
    ((norm_nonneg _).trans (hC (0, 0) ⟨by norm_num, mem_univ _⟩).1) (Real.exp_pos _)
  have : CompleteSpace (TR.StripSections d p) := completeSpace_stripBoundarySpace hp hp' _ _
  refine ⟨GLUA.Piece.ofBijective c sol ?_ ⟨C, ?_⟩ hin ?_ hb, rfl, rfl, hsec,
    fun q hq => hrep hq, fun ε hε => ?_⟩
  · filter_upwards [CR.rep_ae_eq sol] with q hq
    rw [hq, hc.radius_eq]
    exact hsup q
  · filter_upwards [hjet] with q hq
    exact hq.trans (mul_le_of_le_one_right hC0
      (Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg q.2])))
  · rw [hc.op_eq_equation hin]
    exact equation_eq_zero_of_isSectionOf hK hD hv hsec
  · have hlim : Tendsto (fun t => C * Real.exp (-δ * t)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp
        ((tendsto_id (α := ℝ)).const_mul_atTop_of_neg (neg_neg_of_pos hδ))).const_mul C
    obtain ⟨R₁, hR₁⟩ := eventually_atTop.1 (hlim.eventually_le_const hε)
    exact ⟨R₁, hjet.mono fun q hq h => hq.trans (hR₁ _ h)⟩

end FloerAnalysis.Continuation
