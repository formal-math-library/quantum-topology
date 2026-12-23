/-
The readings that are positive along every disc near two spliced evaluated discs.
-/
import Canon.Lemmas.FloerApplications.Signs.EndMembership
import Canon.Lemmas.FloerApplications.Signs.OrbitEndBall
import Canon.Lemmas.FloerApplications.Signs.OrbitEndSide
import Canon.Lemmas.FloerApplications.Signs.OrbitEndSpeed
import Canon.Lemmas.FloerApplications.Signs.OrbitSlice

/-!
# The window around a broken pair

Two evaluated discs give two readings, each a little window on its disc.  Moved apart with the
necks, they are positive along every disc of the glued class near the spliced pair, the second
taken with the product of the signs of the discs, and their two values determine that disc.

## Main results

* `FarFloer.Signs.IsEvalPair.exists_section`: the small section of a nearby disc.
* `FarFloer.Signs.IsOrbitSetting.isPositiveReading_of_window`: the pair at one disc.
* `FarFloer.Signs.IsEvalPair.exists_window`: the window.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory HeegaardFloer HeegaardFloer.PathCoefficients SingularInstanton
open FloerAnalysis FloerAnalysis.Continuation

noncomputable section

namespace FarFloer.Signs

/-- Far before the middle the glued map is the first, moved. -/
theorem glueTime_add_neg_add {Z Y : Type*} {T s t σ : ℝ} (f₁ f₂ : (ℝ × ℝ) × Z → Y) (w : Z)
    (h : t + σ ≤ T) : GLUB.glueTime T f₁ f₂ ((s, t + -T + σ), w) = f₁ ((s, t + σ), w) := by
  simp only [GLUB.glueTime]
  rw [if_pos (by linarith)]
  congr 2
  simp only [Prod.mk_add_mk, add_zero, Prod.mk.injEq, true_and]
  ring

/-- Far after the middle the glued map is the second, moved. -/
theorem glueTime_add_add {Z Y : Type*} {T s t σ : ℝ} (f₁ f₂ : (ℝ × ℝ) × Z → Y) (w : Z)
    (h : -T < t + σ) : GLUB.glueTime T f₁ f₂ ((s, t + T + σ), w) = f₂ ((s, t + σ), w) := by
  simp only [GLUB.glueTime]
  rw [if_neg (by linarith)]
  congr 2
  simp only [Prod.mk_add_mk, add_zero, Prod.mk.injEq, true_and]
  ring

/-- A bijective completion by two forms gives two vectors of the kernel dual to the forms. -/
theorem exists_dual_pair {A Z : Type*} [AddCommGroup A] [Module ℝ A] [AddCommGroup Z] [Module ℝ Z]
    {D : A →ₗ[ℝ] Z} (la lb : A →ₗ[ℝ] ℝ)
    (h : Function.Bijective fun v => (D v, ![la v, lb v])) :
    ∃ ka kb, (D ka = 0 ∧ la ka = 1 ∧ lb ka = 0) ∧ (D kb = 0 ∧ la kb = 0 ∧ lb kb = 1) ∧
      ∀ w, D w = 0 → ∃ α β : ℝ, w = α • ka + β • kb := by
  obtain ⟨ka, hka⟩ := h.2 (0, ![1, 0])
  obtain ⟨kb, hkb⟩ := h.2 (0, ![0, 1])
  obtain ⟨a0, a'⟩ := Prod.mk.inj hka
  obtain ⟨b0, b'⟩ := Prod.mk.inj hkb
  have a1 : la ka = 1 := congrFun a' 0
  have a2 : lb ka = 0 := congrFun a' 1
  have b1 : la kb = 0 := congrFun b' 0
  have b2 : lb kb = 1 := congrFun b' 1
  refine ⟨ka, kb, ⟨a0, a1, a2⟩, ⟨b0, b1, b2⟩, fun w hw => ⟨la w, lb w, h.1 ?_⟩⟩
  simp [hw, a0, a1, a2, b0, b1, b2]

namespace IsOrbitSetting

variable {d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ : Set X}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {F : Orientation.FramedTori (d := d) Tα Tβ}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {S : ℝ} {x y : ↥(Tα ∩ Tβ)}
  {φ : WhitneyClass Tα Tβ (x : X) y} {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {o : CoherentOrientation 𝒥 Tα Tβ}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R r : ℝ}
  {u : moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ} {ξ : TR.StripSections d p}

/-- **The pair at one disc.**  Readings nearly two evaluations along a short window, with slopes
of which the first is positive, are positive, the second taken with the sign of the evaluations. -/
theorem isPositiveReading_of_window (hS : IsOrbitSetting p F J S φ) (hJ : J ∈ 𝒥)
    (hc : TR.IsDiscChart Tα Tβ (x : X) y Φ Ψ V W ρ R) (hξ : TR.IsSectionOf Φ ρ ξ u.1)
    (hr : 2 * r < ρ) (hsmall : ∀ q, ‖CR.rep ξ q‖ ≤ r) {a b : PointReading d X}
    (ha : a.point ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ))
    (hb : b.point ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) {ℓ₁ ℓ₂ : (Fin d → ℂ) →L[ℝ] ℝ}
    (hbij : Function.Bijective fun w : TR.StripSections d p =>
      (fderiv ℝ (equation (p := p) Φ fun _ => J) ξ w,
        ![ℓ₁ (CR.rep w a.point), ℓ₂ (CR.rep w b.point)])) {C : ℝ}
    (hker : ∀ w, fderiv ℝ (equation (p := p) Φ fun _ => J) ξ w = 0 →
      ‖w‖ ≤ C * (|ℓ₁ (CR.rep w a.point)| + |ℓ₂ (CR.rep w b.point)|))
    (hfr : (evalPair a.point ℓ₁ b.point ℓ₂).IsFraming
      ((Transverse.chartRep Φ J (CR.rep ξ)).operator J)
      (stripSections d) (stripTargets d) (stripForms d)) {s : ℤ} (hs : s = 1 ∨ s = -1)
    (hsign : o.sign φ J (Transverse.chartRep Φ J (CR.rep ξ))
      (evalPair a.point ℓ₁ b.point ℓ₂) = s) {ε h x₀ y₀ : ℝ} (hε : ε ≤ 1 / 4) (hh : 0 < h)
    (hsolve : ∀ {α β m₁ n₁ m₂ n₂ m n : ℝ}, |m₁ - 1| ≤ ε → |n₁| ≤ ε → |m₂| ≤ ε → |n₂ - 1| ≤ ε →
      |m - 1| ≤ ε → |n| ≤ ε → |α * m₁ + β * n₁ - x₀| ≤ ε → |α * m₂ + β * n₂ - y₀| ≤ ε →
      0 < α * m + β * n)
    (hwa : ∀ σ ∈ Icc 0 h,
      stripForm u.1 (a.shift σ).point ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) a.centre).source ∧
      ∀ w : TR.StripSections d p, ‖w‖ ≤ C →
        |(a.shift σ).inFrame (Transverse.chartRep Φ J (CR.rep ξ)) (CR.rep w (a.shift σ).point) -
          ℓ₁ (CR.rep w a.point)| ≤ ε)
    (hwb : ∀ σ ∈ Icc 0 h,
      stripForm u.1 (b.shift σ).point ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) b.centre).source ∧
      ∀ w : TR.StripSections d p, ‖w‖ ≤ C →
        |(b.shift σ).inFrame (Transverse.chartRep Φ J (CR.rep ξ)) (CR.rep w (b.shift σ).point) -
          ℓ₂ (CR.rep w b.point)| ≤ ε)
    (hsa : |((a.shift h).value u.1 - a.value u.1) / h - x₀| ≤ ε)
    (hsb : |((b.shift h).value u.1 - b.value u.1) / h - y₀| ≤ ε) :
    IsPositiveReading o J φ u.1 a ⟨b.point, b.centre, (s : ℝ) • b.form⟩ ∧ 0 < a.speed u.1 := by
  have hp₁ : a.point ∈ strip := ⟨Ioo_subset_Icc_self ha.1, mem_univ _⟩
  have hp₂ : b.point ∈ strip := ⟨Ioo_subset_Icc_self hb.1, mem_univ _⟩
  obtain ⟨ka, kb, hka, hkb, hspan⟩ := exists_dual_pair
    (D := (fderiv ℝ (equation (p := p) Φ fun _ => J) ξ).toLinearMap)
    (Orientation.evalForm hS.two_lt hS.ne_top ⟨a.point, hp₁⟩ ℓ₁).toLinearMap
    (Orientation.evalForm hS.two_lt hS.ne_top ⟨b.point, hp₂⟩ ℓ₂).toLinearMap hbij
  replace hka : fderiv ℝ (equation (p := p) Φ fun _ => J) ξ ka = 0 ∧
    ℓ₁ (CR.rep ka a.point) = 1 ∧ ℓ₂ (CR.rep ka b.point) = 0 := hka
  replace hkb : fderiv ℝ (equation (p := p) Φ fun _ => J) ξ kb = 0 ∧
    ℓ₁ (CR.rep kb a.point) = 0 ∧ ℓ₂ (CR.rep kb b.point) = 1 := hkb
  have na : ‖ka‖ ≤ C := by
    have := hker ka hka.1
    rw [hka.2.1, hka.2.2] at this
    simpa using this
  have nb : ‖kb‖ ≤ C := by
    have := hker kb hkb.1
    rw [hkb.2.1, hkb.2.2] at this
    simpa using this
  set rep := Transverse.chartRep Φ J (CR.rep ξ)
  have ea : ∀ σ ∈ Icc 0 h,
      stripForm u.1 (a.shift σ).point ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) a.centre).source ∧
      |(a.shift σ).inFrame rep (CR.rep ka (a.shift σ).point) - 1| ≤ ε ∧
      |(a.shift σ).inFrame rep (CR.rep kb (a.shift σ).point)| ≤ ε := fun σ hσ => by
    obtain ⟨hz, hw⟩ := hwa σ hσ
    exact ⟨hz, by simpa [hka.2.1] using hw ka na, by simpa [hkb.2.1] using hw kb nb⟩
  have eb : ∀ σ ∈ Icc 0 h,
      stripForm u.1 (b.shift σ).point ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) b.centre).source ∧
      |(b.shift σ).inFrame rep (CR.rep ka (b.shift σ).point)| ≤ ε ∧
      |(b.shift σ).inFrame rep (CR.rep kb (b.shift σ).point) - 1| ≤ ε := fun σ hσ => by
    obtain ⟨hz, hw⟩ := hwb σ hσ
    exact ⟨hz, by simpa [hka.2.2] using hw ka na, by simpa [hkb.2.2] using hw kb nb⟩
  have hsp := hS.speed_pos_of_nearly_dual hc hξ hr hsmall ha hb hspan hsolve hh ea eb hsa hsb
  have h0 : ∀ e : PointReading d X, e.shift 0 = e := fun e => by simp [PointReading.shift]
  have ea0 := ea 0 (left_mem_Icc.2 hh.le)
  have eb0 := eb 0 (left_mem_Icc.2 hh.le)
  rw [h0] at ea0 eb0
  exact ⟨hS.isPositiveReading_of_nearly_dual hJ hc hξ ha hb ea0.1 eb0.1 hsp hbij hfr hs hsign
    hka hkb hε ea0.2 eb0.2, hsp⟩

end IsOrbitSetting

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {Kj : ℝ}
  {hW : GLUA.IsJetSpace (TR.StripSections d p) GLUA.isTimeInvariant_strip Kj}
  {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

namespace IsEvalPair

variable {Tα Tβ : Set X} {a a' a'' : ↥(Tα ∩ Tβ)}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ₁ Ψ₂ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V₁ V₂ : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W₁ W₂ : Set ((ℝ × ℝ) × X)} {ρ R R' r S : ℝ}
  {P₁ P₂ : GLUA.Piece hW} {u₁ u₂ : C(closedBall (0 : ℂ) 1, X)} {p₁ p₂ : ℝ × ℝ}
  {ℓ₁ ℓ₂ : (Fin d → ℂ) →L[ℝ] ℝ} {F : Orientation.FramedTori (d := d) Tα Tβ}
  {χ : WhitneyClass Tα Tβ (a : X) a''}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- Near the splice the member is, on a window about the first point moved back, the first disc. -/
theorem isSideMember_fst
    (h : IsEvalPair Tα Tβ a a' a'' J Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R R' r P₁ P₂ u₁ u₂ p₁ p₂ ℓ₁ ℓ₂)
    {T ε ε' l : ℝ} (hT : R < T) (hl : p₁.2 + l ≤ T) (hε : ε ≤ ε')
    {v : C(closedBall (0 : ℂ) 1, X)}
    (hv : ∀ s t, dist (GLUB.stripCurve id v s t)
      (GLUB.splice (GLUB.stripCurve id u₁) (GLUB.stripCurve id u₂) (-T) T s t) ≤ ε)
    {η : TR.StripSections d p} (hη : TR.IsSectionOf (GLUB.glueTime T Φ₁ Φ₂) ρ η v) :
    IsSideMember Φ₁ Ψ₁ u₁ p₁ l ε' (-T) Tα Tβ a a'' (GLUB.glueTime T Φ₁ Φ₂)
      (GLUB.glueTime T Ψ₁ Ψ₂) (GLUB.glueSet T R V₁ V₂) (GLUB.glueSet T R W₁ W₂) ρ (R + T) v η where
  chart := h.chart.isDiscChart_glue hT
  isSection := hη
  fibre σ hσ w := glueTime_add_neg_add _ _ w (by linarith [hσ.2])
  inverse σ hσ z := glueTime_add_neg_add _ _ z (by linarith [hσ.2])
  near σ hσ := by
    have hs : p₁.1 ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self h.point₁.1
    have hd := hv ⟨p₁.1, hs⟩ (p₁.2 + -T + σ)
    simp only [GLUB.stripCurve, GLUB.splice, id, GLUB.apply_stripPointIn] at hd
    rw [if_pos (by linarith [hσ.2]), show p₁.2 + -T + σ - -T = p₁.2 + σ by ring] at hd
    exact hd.trans hε

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- Near the splice the member is, on a window about the second point moved on, the second disc. -/
theorem isSideMember_snd
    (h : IsEvalPair Tα Tβ a a' a'' J Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R R' r P₁ P₂ u₁ u₂ p₁ p₂ ℓ₁ ℓ₂)
    {T ε ε' l : ℝ} (hT : R < T) (hl : -T < p₂.2) (hε : ε ≤ ε')
    {v : C(closedBall (0 : ℂ) 1, X)}
    (hv : ∀ s t, dist (GLUB.stripCurve id v s t)
      (GLUB.splice (GLUB.stripCurve id u₁) (GLUB.stripCurve id u₂) (-T) T s t) ≤ ε)
    {η : TR.StripSections d p} (hη : TR.IsSectionOf (GLUB.glueTime T Φ₁ Φ₂) ρ η v) :
    IsSideMember Φ₂ Ψ₂ u₂ p₂ l ε' T Tα Tβ a a'' (GLUB.glueTime T Φ₁ Φ₂)
      (GLUB.glueTime T Ψ₁ Ψ₂) (GLUB.glueSet T R V₁ V₂) (GLUB.glueSet T R W₁ W₂) ρ (R + T) v η where
  chart := h.chart.isDiscChart_glue hT
  isSection := hη
  fibre σ hσ w := glueTime_add_add _ _ w (by linarith [hσ.1])
  inverse σ hσ z := glueTime_add_add _ _ z (by linarith [hσ.1])
  near σ hσ := by
    have hs : p₂.1 ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self h.point₂.1
    have hd := hv ⟨p₂.1, hs⟩ (p₂.2 + T + σ)
    simp only [GLUB.stripCurve, GLUB.splice, id, GLUB.apply_stripPointIn] at hd
    rw [if_neg (by linarith [hσ.1]), show p₂.2 + T + σ - T = p₂.2 + σ by ring] at hd
    exact hd.trans hε

/-- **The small section.**  Near the splice a disc of the class has, in the glued chart, a section
in the ball, at most a third of the radius of the chart. -/
theorem exists_section
    (h : IsEvalPair Tα Tβ a a' a'' J Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R R' r P₁ P₂ u₁ u₂ p₁ p₂ ℓ₁ ℓ₂)
    (hS : IsOrbitSetting p F J S χ) {δ m M : ℝ} (hδ : 0 < δ) (hm : 0 < m)
    (hball : ∀ᶠ T in atTop, GLUA.IsControlledBall hW.jets
      (GLUA.spliceCoefficients GLUA.isTimeInvariant_strip P₁.coeff P₂.coeff T)
      (GLUA.splicedFunctional P₁ P₂ T) (GLUA.splicedSection P₁ P₂ T) δ m M) :
    ∃ ε > 0, ∀ᶠ T in atTop, ∀ v ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a'' χ,
      (∀ s t, dist (GLUB.stripCurve id v s t)
        (GLUB.splice (GLUB.stripCurve id u₁) (GLUB.stripCurve id u₂) (-T) T s t) ≤ ε) →
      ∃ η ∈ ball (GLUA.splicedSection P₁ P₂ T) δ,
        TR.IsSectionOf (GLUB.glueTime T Φ₁ Φ₂) ρ η v ∧ ∀ q, ‖CR.rep η q‖ ≤ ρ / 3 := by
  obtain ⟨⟨C₀, hC₀⟩, -⟩ := CR.hasEquicontinuousReps (d := d) hS.two_lt hS.ne_top
    (fun _ => CR.realSubspace d) (fun _ => CR.realSubspace d)
  have hρ := h.chart.fst.radius_pos
  set δ' := min δ (ρ / (12 * (|C₀| + 1))) with hδ'
  have hδ'0 : 0 < δ' := lt_min hδ (by positivity)
  have hδ'le : |C₀| * δ' ≤ ρ / 12 := by
    have h1 : δ' * (12 * (|C₀| + 1)) ≤ ρ := by
      rw [← le_div_iff₀ (by positivity)]
      exact min_le_right _ _
    nlinarith
  obtain ⟨e, -, hel⟩ := h.norm_splicedFunctional_le
  have hfun : ∀ (T m' : ℝ) (w : TR.StripSections d p),
      (∀ q ∈ HeegaardFloer.strip, ‖CR.rep w q‖ ≤ m') →
        ‖GLUA.splicedFunctional P₁ P₂ T w‖ ≤ (‖ℓ₁‖ + ‖ℓ₂‖) * m' := fun T m' w hw => by
    refine (hel T w).2.trans ?_
    rw [add_mul, ← Real.norm_eq_abs, ← Real.norm_eq_abs]
    exact add_le_add ((ℓ₁.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (hw _ (by simpa [sub_eq_add_neg] using h.point₁_mem (-T))) (norm_nonneg _)))
      ((ℓ₂.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hw _ (h.point₂_mem T)) (norm_nonneg _)))
  obtain ⟨ε, hε, hev⟩ := exists_section_near_splicedSection hS.ne_top hS.straight hS.straight rfl
    h.chart h.radius h.coeff₁ h.coeff₂ h.joined h.decay₁ h.decay₂ h.map₁ h.map₂ hδ'0 hm
    (M := M) (hball.mono fun T hb =>
      have hle := closedBall_subset_closedBall (x := GLUA.splicedSection P₁ P₂ T)
        (min_le_left δ (ρ / (12 * (|C₀| + 1))))
      ⟨fun y hy => hb.inBall y (hle hy), fun y hy => hb.hasFDerivAt y (hle hy),
        fun y hy => hb.norm_deriv_sub_le y (hle hy), fun y hy => hb.bijective y (hle hy),
        fun y hy y' hy' => hb.norm_sub_le y (hle hy) y' (hle hy'),
        hb.norm_sub_le_of_op_eq_zero⟩) hfun
  refine ⟨ε, hε, hev.mono fun T hT v hv hnear => ?_⟩
  have hdisc : v ∈ discs (Orientation.glueJoining (fun _ => J) (fun _ => J) T) Tα Tβ (a : X) a''
      χ := by
    rw [show Orientation.glueJoining (fun _ => J) (fun _ => J) T = fun _ => J from
      funext fun t => by simp [Orientation.glueJoining]]
    obtain ⟨-, hw, hφ, hhol⟩ := id hv
    exact (mem_discs_iff (isPathJoining_of_isStraightJoining hS.straight)).2 ⟨hw, hφ,
      StripDisc.contMDiffOn_stripForm hhol.1,
      fun q hq => GLUB.flat_equation_of_isHolomorphicDisk hS.isPath.1 hhol hq⟩
  obtain ⟨η, hη, hsec⟩ := hT v hdisc (hS.discs v hv).1 (hS.discs v hv).2 hnear
  refine ⟨η, ball_subset_ball (min_le_left _ _) hη, hsec, fun q => ?_⟩
  by_cases hq : q ∈ HeegaardFloer.strip
  · have h1 : ‖CR.rep (η - GLUA.splicedSection P₁ P₂ T) q‖ ≤ ρ / 12 :=
      (hC₀ _ q hq).trans ((mul_le_mul (le_abs_self C₀) (mem_ball_iff_norm.1 hη).le (norm_nonneg _)
        (abs_nonneg _)).trans hδ'le)
    have h2 : ‖CR.rep (GLUA.splicedSection P₁ P₂ T) q‖ ≤ ρ / 4 := by
      rw [GLUB.rep_splicedSection P₁ P₂ T hq]
      have hsh : ∀ c : ℝ, q + (0, c) ∈ HeegaardFloer.strip := fun c =>
        ⟨by simpa using hq.1, mem_univ _⟩
      rcases le_total q.2 0 with h0 | h0
      · exact ((GLUA.norm_preSection_sub_le T q).1 h0).1.trans (h.small₁ _ (hsh T))
      · exact ((GLUA.norm_preSection_sub_le T q).2 h0).1.trans (h.small₂ _ (hsh (-T)))
    simp only [map_sub, Pi.sub_apply] at h1
    linarith [norm_le_norm_add_norm_sub' (CR.rep η q) (CR.rep (GLUA.splicedSection P₁ P₂ T) q)]
  · rw [CR.rep_of_notMem η hq, norm_zero]
    positivity

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- Two discs whose values at the two readings agree have one section in the ball. -/
theorem eq_of_abs_apply_le
    (h : IsEvalPair Tα Tβ a a' a'' J Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R R' r P₁ P₂ u₁ u₂ p₁ p₂ ℓ₁ ℓ₂)
    {T δ m M e C₀ : ℝ} (hb : GLUA.IsControlledBall hW.jets
      (GLUA.spliceCoefficients GLUA.isTimeInvariant_strip P₁.coeff P₂.coeff T)
      (GLUA.splicedFunctional P₁ P₂ T) (GLUA.splicedSection P₁ P₂ T) δ m M)
    (hC₀ : ∀ (w : TR.StripSections d p), ∀ q ∈ HeegaardFloer.strip, ‖CR.rep w q‖ ≤ C₀ * ‖w‖)
    (he : 4 * |M| * |C₀| * e < 1) (he0 : 0 ≤ e) {η η' : TR.StripSections d p}
    (hη : η ∈ ball (GLUA.splicedSection P₁ P₂ T) δ)
    (hη' : η' ∈ ball (GLUA.splicedSection P₁ P₂ T) δ)
    (hop : (GLUA.spliceCoefficients GLUA.isTimeInvariant_strip P₁.coeff P₂.coeff T).op hW.jets η =
      (GLUA.spliceCoefficients GLUA.isTimeInvariant_strip P₁.coeff P₂.coeff T).op hW.jets η')
    (h₁ : |ℓ₁ (CR.rep (η - η') (p₁.1, p₁.2 + -T))| ≤
      e * ‖CR.rep (η - η') (p₁.1, p₁.2 + -T)‖)
    (h₂ : |ℓ₂ (CR.rep (η - η') (p₂.1, p₂.2 + T))| ≤ e * ‖CR.rep (η - η') (p₂.1, p₂.2 + T)‖) :
    η = η' := by
  obtain ⟨f, -, hel⟩ := h.norm_splicedFunctional_le
  have hn := hb.norm_sub_le η (ball_subset_closedBall hη) η' (ball_subset_closedBall hη')
  rw [hop, sub_self, norm_zero, zero_add] at hn
  have hl := (hel T (η - η')).2
  rw [sub_eq_add_neg p₁.2 T] at hl
  have k : ∀ q ∈ HeegaardFloer.strip,
      e * ‖CR.rep (η - η') q‖ ≤ e * (|C₀| * ‖η - η'‖) := fun q hq =>
    mul_le_mul_of_nonneg_left ((hC₀ _ q hq).trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))) he0
  have hsum : ‖GLUA.splicedFunctional P₁ P₂ T (η - η')‖ ≤ 2 * (e * (|C₀| * ‖η - η'‖)) := by
    linarith [h₁.trans (k _ (h.point₁_mem (-T))), h₂.trans (k _ (h.point₂_mem T))]
  have hle : ‖η - η'‖ ≤ 2 * |M| * (2 * (e * (|C₀| * ‖η - η'‖))) :=
    hn.trans (mul_le_mul (mul_le_mul_of_nonneg_left (le_abs_self M) (by norm_num)) hsum
      (norm_nonneg _) (by positivity))
  have : ‖η - η'‖ = 0 := by nlinarith [norm_nonneg (η - η')]
  exact sub_eq_zero.1 (norm_eq_zero.1 this)

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {o : CoherentOrientation 𝒥 Tα Tβ} {φ₁ : WhitneyClass Tα Tβ (a : X) a'}
  {φ₂ : WhitneyClass Tα Tβ (a' : X) a''}

/-- **The window.**  Two readings, one on each disc, moved apart with a long neck are positive
along the discs near the splice and their values determine the disc. -/
theorem exists_window
    (h : IsEvalPair Tα Tβ a a' a'' J Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R R' r P₁ P₂ u₁ u₂ p₁ p₂ ℓ₁ ℓ₂)
    (hI : Orientation.complexPath d X ∈ 𝒥) (hJ : J ∈ 𝒥)
    (hs : ∀ c ∈ Icc (0 : ℝ) 1, Scaling.scaledPath (fun _ _ => c) J ∈ 𝒥)
    (hS : IsOrbitSetting p F J S χ) (hφ₁ : Quot.mk _ ⟨u₁, h.disk₁⟩ = φ₁)
    (hφ₂ : Quot.mk _ ⟨u₂, h.disk₂⟩ = φ₂) (hχ : juxtapose φ₁ φ₂ = χ) {s₁ s₂ : ℤ}
    (hs₁ : Orientation.familySign o φ₁ (memberRep Φ₁ (fun _ => J) (CR.rep P₁.sol)) (fun _ => J)
      (evalBorder p₁ ℓ₁) = s₁)
    (hs₂ : Orientation.familySign o φ₂ (memberRep Φ₂ (fun _ => J) (CR.rep P₂.sol)) (fun _ => J)
      (evalBorder p₂ ℓ₂) = s₂) (hsgn : s₁ * s₂ = 1 ∨ s₁ * s₂ = -1) {k₁ k₂ : Fin d → ℂ}
    (hk₁ : HasDerivAt (fun l => Ψ₁ (p₁, stripForm u₁ (p₁.1, p₁.2 + l))) k₁ 0)
    (hv₁ : 0 < ℓ₁ k₁)
    (hk₂ : HasDerivAt (fun l => Ψ₂ (p₂, stripForm u₂ (p₂.1, p₂.2 + l))) k₂ 0) :
    ∃ A B : PointReading d X, A.point = p₁ ∧ A.centre = stripForm u₁ p₁ ∧ B.point = p₂ ∧
      B.centre = stripForm u₂ p₂ ∧
      HasDerivAt (fun l => (A.shift l).value u₁) (ℓ₁ k₁) 0 ∧
      HasDerivAt (fun l => (B.shift l).value u₂) (((s₁ * s₂ : ℤ) : ℝ) * ℓ₂ k₂) 0 ∧
      ∃ ε > 0, ∀ᶠ T in atTop, ∀ v ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a'' χ,
        (∀ s t, dist (GLUB.stripCurve id v s t)
          (GLUB.splice (GLUB.stripCurve id u₁) (GLUB.stripCurve id u₂) (-T) T s t) ≤ ε) →
        IsPositiveReading o J χ v (A.shift (-T)) (B.shift T) ∧ 0 < (A.shift (-T)).speed v ∧
        ∀ w ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a'' χ,
          (∀ s t, dist (GLUB.stripCurve id w s t)
            (GLUB.splice (GLUB.stripCurve id u₁) (GLUB.stripCurve id u₂) (-T) T s t) ≤ ε) →
          (A.shift (-T)).value w = (A.shift (-T)).value v →
          (B.shift T).value w = (B.shift T).value v → w = v := by
  have hp := hS.two_lt
  have hp' := hS.ne_top
  have hp₁ : p₁ ∈ HeegaardFloer.strip := ⟨Ioo_subset_Icc_self h.point₁.1, mem_univ _⟩
  have hp₂ : p₂ ∈ HeegaardFloer.strip := ⟨Ioo_subset_Icc_self h.point₂.1, mem_univ _⟩
  have hρ := h.chart.fst.radius_pos
  obtain ⟨δ, hδ, m, hm, M, C, hC, hball⟩ := h.exists_ball hI hJ hs hS hφ₁ hφ₂ hχ hs₁ hs₂
  obtain ⟨⟨C₀, hC₀⟩, -⟩ := CR.hasEquicontinuousReps (d := d) hp hp'
    (fun _ => CR.realSubspace d) (fun _ => CR.realSubspace d)
  obtain ⟨e₀, he₀, hsolve₀⟩ := exists_pos_of_nearly_solved hv₁ (ℓ₂ k₂)
  set e := min (min e₀ (1 / 4)) (1 / (4 * |M| * |C₀| + 1)) with he
  have he0 : 0 < e := lt_min (lt_min he₀ (by norm_num)) (by positivity)
  have he1 : 4 * |M| * |C₀| * e < 1 := by
    have h1 : e * (4 * |M| * |C₀| + 1) ≤ 1 := by
      rw [← le_div_iff₀ (by positivity)]
      exact min_le_right _ _
    linarith
  have hle₀ : e ≤ e₀ := (min_le_left _ _).trans (min_le_left _ _)
  obtain ⟨A, hAp, hAc, hAd, hA⟩ := exists_side_reading (x' := (a : X)) (y' := (a'' : X)) (J := J)
    h.chart.fst hp hp' hp₁ ((h.small₁ _ hp₁).trans_lt (by linarith)) (h.map₁ _ hp₁) ℓ₁ hk₁
  obtain ⟨B, hBp, hBc, hBd, hB⟩ := exists_side_reading (x' := (a : X)) (y' := (a'' : X)) (J := J)
    h.chart.snd hp hp' hp₂ ((h.small₂ _ hp₂).trans_lt (by linarith)) (h.map₂ _ hp₂) ℓ₂ hk₂
  obtain ⟨l, hl, ⟨εa, hεa, hA⟩, εb, hεb, hB⟩ :=
    ((eventually_mem_nhdsWithin.and ((hA e he0 C).and (hB e he0 C))) :
      ∀ᶠ l in 𝓝[>] (0 : ℝ), _).exists
  obtain ⟨εc, hεc, hsec⟩ := h.exists_section hS hδ hm (hball.mono fun T hT => hT.1)
  refine ⟨A, ⟨B.point, B.centre, ((s₁ * s₂ : ℤ) : ℝ) • B.form⟩, hAp, hAc, hBp, hBc, hAd, ?_,
    min εc (min εa εb), by positivity, ?_⟩
  · exact hBd.const_mul _
  filter_upwards [hball, hsec, eventually_gt_atTop R, eventually_ge_atTop (p₁.2 + l),
    eventually_gt_atTop (-p₂.2)] with T ⟨hb, hco, hat⟩ hsecT hTR hTl hTn v hv hnear
  have hmem : ∀ {w : C(closedBall (0 : ℂ) 1, X)} {η : TR.StripSections d p},
      (∀ s t, dist (GLUB.stripCurve id w s t)
        (GLUB.splice (GLUB.stripCurve id u₁) (GLUB.stripCurve id u₂) (-T) T s t) ≤
          min εc (min εa εb)) →
      TR.IsSectionOf (GLUB.glueTime T Φ₁ Φ₂) ρ η w → _ ∧ _ := fun {w η} hw hη =>
    And.intro
      (h.isSideMember_fst hTR hTl ((min_le_right _ _).trans (min_le_left _ _)) hw hη
        (l := l) (ε' := εa))
      (h.isSideMember_snd hTR (by linarith) ((min_le_right _ _).trans (min_le_right _ _)) hw hη
        (l := l) (ε' := εb))
  obtain ⟨η, hη, hsec', hsmall⟩ := hsecT v hv fun s t => (hnear s t).trans (min_le_left _ _)
  obtain ⟨m₁, m₂⟩ := hmem hnear hsec'
  obtain ⟨hwA, hsA, hlA⟩ := hA (-T) m₁
  obtain ⟨hwB, hsB, hlB⟩ := hB T m₂
  have hD := h.chart.isDiscChart_glue hTR
  obtain ⟨hbij, hker, hfr, hsign⟩ := hat η hη
    (hS.isDecayingSection hD hv hsec')
  have qA : (A.shift (-T)).point = (p₁.1, p₁.2 - T) := by
    simp [PointReading.shift, hAp, sub_eq_add_neg]
  have qB : (B.shift T).point = (p₂.1, p₂.2 + T) := by simp [PointReading.shift, hBp]
  rw [← qA, ← qB] at hbij hker hfr hsign
  obtain ⟨hpos, hsp⟩ := hS.isPositiveReading_of_window (o := o)
    (u := ⟨v, hv⟩) hJ hD hsec' (r := ρ / 3) (by linarith) hsmall
    (a := A.shift (-T)) (b := B.shift T) (qA ▸ ⟨h.point₁.1, mem_univ _⟩)
    (qB ▸ ⟨h.point₂.1, mem_univ _⟩) hbij hker hfr hsgn hsign
    ((min_le_left _ _).trans (min_le_right _ _)) hl
    (fun a1 a2 a3 a4 a5 a6 a7 a8 => hsolve₀ (a1.trans hle₀) (a2.trans hle₀) (a3.trans hle₀)
      (a4.trans hle₀) (a5.trans hle₀) (a6.trans hle₀) (a7.trans hle₀) (a8.trans hle₀))
    hwA hwB hsA hsB
  refine ⟨hpos, hsp, fun w hw hwnear hwa hwb => ?_⟩
  obtain ⟨η', hη', hsec'', -⟩ := hsecT w hw fun s t => (hwnear s t).trans (min_le_left _ _)
  obtain ⟨m₁', m₂'⟩ := hmem hwnear hsec''
  have e₁ := hlA m₁'
  rw [hwa, sub_self, zero_sub, abs_neg, show (A.shift (-T)).point = (p₁.1, p₁.2 + -T) by
    simp [PointReading.shift, hAp]] at e₁
  have hwb' : (B.shift T).value w = (B.shift T).value v := by
    have hs0 : ((s₁ * s₂ : ℤ) : ℝ) ≠ 0 := by rcases hsgn with he' | he' <;> rw [he'] <;> norm_num
    refine mul_left_cancel₀ hs0 ?_
    simpa [PointReading.value, PointReading.shift] using hwb
  have e₂ := hlB m₂'
  rw [hwb', sub_self, zero_sub, abs_neg, qB] at e₂
  have hop : ∀ {z : C(closedBall (0 : ℂ) 1, X)} {ζ : TR.StripSections d p},
      z ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a'' χ →
      ζ ∈ ball (GLUA.splicedSection P₁ P₂ T) δ →
      TR.IsSectionOf (GLUB.glueTime T Φ₁ Φ₂) ρ ζ z →
      (GLUA.spliceCoefficients GLUA.isTimeInvariant_strip P₁.coeff P₂.coeff T).op hW.jets ζ =
        0 := fun {z ζ} hz hζ hs' =>
    (hco.op_eq_equation (hb.inBall ζ (ball_subset_closedBall hζ))).trans
      (hS.equation_eq_zero (u := ⟨z, hz⟩) hD hs')
  obtain rfl := h.eq_of_abs_apply_le hb hC₀ he1 he0.le hη hη'
    ((hop hv hη hsec').trans (hop hw hη' hsec'').symm) e₁ e₂
  exact (hsec'.disc_unique hv.2.choose hw.2.choose hsec'').symm

end IsEvalPair

end FarFloer.Signs

end
