/-
Positive pairs from nearly dual vectors of the kernel and the changes over a short time.
-/
import Canon.Lemmas.FloerApplications.Signs.KernelDeterminant
import Canon.Lemmas.FloerApplications.Signs.OrbitVelocity
import Canon.Lemmas.FloerApplications.Signs.ReadingWindow
import Canon.Lemmas.FloerApplications.Signs.SectionCoordinate

/-!
# Pairs positive by nearly dual vectors

Let two vectors span the kernel at a disc and be, for two readings, nearly dual along a short
window.  Then the changes of the two values over the window fix the sign of the first speed.  If
moreover two evaluations are exactly dual to the vectors and their border has the sign of the
second form, the two readings are positive.

## Main results

* `FarFloer.Signs.bijective_pair_of_det_ne_zero`: framing by forms with nonzero determinant.
* `FarFloer.Signs.IsOrbitSetting.speed_pos_of_nearly_dual`: the speed.
* `FarFloer.Signs.IsOrbitSetting.isPositiveReading_of_nearly_dual`: the pair.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory HeegaardFloer SingularInstanton

noncomputable section

namespace FarFloer.Signs

open FloerAnalysis (translate stripForm)

/-- Two forms with nonzero determinant on two spanning vectors of the kernel complete an operator
which is onto to a bijection. -/
theorem bijective_pair_of_det_ne_zero {A Z : Type*} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup Z] [Module ℝ Z] {D : A →ₗ[ℝ] Z} (hD : Function.Surjective D)
    (la lb : A →ₗ[ℝ] ℝ) {ka kb : A} (ha : D ka = 0) (hb : D kb = 0)
    (hspan : ∀ w, D w = 0 → ∃ α β : ℝ, w = α • ka + β • kb)
    (hdet : la ka * lb kb - la kb * lb ka ≠ 0) :
    Function.Bijective fun v => (D v, ![la v, lb v]) := by
  refine ⟨fun v v' he => ?_, fun z => ?_⟩
  · obtain ⟨h1, h2⟩ := Prod.mk.inj he
    obtain ⟨α, β, hw⟩ := hspan (v - v') (by rw [map_sub, h1, sub_self])
    have e1 := congrFun h2 0
    have e2 := congrFun h2 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at e1 e2
    have z1 : α * la ka + β * la kb = 0 := by
      have := congrArg la hw
      simp only [map_sub, map_add, map_smul, smul_eq_mul] at this
      linarith
    have z2 : α * lb ka + β * lb kb = 0 := by
      have := congrArg lb hw
      simp only [map_sub, map_add, map_smul, smul_eq_mul] at this
      linarith
    have hα : α * (la ka * lb kb - la kb * lb ka) = 0 := by
      linear_combination lb kb * z1 - la kb * z2
    have hβ : β * (la ka * lb kb - la kb * lb ka) = 0 := by
      linear_combination la ka * z2 - lb ka * z1
    rw [(mul_eq_zero.1 hα).resolve_right hdet, (mul_eq_zero.1 hβ).resolve_right hdet] at hw
    simpa [sub_eq_zero] using hw
  · obtain ⟨v, hv⟩ := hD z.1
    set x := z.2 0 - la v
    set y := z.2 1 - lb v
    set δ := la ka * lb kb - la kb * lb ka
    refine ⟨v + (((x * lb kb - y * la kb) / δ) • ka + ((y * la ka - x * lb ka) / δ) • kb),
      Prod.ext ?_ (funext fun i => ?_)⟩
    · simp [hv, ha, hb]
    · fin_cases i
      · simp only [Matrix.cons_val_zero, Fin.zero_eta, map_add, map_smul, smul_eq_mul]
        rw [show (x * lb kb - y * la kb) / δ * la ka + (y * la ka - x * lb ka) / δ * la kb =
          x * δ / δ by simp only [δ]; ring, mul_div_assoc, div_self hdet, mul_one]
        simp [x]
      · simp only [Matrix.cons_val_one, Fin.mk_one, map_add, map_smul, smul_eq_mul]
        rw [show (x * lb kb - y * la kb) / δ * lb ka + (y * la ka - x * lb ka) / δ * lb kb =
          y * δ / δ by simp only [δ]; ring, mul_div_assoc, div_self hdet, mul_one]
        simp [y]

/-- Nearly dual values have positive determinant. -/
theorem det_pos_of_nearly_dual {m n m' n' ε : ℝ} (hε : ε ≤ 1 / 4) (hm : |m - 1| ≤ ε) (hn : |n| ≤ ε)
    (hm' : |m'| ≤ ε) (hn' : |n' - 1| ≤ ε) : 0 < m * n' - n * m' := by
  obtain ⟨a1, a2⟩ := abs_le.1 hm
  obtain ⟨b1, b2⟩ := abs_le.1 hn'
  have hp : |n * m'| ≤ 1 / 4 * (1 / 4) := by
    rw [abs_mul]
    exact mul_le_mul (hn.trans hε) (hm'.trans hε) (abs_nonneg _) (by norm_num)
  have hq : (3 : ℝ) / 4 * (3 / 4) ≤ m * n' :=
    mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
  linarith [(abs_le.1 hp).2]

/-- An integer sign times the sign of `s` times a positive number is `s`: it is one. -/
theorem sign_mul_eq_one {σ s : ℤ} (hs : s = 1 ∨ s = -1) {m n m' n' : ℝ} (h : 0 < m * n' - n * m')
    (he : σ * (SignType.sign (m * ((s : ℝ) * n') - n * ((s : ℝ) * m')) : ℤ) = s) : σ = 1 := by
  rw [show m * ((s : ℝ) * n') - n * ((s : ℝ) * m') = (s : ℝ) * (m * n' - n * m') by ring,
    sign_mul, sign_pos h, mul_one] at he
  rcases hs with rfl | rfl <;> simp at he ⊢ <;> omega

namespace IsOrbitSetting

variable {d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {F : FloerAnalysis.Orientation.FramedTori (d := d) Tα Tβ}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {S : ℝ} {x y : ↥(Tα ∩ Tβ)}
  {φ : WhitneyClass Tα Tβ (x : X) y}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R r : ℝ}
  {u : moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ} {ξ : FloerAnalysis.TR.StripSections d p}
  {a b : PointReading d X} {ka kb : FloerAnalysis.TR.StripSections d p} {ε h : ℝ}

/-- **The speed.**  Where the kernel is spanned by two vectors nearly dual to two readings along a
window, slopes near numbers of which the first is positive make the first speed positive. -/
theorem speed_pos_of_nearly_dual (hS : IsOrbitSetting p F J S φ)
    (hc : FloerAnalysis.TR.IsDiscChart Tα Tβ (x : X) y Φ Ψ V W ρ R)
    (hξ : FloerAnalysis.TR.IsSectionOf Φ ρ ξ u.1) (hr : 2 * r < ρ)
    (hsmall : ∀ q, ‖FloerAnalysis.CR.rep ξ q‖ ≤ r)
    (ha : a.point ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ))
    (hb : b.point ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ))
    (hspan : ∀ w, fderiv ℝ (FloerAnalysis.Continuation.equation (p := p) Φ fun _ => J) ξ w = 0 →
      ∃ α β : ℝ, w = α • ka + β • kb) {s t : ℝ}
    (hsolve : ∀ {α β m₁ n₁ m₂ n₂ m n : ℝ}, |m₁ - 1| ≤ ε → |n₁| ≤ ε → |m₂| ≤ ε → |n₂ - 1| ≤ ε →
      |m - 1| ≤ ε → |n| ≤ ε → |α * m₁ + β * n₁ - s| ≤ ε → |α * m₂ + β * n₂ - t| ≤ ε →
      0 < α * m + β * n)
    (hh : 0 < h)
    (hwa : ∀ σ ∈ Icc 0 h,
      stripForm u.1 (a.shift σ).point ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) a.centre).source ∧
      |(a.shift σ).inFrame (FloerAnalysis.Transverse.chartRep Φ J (FloerAnalysis.CR.rep ξ))
          (FloerAnalysis.CR.rep ka (a.shift σ).point) - 1| ≤ ε ∧
      |(a.shift σ).inFrame (FloerAnalysis.Transverse.chartRep Φ J (FloerAnalysis.CR.rep ξ))
          (FloerAnalysis.CR.rep kb (a.shift σ).point)| ≤ ε)
    (hwb : ∀ σ ∈ Icc 0 h,
      stripForm u.1 (b.shift σ).point ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) b.centre).source ∧
      |(b.shift σ).inFrame (FloerAnalysis.Transverse.chartRep Φ J (FloerAnalysis.CR.rep ξ))
          (FloerAnalysis.CR.rep ka (b.shift σ).point)| ≤ ε ∧
      |(b.shift σ).inFrame (FloerAnalysis.Transverse.chartRep Φ J (FloerAnalysis.CR.rep ξ))
          (FloerAnalysis.CR.rep kb (b.shift σ).point) - 1| ≤ ε)
    (hsa : |((a.shift h).value u.1 - a.value u.1) / h - s| ≤ ε)
    (hsb : |((b.shift h).value u.1 - b.value u.1) / h - t| ≤ ε) :
    0 < a.speed u.1 := by
  obtain ⟨k, hk, hkv, -⟩ := hS.exists_velocity hc hξ hr hsmall
  obtain ⟨α, β, rfl⟩ := hspan k hk
  set rep := FloerAnalysis.Transverse.chartRep Φ J (FloerAnalysis.CR.rep ξ)
  have h0 : ∀ e : PointReading d X, e.shift 0 = e := fun e => by simp [PointReading.shift]
  have key : ∀ e : PointReading d X, e.point ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) →
      (∀ σ ∈ Icc 0 h, stripForm u.1 (e.shift σ).point ∈
        (extChartAt 𝓘(ℝ, Fin d → ℂ) e.centre).source) →
      ∃ σ ∈ Icc 0 h, ((e.shift h).value u.1 - e.value u.1) / h =
        α * (e.shift σ).inFrame rep (FloerAnalysis.CR.rep ka (e.shift σ).point) +
          β * (e.shift σ).inFrame rep (FloerAnalysis.CR.rep kb (e.shift σ).point) := by
    intro e he hze
    have hep : e.point ∈ strip := ⟨Ioo_subset_Icc_self he.1, mem_univ _⟩
    have hd := fun σ hσ => hasDerivAt_value_translate (u := u) e he (hze σ hσ)
    obtain ⟨σ, hσ, hσe⟩ := exists_hasDerivAt_eq_slope (fun σ => e.value (translate σ u.1))
      (fun σ => (e.shift σ).speed u.1) hh (fun σ hσ => (hd σ hσ).continuousAt.continuousWithinAt)
      fun σ hσ => hd σ (Ioo_subset_Icc_self hσ)
    refine ⟨σ, Ioo_subset_Icc_self hσ, ?_⟩
    have hsp := hkv (e.shift σ) ⟨he.1, mem_univ _⟩ (hze σ (Ioo_subset_Icc_self hσ))
    simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hsp
    rw [hsp, hσe, sub_zero, e.value_translate h hep, e.value_translate 0 hep, h0]
  obtain ⟨σa, hσa, hea⟩ := key a ha fun σ hσ => (hwa σ hσ).1
  obtain ⟨σb, hσb, heb⟩ := key b hb fun σ hσ => (hwb σ hσ).1
  rw [hea] at hsa
  rw [heb] at hsb
  have hwa0 := hwa 0 (left_mem_Icc.2 hh.le)
  rw [h0] at hwa0
  have hsp := hkv a ha hwa0.1
  simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hsp
  rw [← hsp]
  exact hsolve (hwa σa hσa).2.1 (hwa σa hσa).2.2 (hwb σb hσb).2.1 (hwb σb hσb).2.2 hwa0.2.1
    hwa0.2.2 hsa hsb

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {o : CoherentOrientation 𝒥 Tα Tβ} {ℓ₁ ℓ₂ : (Fin d → ℂ) →L[ℝ] ℝ}

/-- **The sign of another pair of evaluations.**  Two evaluations with nonzero determinant on
vectors exactly dual to a framing pair frame, and the sign changes by that of the determinant. -/
theorem sign_evalPair_of_det (hS : IsOrbitSetting p F J S φ) (hJ : J ∈ 𝒥)
    (hc : FloerAnalysis.TR.IsDiscChart Tα Tβ (x : X) y Φ Ψ V W ρ R)
    (hξ : FloerAnalysis.TR.IsSectionOf Φ ρ ξ u.1) {q₁ q₂ : ℝ × ℝ} (h₁ : q₁ ∈ strip)
    (h₂ : q₂ ∈ strip) {l₁ l₂ : (Fin d → ℂ) →L[ℝ] ℝ}
    (hfr : (evalPair q₁ ℓ₁ q₂ ℓ₂).IsFraming
      ((FloerAnalysis.Transverse.chartRep Φ J (FloerAnalysis.CR.rep ξ)).operator J)
      (stripSections d) (stripTargets d) (stripForms d))
    (hbij : Function.Bijective fun w : FloerAnalysis.TR.StripSections d p =>
      (fderiv ℝ (FloerAnalysis.Continuation.equation (p := p) Φ fun _ => J) ξ w,
        ![ℓ₁ (FloerAnalysis.CR.rep w q₁), ℓ₂ (FloerAnalysis.CR.rep w q₂)]))
    (hka : fderiv ℝ (FloerAnalysis.Continuation.equation (p := p) Φ fun _ => J) ξ ka = 0 ∧
      ℓ₁ (FloerAnalysis.CR.rep ka q₁) = 1 ∧ ℓ₂ (FloerAnalysis.CR.rep ka q₂) = 0)
    (hkb : fderiv ℝ (FloerAnalysis.Continuation.equation (p := p) Φ fun _ => J) ξ kb = 0 ∧
      ℓ₁ (FloerAnalysis.CR.rep kb q₁) = 0 ∧ ℓ₂ (FloerAnalysis.CR.rep kb q₂) = 1)
    (hdet : l₁ (FloerAnalysis.CR.rep ka q₁) * l₂ (FloerAnalysis.CR.rep kb q₂) -
      l₁ (FloerAnalysis.CR.rep kb q₁) * l₂ (FloerAnalysis.CR.rep ka q₂) ≠ 0) :
    (evalPair q₁ l₁ q₂ l₂).IsFraming
        ((FloerAnalysis.Transverse.chartRep Φ J (FloerAnalysis.CR.rep ξ)).operator J)
        (stripSections d) (stripTargets d) (stripForms d) ∧
      o.sign φ J (FloerAnalysis.Transverse.chartRep Φ J (FloerAnalysis.CR.rep ξ))
          (evalPair q₁ l₁ q₂ l₂) *
        (SignType.sign (l₁ (FloerAnalysis.CR.rep ka q₁) * l₂ (FloerAnalysis.CR.rep kb q₂) -
          l₁ (FloerAnalysis.CR.rep kb q₁) * l₂ (FloerAnalysis.CR.rep ka q₂)) : ℤ) =
        o.sign φ J (FloerAnalysis.Transverse.chartRep Φ J (FloerAnalysis.CR.rep ξ))
          (evalPair q₁ ℓ₁ q₂ ℓ₂) := by
  set D := fderiv ℝ (FloerAnalysis.Continuation.equation (p := p) Φ fun _ => J) ξ with hD
  have hf := hS.isDecayingSection hc u.2 hξ
  have hspan : ∀ w, D w = 0 → ∃ α β : ℝ, w = α • ka + β • kb := fun w hw =>
    ⟨ℓ₁ (FloerAnalysis.CR.rep w q₁), ℓ₂ (FloerAnalysis.CR.rep w q₂), hbij.1 (Prod.ext
      (show D w = D _ by
        rw [map_add, map_smul, map_smul, hka.1, hkb.1, smul_zero, smul_zero, add_zero, hw])
      (funext fun i => by
        fin_cases i <;>
          simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
            map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hka.2.1, hka.2.2,
            hkb.2.1, hkb.2.2, mul_one, mul_zero, add_zero, zero_add]))⟩
  have hnew := bijective_pair_of_det_ne_zero (D := D.toLinearMap)
    (fun z => (hbij.2 (z, 0)).imp fun w hw => congrArg Prod.fst hw)
    (FloerAnalysis.Orientation.evalForm hS.two_lt hS.ne_top ⟨q₁, h₁⟩ l₁).toLinearMap
    (FloerAnalysis.Orientation.evalForm hS.two_lt hS.ne_top ⟨q₂, h₂⟩ l₂).toLinearMap
    hka.1 hkb.1 hspan hdet
  rw [hD, hS.straight.fderiv_eq hS.two_lt hS.ne_top hc u.2.2.1 hf hξ.2] at hnew
  have hg := (isFraming_evalPair_iff hS.two_lt hS.ne_top hS.extendsLocally
    hS.straight.toIsTamedJoining (hS.isOver_chartRep hc u.2 hξ) h₁ h₂ (ℓ₁ := l₁) (ℓ₂ := l₂)).2 hnew
  have hker : ∀ v : FloerAnalysis.TR.StripSections d p, D v = 0 →
      FloerAnalysis.CR.rep v ∈ stripSections d ∧
        (FloerAnalysis.Transverse.chartRep Φ J (FloerAnalysis.CR.rep ξ)).operator J
          (FloerAnalysis.CR.rep v) = 0 :=
    fun v hv => by
      obtain ⟨e₁, e₂⟩ := kernel_mem_stripSections hS.two_lt hS.ne_top hS.extendsLocally hS.straight
        hc u.2.2.1 hf hξ.2 hv
      rw [FloerAnalysis.Orientation.fieldOperator_familyLead_const] at e₂
      exact ⟨e₁, e₂⟩
  refine ⟨hg, ?_⟩
  have hsd := sign_mul_sign_det o hJ (hS.isOver_chartRep hc u.2 hξ) hfr hg
    (k := ![FloerAnalysis.CR.rep ka, FloerAnalysis.CR.rep kb])
    (fun j => by fin_cases j; exacts [(hker _ hka.1).1, (hker _ hkb.1).1])
    (fun j => by fin_cases j; exacts [(hker _ hka.1).2, (hker _ hkb.1).2])
  have hd : ∀ m₁ m₂ : (Fin d → ℂ) →L[ℝ] ℝ, (valueMatrix (fun ζ => ![m₁ (ζ q₁), m₂ (ζ q₂)])
      ![FloerAnalysis.CR.rep ka, FloerAnalysis.CR.rep kb]).det =
      m₁ (FloerAnalysis.CR.rep ka q₁) * m₂ (FloerAnalysis.CR.rep kb q₂) -
        m₁ (FloerAnalysis.CR.rep kb q₁) * m₂ (FloerAnalysis.CR.rep ka q₂) := fun m₁ m₂ => by
    rw [Matrix.det_fin_two]
    rfl
  erw [hd, hd, hka.2.1, hka.2.2, hkb.2.1, hkb.2.2] at hsd
  simp only [mul_zero, sub_zero, sign_one, SignType.coe_one, mul_one] at hsd
  exact hsd

/-- **The pair.**  Readings nearly dual to vectors of the kernel exactly dual to two evaluations
are, the second taken with the sign of their border, positive where the first speed is. -/
theorem isPositiveReading_of_nearly_dual (hS : IsOrbitSetting p F J S φ) (hJ : J ∈ 𝒥)
    (hc : FloerAnalysis.TR.IsDiscChart Tα Tβ (x : X) y Φ Ψ V W ρ R)
    (hξ : FloerAnalysis.TR.IsSectionOf Φ ρ ξ u.1)
    (ha : a.point ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ))
    (hb : b.point ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ))
    (hza : stripForm u.1 a.point ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) a.centre).source)
    (hzb : stripForm u.1 b.point ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) b.centre).source)
    (hsp : 0 < a.speed u.1)
    (hbij : Function.Bijective fun w : FloerAnalysis.TR.StripSections d p =>
      (fderiv ℝ (FloerAnalysis.Continuation.equation (p := p) Φ fun _ => J) ξ w,
        ![ℓ₁ (FloerAnalysis.CR.rep w a.point), ℓ₂ (FloerAnalysis.CR.rep w b.point)]))
    (hfr : (evalPair a.point ℓ₁ b.point ℓ₂).IsFraming
      ((FloerAnalysis.Transverse.chartRep Φ J (FloerAnalysis.CR.rep ξ)).operator J)
      (stripSections d) (stripTargets d) (stripForms d)) {s : ℤ} (hs : s = 1 ∨ s = -1)
    (hsign : o.sign φ J (FloerAnalysis.Transverse.chartRep Φ J (FloerAnalysis.CR.rep ξ))
      (evalPair a.point ℓ₁ b.point ℓ₂) = s)
    (hka : fderiv ℝ (FloerAnalysis.Continuation.equation (p := p) Φ fun _ => J) ξ ka = 0 ∧
      ℓ₁ (FloerAnalysis.CR.rep ka a.point) = 1 ∧ ℓ₂ (FloerAnalysis.CR.rep ka b.point) = 0)
    (hkb : fderiv ℝ (FloerAnalysis.Continuation.equation (p := p) Φ fun _ => J) ξ kb = 0 ∧
      ℓ₁ (FloerAnalysis.CR.rep kb a.point) = 0 ∧ ℓ₂ (FloerAnalysis.CR.rep kb b.point) = 1)
    (hε : ε ≤ 1 / 4)
    (hea : |a.inFrame (FloerAnalysis.Transverse.chartRep Φ J (FloerAnalysis.CR.rep ξ))
        (FloerAnalysis.CR.rep ka a.point) - 1| ≤ ε ∧
      |a.inFrame (FloerAnalysis.Transverse.chartRep Φ J (FloerAnalysis.CR.rep ξ))
        (FloerAnalysis.CR.rep kb a.point)| ≤ ε)
    (heb : |b.inFrame (FloerAnalysis.Transverse.chartRep Φ J (FloerAnalysis.CR.rep ξ))
        (FloerAnalysis.CR.rep ka b.point)| ≤ ε ∧
      |b.inFrame (FloerAnalysis.Transverse.chartRep Φ J (FloerAnalysis.CR.rep ξ))
        (FloerAnalysis.CR.rep kb b.point) - 1| ≤ ε) :
    IsPositiveReading o J φ u.1 a ⟨b.point, b.centre, (s : ℝ) • b.form⟩ := by
  set rep := FloerAnalysis.Transverse.chartRep Φ J (FloerAnalysis.CR.rep ξ)
  have hdet : 0 < a.inFrame rep (FloerAnalysis.CR.rep ka a.point) *
        b.inFrame rep (FloerAnalysis.CR.rep kb b.point) -
      a.inFrame rep (FloerAnalysis.CR.rep kb a.point) *
        b.inFrame rep (FloerAnalysis.CR.rep ka b.point) :=
    det_pos_of_nearly_dual hε hea.1 hea.2 heb.1 heb.2
  have hl : (PointReading.mk b.point b.centre ((s : ℝ) • b.form)).inFrame rep =
      (s : ℝ) • b.inFrame rep := ContinuousLinearMap.smul_comp _ _ _
  have hs0 : (s : ℝ) ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  obtain ⟨hg, hsg⟩ := hS.sign_evalPair_of_det (o := o) hJ hc hξ
    ⟨Ioo_subset_Icc_self ha.1, mem_univ _⟩ ⟨Ioo_subset_Icc_self hb.1, mem_univ _⟩
    (l₁ := a.inFrame rep) (l₂ := (s : ℝ) • b.inFrame rep) hfr hbij hka hkb (by
      simp only [smul_apply, smul_eq_mul]
      exact fun he => mul_ne_zero hs0 hdet.ne' (by linear_combination he))
  have hborder : pairBorder rep a ⟨b.point, b.centre, (s : ℝ) • b.form⟩ =
      evalPair a.point (a.inFrame rep) b.point ((s : ℝ) • b.inFrame rep) := by
    rw [← hl]; rfl
  refine ⟨ha, hb, hza, hzb, rep, hS.isOver_chartRep hc u.2 hξ, fun q hq => (hξ.2 q hq).symm,
    hS.isLinearization_chartRep hc u.2 hξ, by rw [hborder]; exact hg, ?_⟩
  have h' := hsg.trans hsign
  simp only [smul_apply, smul_eq_mul] at h'
  rw [hborder, sign_mul_eq_one hs hdet h']
  simpa using hsp

end IsOrbitSetting

end FarFloer.Signs

end
