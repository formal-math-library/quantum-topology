/-
Simple closed curves in the sphere as the real line with infinity.
-/
import Canon.Lemmas.Kleinian.Uniformisation.JordanSphere

/-!
# Charts of a sphere in which a closed curve is the real line

By the Schoenflies theorem a simple closed curve in a sphere becomes the real line with infinity in
some chart, and its points become any given numbers in the same order.

## Main results

* `DefectTQFT.RTDefect.exists_homeomorph_comp_eq`: two simple closed curves in the sphere.
* `DefectTQFT.RTDefect.exists_lineChart`: the chart.
-/

open Set Topology Function Kleinian.Uniformisation
open scoped OnePoint

noncomputable section

namespace DefectTQFT.RTDefect

/-- Simple closed curves in the sphere are carried to one another, with their parameters. -/
theorem exists_homeomorph_comp_eq {γ γ' : Circle → OnePoint ℂ} (hγ : IsEmbedding γ)
    (hγ' : IsEmbedding γ') : ∃ H : OnePoint ℂ ≃ₜ OnePoint ℂ, ∀ s, H (γ s) = γ' s := by
  have key {γ : Circle → OnePoint ℂ} (hγ : IsEmbedding γ) :
      ∃ (T : OnePoint ℂ ≃ₜ OnePoint ℂ) (c : Circle → ℂ), Continuous c ∧ Injective c ∧
        ∀ u, T (γ u) = c u := by
    obtain ⟨e, he⟩ := exists_coe_notMem_range hγ
    have hfin (u : Circle) : ∃ z : ℂ, (z : OnePoint ℂ) = inversionAt e (γ u) :=
      OnePoint.ne_infty_iff_exists.1 fun h =>
        he ⟨u, (inversionAt e).injective (h.trans (inversionAt_self e).symm)⟩
    choose c hc using hfin
    refine ⟨inversionAt e, c, ?_, fun u v h => hγ.injective ((inversionAt e).injective ?_),
      fun u => (hc u).symm⟩
    · rw [OnePoint.isOpenEmbedding_coe.isInducing.continuous_iff]
      exact ((inversionAt e).continuous.comp hγ.continuous).congr fun u => (hc u).symm
    · rw [← hc u, ← hc v, h]
  obtain ⟨T, c, hc, hci, hT⟩ := key hγ
  obtain ⟨T', c', hc', hci', hT'⟩ := key hγ'
  have hext (s : Circle) : extend c c' 0 (c s) = c' s := hci.extend_apply c' 0 s
  obtain ⟨G, hG⟩ := Jordan.exists_homeomorph_plane (J := range c) (J' := range c')
    (h₀ := extend c c' 0) ⟨c, hc, hci, rfl⟩ ⟨c', hc', hci', rfl⟩
    (by
      rw [continuousOn_iff_continuous_domRestrict,
        ← (hc.isClosedEmbedding hci).isEmbedding.toHomeomorph.comp_continuous_iff']
      exact hc'.congr fun s => (hext s).symm)
    (by
      rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ h
      rw [hext, hext] at h
      rw [hci' h])
    (by rw [← range_comp]; exact congrArg range (funext hext))
  refine ⟨T.trans (G.onePointCongr.trans T'.symm), fun s => T'.injective ?_⟩
  rw [hT' s]
  change T' (T'.symm (G.onePointCongr (T (γ s)))) = _
  rw [T'.apply_symm_apply, hT s]
  exact congrArg _ ((hG ⟨s, rfl⟩).trans (hext s))

section Line

variable (u : ℝ → ℝ) (n : ℝ)

/-- The place on the real line at the time `t`, between the times `0` and `n` of infinity. -/
def linePlace (t : ℝ) : ℝ :=
  u t - 1 / min t 1 + 1 / min (n - t) 1

/-- The denominator of the place. -/
def lineDenom (t : ℝ) : ℝ :=
  max 0 (min t 1) * max 0 (min (n - t) 1)

/-- The numerator of the place. -/
def lineNum (t : ℝ) : ℝ :=
  u t * lineDenom n t - max 0 (min (n - t) 1) + max 0 (min t 1)

variable {u n}

theorem lineDenom_pos {t : ℝ} (ht : t ∈ Ioo 0 n) : 0 < lineDenom n t :=
  mul_pos (lt_max_of_lt_right (lt_min ht.1 one_pos))
    (lt_max_of_lt_right (lt_min (sub_pos.2 ht.2) one_pos))

theorem lineNum_div {t : ℝ} (ht : t ∈ Ioo 0 n) :
    lineNum u n t / lineDenom n t = linePlace u n t := by
  have h₁ : 0 < min t 1 := lt_min ht.1 one_pos
  have h₂ : 0 < min (n - t) 1 := lt_min (sub_pos.2 ht.2) one_pos
  rw [lineNum, lineDenom, linePlace, max_eq_right h₁.le, max_eq_right h₂.le]
  field_simp

/-- The places are met from the left to the right. -/
theorem strictMonoOn_linePlace (hu : StrictMono u) : StrictMonoOn (linePlace u n) (Ioo 0 n) := by
  intro s hs t ht hst
  have h₁ : 1 / min t 1 ≤ 1 / min s 1 :=
    one_div_le_one_div_of_le (lt_min hs.1 one_pos) (min_le_min_right 1 hst.le)
  have h₂ : 1 / min (n - s) 1 ≤ 1 / min (n - t) 1 :=
    one_div_le_one_div_of_le (lt_min (sub_pos.2 ht.2) one_pos) (min_le_min_right 1 (by linarith))
  have := hu hst
  simp only [linePlace]
  linarith

theorem continuous_lineDenom : Continuous (lineDenom n) := by
  unfold lineDenom
  fun_prop

theorem continuous_lineNum (hu : Continuous u) : Continuous (lineNum u n) := by
  have := continuous_lineDenom (n := n)
  unfold lineNum
  fun_prop

/-- Every real number is a place. -/
theorem exists_linePlace_eq (hn : 0 < n) (hu : Continuous u) (r : ℝ) :
    ∃ t ∈ Ioo 0 n, linePlace u n t = r := by
  have hc : Continuous fun t => lineNum u n t - r * lineDenom n t :=
    (continuous_lineNum hu).sub (continuous_const.mul continuous_lineDenom)
  have h₀ : lineNum u n 0 - r * lineDenom n 0 < 0 := by
    have : 0 < min n 1 := lt_min hn one_pos
    simp [lineNum, lineDenom, this.le, hn]
  have h₁ : 0 < lineNum u n n - r * lineDenom n n := by
    simp [lineNum, lineDenom, hn]
  obtain ⟨t, ht, h⟩ := intermediate_value_Ioo hn.le hc.continuousOn ⟨h₀, h₁⟩
  refine ⟨t, ht, ?_⟩
  rw [← lineNum_div ht, div_eq_iff (lineDenom_pos ht).ne']
  exact sub_eq_zero.1 h

/-- The curve that runs once along the real line and infinity. -/
def lineCurve (u : ℝ → ℝ) (n t : ℝ) : OnePoint ℂ :=
  (inversionAt Complex.I).symm
    ((lineDenom n t / (lineNum u n t - lineDenom n t * Complex.I) : ℂ) : OnePoint ℂ)

theorem continuous_lineCurve (hn : 0 < n) (hu : Continuous u) : Continuous (lineCurve u n) := by
  refine (inversionAt Complex.I).symm.continuous.comp (OnePoint.continuous_coe.comp ?_)
  refine Continuous.div ?_ ?_ fun t h => ?_
  · exact Complex.continuous_ofReal.comp continuous_lineDenom
  · exact (Complex.continuous_ofReal.comp (continuous_lineNum hu)).sub
      ((Complex.continuous_ofReal.comp continuous_lineDenom).mul continuous_const)
  · have h₁ : lineDenom n t = 0 := by simpa using congrArg Complex.im h
    have h₂ : lineNum u n t = 0 := by simpa [h₁] using congrArg Complex.re h
    rw [lineNum, h₁, mul_zero, zero_sub, neg_add_eq_zero] at h₂
    rw [lineDenom, h₂, mul_self_eq_zero] at h₁
    rw [h₁] at h₂
    simp only [sup_eq_left, inf_le_iff, (zero_lt_one (α := ℝ)).not_ge, or_false] at h₁ h₂
    linarith

theorem lineCurve_eq_infty {t : ℝ} (ht : t = 0 ∨ t = n) : lineCurve u n t = ∞ := by
  have h : lineDenom n t = 0 := by
    rcases ht with rfl | rfl <;> simp [lineDenom]
  rw [lineCurve, h, Homeomorph.symm_apply_eq]
  simp [inversionAt, sphereMoebius_apply, OnePoint.smul_infty_eq_ite,
    Matrix.GeneralLinearGroup.mkOfDetNeZero]

theorem lineCurve_eq {t : ℝ} (ht : t ∈ Ioo 0 n) :
    lineCurve u n t = ((linePlace u n t : ℂ) : OnePoint ℂ) := by
  have h₀ : (linePlace u n t : ℂ) ≠ Complex.I := fun h => by simpa using congrArg Complex.im h
  have h₁ : (lineDenom n t : ℂ) ≠ 0 := by exact_mod_cast (lineDenom_pos ht).ne'
  rw [lineCurve, Homeomorph.symm_apply_eq, inversionAt_coe h₀, ← lineNum_div ht]
  congr 1
  push_cast
  rw [← inv_div, sub_div, mul_div_assoc, mul_comm (lineDenom n t : ℂ), div_mul_cancel₀ _ h₁]

/-- A simple closed curve as a map of the circle. -/
theorem exists_circle {X : Type*} [TopologicalSpace X] [T2Space X] (hn : 0 < n) {E : ℝ → X}
    (hE : Continuous E) (h₀ : E 0 = E n) (hinj : InjOn E (Ico 0 n)) :
    ∃ γ : Circle → X, IsEmbedding γ ∧ ∀ t ∈ Ico 0 n,
      γ (AddCircle.homeomorphCircle hn.ne' (t : AddCircle n)) = E t := by
  have := Fact.mk hn
  have hc : Continuous (AddCircle.liftIco n 0 E) :=
    AddCircle.liftIco_zero_continuous h₀ hE.continuousOn
  have hi : Injective (AddCircle.liftIco n 0 E) := fun s t h => by
    obtain ⟨s, hs, rfl⟩ := AddCircle.coe_image_Ico_eq n 0 ▸ mem_univ s
    obtain ⟨t, ht, rfl⟩ := AddCircle.coe_image_Ico_eq n 0 ▸ mem_univ t
    rw [AddCircle.liftIco_coe_apply hs, AddCircle.liftIco_coe_apply ht] at h
    rw [zero_add] at hs ht
    rw [hinj hs ht h]
  refine ⟨AddCircle.liftIco n 0 E ∘ (AddCircle.homeomorphCircle hn.ne').symm,
    ((hc.comp (Homeomorph.continuous _)).isClosedEmbedding
      (hi.comp (Homeomorph.injective _))).isEmbedding, fun t ht => ?_⟩
  rw [comp_apply, Homeomorph.symm_apply_apply, AddCircle.liftIco_zero_coe_apply ht]

/-- **Charts with a given line.**  A simple closed curve in a sphere is the real line with infinity
in some chart, with given places. -/
theorem exists_lineChart {X : Type*} [TopologicalSpace X] (e : X ≃ₜ OnePoint ℂ) (hn : 0 < n)
    {E : ℝ → X} (hE : Continuous E) (h₀ : E 0 = E n) (hinj : InjOn E (Ico 0 n))
    (hu : Continuous u) (hu' : StrictMono u) :
    ∃ c : X ≃ₜ OnePoint ℂ, c (E 0) = ∞ ∧
      (∀ t ∈ Ioo 0 n, c (E t) = ((linePlace u n t : ℂ) : OnePoint ℂ)) ∧
      ∀ x, (∃ z : ℂ, c x = z ∧ z.im ≠ 0) ↔ ∀ t ∈ Ico 0 n, E t ≠ x := by
  have := e.symm.t2Space
  have hcases {t : ℝ} (ht : t ∈ Ico 0 n) : t = 0 ∨ t ∈ Ioo 0 n :=
    ht.1.eq_or_lt.imp Eq.symm fun h => ⟨h, ht.2⟩
  obtain ⟨γ, hγ, hγE⟩ := exists_circle hn (e.continuous.comp hE) (congrArg e h₀)
    (e.injective.comp_injOn hinj)
  obtain ⟨γ', hγ', hγE'⟩ := exists_circle hn (continuous_lineCurve hn hu)
    ((lineCurve_eq_infty (.inl rfl)).trans (lineCurve_eq_infty (.inr rfl)).symm) (by
      intro s hs t ht h
      rcases hcases hs with rfl | hs <;> rcases hcases ht with rfl | ht
      · rfl
      · rw [lineCurve_eq_infty (.inl rfl), lineCurve_eq ht] at h
        exact (OnePoint.infty_ne_coe _ h).elim
      · rw [lineCurve_eq_infty (.inl rfl), lineCurve_eq hs] at h
        exact (OnePoint.coe_ne_infty _ h).elim
      · rw [lineCurve_eq hs, lineCurve_eq ht] at h
        exact (strictMonoOn_linePlace hu').injOn hs ht
          (Complex.ofReal_injective (OnePoint.coe_injective h)))
  obtain ⟨H, hH⟩ := exists_homeomorph_comp_eq hγ hγ'
  have hc (t : ℝ) (ht : t ∈ Ico 0 n) : e.trans H (E t) = lineCurve u n t :=
    (congrArg H (hγE t ht).symm).trans ((hH _).trans (hγE' t ht))
  have hc₀ : e.trans H (E 0) = ∞ := (hc 0 ⟨le_rfl, hn⟩).trans (lineCurve_eq_infty (.inl rfl))
  have hc₁ (t : ℝ) (ht : t ∈ Ioo 0 n) : e.trans H (E t) = ((linePlace u n t : ℂ) : OnePoint ℂ) :=
    (hc t ⟨ht.1.le, ht.2⟩).trans (lineCurve_eq ht)
  refine ⟨e.trans H, hc₀, hc₁, fun x => ⟨?_, fun h => ?_⟩⟩
  · rintro ⟨z, hz, hz'⟩ t ht rfl
    rcases hcases ht with rfl | ht
    · exact OnePoint.infty_ne_coe _ (hc₀.symm.trans hz)
    · refine hz' ?_
      rw [← OnePoint.coe_injective ((hc₁ t ht).symm.trans hz), Complex.ofReal_im]
  · have hx : e.trans H x ≠ ∞ := fun hx =>
      h 0 ⟨le_rfl, hn⟩ ((e.trans H).injective (hc₀.trans hx.symm))
    obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 hx
    refine ⟨z, hz.symm, fun hz' => ?_⟩
    obtain ⟨t, ht, ht'⟩ := exists_linePlace_eq hn hu z.re
    refine h t ⟨ht.1.le, ht.2⟩ ((e.trans H).injective ((hc₁ t ht).trans ?_))
    rw [← hz, ht', show (z.re : ℂ) = z from Complex.ext rfl (by simp [hz'])]

end Line

end DefectTQFT.RTDefect
