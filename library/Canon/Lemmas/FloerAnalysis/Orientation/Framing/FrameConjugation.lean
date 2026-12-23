/-
Two representatives along one map have Fredholm operators together.
-/
import Canon.Lemmas.FloerAnalysis.CR.CompactOperator
import Canon.Lemmas.FloerAnalysis.CR.EquicontinuousReps
import Canon.Lemmas.FloerAnalysis.CR.FredholmOperations
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GaugeBasic
import Canon.Lemmas.FloerAnalysis.Orientation.Framing.FieldOperator

/-!
# Changing the frame of an operator

Along one map the operators of two representatives differ by the change of frame and by a term
of order zero that tends to zero at both ends, since either potential tends to the derivative of
the limit frame, seen in that frame.  So their extensions to `W^{1,p}` are Fredholm together,
with one index, and the edge conditions are totally real together.

## Main results

* `FloerAnalysis.Orientation.isFredholm_linOperator_of_decay`: compact changes of the term of
  order zero.
* `FloerAnalysis.Orientation.isFredholm_lead_of_frame`: Fredholm operators in every frame.
* `FloerAnalysis.Orientation.exists_edge_bound_of_frame`: the edge condition in every frame.
-/

open Set Filter MeasureTheory
open scoped Manifold ContDiff ENNReal Topology

noncomputable section

namespace FloerAnalysis.Orientation

open HeegaardFloer (strip StripRep WhitneyClass realVectors tangentVectors EndomorphismPath
  IsAlmostComplexPath ConvergesAtEnd)

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

set_option maxHeartbeats 800000 in
-- the classes of sections of class `W^{1,p}` are slow to unfold
/-- A term of order zero that tends to zero at both ends changes neither the Fredholm property
nor the index. -/
theorem isFredholm_linOperator_of_decay (hp : 2 < p) (hp' : p ≠ ⊤)
    {A B B' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hA : ContinuousOn A strip)
    (hB : ContinuousOn B strip) (hB' : ContinuousOn B' strip)
    (hb : ∃ C, ∀ x ∈ strip, ‖A x‖ ≤ C ∧ ‖B x‖ ≤ C ∧ ‖B' x‖ ≤ C)
    (h0 : ∀ ε > 0, ∃ R, ∀ x ∈ strip, R ≤ |x.2| → ‖B' x - B x‖ ≤ ε)
    (hL : (TR.linOperator A B :
      TR.StripSections d p →L[ℝ] Lp (Fin d → ℂ) p stripVolume).IsFredholm) :
    (TR.linOperator A B' : TR.StripSections d p →L[ℝ] Lp (Fin d → ℂ) p stripVolume).IsFredholm ∧
      (TR.linOperator A B' : TR.StripSections d p →L[ℝ]
          Lp (Fin d → ℂ) p stripVolume).toLinearMap.index =
        (TR.linOperator A B : TR.StripSections d p →L[ℝ]
          Lp (Fin d → ℂ) p stripVolume).toLinearMap.index := by
  have := completeSpace_stripBoundarySpace (V := Fin d → ℂ) hp hp'
    (fun _ => CR.realSubspace d) (fun _ => CR.realSubspace d)
  obtain ⟨C, hC⟩ := hb
  have hbd : ∃ C, ∀ x ∈ strip, ‖(fun y => B' y - B y) x‖ ≤ C := ⟨C + C, fun x hx =>
    (norm_sub_le _ _).trans (add_le_add (hC x hx).2.2 (hC x hx).2.1)⟩
  have hK := CR.isCompactOperator_zeroOrder (CR.hasEquicontinuousReps (d := d) hp hp'
    (fun _ => CR.realSubspace d) fun _ => CR.realSubspace d) (hB'.sub hB) hbd
    fun ε hε => h0 ε hε
  have he : (TR.linOperator A B' : TR.StripSections d p →L[ℝ] Lp (Fin d → ℂ) p stripVolume) =
      TR.linOperator A B + CR.zeroOrder fun y => B' y - B y := by
    refine ContinuousLinearMap.ext fun η => Lp.ext ?_
    filter_upwards [TR.linOperator_ae_eq (p := p) hA hB'
        ⟨C, fun x hx => ⟨(hC x hx).1, (hC x hx).2.2⟩⟩ η,
      Lp.coeFn_add (TR.linOperator A B η) (CR.zeroOrder (fun y => B' y - B y) η),
      TR.linOperator_ae_eq (p := p) hA hB ⟨C, fun x hx => ⟨(hC x hx).1, (hC x hx).2.1⟩⟩ η,
      CR.zeroOrder_ae_eq (hB'.sub hB) hbd η, CR.rep_ae_eq η] with x h₁ h₂ h₃ h₄ h₅
    rw [h₁, add_apply, h₂, Pi.add_apply, h₃, show (CR.zeroOrder (fun y => B' y - B y) η :
      ℝ × ℝ → Fin d → ℂ) x = (B' x - B x) (CR.rep η x) from h₄, ← h₅, sub_apply]
    abel
  rw [he]
  exact isFredholm_add_compact hL hK

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {x y : X} {φ : WhitneyClass Tα Tβ x y}
  {r r₀ : StripRep d X} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}

/-- A representative over a class is smoothly over it. -/
theorem isSmoothlyOver_of_isOver (hr : r.IsOver φ) : r.IsSmoothlyOver φ :=
  ⟨hr, fun _ _ ⟨l, _, _, hl, _, _, hf, _⟩ => ⟨l, hl, hf⟩⟩

/-- The change between two frames along one map carries one lead to the other. -/
theorem lead_frameChange (hr : r.IsOver φ) (hr₀ : r₀.IsOver φ)
    (hm : ∀ q ∈ strip, r.map q = r₀.map q) {q : ℝ × ℝ} (hq : q ∈ strip) (v : Fin d → ℂ) :
    lead r J q (frameChange r₀ r 0 q v) = frameChange r₀ r 0 q (lead r₀ J q v) := by
  have h1 := DFunLike.congr_fun (hr.2.1 q hq).1 (r₀.frame q v)
  have h2 := DFunLike.congr_fun (hr₀.2.1 q hq).1
    (GLUB.flatPath J q.1 (r₀.map q) (r₀.frame q v))
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
  simp only [lead, frameChange, ContinuousLinearMap.comp_apply, sub_zero, Prod.mk.eta]
  rw [h1, h2, hm q hq]

/-- The changes of frame in the two directions are inverse to each other. -/
theorem frameChange_frameChange (hr : r.IsOver φ) (hr₀ : r₀.IsOver φ) {q : ℝ × ℝ}
    (hq : q ∈ strip) (v : Fin d → ℂ) :
    frameChange r r₀ 0 q (frameChange r₀ r 0 q v) = v := by
  have h1 := DFunLike.congr_fun (hr.2.1 q hq).1 (r₀.frame q v)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1
  simp only [frameChange, ContinuousLinearMap.comp_apply, sub_zero, Prod.mk.eta]
  rw [h1]
  exact DFunLike.congr_fun (hr₀.2.1 q hq).2 v

/-- The changes of frame keep the real vectors on the edges. -/
theorem frameChange_mem_realVectors (hr : r.IsOver φ) (hr₀ : r₀.IsOver φ)
    (hm : ∀ q ∈ strip, r.map q = r₀.map q) {q : ℝ × ℝ} (hq : q ∈ strip)
    (he : q.1 = 0 ∨ q.1 = 1) {v : Fin d → ℂ} (hv : v ∈ realVectors d) :
    frameChange r₀ r 0 q v ∈ realVectors d := by
  obtain ⟨s, t⟩ := q
  have key : r₀.frame (s, t) v ∈ r.frame (s, t) '' realVectors d := by
    have h₁ := (hr.2.2.2.2.1 t)
    have h₂ := (hr₀.2.2.2.2.1 t)
    rcases he with rfl | rfl
    · rw [h₁.2, hm _ hq, ← h₂.2]
      exact mem_image_of_mem _ hv
    · rw [h₁.1, hm _ hq, ← h₂.1]
      exact mem_image_of_mem _ hv
  obtain ⟨w, hw, hwe⟩ := key
  simp only [frameChange, ContinuousLinearMap.comp_apply, sub_zero]
  rw [← hwe]
  have h := DFunLike.congr_fun (hr.2.1 _ hq).2 w
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h
  rwa [h]

/-- **The term at the ends.**  In the frame of `r₀` the potential of `r` tends to that of `r₀`. -/
theorem exists_gauged_potential_close (hr : r.IsOver φ) (hr₀ : r₀.IsOver φ)
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) (hm : ∀ q ∈ strip, r.map q = r₀.map q) {z : X}
    {σ : ℤˣ} (he : r.HasEnd z σ) (he₀ : r₀.HasEnd z σ) {ε : ℝ} (hε : 0 < ε) :
    ∃ R, ∀ q ∈ strip, R ≤ ((σ : ℤ) : ℝ) * q.2 →
      ‖(frameChange r r₀ 0 q).comp (fderivWithin ℝ (frameChange r₀ r 0) strip q (1, 0) +
        (lead r J q).comp (fderivWithin ℝ (frameChange r₀ r 0) strip q (0, 1)) +
        (r.potential q).comp (frameChange r₀ r 0 q)) - r₀.potential q‖ ≤ ε := by
  obtain ⟨R₁, l, hsrc, hlu, -, hlf, hlp⟩ := exists_rep_end hr he
  obtain ⟨R₂, l₀, hsrc₀, hlu₀, -, hlf₀, hlp₀⟩ := exists_rep_end hr₀ he₀
  set X' : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun s => Ring.inverse (l s) * l₀ s with hX
  have hchart : ∀ {a b : StripRep d X}, b.IsOver φ → (∀ q ∈ strip, b.map q = a.map q) →
      ∀ q ∈ strip, b.map q ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source →
        frameChange a b 0 q = Ring.inverse (b.frameInChart z q) * a.frameInChart z q :=
    fun {a b} hb hab q hq hq' => by
      have h := frameChange_eq_chart (r := a) (c := 0) hb hq (by simpa using hab q hq) hq'
      simpa using h
  have hF : EndLimit (frameChange r₀ r 0) X' σ :=
    ((hlf.inverse hlu).mul hlf₀).congr (T₀ := R₁) fun q hq hqR =>
      hchart hr hm q hq (hsrc q hq hqR)
  have hF' : EndLimit (frameChange r r₀ 0) (fun s => Ring.inverse (l₀ s) * l s) σ :=
    ((hlf₀.inverse hlu₀).mul hlf).congr (T₀ := R₂) fun q hq hqR =>
      hchart hr₀ (fun q hq => (hm q hq).symm) q hq (hsrc₀ q hq hqR)
  have hmain : EndLimit (fun q => frameChange r r₀ 0 q *
      (fderivWithin ℝ (frameChange r₀ r 0) strip q (1, 0) +
        r.potential q * frameChange r₀ r 0 q) + -r₀.potential q) (fun _ => 0) σ := by
    refine ((hF'.mul ((hF.fderivWithin_apply (1, 0)).add (hlp.mul hF))).add
      (hlp₀.comp_contDiff contDiff_neg)).congr_limit fun s hs => ?_
    have hu := uniqueDiffOn_Icc zero_lt_one s hs
    have hld := (hlf.contDiffOn_limit.differentiableOn (by simp)) s hs
    have hXd := (hF.contDiffOn_limit.differentiableOn (by simp)) s hs
    have hprod : ∀ t ∈ Icc (0 : ℝ) 1, l t * X' t = l₀ t := fun t ht => by
      rw [hX, ← mul_assoc, Ring.mul_inverse_cancel _ (hlu t ht), one_mul]
    have hd : derivWithin l (Icc 0 1) s * X' s + l s * derivWithin X' (Icc 0 1) s =
        derivWithin l₀ (Icc 0 1) s := by
      rw [← (hld.hasDerivWithinAt.mul hXd.hasDerivWithinAt).derivWithin hu]
      exact derivWithin_congr hprod (hprod s hs)
    have hX' : derivWithin X' (Icc 0 1) s = Ring.inverse (l s) *
        (derivWithin l₀ (Icc 0 1) s - derivWithin l (Icc 0 1) s * X' s) := by
      rw [← hd, add_sub_cancel_left, ← mul_assoc, Ring.inverse_mul_cancel _ (hlu s hs), one_mul]
    show (0 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) = _
    dsimp only
    rw [one_smul, hX', mul_assoc (Ring.inverse (l s)) (derivWithin l (Icc 0 1) s) (X' s),
      ← mul_add, sub_add_cancel, mul_assoc (Ring.inverse (l₀ s)) (l s),
      ← mul_assoc (l s), Ring.mul_inverse_cancel _ (hlu s hs), one_mul, add_neg_cancel]
  have htime : EndLimit (fun q => fderivWithin ℝ (frameChange r₀ r 0) strip q (0, 1))
      (fun _ => 0) σ :=
    (hF.fderivWithin_apply (0, 1)).congr_limit fun s _ => by
      show (0 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) = (0 : ℝ) • _
      exact (zero_smul ℝ (derivWithin X' (Icc 0 1) s)).symm
  obtain ⟨CA, hCA0, hCA⟩ := (hasUniformDerivBounds_coefficients hr hJ).1.exists_norm_le
  obtain ⟨CF, hCF⟩ := (hasBoundedDeriv_frameChange (isSmoothlyOver_of_isOver hr)
    (isSmoothlyOver_of_isOver hr₀) (c := 0)
    fun q hq => by simpa using (hm q hq).symm).2 0
  set M := |CF| * CA + 1
  have hM : 0 < M := by positivity
  obtain ⟨Ra, hRa⟩ := exists_norm_sub_le_of_convergesAtEnd hmain.convergesAtEnd (half_pos hε)
  obtain ⟨Rb, hRb⟩ := exists_norm_sub_le_of_convergesAtEnd htime.convergesAtEnd
    (show 0 < ε / 2 / M by positivity)
  refine ⟨max Ra Rb, fun q hq hqR => ?_⟩
  have ha := hRa q hq ((le_max_left _ _).trans hqR)
  have hb := hRb q hq ((le_max_right _ _).trans hqR)
  rw [sub_zero] at ha hb
  have hsplit : (frameChange r r₀ 0 q).comp (fderivWithin ℝ (frameChange r₀ r 0) strip q (1, 0) +
        (lead r J q).comp (fderivWithin ℝ (frameChange r₀ r 0) strip q (0, 1)) +
        (r.potential q).comp (frameChange r₀ r 0 q)) - r₀.potential q =
      (frameChange r r₀ 0 q * (fderivWithin ℝ (frameChange r₀ r 0) strip q (1, 0) +
        r.potential q * frameChange r₀ r 0 q) + -r₀.potential q) +
        frameChange r r₀ 0 q *
          (lead r J q * fderivWithin ℝ (frameChange r₀ r 0) strip q (0, 1)) := by
    simp only [← ContinuousLinearMap.mul_def, mul_add]
    abel
  rw [hsplit]
  refine (norm_add_le _ _).trans ((add_le_add ha ?_).trans (add_halves ε).le)
  have hCFq : ‖frameChange r r₀ 0 q‖ ≤ |CF| := by
    have := hCF q hq
    rw [norm_iteratedFDerivWithin_zero] at this
    exact this.trans (le_abs_self _)
  calc ‖frameChange r r₀ 0 q *
        (lead r J q * fderivWithin ℝ (frameChange r₀ r 0) strip q (0, 1))‖
      ≤ |CF| * (CA * (ε / 2 / M)) :=
        (norm_mul_le _ _).trans (mul_le_mul hCFq ((norm_mul_le _ _).trans
          (mul_le_mul (hCA () q hq) hb (norm_nonneg _) hCA0)) (norm_nonneg _) (abs_nonneg _))
    _ ≤ M * (ε / 2 / M) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)
    _ = ε / 2 := mul_div_cancel₀ _ hM.ne'

set_option maxHeartbeats 800000 in
-- the classes of sections of class `W^{1,p}` are slow to unfold
/-- **Fredholm in every frame.**  Along one map the operators of two representatives are Fredholm
together, with one index. -/
theorem isFredholm_lead_of_frame (hp : 2 < p) (hp' : p ≠ ⊤) (hr : r.IsOver φ) (hr₀ : r₀.IsOver φ)
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) (hm : ∀ q ∈ strip, r.map q = r₀.map q)
    (hL : (TR.linOperator (lead r₀ J) r₀.potential : TR.StripSections d p →L[ℝ]
      Lp (Fin d → ℂ) p stripVolume).IsFredholm) :
    (TR.linOperator (lead r J) r.potential : TR.StripSections d p →L[ℝ]
        Lp (Fin d → ℂ) p stripVolume).IsFredholm ∧
      (TR.linOperator (lead r J) r.potential : TR.StripSections d p →L[ℝ]
          Lp (Fin d → ℂ) p stripVolume).toLinearMap.index =
        (TR.linOperator (lead r₀ J) r₀.potential : TR.StripSections d p →L[ℝ]
          Lp (Fin d → ℂ) p stripVolume).toLinearMap.index := by
  obtain ⟨hA, hP⟩ := hasUniformDerivBounds_coefficients hr hJ
  obtain ⟨hA₀, hP₀⟩ := hasUniformDerivBounds_coefficients hr₀ hJ
  have hm' : ∀ q ∈ strip, r₀.map q = r.map q := fun q hq => (hm q hq).symm
  have hF := hasBoundedDeriv_frameChange (isSmoothlyOver_of_isOver hr₀)
    (isSmoothlyOver_of_isOver hr) (c := 0) fun q hq => by simpa using hm q hq
  have hF' := hasBoundedDeriv_frameChange (isSmoothlyOver_of_isOver hr)
    (isSmoothlyOver_of_isOver hr₀) (c := 0) fun q hq => by simpa using hm' q hq
  have hbound : ∀ {G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}, HasBoundedDeriv G strip →
      ∃ C, ∀ q ∈ strip, ‖G q‖ ≤ C ∧ ‖fderivWithin ℝ G strip q‖ ≤ C := fun {G} hG => by
    obtain ⟨C₀, h₀⟩ := hG.2 0
    obtain ⟨C₁, h₁⟩ := hG.2 1
    refine ⟨max C₀ C₁, fun q hq => ⟨?_, ?_⟩⟩
    · have := h₀ q hq
      rw [norm_iteratedFDerivWithin_zero] at this
      exact this.trans (le_max_left _ _)
    · have := h₁ q hq
      rw [norm_iteratedFDerivWithin_one _ (uniqueDiffOn_strip q hq)] at this
      exact this.trans (le_max_right _ _)
  obtain ⟨C, hC⟩ := hbound hF
  obtain ⟨C', hC'⟩ := hbound hF'
  obtain ⟨CA, -, hCA⟩ := hA.exists_norm_le
  obtain ⟨CA₀, -, hCA₀⟩ := hA₀.exists_norm_le
  obtain ⟨CP, -, hCP⟩ := hP.exists_norm_le
  obtain ⟨CP₀, -, hCP₀⟩ := hP₀.exists_norm_le
  have hedge : ∀ j : ℝ, j = 0 ∨ j = 1 → ∀ t v,
      frameChange r₀ r 0 (j, t) v ∈ CR.realSubspace d ↔ v ∈ CR.realSubspace d := fun j hj t v => by
    have hq : (j, t) ∈ strip := ⟨by rcases hj with rfl | rfl <;> simp, mem_univ _⟩
    refine ⟨fun h => ?_, fun h => frameChange_mem_realVectors hr hr₀ hm hq hj h⟩
    rw [← frameChange_frameChange hr hr₀ hq v]
    exact frameChange_mem_realVectors hr₀ hr hm' hq hj h
  obtain ⟨e, e', S, hSc, ⟨CS, hCS⟩, hSeq, hconj⟩ := TR.exists_structureGaugeEquiv (p := p)
    (F₀ := fun _ => CR.realSubspace d) (F₁ := fun _ => CR.realSubspace d)
    (F₀' := fun _ => CR.realSubspace d) (F₁' := fun _ => CR.realSubspace d)
    (J := lead r J) (J' := lead r₀ J) (A := r.potential) hF.1 hF'.1
    (fun q hq v => ⟨frameChange_frameChange hr hr₀ hq v, frameChange_frameChange hr₀ hr hq v⟩)
    (fun q hq v => (lead_frameChange hr hr₀ hm hq v).symm) (C := max C C')
    (fun q hq => ⟨(hC q hq).1.trans (le_max_left _ _), (hC q hq).2.trans (le_max_left _ _)⟩)
    (fun q hq => ⟨(hC' q hq).1.trans (le_max_right _ _), (hC' q hq).2.trans (le_max_right _ _)⟩)
    (hedge 0 (.inl rfl)) (hedge 1 (.inr rfl)) (hA.1 ()).continuousOn (hA₀.1 ()).continuousOn
    (hP.1 ()).continuousOn ⟨max CA (max CA₀ CP), fun q hq => ⟨(hCA () q hq).trans (le_max_left _ _),
      (hCA₀ () q hq).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (hCP () q hq).trans ((le_max_right _ _).trans (le_max_right _ _))⟩⟩
  have hdec : ∀ ε > 0, ∃ R, ∀ q ∈ strip, R ≤ |q.2| → ‖S q - r₀.potential q‖ ≤ ε := fun ε hε => by
    obtain ⟨-, -, -, -, -, hx, hy⟩ := id hr
    obtain ⟨-, -, -, -, -, hx₀, hy₀⟩ := id hr₀
    obtain ⟨R₁, hR₁⟩ := exists_gauged_potential_close hr hr₀ hJ hm hy hy₀ hε
    obtain ⟨R₂, hR₂⟩ := exists_gauged_potential_close hr hr₀ hJ hm hx hx₀ hε
    refine ⟨max R₁ R₂, fun q hq hqR => ?_⟩
    rw [hSeq q]
    rcases le_total 0 q.2 with h | h
    · rw [abs_of_nonneg h] at hqR
      exact hR₁ q hq (by simpa using (le_max_left _ _).trans hqR)
    · rw [abs_of_nonpos h] at hqR
      exact hR₂ q hq (by simpa using (le_max_right _ _).trans hqR)
  obtain ⟨hS, hSi⟩ := isFredholm_linOperator_of_decay hp hp' (hA₀.1 ()).continuousOn
    (hP₀.1 ()).continuousOn hSc ⟨max CA₀ (max CP₀ CS), fun q hq =>
      ⟨(hCA₀ () q hq).trans (le_max_left _ _),
        (hCP₀ () q hq).trans ((le_max_left _ _).trans (le_max_right _ _)),
        (hCS q hq).trans ((le_max_right _ _).trans (le_max_right _ _))⟩⟩ hdec hL
  have hD : (TR.linOperator (lead r J) r.potential : TR.StripSections d p →L[ℝ]
      Lp (Fin d → ℂ) p stripVolume) = e'.toContinuousLinearMap.comp
        ((TR.linOperator (lead r₀ J) S).comp e.symm.toContinuousLinearMap) := by
    refine ContinuousLinearMap.ext fun η => ?_
    simpa using hconj (e.symm η)
  obtain ⟨h₁, h₂⟩ := isFredholm_equiv_comp hS e.symm e'
  rw [hD]
  exact ⟨h₁, h₂.trans hSi⟩

/-- An operator that keeps the real vectors enlarges imaginary parts boundedly. -/
theorem norm_coordIm_le_of_real {T : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hT : ∀ v ∈ realVectors d, T v ∈ realVectors d) (v : Fin d → ℂ) :
    ‖TorusChart.coordIm d (T v)‖ ≤ ‖T‖ * ‖TorusChart.coordIm d v‖ := by
  set a : Fin d → ℂ := fun k => ((v k).re : ℂ) with ha
  set b : Fin d → ℂ := fun k => ((v k).im : ℂ) * Complex.I with hb
  have hv : v = a + b := funext fun k => (Complex.re_add_im (v k)).symm
  have hTa : TorusChart.coordIm d (T a) = 0 := funext fun k =>
    hT a (fun k => Complex.ofReal_im _) k
  have hbn : ‖b‖ ≤ ‖TorusChart.coordIm d v‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun k => le_trans
      (by simp [hb, TorusChart.coordIm]) (norm_le_pi_norm (TorusChart.coordIm d v) k)
  calc ‖TorusChart.coordIm d (T v)‖ = ‖TorusChart.coordIm d (T b)‖ := by
        rw [hv, map_add, map_add, hTa, zero_add]
    _ ≤ ‖T b‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun k =>
        ((Complex.abs_im_le_norm _).trans' (by simp [TorusChart.coordIm])).trans
          (norm_le_pi_norm (T b) k)
    _ ≤ ‖T‖ * ‖TorusChart.coordIm d v‖ :=
        (T.le_opNorm b).trans (mul_le_mul_of_nonneg_left hbn (norm_nonneg _))

/-- **The edge condition in every frame.**  If one lead is uniformly totally real on the edges,
so is the other. -/
theorem exists_edge_bound_of_frame (hr : r.IsOver φ) (hr₀ : r₀.IsOver φ)
    (hm : ∀ q ∈ strip, r.map q = r₀.map q) {k : ℝ}
    (hk : ∀ q ∈ strip, q.1 = 0 ∨ q.1 = 1 → ∀ v,
      ‖v‖ ≤ k * (‖TorusChart.coordIm d v‖ + ‖TorusChart.coordIm d (lead r₀ J q v)‖)) :
    ∃ k' : ℝ, ∀ q ∈ strip, q.1 = 0 ∨ q.1 = 1 → ∀ v,
      ‖v‖ ≤ k' * (‖TorusChart.coordIm d v‖ + ‖TorusChart.coordIm d (lead r J q v)‖) := by
  have hm' : ∀ q ∈ strip, r₀.map q = r.map q := fun q hq => (hm q hq).symm
  obtain ⟨C, hC⟩ := (hasBoundedDeriv_frameChange (isSmoothlyOver_of_isOver hr₀)
    (isSmoothlyOver_of_isOver hr) (c := 0) fun q hq => by simpa using hm q hq).2 0
  obtain ⟨C', hC'⟩ := (hasBoundedDeriv_frameChange (isSmoothlyOver_of_isOver hr)
    (isSmoothlyOver_of_isOver hr₀) (c := 0) fun q hq => by simpa using hm' q hq).2 0
  refine ⟨|C| * (|k| * |C'|), fun q hq he v => ?_⟩
  set G := frameChange r₀ r 0 q
  set G' := frameChange r r₀ 0 q
  have hG : ‖G‖ ≤ |C| := by
    have := hC q hq
    rw [norm_iteratedFDerivWithin_zero] at this
    exact this.trans (le_abs_self _)
  have hG' : ‖G'‖ ≤ |C'| := by
    have := hC' q hq
    rw [norm_iteratedFDerivWithin_zero] at this
    exact this.trans (le_abs_self _)
  have him : ∀ w, ‖TorusChart.coordIm d (G' w)‖ ≤ |C'| * ‖TorusChart.coordIm d w‖ := fun w =>
    (norm_coordIm_le_of_real (fun u hu => frameChange_mem_realVectors hr₀ hr hm' hq he hu) w).trans
      (mul_le_mul_of_nonneg_right hG' (norm_nonneg _))
  have hlead : lead r₀ J q (G' v) = G' (lead r J q v) :=
    lead_frameChange hr₀ hr hm' hq v
  calc ‖v‖ = ‖G (G' v)‖ := by rw [frameChange_frameChange hr₀ hr hq v]
    _ ≤ |C| * ‖G' v‖ := (G.le_opNorm _).trans (mul_le_mul_of_nonneg_right hG (norm_nonneg _))
    _ ≤ |C| * (|k| * (|C'| * ‖TorusChart.coordIm d v‖ +
          |C'| * ‖TorusChart.coordIm d (lead r J q v)‖)) :=
        mul_le_mul_of_nonneg_left ((hk q hq he (G' v)).trans
          ((mul_le_mul_of_nonneg_right (le_abs_self k) (by positivity)).trans
            (mul_le_mul_of_nonneg_left (add_le_add (him v) (hlead ▸ him _)) (abs_nonneg k))))
          (abs_nonneg C)
    _ = _ := by ring

end FloerAnalysis.Orientation
