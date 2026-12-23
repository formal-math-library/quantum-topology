/-
Rectangles glued from two triangles along a long neck.
-/
import Canon.Lemmas.FloerAnalysis.GLUB.BrokenTimes
import Canon.Lemmas.FloerAnalysis.GLUB.Reduction
import Canon.Lemmas.FloerAnalysis.TRI.RectangleChartClose
import Canon.Lemmas.FloerAnalysis.TRI.RectangleGluedZeros

/-!
# Two triangles glued to a rectangle

In joined charts two triangles are the zeros of two pieces.  A rectangle of height `2T` uniformly
near their splice is a section of the glued chart near the spliced section, and conversely small
sections near it give maps near the splice.  When every long neck has exactly one small zero of
the equation of a family at its height, there is exactly one rectangle of every large height spliced
there.

## Main results

* `FloerAnalysis.Punctured.rep_gluedSection_eqOn`: the values of a spliced section.
* `FloerAnalysis.IsJoinedPair.exists_spliced_rectangle`: existence at every large height.
* `FloerAnalysis.IsJoinedPair.exists_section_of_spliced`: the sections of spliced rectangles.
* `FloerAnalysis.IsJoinedPair.exists_forall_eq_of_spliced_rectangle`: uniqueness.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory
open HeegaardFloer (strip realVectors)

noncomputable section

namespace FloerAnalysis

namespace Punctured

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : Bool → Finset ℝ} {hC : ∀ k, IsSpaced (C k)}
  {G : Bool → Type*} [∀ k, NormedAddCommGroup (G k)] [∀ k, NormedSpace ℝ (G k)]

/-- The values of a spliced section are the spliced values of the two zeros. -/
theorem rep_gluedSection_eqOn (P : ∀ k, PuncturedPiece (CR.realSubspace d) (hC k) p (G k))
    {T : ℝ} (hN : IsLongNeck C T) :
    EqOn (rep (gluedSection P hN))
      (fun q => GLUA.preSection T (rep (P false).sol) (rep (P true).sol) (q + (0, -T)))
      (puncturedStrip (gluePunctures C T)) := by
  have e₁ : ∀ x : ℝ × ℝ, x + (0, -T) + (0, T) = moveTime (glueShift T false) x := fun x => by
    ext <;> simp [moveTime, glueShift]
  have e₂ : ∀ x : ℝ × ℝ, x + (0, -T) + (0, -T) = moveTime (glueShift T true) x := fun x => by
    ext
    · simp [moveTime]
    · simp only [moveTime, glueShift, cond_true, Prod.snd_add]; ring
  have hmove : ∀ k, MapsTo (moveTime (glueShift T k)) (puncturedStrip (gluePunctures C T))
      (puncturedStrip (C k)) := fun k x hx => by
    refine ⟨⟨hx.1.1, mem_univ _⟩, fun c hc => ?_⟩
    have h := cornerSize_moveTime (c + glueShift T k) (glueShift T k) x
    rw [add_sub_cancel_right] at h
    rw [h]
    exact hx.2 _ (mem_gluePunctures_of_mem (k := k) (by simpa using hc))
  refine eqOn_puncturedStrip_of_ae ?_ (continuousOn_rep _) ?_
  · filter_upwards [rep_shiftSections_ae (hC' := hN.isSpaced hC) (hN.isShiftCut_splice false)
      (P false).sol, rep_shiftSections_ae (hC' := hN.isSpaced hC) (hN.isShiftCut_splice true)
      (P true).sol] with x h₁ h₂
    rw [gluedSection, Fintype.sum_bool, map_add, Pi.add_apply, h₁, h₂, add_comm]
    simp only [GLUA.preSection, e₁, e₂, spliceCut, cond_false, cond_true, Prod.snd_add,
      sub_eq_add_neg]
  · have hcont : ∀ τ : ℝ, Continuous (moveTime τ) := fun τ =>
      continuous_fst.prodMk (continuous_snd.sub continuous_const)
    have hc := fun k => (continuousOn_rep (P k).sol).comp (hcont (glueShift T k)).continuousOn
      (hmove k)
    have hsnd : Continuous fun q : ℝ × ℝ => (q + (0, -T)).2 :=
      continuous_snd.comp (continuous_add_const _)
    simp only [GLUA.preSection, e₁, e₂]
    exact ContinuousOn.add
      ((GLUA.isCutoff_leftCutoff.contDiff.continuous.comp hsnd).continuousOn.fun_smul (hc false))
      ((GLUA.isCutoff_rightCutoff.contDiff.continuous.comp hsnd).continuousOn.fun_smul (hc true))

end Punctured

namespace IsJoinedPair

open Punctured

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {X : Type*} [MetricSpace X]
  [ChartedSpace (Fin d → ℂ) X] {Tα Tβ Tγ Tδ : Set X} {x₁ y₁ w y₂ v : X} {ρ R r : ℝ}
  {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ₁ Ψ₂ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V₁ V₂ : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W₁ W₂ : Set ((ℝ × ℝ) × X)}
  {K : ℝ → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {G : Bool → Type*} [∀ k, NormedAddCommGroup (G k)] [∀ k, NormedSpace ℝ (G k)]
  {P : ∀ k, PuncturedPiece (CR.realSubspace d) isSpaced_zero p (G k)}
  {u₁ u₂ : C(closedBall (0 : ℂ) 1, X)}
  {A : Type*} {ev : A → C(closedBall (0 : ℂ) 1, X)} {L : A → ℝ}
  (h : IsJoinedPair Tα Tβ Tγ Tδ x₁ y₁ w y₂ v Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R) (hr : r < ρ)
  (hrad : ∀ k, (P k).coeff.radius = r)
  (hsol₁ : ∀ q ∈ triangleStrip, stripForm u₁ q = Φ₁ (q, rep (P false).sol q))
  (hsol₂ : ∀ q ∈ triangleStrip, stripForm u₂ q = Φ₂ (q, rep (P true).sol q))
  (hu₁ : ∀ s : Icc (0 : ℝ) 1, (s : ℝ) = 0 → u₁ (GLUB.stripPointIn s 0) = y₁)
  (hu₂ : ∀ s : Icc (0 : ℝ) 1, (s : ℝ) = 0 → u₂ (GLUB.stripPointIn s 0) = y₂)
  (hA₁ : ∀ a, ∀ s : Icc (0 : ℝ) 1, (s : ℝ) = 0 → ev a (GLUB.stripPointIn s 0) = y₁)
  (hA₂ : ∀ a, ∀ s : Icc (0 : ℝ) 1, (s : ℝ) = 0 → ev a (GLUB.stripPointIn s (L a)) = y₂)

include hrad in
/-- The zeros are small and tend to zero at the common vertex. -/
theorem sol_bounds (hp : 2 < p) (hp' : p ≠ ⊤) :
    0 < r ∧ (∀ k q, ‖rep (P k).sol q‖ ≤ r / 2) ∧
      (∀ δ > 0, ∃ R', ∀ q ∈ strip, R' ≤ q.2 → ‖rep (P false).sol q‖ ≤ δ) ∧
      ∀ δ > 0, ∃ R', ∀ q ∈ strip, q.2 ≤ -R' → ‖rep (P true).sol q‖ ≤ δ := by
  have hend : ∀ k, ∀ δ > 0, ∃ R', ∀ q : ℝ × ℝ, R' ≤ |q.2| → ‖rep (P k).sol q‖ ≤ δ :=
    fun k δ hδ => (exists_norm_rep_le_of_end hp hp' (P k).sol hδ).imp fun R' hR q hq => by
      by_cases hm : q ∈ puncturedStrip ({0} : Finset ℝ)
      · exact hR q hm (Or.inl hq)
      · rw [rep_of_notMem _ hm, norm_zero]; exact hδ.le
  refine ⟨hrad false ▸ (P false).coeff.radius_pos, fun k q => norm_rep_sol_le hrad k q, ?_, ?_⟩
  · exact fun δ hδ => (hend false δ hδ).imp fun R' hR q _ hq => hR q (hq.trans (le_abs_self _))
  · exact fun δ hδ => (hend true δ hδ).imp fun R' hR q _ hq =>
      hR q (by linarith [neg_le_abs q.2])

omit [ChartedSpace (Fin d → ℂ) X] in
include hsol₁ hsol₂ in
/-- Off the two left vertices the splice of the triangles is read in the charts. -/
theorem splice_eq_chart {T : ℝ} (s : Icc (0 : ℝ) 1) (t : ℝ)
    (h₀ : (((s : ℝ), t) : ℝ × ℝ) ≠ 0) (h₁ : (((s : ℝ), t) : ℝ × ℝ) ≠ (0, 2 * T)) :
    GLUB.splice (fun s t => u₁ (GLUB.stripPointIn s t)) (fun s t => u₂ (GLUB.stripPointIn s t))
        0 (2 * T) s t =
      if t ≤ T then Φ₁ (((s : ℝ), t), rep (P false).sol ((s : ℝ), t))
      else Φ₂ (((s : ℝ), t) + (0, -(2 * T)),
        rep (P true).sol (((s : ℝ), t) + (0, -(2 * T)))) := by
  have hx : (((s : ℝ), t) : ℝ × ℝ) ∈ strip := ⟨s.2, mem_univ _⟩
  simp only [GLUB.splice, zero_add, sub_zero, show 2 * T / 2 = T by ring]
  split_ifs with ht
  · rw [GLUB.apply_stripPointIn]
    exact hsol₁ _ ⟨hx, by simpa using h₀⟩
  · rw [GLUB.apply_stripPointIn, ← hsol₂ _ (move_mem_triangleStrip hx h₁)]
    simp [sub_eq_add_neg]

include h hr hrad hsol₁ hsol₂ hA₁ hA₂

include hu₁ hu₂ in
/-- **Existence.**  When small sections that solve the glued equation are rectangles of the
space, every large height is that of a rectangle spliced there. -/
theorem exists_spliced_rectangle (hp : 2 < p) (hp' : p ≠ ⊤)
    (hzero : ∃ m > 0, ∀ ε > 0, ∀ᶠ T in atTop,
      ∀ hN : IsLongNeck (fun _ : Bool => ({0} : Finset ℝ)) T,
      ∃ η : PuncturedSections d (hN.isSpaced fun _ => isSpaced_zero) p,
        (∀ q, ‖rep η q‖ ≤ ε) ∧ (∀ q, ‖rep (gluedSection P hN + η) q‖ ≤ r) ∧
        gluedEquation Φ₁ Φ₂ (K T) T (gluedSection P hN + η) = 0 ∧
        ∀ ζ, gluedEquation Φ₁ Φ₂ (K T) T (gluedSection P hN + ζ) = 0 →
          (∀ q, ‖rep ζ q‖ ≤ m) → ζ = η)
    (hrect : ∃ e > 0, ∃ T₀ : ℝ, ∀ T > T₀,
      ∀ (hN : IsLongNeck (fun _ : Bool => ({0} : Finset ℝ)) T)
        (ξ : PuncturedSections d (hN.isSpaced fun _ => isSpaced_zero) p),
      (∀ q, ‖rep ξ q‖ ≤ r) → gluedEquation Φ₁ Φ₂ (K T) T ξ = 0 →
      (∀ (s : Icc (0 : ℝ) 1) (t : ℝ), (((s : ℝ), t) : ℝ × ℝ) ∈
          puncturedStrip (gluePunctures (fun _ : Bool => ({0} : Finset ℝ)) T) →
        dist (glueTop T Φ₁ Φ₂ (((s : ℝ), t), rep ξ ((s : ℝ), t)))
          (GLUB.splice (fun s t => u₁ (GLUB.stripPointIn s t))
            (fun s t => u₂ (GLUB.stripPointIn s t)) 0 (2 * T) s t) ≤ e) →
      ∃ a, L a = 2 * T ∧ ∀ q ∈ puncturedStrip (gluePunctures (fun _ : Bool => ({0} : Finset ℝ)) T),
        stripForm (ev a) q = glueTop T Φ₁ Φ₂ (q, rep ξ q)) :
    ∀ ε > 0, ∃ T₀ : ℝ, ∀ g > T₀, ∃ a, L a = g ∧
      GLUB.IsSplicedAt (fun s t => u₁ (GLUB.stripPointIn s t))
        (fun s t => u₂ (GLUB.stripPointIn s t)) ε 0 g fun s t => ev a (GLUB.stripPointIn s t) := by
  intro ε hε
  obtain ⟨hr0, hb, hs₁, hs₂⟩ := sol_bounds hrad hp hp'
  obtain ⟨e₁, he₁, T₁, hT₁⟩ := hrect
  obtain ⟨m, hm, T₂, hT₂⟩ := h.exists_dist_glue_le (r := r / 2) (by linarith)
    (fun q _ => hb false q) (fun q _ => hb true q) hs₁ hs₂ (lt_min hε he₁)
  obtain ⟨mz, -, hz⟩ := hzero
  obtain ⟨T₃, hT₃⟩ := eventually_atTop.1 ((hz m hm).and
    (eventually_isLongNeck fun _ : Bool => ({0} : Finset ℝ)))
  refine ⟨2 * max (max T₁ T₂) (max T₃ ε⁻¹), fun g hg => ?_⟩
  simp only [gt_iff_lt, mul_max_of_nonneg _ _ (zero_le_two : (0 : ℝ) ≤ 2), max_lt_iff] at hg
  obtain ⟨⟨hg₁, hg₂⟩, hg₃, hgε⟩ := hg
  have hinv := inv_pos.2 hε
  obtain ⟨hex, hN⟩ := hT₃ (g / 2) (by linarith)
  obtain ⟨η, hη, hball, hop, -⟩ := hex hN
  have hdist : ∀ (s : Icc (0 : ℝ) 1) (t : ℝ), (((s : ℝ), t) : ℝ × ℝ) ∈
      puncturedStrip (gluePunctures (fun _ : Bool => ({0} : Finset ℝ)) (g / 2)) →
      dist (glueTop (g / 2) Φ₁ Φ₂ (((s : ℝ), t), rep (gluedSection P hN + η) ((s : ℝ), t)))
        (GLUB.splice (fun s t => u₁ (GLUB.stripPointIn s t))
          (fun s t => u₂ (GLUB.stripPointIn s t)) 0 (2 * (g / 2)) s t) ≤ min ε e₁ := by
    intro s t hst
    obtain ⟨hxs, hx₀, hx₁⟩ := mem_puncturedStrip_pair.1 hst
    rw [splice_eq_chart hsol₁ hsol₂ s t hx₀ hx₁, map_add, Pi.add_apply,
      rep_gluedSection_eqOn P hN hst]
    exact (hT₂ (g / 2) (by linarith) _ hxs hx₀ hx₁ _ (hη _)).2
  obtain ⟨a, hLa, ha⟩ := hT₁ (g / 2) (by linarith) hN _ hball hop fun s t hst =>
    (hdist s t hst).trans (min_le_right _ _)
  have hgT : 2 * (g / 2) = g := by ring
  rw [hgT] at hLa
  refine ⟨a, hLa, by linarith, fun s t => ?_⟩
  by_cases hst : (((s : ℝ), t) : ℝ × ℝ) ∈
      puncturedStrip (gluePunctures (fun _ : Bool => ({0} : Finset ℝ)) (g / 2))
  · have hd := hdist s t hst
    rw [hgT] at hd
    dsimp only
    rw [GLUB.apply_stripPointIn, ha _ hst]
    exact hd.trans (min_le_left _ _)
  · rw [mem_puncturedStrip_pair] at hst
    simp only [not_and, not_not, hgT] at hst
    rcases eq_or_ne (((s : ℝ), t) : ℝ × ℝ) 0 with h0 | h0
    · obtain ⟨hs, ht⟩ := Prod.ext_iff.1 h0
      simp only [Prod.fst_zero, Prod.snd_zero] at hs ht
      subst ht
      simp only [GLUB.splice, zero_add, sub_zero]
      rw [if_pos (by linarith [hN.pos]), hA₁ a s hs, hu₁ s hs, dist_self]
      exact hε.le
    · obtain ⟨hs, ht⟩ := Prod.ext_iff.1 (hst ⟨s.2, mem_univ _⟩ h0)
      simp only at hs ht
      subst ht
      simp only [GLUB.splice, zero_add, sub_zero]
      rw [if_neg (by linarith [hN.pos]), sub_self, hu₂ s hs, ← hLa, hA₂ a s hs, dist_self]
      exact hε.le

omit hA₁ hA₂ in
/-- **Sections of spliced rectangles.**  When the rectangles of the space inside the glued chart
are sections that solve the glued equation, a rectangle of large height spliced at the pair is a
small such section near the spliced one. -/
theorem exists_section_of_spliced (hp : 2 < p) (hp' : p ≠ ⊤) {m : ℝ} (hm : 0 < m)
    (hsec : ∃ T₀ : ℝ, ∀ T > T₀, ∀ (hN : IsLongNeck (fun _ : Bool => ({0} : Finset ℝ)) T) (a : A),
      L a = 2 * T →
      (∀ q ∈ puncturedStrip (gluePunctures (fun _ : Bool => ({0} : Finset ℝ)) T),
        (q, stripForm (ev a) q) ∈ glueTopSet T R W₁ W₂ ∧
          ‖glueTop T Ψ₁ Ψ₂ (q, stripForm (ev a) q)‖ ≤ r) →
      ∃ ξ : PuncturedSections d (hN.isSpaced fun _ => isSpaced_zero) p,
        EqOn (rep ξ) (fun q => glueTop T Ψ₁ Ψ₂ (q, stripForm (ev a) q))
          (puncturedStrip (gluePunctures (fun _ : Bool => ({0} : Finset ℝ)) T)) ∧
        gluedEquation Φ₁ Φ₂ (K T) T ξ = 0) :
    ∃ ε > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∀ (hN : IsLongNeck (fun _ : Bool => ({0} : Finset ℝ)) T) (a : A),
      L a = 2 * T →
      GLUB.IsSplicedAt (fun s t => u₁ (GLUB.stripPointIn s t))
          (fun s t => u₂ (GLUB.stripPointIn s t)) ε 0 (L a)
          (fun s t => ev a (GLUB.stripPointIn s t)) →
      ∃ ξ : PuncturedSections d (hN.isSpaced fun _ => isSpaced_zero) p,
        (∀ q, ‖rep ξ q‖ ≤ r) ∧
        gluedEquation Φ₁ Φ₂ (K T) T ξ = 0 ∧
        (∀ q, ‖rep (ξ - gluedSection P hN) q‖ ≤ m) ∧
        ∀ q ∈ puncturedStrip (gluePunctures (fun _ : Bool => ({0} : Finset ℝ)) T),
          glueTop T Φ₁ Φ₂ (q, rep ξ q) = stripForm (ev a) q := by
  obtain ⟨hr0, hb, hs₁, hs₂⟩ := sol_bounds hrad hp hp'
  obtain ⟨T₁, hT₁⟩ := hsec
  obtain ⟨e, he, T₂, hT₂⟩ := h.exists_dist_splicedSection_le (r := r / 2) (by linarith)
    (fun q _ => hb false q) (fun q _ => hb true q) hs₁ hs₂ (lt_min hm (half_pos hr0))
  refine ⟨e, he, max T₁ T₂, fun T hT hN b hLb hsp => ?_⟩
  obtain ⟨hT₁', hT₂'⟩ := max_lt_iff.1 hT
  have hread : ∀ q ∈ puncturedStrip (gluePunctures (fun _ : Bool => ({0} : Finset ℝ)) T),
      (q, stripForm (ev b) q) ∈ glueTopSet T R W₁ W₂ ∧
      glueTop T Φ₁ Φ₂ (q, glueTop T Ψ₁ Ψ₂ (q, stripForm (ev b) q)) = stripForm (ev b) q ∧
      ‖glueTop T Ψ₁ Ψ₂ (q, stripForm (ev b) q)‖ ≤ r ∧
      ‖glueTop T Ψ₁ Ψ₂ (q, stripForm (ev b) q) - rep (gluedSection P hN) q‖ ≤ m := by
    intro q hq
    obtain ⟨hxs, hx₀, hx₁⟩ := mem_puncturedStrip_pair.1 hq
    have hd := hsp.2 (⟨q.1, by exact hxs.1⟩ : Icc (0 : ℝ) 1) q.2
    dsimp only at hd
    rw [hLb, GLUB.apply_stripPointIn, splice_eq_chart hsol₁ hsol₂ _ _ hx₀ hx₁] at hd
    simp only [Prod.mk.eta] at hd
    obtain ⟨h₁, h₂, h₃⟩ := hT₂ T hT₂' q hxs hx₀ hx₁ _ hd
    have hpe : rep (gluedSection P hN) q =
        GLUA.preSection T (rep (P false).sol) (rep (P true).sol) (q + (0, -T)) :=
      rep_gluedSection_eqOn P hN hq
    rw [← hpe] at h₃
    have hpre : ‖rep (gluedSection P hN) q‖ ≤ r / 2 := by
      rw [rep_gluedSection_eqOn P hN hq]
      rcases le_total (q + (0, -T)).2 0 with ht | ht
      · exact ((GLUA.norm_preSection_sub_le T _).1 ht).1.trans (hb false _)
      · exact ((GLUA.norm_preSection_sub_le T _).2 ht).1.trans (hb true _)
    refine ⟨h₁, h₂, ?_, h₃.trans (min_le_left _ _)⟩
    linarith [norm_le_norm_add_norm_sub' (glueTop T Ψ₁ Ψ₂ (q, stripForm (ev b) q))
      (rep (gluedSection P hN) q), h₃.trans (min_le_right m (r / 2))]
  obtain ⟨ξ, hξ, hop⟩ := hT₁ T hT₁' hN b hLb fun q hq => ⟨(hread q hq).1, (hread q hq).2.2.1⟩
  refine ⟨ξ, fun q => ?_, hop, fun q => ?_, fun q hq => (hξ hq).symm ▸ (hread q hq).2.1⟩
  · by_cases hq : q ∈ puncturedStrip (gluePunctures (fun _ : Bool => ({0} : Finset ℝ)) T)
    · exact (hξ hq).symm ▸ (hread q hq).2.2.1
    · rw [rep_of_notMem _ hq, norm_zero]
      exact hr0.le
  · by_cases hq : q ∈ puncturedStrip (gluePunctures (fun _ : Bool => ({0} : Finset ℝ)) T)
    · rw [map_sub, Pi.sub_apply, hξ hq]
      exact (hread q hq).2.2.2
    · rw [rep_of_notMem _ hq, norm_zero]
      exact hm.le

/-- **Uniqueness.**  When the rectangles of the space inside the glued chart are sections that
solve the glued equation, at every large height at most one of them is spliced there. -/
theorem exists_forall_eq_of_spliced_rectangle (hp : 2 < p) (hp' : p ≠ ⊤)
    (hzero : ∃ m > 0, ∀ ε > 0, ∀ᶠ T in atTop,
      ∀ hN : IsLongNeck (fun _ : Bool => ({0} : Finset ℝ)) T,
      ∃ η : PuncturedSections d (hN.isSpaced fun _ => isSpaced_zero) p,
        (∀ q, ‖rep η q‖ ≤ ε) ∧ (∀ q, ‖rep (gluedSection P hN + η) q‖ ≤ r) ∧
        gluedEquation Φ₁ Φ₂ (K T) T (gluedSection P hN + η) = 0 ∧
        ∀ ζ, gluedEquation Φ₁ Φ₂ (K T) T (gluedSection P hN + ζ) = 0 →
          (∀ q, ‖rep ζ q‖ ≤ m) → ζ = η)
    (hinj : ∀ a a', L a = L a' → ev a = ev a' → a = a')
    (hsec : ∃ T₀ : ℝ, ∀ T > T₀, ∀ (hN : IsLongNeck (fun _ : Bool => ({0} : Finset ℝ)) T) (a : A),
      L a = 2 * T →
      (∀ q ∈ puncturedStrip (gluePunctures (fun _ : Bool => ({0} : Finset ℝ)) T),
        (q, stripForm (ev a) q) ∈ glueTopSet T R W₁ W₂ ∧
          ‖glueTop T Ψ₁ Ψ₂ (q, stripForm (ev a) q)‖ ≤ r) →
      ∃ ξ : PuncturedSections d (hN.isSpaced fun _ => isSpaced_zero) p,
        EqOn (rep ξ) (fun q => glueTop T Ψ₁ Ψ₂ (q, stripForm (ev a) q))
          (puncturedStrip (gluePunctures (fun _ : Bool => ({0} : Finset ℝ)) T)) ∧
        gluedEquation Φ₁ Φ₂ (K T) T ξ = 0) :
    ∃ ε > 0, ∃ T₀ : ℝ, ∀ a a', T₀ < L a → L a = L a' →
      GLUB.IsSplicedAt (fun s t => u₁ (GLUB.stripPointIn s t))
          (fun s t => u₂ (GLUB.stripPointIn s t)) ε 0 (L a)
          (fun s t => ev a (GLUB.stripPointIn s t)) →
      GLUB.IsSplicedAt (fun s t => u₁ (GLUB.stripPointIn s t))
          (fun s t => u₂ (GLUB.stripPointIn s t)) ε 0 (L a)
          (fun s t => ev a' (GLUB.stripPointIn s t)) → a = a' := by
  obtain ⟨m, hm, hz⟩ := hzero
  obtain ⟨e, he, T₂, hT₂⟩ := h.exists_section_of_spliced hr hrad hsol₁ hsol₂ hp hp'
    hm hsec
  obtain ⟨T₃, hT₃⟩ := eventually_atTop.1 ((hz 1 one_pos).and
    (eventually_isLongNeck fun _ : Bool => ({0} : Finset ℝ)))
  refine ⟨e, he, 2 * max T₂ T₃, fun a a' hg hLL ha ha' => ?_⟩
  simp only [mul_max_of_nonneg _ _ (zero_le_two : (0 : ℝ) ≤ 2), max_lt_iff] at hg
  obtain ⟨hg₂, hg₃⟩ := hg
  set T := L a / 2 with hTdef
  have hgT : 2 * T = L a := by rw [hTdef]; ring
  obtain ⟨hex, hN⟩ := hT₃ T (by linarith)
  obtain ⟨η, -, -, -, huniq⟩ := hex hN
  have key : ∀ b, L b = L a → GLUB.IsSplicedAt (fun s t => u₁ (GLUB.stripPointIn s t))
      (fun s t => u₂ (GLUB.stripPointIn s t)) e 0 (L b)
        (fun s t => ev b (GLUB.stripPointIn s t)) →
      ∀ q ∈ puncturedStrip (gluePunctures (fun _ : Bool => ({0} : Finset ℝ)) T),
        glueTop T Φ₁ Φ₂ (q, rep (gluedSection P hN + η) q) = stripForm (ev b) q := by
    intro b hLb hsp q hq
    obtain ⟨ξ, -, hop, hsmall, hξ⟩ := hT₂ T (by linarith) hN b (by rw [hLb, hgT]) hsp
    have hadd : gluedSection P hN + (ξ - gluedSection P hN) = ξ := add_sub_cancel _ _
    rw [← huniq _ (hadd.symm ▸ hop) hsmall, hadd]
    exact hξ q hq
  refine hinj a a' hLL (GLUB.eq_of_forall_stripPointIn fun s t => ?_)
  by_cases hst : (((s : ℝ), t) : ℝ × ℝ) ∈
      puncturedStrip (gluePunctures (fun _ : Bool => ({0} : Finset ℝ)) T)
  · rw [GLUB.apply_stripPointIn, GLUB.apply_stripPointIn, ← key a rfl ha _ hst,
      ← key a' hLL.symm (hLL ▸ ha') _ hst]
  · rw [mem_puncturedStrip_pair] at hst
    simp only [not_and, not_not, hgT] at hst
    rcases eq_or_ne (((s : ℝ), t) : ℝ × ℝ) 0 with h0 | h0
    · obtain ⟨hs, ht⟩ := Prod.ext_iff.1 h0
      simp only [Prod.fst_zero, Prod.snd_zero] at hs ht
      subst ht
      rw [hA₁ a s hs, hA₁ a' s hs]
    · obtain ⟨hs, ht⟩ := Prod.ext_iff.1 (hst ⟨s.2, mem_univ _⟩ h0)
      simp only at hs ht
      subst ht
      rw [hA₂ a s hs, hLL, hA₂ a' s hs]

end IsJoinedPair

end FloerAnalysis
