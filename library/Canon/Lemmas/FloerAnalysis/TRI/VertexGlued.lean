/-
Triangles glued with a disc at the top vertex, centred at the disc.
-/
import Canon.Lemmas.FloerAnalysis.GLUB.BrokenTimes
import Canon.Lemmas.FloerAnalysis.GLUB.Reduction
import Canon.Lemmas.FloerAnalysis.TRI.GlueSections
import Canon.Lemmas.FloerAnalysis.TRI.GluedTriangleClose
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedValues
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRegular

/-!
# A triangle glued with a disc

In joined chart families a triangle and a disc are the zeros of two pieces on punctured strips.
A triangle uniformly near their splice at the time `2T` is a section of the glued family near the
spliced section, and its centre at the time `2T` vanishes exactly when the increment satisfies
the normalisation of the disc.  When every long neck has exactly one small normalised increment
that solves the glued equation, there is for every late time exactly one triangle spliced there
with centred disc.

## Main definitions

* `FloerAnalysis.Punctured.gluedEquation`: the equation in the glued chart family.
* `FloerAnalysis.Punctured.HasGluedZeros`: one small normalised increment at every long neck.

## Main results

* `FloerAnalysis.exists_centre_iff`: the centre is the normalisation of the disc.
* `FloerAnalysis.exists_spliced_of_centre`: existence.
* `FloerAnalysis.exists_forall_eq_of_centre`: uniqueness.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory
open HeegaardFloer (strip realVectors)

noncomputable section

namespace FloerAnalysis

namespace Punctured

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Two maps continuous on the strip without the punctures that agree almost everywhere agree
there. -/
theorem eqOn_puncturedStrip_of_ae {E : Type*} [TopologicalSpace E] [T2Space E] {C : Finset ℝ}
    {f g : ℝ × ℝ → E} (h : f =ᵐ[puncturedMeasure C] g) (hf : ContinuousOn f (puncturedStrip C))
    (hg : ContinuousOn g (puncturedStrip C)) : EqOn f g (puncturedStrip C) := by
  refine Measure.eqOn_of_ae_eq (ae_restrict_of_ae_restrict_of_subset puncturedStrip_subset
    ((restrict_strip_absolutelyContinuous C).ae_le h)) hf hg fun x hx => ?_
  refine closure_mono (interior_maximal interior_strip_subset isOpen_interior) ?_
  exact CR.closure_interior_strip.ge hx.1

/-- A bound of the values almost everywhere bounds the representative. -/
theorem norm_rep_le_of_ae_norm_le {C : Finset ℝ} {hC : IsSpaced C}
    (ξ : PuncturedSections d hC p) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ᵐ x ∂puncturedMeasure C,
      ‖((ξ : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p (puncturedMeasure C)) x).1‖ ≤ c)
    (q : ℝ × ℝ) : ‖rep ξ q‖ ≤ c := by
  by_cases hq : q ∈ puncturedStrip C
  · refine (le_max_left _ _).trans (eqOn_puncturedStrip_of_ae (f := fun a => max ‖rep ξ a‖ c)
      (g := fun _ => c) ?_ ?_ continuousOn_const hq).le
    · filter_upwards [h, rep_ae_eq ξ] with x hx he
      exact max_eq_right (he ▸ hx)
    · exact (continuous_id.max continuous_const).comp_continuousOn (continuousOn_rep ξ).norm
  · rwa [rep_of_notMem ξ hq, norm_zero]

/-- The values of a moved section. -/
theorem rep_shiftSections_ae {C C' : Finset ℝ} {hC : IsSpaced C} {hC' : IsSpaced C'} {χ : ℝ → ℝ}
    {τ : ℝ} (h : IsShiftCut C C' χ τ) (ξ : PuncturedSections d hC p) :
    rep (shiftSections (hC' := hC') h ξ) =ᵐ[puncturedMeasure C']
      fun x => χ x.2 • rep ξ (moveTime τ x) := by
  filter_upwards [rep_ae_eq (shiftSections (hC' := hC') h ξ),
    ae_moveTime (rep_ae_eq ξ) C' τ,
    coeFn_shiftJets h (ξ : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p (puncturedMeasure C))]
    with x h₁ h₂ h₃
  rw [← h₁, coe_shiftSections, h₃, shiftField, jetPull_apply, ← h₂]

variable {C : Bool → Finset ℝ} {hC : ∀ k, IsSpaced (C k)} {G : Bool → Type*}
  [∀ k, NormedAddCommGroup (G k)] [∀ k, NormedSpace ℝ (G k)]
  (P : ∀ k, PuncturedPiece (CR.realSubspace d) (hC k) p (G k))
  (hC₁ : C false = {0}) (hC₂ : C true = ∅)

include hC₁ hC₂ in
/-- A triangle and a disc glue to a triangle. -/
theorem puncturedStrip_glue (T : ℝ) : puncturedStrip (gluePunctures C T) = triangleStrip := by
  rw [gluePunctures, hC₁, hC₂, Finset.image_empty, Finset.union_empty, puncturedStrip_zero]

include hC₂ in
/-- The strip of the disc has no punctures. -/
theorem puncturedStrip_disc : puncturedStrip (C true) = strip := by
  simp [puncturedStrip, hC₂]

include hC₁ hC₂ in
/-- The representative of the spliced section is the spliced map of the representatives. -/
theorem rep_gluedSection {T : ℝ} (hN : IsLongNeck C T) :
    EqOn (rep (gluedSection P hN))
      (fun q => GLUA.preSection T (rep (P false).sol) (rep (P true).sol) (q + (0, -T)))
      triangleStrip := by
  rw [← puncturedStrip_glue hC₁ hC₂ T]
  refine eqOn_puncturedStrip_of_ae ?_ (continuousOn_rep _) ?_
  · filter_upwards [rep_shiftSections_ae (hC' := hN.isSpaced hC) (hN.isShiftCut_splice false)
      (P false).sol, rep_shiftSections_ae (hC' := hN.isSpaced hC) (hN.isShiftCut_splice true)
      (P true).sol] with x h₁ h₂
    rw [gluedSection, Fintype.sum_bool, map_add, Pi.add_apply, h₁, h₂, add_comm]
    have e₁ : x + (0, -T) + (0, T) = moveTime (glueShift T false) x := by
      ext <;> simp [moveTime, glueShift]
    have e₂ : x + (0, -T) + (0, -T) = moveTime (glueShift T true) x := by
      ext
      · simp [moveTime]
      · simp only [moveTime, glueShift, cond_true, Prod.snd_add]; ring
    simp only [GLUA.preSection, e₁, e₂, spliceCut, cond_false, cond_true, Prod.snd_add,
      sub_eq_add_neg]
  · rw [puncturedStrip_glue hC₁ hC₂ T]
    have hc₁ : ContinuousOn (fun q : ℝ × ℝ => rep (P false).sol (q + (0, -T) + (0, T)))
        triangleStrip :=
      (continuousOn_rep _).comp (by fun_prop : Continuous fun q : ℝ × ℝ =>
        q + (0, -T) + (0, T)).continuousOn fun q hq => by
          rw [hC₁, puncturedStrip_zero]
          rwa [show q + (0, -T) + (0, T) = q by ext <;> simp]
    have hc₂ : ContinuousOn (fun q : ℝ × ℝ => rep (P true).sol (q + (0, -T) + (0, -T)))
        triangleStrip :=
      (continuousOn_rep _).comp (by fun_prop : Continuous fun q : ℝ × ℝ =>
        q + (0, -T) + (0, -T)).continuousOn fun q hq => by
          rw [puncturedStrip_disc hC₂]
          exact ⟨by simpa using hq.1.1, mem_univ _⟩
    have hsnd : Continuous fun q : ℝ × ℝ => (q + (0, -T)).2 :=
      continuous_snd.comp (continuous_add_const _)
    exact ContinuousOn.add
      ((GLUA.isCutoff_leftCutoff.contDiff.continuous.comp hsnd).continuousOn.fun_smul hc₁)
      ((GLUA.isCutoff_rightCutoff.contDiff.continuous.comp hsnd).continuousOn.fun_smul hc₂)

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- The equation of a family over the triangle in the chart family glued at the neck length
`T`. -/
def gluedEquation (Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X) (J : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)
    (T : ℝ) {C' : Finset ℝ} {hC' : IsSpaced C'} (ξ : PuncturedSections d hC' p) :
    Lp (Fin d → ℂ) p (puncturedMeasure C') :=
  puncturedMap (triangleLead (glueTop T Φ₁ Φ₂) fun _ : EuclideanSpace ℝ (Fin 0) => J)
    (triangleZero (glueTop T Φ₁ Φ₂) fun _ : EuclideanSpace ℝ (Fin 0) => J) (0, ξ)

/-- At every long neck exactly one increment with small values solves the glued equation with
both normalisations zero, and it tends to zero with the length of the neck. -/
def HasGluedZeros (Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X)
    (J : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) : Prop :=
  ∃ m > 0, ∀ ε > 0, ∀ᶠ T in atTop, ∀ hN : IsLongNeck C T,
    ∃ η : PuncturedSections d (hN.isSpaced hC) p, ‖η‖ ≤ ε ∧
      gluedEquation Φ₁ Φ₂ J T (gluedSection P hN + η) = 0 ∧
      (∀ k, gluedFunctional P hN k η = 0) ∧
      ∀ ζ, gluedEquation Φ₁ Φ₂ J T (gluedSection P hN + ζ) = 0 →
        (∀ k, gluedFunctional P hN k ζ = 0) → (∀ q, ‖rep ζ q‖ ≤ m) → ζ = η

end Punctured

open Punctured

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {X : Type*} [MetricSpace X]
  [ChartedSpace (Fin d → ℂ) X] {Tα Tβ Tγ : Set X} {x y v z : X}
  {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ₁ Ψ₂ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V₁ V₂ : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W₁ W₂ : Set ((ℝ × ℝ) × X)} {ρ R r : ℝ}
  {J : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {C : Bool → Finset ℝ} {hC : ∀ k, IsSpaced (C k)} {G : Bool → Type*}
  [∀ k, NormedAddCommGroup (G k)] [∀ k, NormedSpace ℝ (G k)]
  {P : ∀ k, PuncturedPiece (CR.realSubspace d) (hC k) p (G k)}
  {u₀ D : C(closedBall (0 : ℂ) 1, X)}
  (hJ : IsJoinedTop Tα Tβ Tγ x y v z Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R) (hr : r < ρ)
  (hC₁ : C false = {0}) (hC₂ : C true = ∅) (hrad : ∀ k, (P k).coeff.radius = r)
  (hsol₁ : ∀ q ∈ triangleStrip, stripForm u₀ q = Φ₁ (q, rep (P false).sol q))
  (hsol₂ : ∀ q ∈ strip, stripForm D q = Φ₂ (q, rep (P true).sol q))

include hrad in
/-- The representative of a zero is bounded by half the radius. -/
theorem norm_rep_sol_le (k : Bool) (q : ℝ × ℝ) : ‖rep (P k).sol q‖ ≤ r / 2 := by
  refine norm_rep_le_of_ae_norm_le _ (hrad k ▸ half_pos (P k).coeff.radius_pos).le ?_ q
  filter_upwards [(P k).ae_norm_sol_le, (P k).isStoredJets (P k).sol] with x h₁ h₂
  rw [← h₂.1, ← hrad k]
  exact h₁

include hJ hr hC₁ hC₂ hrad hsol₁ hsol₂ in
/-- The spliced section is bounded by half the radius, and near it sections give maps near the
splice. -/
theorem exists_dist_gluedSection_le (hp : 2 < p) (hp' : p ≠ ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∃ m > 0, ∃ T₀, ∀ T > T₀, ∀ (hN : IsLongNeck C T)
      (η : PuncturedSections d (hN.isSpaced hC) p), (∀ q, ‖rep η q‖ ≤ m) →
      (∀ q, ‖rep (gluedSection P hN + η) q‖ ≤ r) ∧
      ∀ (s : Icc (0 : ℝ) 1) (t : ℝ), (((s : ℝ), t) : ℝ × ℝ) ∈ triangleStrip →
        dist (glueTop T Φ₁ Φ₂ (((s : ℝ), t), rep (gluedSection P hN + η) ((s : ℝ), t)))
          (GLUB.splice (fun s t => u₀ (GLUB.stripPointIn s t))
            (fun s t => D (GLUB.stripPointIn s t)) 0 (2 * T) s t) ≤ ε := by
  have hr0 : 0 < r := hrad false ▸ (P false).coeff.radius_pos
  obtain ⟨m, hm, T₀, hT₀⟩ := hJ.exists_dist_glue_splice_le (r := r / 2) (by linarith)
    (fun q _ => norm_rep_sol_le hrad false q) (fun q _ => norm_rep_sol_le hrad true q)
    (fun δ hδ => (exists_norm_rep_le_of_end hp hp' (P false).sol hδ).imp fun R' h q _ hqR => by
      by_cases hq : q ∈ puncturedStrip (C false)
      · exact h q hq (Or.inl (hqR.trans (le_abs_self _)))
      · rw [rep_of_notMem _ hq, norm_zero]; exact hδ.le)
    (fun δ hδ => (exists_norm_rep_le_of_end hp hp' (P true).sol hδ).imp fun R' h q _ hqR => by
      by_cases hq : q ∈ puncturedStrip (C true)
      · exact h q hq (Or.inl (by linarith [neg_le_abs q.2]))
      · rw [rep_of_notMem _ hq, norm_zero]; exact hδ.le)
    (f₁ := fun s t => u₀ (GLUB.stripPointIn s t)) (f₂ := fun s t => D (GLUB.stripPointIn s t))
    (fun s t hst => (GLUB.apply_stripPointIn u₀ s t).trans (hsol₁ _ hst))
    (fun s t => (GLUB.apply_stripPointIn D s t).trans (hsol₂ _ ⟨s.2, mem_univ _⟩)) hε
  refine ⟨min m (r / 2), lt_min hm (half_pos hr0), T₀, fun T hT hN η hη => ?_⟩
  refine ⟨fun q => ?_, fun s t hst => ?_⟩
  · by_cases hq : q ∈ triangleStrip
    · rw [map_add, Pi.add_apply, rep_gluedSection P hC₁ hC₂ hN hq]
      refine (norm_add_le _ _).trans ?_
      have : ‖GLUA.preSection T (rep (P false).sol) (rep (P true).sol) (q + (0, -T))‖ ≤ r / 2 := by
        rcases le_total (q + (0, -T)).2 0 with h | h
        · exact ((GLUA.norm_preSection_sub_le T _).1 h).1.trans (norm_rep_sol_le hrad false _)
        · exact ((GLUA.norm_preSection_sub_le T _).2 h).1.trans (norm_rep_sol_le hrad true _)
      linarith [(hη q).trans (min_le_right _ _)]
    · rw [rep_of_notMem _ (by rwa [puncturedStrip_glue hC₁ hC₂]), norm_zero]
      exact hr0.le
  · have := (hT₀ T hT (rep η) (fun q _ => (hη q).trans (min_le_left _ _)) s t hst).2
    rwa [map_add, Pi.add_apply, rep_gluedSection P hC₁ hC₂ hN hst]

include hJ hr hC₁ hC₂ hrad hsol₁ hsol₂ in
/-- A map near the splice lies in the glued family, with reading near the spliced section. -/
theorem exists_reading_of_close (hp : 2 < p) (hp' : p ≠ ⊤) {m : ℝ} (hm : 0 < m) :
    ∃ ε > 0, ∃ T₀, ∀ T > T₀, ∀ (hN : IsLongNeck C T) (w : C(closedBall (0 : ℂ) 1, X)),
      (∀ s t, dist (w (GLUB.stripPointIn s t))
        (GLUB.splice (fun s t => u₀ (GLUB.stripPointIn s t))
          (fun s t => D (GLUB.stripPointIn s t)) 0 (2 * T) s t) ≤ ε) →
      ∀ q ∈ triangleStrip, (q, stripForm w q) ∈ glueTopSet T R W₁ W₂ ∧
        glueTop T Φ₁ Φ₂ (q, glueTop T Ψ₁ Ψ₂ (q, stripForm w q)) = stripForm w q ∧
        ‖glueTop T Ψ₁ Ψ₂ (q, stripForm w q)‖ ≤ r ∧
        ‖glueTop T Ψ₁ Ψ₂ (q, stripForm w q) - rep (gluedSection P hN) q‖ ≤ m := by
  have hr0 : 0 < r := hrad false ▸ (P false).coeff.radius_pos
  obtain ⟨ε, hε, T₀, hT₀⟩ := hJ.exists_dist_preSection_le (r := r / 2) (by linarith)
    (fun q _ => norm_rep_sol_le hrad false q) (fun q _ => norm_rep_sol_le hrad true q)
    (fun δ hδ => (exists_norm_rep_le_of_end hp hp' (P false).sol hδ).imp fun R' h q _ hqR => by
      by_cases hq : q ∈ puncturedStrip (C false)
      · exact h q hq (Or.inl (hqR.trans (le_abs_self _)))
      · rw [rep_of_notMem _ hq, norm_zero]; exact hδ.le)
    (fun δ hδ => (exists_norm_rep_le_of_end hp hp' (P true).sol hδ).imp fun R' h q _ hqR => by
      by_cases hq : q ∈ puncturedStrip (C true)
      · exact h q hq (Or.inl (by linarith [neg_le_abs q.2]))
      · rw [rep_of_notMem _ hq, norm_zero]; exact hδ.le)
    (f₁ := fun s t => u₀ (GLUB.stripPointIn s t)) (f₂ := fun s t => D (GLUB.stripPointIn s t))
    (fun s t hst => (GLUB.apply_stripPointIn u₀ s t).trans (hsol₁ _ hst))
    (fun s t => (GLUB.apply_stripPointIn D s t).trans (hsol₂ _ ⟨s.2, mem_univ _⟩))
    (lt_min hm (half_pos hr0))
  refine ⟨ε, hε, T₀, fun T hT hN w hw q hq => ?_⟩
  have hw' : ∀ (s : Icc (0 : ℝ) 1) (t : ℝ), dist (stripForm w ((s : ℝ), t))
      (GLUB.splice (fun s t => u₀ (GLUB.stripPointIn s t))
        (fun s t => D (GLUB.stripPointIn s t)) 0 (2 * T) s t) ≤ ε := fun s t => by
    rw [← GLUB.apply_stripPointIn]; exact hw s t
  obtain ⟨h₁, h₂, h₃⟩ :=
    hT₀ T hT (fun s t => stripForm w ((s : ℝ), t)) (fun s t _ => hw' s t) ⟨q.1, hq.1.1⟩ q.2 hq
  simp only [Prod.mk.eta] at h₁ h₂ h₃
  rw [rep_gluedSection P hC₁ hC₂ hN hq]
  refine ⟨h₁, h₂, ?_, h₃.trans (min_le_left _ _)⟩
  have : ‖GLUA.preSection T (rep (P false).sol) (rep (P true).sol) (q + (0, -T))‖ ≤ r / 2 := by
    rcases le_total (q + (0, -T)).2 0 with h | h
    · exact ((GLUA.norm_preSection_sub_le T _).1 h).1.trans (norm_rep_sol_le hrad false _)
    · exact ((GLUA.norm_preSection_sub_le T _).2 h).1.trans (norm_rep_sol_le hrad true _)
  linarith [norm_le_norm_add_norm_sub' (glueTop T Ψ₁ Ψ₂ (q, stripForm w q))
    (GLUA.preSection T (rep (P false).sol) (rep (P true).sol) (q + (0, -T))),
    h₃.trans (min_le_right m (r / 2))]

variable {A : Type*} {ev : A → C(closedBall (0 : ℂ) 1, X)} {Φc : A → ℝ → ℝ}

include hJ hr hC₁ hC₂ hrad hsol₂ in
/-- **The centre is the normalisation of the disc.**  If the centre is, near the disc, the pairing
of a weight of compact support with the difference of readings, and this pairing is the
normalisation of the disc, then near the splice at `2T` the centre at `2T` vanishes exactly when
the normalisation of the increment does. -/
theorem exists_centre_iff {ψ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] ℝ} {R' ε' : ℝ} (hε' : 0 < ε')
    (hsupp : ∀ q ∉ Ioo (0 : ℝ) 1 ×ˢ Icc (-R') R', ψ q = 0)
    (hid : ∀ (a : A) (b : ℝ) (g : ℝ × ℝ → X),
      (∀ (s : Icc (0 : ℝ) 1) t, g ((s : ℝ), t) = ev a (GLUB.stripPointIn s (t + b))) →
      (∀ (s : Icc (0 : ℝ) 1) t, |t| ≤ R' → dist (g ((s : ℝ), t)) (stripForm D ((s : ℝ), t)) < ε') →
      Φc a b = ∫ q in strip, ψ q (Ψ₂ (q, g q) - Ψ₂ (q, stripForm D q)))
    (hfun : ∀ ξ, (P true).functional ξ = 0 ↔ ∫ q in strip, ψ q (rep ξ q) = 0) :
    ∃ ε > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∀ (hN : IsLongNeck C T) (a : A)
      (ζ : PuncturedSections d (hN.isSpaced hC) p),
      EqOn (rep (gluedSection P hN + ζ)) (fun q => glueTop T Ψ₁ Ψ₂ (q, stripForm (ev a) q))
        triangleStrip →
      (∀ s t, dist (ev a (GLUB.stripPointIn s t))
        (GLUB.splice (fun s t => u₀ (GLUB.stripPointIn s t))
          (fun s t => D (GLUB.stripPointIn s t)) 0 (2 * T) s t) ≤ ε) →
      (Φc a (2 * T) = 0 ↔ gluedFunctional P hN true ζ = 0) := by
  refine ⟨ε' / 2, half_pos hε', max (4 * |R'|) (|R'| + 2), fun T hT hN a ζ hζ hclose => ?_⟩
  obtain ⟨hT₁, hT₂⟩ := max_lt_iff.1 hT
  have hR' := le_abs_self R'
  have hpos : 0 < T := hN.pos
  have hfar : ∀ t, |t| ≤ R' → T < t + 2 * T ∧ 2 ≤ t + T := fun t ht => by
    constructor <;> linarith [(abs_le.1 ht).1]
  rw [hid a (2 * T) (fun q => stripForm (ev a) (q + (0, 2 * T)))
    (fun s t => by rw [GLUB.apply_stripPointIn]; simp) (fun s t ht => ?_),
    gluedFunctional, ContinuousLinearMap.comp_apply, hfun]
  · refine iff_of_eq (congrArg (fun c : ℝ => c = 0) (integral_congr_ae ?_))
    filter_upwards [(restrict_strip_absolutelyContinuous (C true)).ae_le
      (rep_shiftSections_ae (hC' := hC true) (hN.isShiftCut_res true) ζ),
      ae_restrict_mem CR.measurableSet_strip] with q hq hqs
    by_cases hw : q ∈ Ioo (0 : ℝ) 1 ×ˢ Icc (-R') R'
    · congr 1
      have ht : |q.2| ≤ R' := abs_le.2 hw.2
      set q' : ℝ × ℝ := q + (0, 2 * T) with hq'
      have hq's : q' ∈ triangleStrip :=
        ⟨⟨by simpa [hq'] using hqs.1, mem_univ _⟩, fun h => by
          have h2 := congrArg Prod.snd (mem_singleton_iff.1 h)
          simp [hq'] at h2
          linarith [(hfar _ ht).1]⟩
      have hback : q' + (0, -(2 * T)) = q := by ext <;> simp [hq']
      have hback' : q' + (0, -T) + (0, -T) = q := by
        ext
        · simp [hq']
        · simp only [hq', Prod.snd_add]; ring
      have hΨ : glueTop T Ψ₁ Ψ₂ (q', stripForm (ev a) q') = Ψ₂ (q, stripForm (ev a) q') := by
        rw [glueTop_of_lt (show T < (q', stripForm (ev a) q').1.2 by
          simpa [hq'] using (hfar _ ht).1), hback]
      have hsplice : rep (gluedSection P hN) q' = rep (P true).sol q := by
        rw [rep_gluedSection P hC₁ hC₂ hN hq's]
        have h2 : 2 ≤ (q' + (0, -T)).2 := by
          simp only [hq', Prod.snd_add]; linarith [(hfar _ ht).2]
        have h := ((GLUA.norm_preSection_sub_le (ξ₁ := rep (P false).sol)
          (ξ₂ := rep (P true).sol) T (q' + (0, -T))).2 (by linarith)).2
        rw [if_pos h2, norm_le_zero_iff, sub_eq_zero, hback'] at h
        exact h
      have hD : Ψ₂ (q, stripForm D q) = rep (P true).sol q := by
        rw [hsol₂ q hqs]
        exact (hJ.snd.left_inv (q, _) (hJ.snd.subset_source
          ⟨hqs, mem_ball_zero_iff.2 ((norm_rep_sol_le hrad true q).trans_lt (by
            linarith [hrad true ▸ (P true).coeff.radius_pos]))⟩)).2
      have hpart : partCut T true (q.2 + glueShift T true) = 1 := by
        simpa using (cuts_eq_of_abs_le hN.four_le (w := |q.2|) (j := true) (by linarith)
          (by simp) true).2.2.1
      have hm : moveTime (-glueShift T true) q = q' := by
        ext <;> simp [moveTime, glueShift, hq']
      have hsum : Ψ₂ (q, stripForm (ev a) q') = rep (P true).sol q + rep ζ q' := by
        rw [← hΨ, ← hsplice, ← Pi.add_apply, ← map_add]
        exact (hζ hq's).symm
      rw [hq, hpart, one_smul, hm, hsum, hD, add_sub_cancel_left]
    · simp [hsupp q hw]
  · have h := hclose s (t + 2 * T)
    have h2 : ¬ t + 2 * T ≤ (0 + 2 * T) / 2 := by linarith [(hfar t ht).1]
    simp only [GLUB.splice, if_neg h2, add_sub_cancel_right] at h
    rw [GLUB.apply_stripPointIn, GLUB.apply_stripPointIn] at h
    simp only [Prod.mk_add_mk, add_zero]
    linarith

include hJ hr hC₁ hC₂ hrad hsol₁ hsol₂ in
/-- **Existence.**  When small sections that solve the glued equation are triangles of the space,
there is for every late time a triangle spliced there whose centre at that time vanishes. -/
theorem exists_spliced_of_centre (hp : 2 < p) (hp' : p ≠ ⊤)
    (hu₀ : IsWhitneyTriangle Tα Tβ Tγ x y v u₀) (hglue : HasGluedZeros P Φ₁ Φ₂ J)
    (hA : ∀ a, IsWhitneyTriangle Tα Tβ Tγ x y z (ev a))
    (htri : ∃ e > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∀ (hN : IsLongNeck C T)
      (ξ : PuncturedSections d (hN.isSpaced hC) p), (∀ q, ‖rep ξ q‖ ≤ r) →
      gluedEquation Φ₁ Φ₂ J T ξ = 0 →
      (∀ (s : Icc (0 : ℝ) 1) (t : ℝ), (((s : ℝ), t) : ℝ × ℝ) ∈ triangleStrip →
        dist (glueTop T Φ₁ Φ₂ (((s : ℝ), t), rep ξ ((s : ℝ), t)))
          (GLUB.splice (fun s t => u₀ (GLUB.stripPointIn s t))
            (fun s t => D (GLUB.stripPointIn s t)) 0 (2 * T) s t) ≤ e) →
      ∃ a, ∀ q ∈ triangleStrip, stripForm (ev a) q = glueTop T Φ₁ Φ₂ (q, rep ξ q))
    (hcen : ∃ e > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∀ (hN : IsLongNeck C T) (a : A)
      (ζ : PuncturedSections d (hN.isSpaced hC) p),
      EqOn (rep (gluedSection P hN + ζ)) (fun q => glueTop T Ψ₁ Ψ₂ (q, stripForm (ev a) q))
        triangleStrip →
      (∀ s t, dist (ev a (GLUB.stripPointIn s t))
        (GLUB.splice (fun s t => u₀ (GLUB.stripPointIn s t))
          (fun s t => D (GLUB.stripPointIn s t)) 0 (2 * T) s t) ≤ e) →
      (Φc a (2 * T) = 0 ↔ gluedFunctional P hN true ζ = 0)) :
    ∀ ε > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∃ a,
      GLUB.IsSplicedAt (fun s t => u₀ (GLUB.stripPointIn s t))
        (fun s t => D (GLUB.stripPointIn s t)) ε 0 T (fun s t => ev a (GLUB.stripPointIn s t)) ∧
      Φc a T = 0 := by
  intro ε hε
  obtain ⟨e₁, he₁, T₁, hT₁⟩ := htri
  obtain ⟨e₂, he₂, T₂, hT₂⟩ := hcen
  set e := min ε (min e₁ e₂)
  have he : 0 < e := lt_min hε (lt_min he₁ he₂)
  obtain ⟨m, hm, T₃, hT₃⟩ :=
    exists_dist_gluedSection_le hJ hr hC₁ hC₂ hrad hsol₁ hsol₂ hp hp' he
  obtain ⟨K, hK, hKb⟩ := exists_norm_rep_le (d := d) (hC := isSpaced_zero) hp hp'
  have hKb' : ∀ {C' : Finset ℝ} {h : IsSpaced C'}, C' = {0} →
      ∀ (ξ : PuncturedSections d h p) q, ‖rep ξ q‖ ≤ K * ‖ξ‖ := by
    rintro C' h rfl
    exact hKb
  obtain ⟨mz, -, hz⟩ := hglue
  obtain ⟨T₄, hT₄⟩ := eventually_atTop.1 ((hz (m / (K + 1)) (by positivity)).and
    ((eventually_isLongNeck C).and (eventually_ge_atTop (R + 1))))
  refine ⟨2 * max (max T₁ T₂) (max (max T₃ T₄) ε⁻¹), fun T hT => ?_⟩
  have hinv := inv_pos.2 hε
  simp only [gt_iff_lt, mul_max_of_nonneg _ _ (zero_le_two : (0 : ℝ) ≤ 2), max_lt_iff] at hT
  obtain ⟨⟨hT₁', hT₂'⟩, ⟨hT₃', hT₄'⟩, hTε⟩ := hT
  obtain ⟨hex, hN, hTR⟩ := hT₄ (T / 2) (by linarith)
  obtain ⟨η, hη, hop, hl, -⟩ := hex hN
  have hηm : ∀ q, ‖rep η q‖ ≤ m := fun q => by
    refine (hKb' (by simp [gluePunctures, hC₁, hC₂]) η q).trans
      ((mul_le_mul_of_nonneg_left hη hK).trans ?_)
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨hball, hd⟩ := hT₃ (T / 2) (by linarith) hN η hηm
  obtain ⟨a, ha⟩ := hT₁ (T / 2) (by linarith) hN _ hball hop fun s t hst =>
    (hd s t hst).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hclose : ∀ s t, dist (ev a (GLUB.stripPointIn s t))
      (GLUB.splice (fun s t => u₀ (GLUB.stripPointIn s t))
        (fun s t => D (GLUB.stripPointIn s t)) 0 (2 * (T / 2)) s t) ≤ e := fun s t => by
    by_cases hst : (((s : ℝ), t) : ℝ × ℝ) ∈ triangleStrip
    · rw [GLUB.apply_stripPointIn, ha _ hst]
      exact hd s t hst
    · have h0 : (((s : ℝ), t) : ℝ × ℝ) = 0 := by
        by_contra h
        exact hst ⟨⟨s.2, mem_univ _⟩, h⟩
      obtain ⟨hs0, ht0⟩ := Prod.ext_iff.1 h0
      simp only [Prod.fst_zero, Prod.snd_zero] at hs0 ht0
      have hm1 : (GLUB.stripPointIn s t : ℂ) = -1 := by
        simp [GLUB.stripPointIn, StripPath.stripPoint, StripPath.stripPair, hs0, ht0,
          stripMap_zero_eq]
      simp only [GLUB.splice, zero_add, sub_zero]
      rw [if_pos (by rw [ht0]; linarith [hN.pos]), (hA a).2.1 _ hm1, hu₀.2.1 _ hm1, dist_self]
      exact he.le
  have hrep : EqOn (rep (gluedSection P hN + η))
      (fun q => glueTop (T / 2) Ψ₁ Ψ₂ (q, stripForm (ev a) q)) triangleStrip := fun q hq => by
    have h := hJ.isTriangleChart_glue hTR
    show _ = glueTop (T / 2) Ψ₁ Ψ₂ (q, stripForm (ev a) q)
    rw [ha q hq]
    exact (h.left_inv (q, _) (h.subset_source
      ⟨hq, mem_ball_zero_iff.2 ((hball q).trans_lt hr)⟩)).2.symm
  have hΦ := (hT₂ (T / 2) (by linarith) hN a η hrep fun s t => (hclose s t).trans
    ((min_le_right _ _).trans (min_le_right _ _))).2 (hl true)
  rw [show 2 * (T / 2) = T by ring] at hΦ hclose
  exact ⟨a, ⟨by linarith, fun s t => (hclose s t).trans (min_le_left _ _)⟩, hΦ⟩

include hJ hr hC₁ hC₂ hrad hsol₁ hsol₂ in
/-- **Uniqueness.**  When the triangles of the space inside the glued family are sections that
solve the glued equation, at every late time at most one of them is spliced there with vanishing
centre. -/
theorem exists_forall_eq_of_centre (hp : 2 < p) (hp' : p ≠ ⊤) [Subsingleton (G false)]
    (hglue : HasGluedZeros P Φ₁ Φ₂ J) (hev : Function.Injective ev)
    (hA : ∀ a, IsWhitneyTriangle Tα Tβ Tγ x y z (ev a))
    (hsec : ∃ T₀ : ℝ, ∀ T > T₀, ∀ (hN : IsLongNeck C T) (a : A),
      (∀ q ∈ triangleStrip, (q, stripForm (ev a) q) ∈ glueTopSet T R W₁ W₂ ∧
        ‖glueTop T Ψ₁ Ψ₂ (q, stripForm (ev a) q)‖ ≤ r) →
      ∃ ξ : PuncturedSections d (hN.isSpaced hC) p,
        EqOn (rep ξ) (fun q => glueTop T Ψ₁ Ψ₂ (q, stripForm (ev a) q)) triangleStrip ∧
        gluedEquation Φ₁ Φ₂ J T ξ = 0)
    (hcen : ∃ e > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∀ (hN : IsLongNeck C T) (a : A)
      (ζ : PuncturedSections d (hN.isSpaced hC) p),
      EqOn (rep (gluedSection P hN + ζ)) (fun q => glueTop T Ψ₁ Ψ₂ (q, stripForm (ev a) q))
        triangleStrip →
      (∀ s t, dist (ev a (GLUB.stripPointIn s t))
        (GLUB.splice (fun s t => u₀ (GLUB.stripPointIn s t))
          (fun s t => D (GLUB.stripPointIn s t)) 0 (2 * T) s t) ≤ e) →
      (Φc a (2 * T) = 0 ↔ gluedFunctional P hN true ζ = 0)) :
    ∃ ε > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∀ a a',
      GLUB.IsSplicedAt (fun s t => u₀ (GLUB.stripPointIn s t))
          (fun s t => D (GLUB.stripPointIn s t)) ε 0 T (fun s t => ev a (GLUB.stripPointIn s t)) →
        Φc a T = 0 →
      GLUB.IsSplicedAt (fun s t => u₀ (GLUB.stripPointIn s t))
          (fun s t => D (GLUB.stripPointIn s t)) ε 0 T (fun s t => ev a' (GLUB.stripPointIn s t)) →
        Φc a' T = 0 → a = a' := by
  obtain ⟨T₁, hT₁⟩ := hsec
  obtain ⟨e₂, he₂, T₂, hT₂⟩ := hcen
  obtain ⟨m, hm, hz⟩ := hglue
  obtain ⟨e₃, he₃, T₃, hT₃⟩ :=
    exists_reading_of_close hJ hr hC₁ hC₂ hrad hsol₁ hsol₂ hp hp' hm
  obtain ⟨T₄, hT₄⟩ := eventually_atTop.1 ((hz 1 one_pos).and (eventually_isLongNeck C))
  refine ⟨min e₂ e₃, lt_min he₂ he₃, 2 * max (max T₁ T₂) (max T₃ T₄),
    fun T hT a a' ha h0 ha' h0' => ?_⟩
  simp only [gt_iff_lt, mul_max_of_nonneg _ _ (zero_le_two : (0 : ℝ) ≤ 2), max_lt_iff] at hT
  obtain ⟨⟨hT₁', hT₂'⟩, hT₃', hT₄'⟩ := hT
  obtain ⟨hex, hN⟩ := hT₄ (T / 2) (by linarith)
  obtain ⟨η, -, -, -, huniq⟩ := hex hN
  have hTT : 2 * (T / 2) = T := by ring
  have key : ∀ w, GLUB.IsSplicedAt (fun s t => u₀ (GLUB.stripPointIn s t))
      (fun s t => D (GLUB.stripPointIn s t)) (min e₂ e₃) 0 T
        (fun s t => ev w (GLUB.stripPointIn s t)) → Φc w T = 0 →
      ∀ q ∈ triangleStrip,
        glueTop (T / 2) Φ₁ Φ₂ (q, rep (gluedSection P hN + η) q) = stripForm (ev w) q := by
    intro w hw hw0
    rw [← hTT] at hw hw0
    have hread := hT₃ (T / 2) (by linarith) hN (ev w) fun s t =>
      (hw.2 s t).trans (min_le_right _ _)
    obtain ⟨ξ, hξ, hop⟩ :=
      hT₁ (T / 2) (by linarith) hN w fun q hq => ⟨(hread q hq).1, (hread q hq).2.2.1⟩
    have hadd : gluedSection P hN + (ξ - gluedSection P hN) = ξ := add_sub_cancel _ _
    have hl : ∀ k, gluedFunctional P hN k (ξ - gluedSection P hN) = 0 := fun k => by
      cases k
      · exact Subsingleton.elim _ _
      · exact (hT₂ (T / 2) (by linarith) hN w _ (hadd.symm ▸ hξ) fun s t =>
          (hw.2 s t).trans (min_le_left _ _)).1 hw0
    have hsmall : ∀ q, ‖rep (ξ - gluedSection P hN) q‖ ≤ m := fun q => by
      by_cases hq : q ∈ triangleStrip
      · rw [map_sub, Pi.sub_apply, hξ hq]
        exact (hread q hq).2.2.2
      · rw [rep_of_notMem _ (by rwa [puncturedStrip_glue hC₁ hC₂]), norm_zero]
        exact hm.le
    intro q hq
    rw [← huniq _ (hadd.symm ▸ hop) hl hsmall, hadd, hξ hq]
    exact (hread q hq).2.1
  refine hev (GLUB.eq_of_forall_stripPointIn fun s t => ?_)
  by_cases hst : (((s : ℝ), t) : ℝ × ℝ) ∈ triangleStrip
  · rw [GLUB.apply_stripPointIn, GLUB.apply_stripPointIn, ← key a ha h0 _ hst,
      ← key a' ha' h0' _ hst]
  · have h : (((s : ℝ), t) : ℝ × ℝ) = 0 := by
      by_contra h
      exact hst ⟨⟨s.2, mem_univ _⟩, h⟩
    obtain ⟨hs0, ht0⟩ := Prod.ext_iff.1 h
    simp only [Prod.fst_zero, Prod.snd_zero] at hs0 ht0
    have hm1 : (GLUB.stripPointIn s t : ℂ) = -1 := by
      simp [GLUB.stripPointIn, StripPath.stripPoint, StripPath.stripPair, hs0, ht0,
        stripMap_zero_eq]
    rw [(hA a).2.1 _ hm1, (hA a').2.1 _ hm1]

end FloerAnalysis
