/-
Sections, recentring and joining of chart families along discs.
-/
import Canon.Lemmas.FloerAnalysis.GLUA.DiscCoordinates
import Canon.Lemmas.FloerAnalysis.GLUB.ChartTranslation
import Canon.Lemmas.FloerAnalysis.GLUB.GluedChart
import Canon.Lemmas.FloerAnalysis.REG.StripDisc
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Discs as sections of chart families made from coordinates

Coordinates along a strip map that are static at the ends become, after recentring by a smooth
field that is real on the edges and vanishes at the ends, a chart family in which the map has
values close to zero; a disc with exponential ends in such a family is a section.  Two families
that are at a common end the same linear images of one chart are joined there.

## Main results

* `FloerAnalysis.GLUA.exists_recentering`: the recentring field.
* `FloerAnalysis.GLUA.exists_isSectionOf`: the section of a disc.
* `FloerAnalysis.GLUA.IsDiscCoordinates.reflect`: coordinates of the reversed strip map.
* `FloerAnalysis.GLUA.agreeBeyond_of_eq`: agreement at the common end.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric
open HeegaardFloer (strip realVectors IsWhitneyDisk)

noncomputable section

namespace FloerAnalysis.GLUA

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

omit [ChartedSpace (Fin d → ℂ) X] in
/-- Coordinates independent of the time beyond `R` and zero at `y` there are small along a map
with limit `y`. -/
theorem exists_small_of_static {F : (ℝ × ℝ) × X → Fin d → ℂ} {O : Set ((ℝ × ℝ) × X)}
    {g : ℝ × ℝ → X} {y : X} {R : ℝ} (hO : IsOpen O) (hF : ContinuousOn F O)
    (hgO : ∀ p ∈ strip, (p, g p) ∈ O)
    (hstatic : ∀ (p : ℝ × ℝ) (z : X) (t : ℝ), R < p.2 → R < t → (p, z) ∈ O →
      ((p.1, t), z) ∈ O ∧ F (p, z) = F ((p.1, t), z))
    (hzero : ∀ p ∈ strip, R < p.2 → (p, y) ∈ O ∧ F (p, y) = 0)
    (hy : ∀ U ∈ 𝓝 y, ∃ R', ∀ p ∈ strip, R' ≤ p.2 → g p ∈ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ R', ∀ p ∈ strip, R' ≤ p.2 → ‖F (p, g p)‖ < ε := by
  have hev : ∀ᶠ z in 𝓝 y, ∀ s ∈ Icc (0 : ℝ) 1, ‖F ((s, R + 1), z)‖ < ε := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually
      (P := fun z s => ‖F ((s, R + 1), z)‖ < ε) fun s hs => ?_
    obtain ⟨hm, h0⟩ := hzero (s, R + 1) ⟨hs, mem_univ _⟩ (lt_add_one R)
    have hc : ContinuousAt (fun w : X × ℝ => ‖F ((w.2, R + 1), w.1)‖) (y, s) :=
      ((hF.continuousAt (hO.mem_nhds hm)).comp (x := (y, s))
        (f := fun w : X × ℝ => ((w.2, R + 1), w.1)) (by fun_prop)).norm
    exact hc.eventually (eventually_lt_nhds (by simpa [h0] using hε))
  obtain ⟨R', hR'⟩ := hy _ hev
  refine ⟨max R' (R + 1), fun p hp hpR => ?_⟩
  rw [(hstatic p (g p) (R + 1) ((lt_add_one R).trans_le ((le_max_right _ _).trans hpR))
    (lt_add_one R) (hgO p hp)).2]
  exact hR' p hp ((le_max_left _ _).trans hpR) p.1 hp.1

/-- **Recentring.** Coordinates along a map with static ends are, up to an arbitrarily small
error, a smooth field on the plane that is real on the edges and vanishes beyond any large
time. -/
theorem exists_recentering [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {F : (ℝ × ℝ) × X → Fin d → ℂ}
    {O : Set ((ℝ × ℝ) × X)} {g : ℝ × ℝ → X} {x y : X} {R : ℝ} (hO : IsOpen O)
    (hF : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞ F O)
    (hg : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ g strip)
    (hgO : ∀ p ∈ strip, (p, g p) ∈ O)
    (hedge : ∀ t : ℝ, F ((0, t), g (0, t)) ∈ realVectors d ∧ F ((1, t), g (1, t)) ∈ realVectors d)
    (hpos : ∀ (p : ℝ × ℝ) (z : X) (t : ℝ), R < p.2 → R < t → (p, z) ∈ O →
      ((p.1, t), z) ∈ O ∧ F (p, z) = F ((p.1, t), z))
    (hneg : ∀ (p : ℝ × ℝ) (z : X) (t : ℝ), p.2 < -R → t < -R → (p, z) ∈ O →
      ((p.1, t), z) ∈ O ∧ F (p, z) = F ((p.1, t), z))
    (hy : ∀ p ∈ strip, R < p.2 → (p, y) ∈ O ∧ F (p, y) = 0)
    (hx : ∀ p ∈ strip, p.2 < -R → (p, x) ∈ O ∧ F (p, x) = 0)
    (hgy : ∀ U ∈ 𝓝 y, ∃ R', ∀ p ∈ strip, R' ≤ p.2 → g p ∈ U)
    (hgx : ∀ U ∈ 𝓝 x, ∃ R', ∀ p ∈ strip, p.2 ≤ -R' → g p ∈ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ R₀ > R, ∀ R₁ > R₀, ∃ η : ℝ × ℝ → Fin d → ℂ, ContDiff ℝ ∞ η ∧
      (∀ t : ℝ, η (0, t) ∈ realVectors d ∧ η (1, t) ∈ realVectors d) ∧
      (∀ p : ℝ × ℝ, R₁ ≤ |p.2| → η p = 0) ∧
      ∀ p ∈ strip, ‖η p - F (p, g p)‖ < ε := by
  obtain ⟨a, ha⟩ := exists_small_of_static hO hF.continuousOn hgO hpos hy hgy hε
  have hr : ∀ p ∈ strip, (p.1, -p.2) ∈ strip := fun p hp => ⟨hp.1, mem_univ _⟩
  obtain ⟨b, hb⟩ := exists_small_of_static (F := fun q => F ((q.1.1, -q.1.2), q.2))
    (O := (fun q : (ℝ × ℝ) × X => ((q.1.1, -q.1.2), q.2)) ⁻¹' O)
    (g := fun p => g (p.1, -p.2)) (y := x) (R := R) (hO.preimage (by fun_prop))
    (hF.continuousOn.comp (by fun_prop) fun q hq => hq) (fun p hp => hgO _ (hr p hp))
    (fun p z t hp ht h => hneg (p.1, -p.2) z (-t) (neg_lt_neg hp) (neg_lt_neg ht) h)
    (fun p hp hpR => hx _ (hr p hp) (neg_lt_neg hpR))
    (fun U hU => by
      obtain ⟨R', hR'⟩ := hgx U hU
      exact ⟨R', fun p hp hpR => hR' _ (hr p hp) (neg_le_neg hpR)⟩) hε
  have hh : ContDiffOn ℝ ∞ (fun p => F (p, g p)) strip :=
    contMDiffOn_iff_contDiffOn.1 (hF.comp (contMDiffOn_id.prodMk hg) hgO)
  obtain ⟨h, hhs, hheq⟩ := TR.exists_extension_strip hh
  set R₀ := max (max a b) (max R 0) + 1
  have hR : R < R₀ ∧ a < R₀ ∧ b < R₀ ∧ 0 < R₀ := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      linarith [le_max_left a b, le_max_right a b, le_max_left R 0, le_max_right R 0,
        le_max_left (max a b) (max R 0), le_max_right (max a b) (max R 0)]
  refine ⟨R₀, hR.1, fun R₁ hR₁ => ?_⟩
  let β : ContDiffBump (0 : ℝ) := ⟨R₀, R₁, hR.2.2.2, hR₁⟩
  refine ⟨fun p => β p.2 • h p, (β.contDiff.comp contDiff_snd).smul hhs, fun t => ⟨?_, ?_⟩,
    fun p hp => ?_, fun p hp => ?_⟩
  · intro k
    have := (hedge t).1 k
    simp [(hheq (0, t) ⟨left_mem_Icc.2 zero_le_one, mem_univ _⟩).1, this]
  · intro k
    have := (hedge t).2 k
    simp [(hheq (1, t) ⟨right_mem_Icc.2 zero_le_one, mem_univ _⟩).1, this]
  · simp [β.zero_of_le_dist (show R₁ ≤ dist p.2 0 by simpa [Real.dist_eq] using hp)]
  · simp only [(hheq p hp).1]
    rcases le_or_gt |p.2| R₀ with h0 | h0
    · rw [β.one_of_mem_closedBall (mem_closedBall_zero_iff.2 (by simpa using h0)), one_smul,
        sub_self, norm_zero]
      exact hε
    · rw [show β p.2 • F (p, g p) - F (p, g p) = (β p.2 - 1) • F (p, g p) by
        rw [sub_smul, one_smul], norm_smul]
      refine lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ?_) ?_
      · rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith [β.nonneg' p.2, β.le_one (x := p.2)]
      · rcases lt_abs.1 h0 with h1 | h1
        · exact ha p hp (by linarith)
        · simpa using hb (p.1, -p.2) (hr p hp) (by simp only; linarith)

/-- Coordinates along a map give coordinates along the map with the time reversed. -/
theorem IsDiscCoordinates.reflect [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {x y : X}
    {g : ℝ × ℝ → X} {F : (ℝ × ℝ) × X → Fin d → ℂ} {O : Set ((ℝ × ℝ) × X)} {R : ℝ}
    (h : IsDiscCoordinates Tα Tβ x y g F O R) :
    IsDiscCoordinates Tα Tβ y x (fun p => g (p.1, -p.2))
      (fun q => F ((q.1.1, -q.1.2), q.2)) ((fun q => ((q.1.1, -q.1.2), q.2)) ⁻¹' O) R := by
  have hr : ∀ p ∈ strip, (p.1, -p.2) ∈ strip := fun p hp => ⟨hp.1, mem_univ _⟩
  refine ⟨h.time_nonneg, h.isOpen.preimage (by fun_prop), h.contMDiffOn.comp
    ((((contDiff_fst.prodMk contDiff_snd.neg).contMDiff).comp contMDiff_fst).prodMk
      contMDiff_snd).contMDiffOn fun q hq => hq,
    fun p z t hp ht hm => h.static_neg (p.1, -p.2) z (-t) (neg_lt_neg hp) (neg_lt_neg ht) hm,
    fun p z t hp ht hm => h.static_pos (p.1, -p.2) z (-t) (show R < -p.2 by linarith)
      (show R < -t by linarith) hm,
    fun p hp => h.graph _ (hr p hp), fun p hp hR => h.end_neg _ (hr p hp) (neg_lt_neg hR),
    fun p hp hR => h.end_pos _ (hr p hp) (show R < -p.2 by linarith),
    fun t z => h.edge_zero (-t) z, fun t z => h.edge_one (-t) z,
    fun p hR => h.zero_neg _ (neg_lt_neg hR), fun p hR => h.zero_pos _ (show R < -p.2 by linarith)⟩

section Section

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {x y : X}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}

/-- A disc with exponential ends whose coordinates in a chart family have norm at most `r < ρ` is
a section of the family. -/
theorem exists_isSectionOf {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (h : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) {u : C(closedBall (0 : ℂ) 1, X)}
    (hu : IsWhitneyDisk Tα Tβ x y u)
    (hsm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ (stripForm u) strip)
    (hends : HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) u x y) {r : ℝ} (hr : r < ρ)
    (hnear : ∀ q ∈ strip, (q, stripForm u q) ∈ W ∧ ‖Ψ (q, stripForm u q)‖ ≤ r) :
    ∃ ξ : TR.StripSections d p, TR.IsSectionOf Φ ρ ξ u ∧
      EqOn (CR.rep ξ) (fun q => Ψ (q, stripForm u q)) strip := by
  set f : ℝ × ℝ → Fin d → ℂ := fun q => Ψ (q, stripForm u q)
  have hdec := GLUB.hasDecayingJet_chart_section h hsm (fun q hq => (hnear q hq).1) hends.1 hends.2
  have hfc : ContinuousOn f strip := hdec.1.continuousOn
  have hedge : ∀ t : ℝ, f (0, t) ∈ CR.realSubspace d ∧ f (1, t) ∈ CR.realSubspace d := fun t => by
    have h0 : ((0 : ℝ), t) ∈ strip := ⟨by simp, mem_univ _⟩
    have h1 : ((1 : ℝ), t) ∈ strip := ⟨by simp, mem_univ _⟩
    exact ⟨(h.edge_zero t _ (mem_ball_zero_iff.2 ((hnear _ h0).2.trans_lt hr))).1
        ((h.right_inv _ (hnear _ h0).1).2.symm ▸ StripDisc.stripForm_mem_of_zero hu t),
      (h.edge_one t _ (mem_ball_zero_iff.2 ((hnear _ h1).2.trans_lt hr))).1
        ((h.right_inv _ (hnear _ h1).1).2.symm ▸ StripDisc.stripForm_mem_of_one hu t)⟩
  obtain ⟨ξ, hξ⟩ := GLUB.exists_section_of_hasDecayingJet (p := p)
    (F₀ := fun _ => CR.realSubspace d) (F₁ := fun _ => CR.realSubspace d) hdec hedge
  have hrep : EqOn (CR.rep ξ) f strip :=
    CR.rep_eqOn ξ hfc (hξ.mono fun q hq => congrArg Prod.fst hq)
  refine ⟨ξ, ⟨⟨max r 0, max_lt hr h.radius_pos, fun q => ?_⟩, fun q hq => ?_⟩, hrep⟩
  · by_cases hq : q ∈ strip
    · rw [hrep hq]
      exact (hnear q hq).2.trans (le_max_left _ _)
    · simp [CR.rep_of_notMem ξ hq]
  · rw [hrep hq]
    exact ((h.right_inv _ (hnear q hq).1).2).symm

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- Two chart families whose sources are the same band times the same ball and whose inverses
are, beyond `R` at the common end, linear images of one chart by injective maps, are the same
there. -/
theorem agreeBeyond_of_eq {z : X} {Φ' : (ℝ × ℝ) × (Fin d → ℂ) → X}
    {Ψ' : (ℝ × ℝ) × X → Fin d → ℂ} {W' : Set ((ℝ × ℝ) × X)} {I : Set ℝ}
    (h : TR.IsDiscChart Tα Tβ x y Φ Ψ ((I ×ˢ univ) ×ˢ ball 0 ρ) W ρ R)
    (h' : TR.IsDiscChart Tα Tβ y z Φ' Ψ' ((I ×ˢ univ) ×ˢ ball 0 ρ) W' ρ R)
    {e : OpenPartialHomeomorph X (Fin d → ℂ)} {A : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hA : ∀ s ∈ I, Function.Injective (A s))
    (hΨ : ∀ q ∈ W, R < q.1.2 → q.2 ∈ e.source ∧ Ψ q = A q.1.1 (e q.2))
    (hΨ' : ∀ q ∈ W', q.1.2 < -R → q.2 ∈ e.source ∧ Ψ' q = A q.1.1 (e q.2)) :
    GLUB.AgreeBeyond R Φ Φ' ((I ×ˢ univ) ×ˢ ball 0 ρ) ((I ×ˢ univ) ×ˢ ball 0 ρ) := by
  intro s t t' v ht ht'
  refine ⟨by simp, fun hm => ?_⟩
  obtain ⟨⟨hs, -⟩, hv⟩ := hm
  obtain ⟨hW, hinv⟩ := h.left_inv ((s, t), v) ⟨⟨hs, mem_univ _⟩, hv⟩
  obtain ⟨hW', hinv'⟩ := h'.left_inv ((s, t'), v) ⟨⟨hs, mem_univ _⟩, hv⟩
  obtain ⟨he, hval⟩ := hΨ _ hW ht
  obtain ⟨he', hval'⟩ := hΨ' _ hW' ht'
  exact e.injOn he he' (hA s hs ((hval.symm.trans hinv).trans (hval'.symm.trans hinv').symm))

end Section

end FloerAnalysis.GLUA
