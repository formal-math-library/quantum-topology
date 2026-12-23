/-
The representatives along a segment of sections of a triangle.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Family.ChartEnds

/-!
# Representatives along a segment of sections

Small sections of a chart family along a triangle that decay at the three ends form a convex set.
Along a segment of them the representatives vary continuously, uniformly up to the three ends,
when those of the zero section settle there: late at each end the map, the frame, the structure
and the potential are close to those of the zero section, uniformly along the segment.

## Main results

* `FarFloer.Signs.segment_mem_triangleSections`: the segments.
* `FarFloer.Signs.isContinuousTriangleFamily_segment`: the families.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter HeegaardFloer FloerAnalysis
open FarFloer.ContactIndependence (frameStructure cornerRep cornerPoint triangleSections
  triangleTargets IsContinuousTriangleFamily HasUniformStructure)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {ρ r : ℝ} {f₀ f₁ : ℝ × ℝ → Fin d → ℂ}

/-- A segment of small decaying sections consists of such sections. -/
theorem segment_mem_triangleSections (hf₀ : f₀ ∈ triangleSections d)
    (hf₁ : f₁ ∈ triangleSections d) (h₀ : ∀ p ∈ FloerAnalysis.triangleStrip, ‖f₀ p‖ ≤ r)
    (h₁ : ∀ p ∈ FloerAnalysis.triangleStrip, ‖f₁ p‖ ≤ r) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    (fun q => (1 - τ) • f₀ q + τ • f₁ q) ∈ triangleSections d ∧
      ∀ p ∈ FloerAnalysis.triangleStrip, ‖(1 - τ) • f₀ p + τ • f₁ p‖ ≤ r :=
  ⟨(triangleSectionSubmodule d).add_mem ((triangleSectionSubmodule d).smul_mem _ hf₀)
      ((triangleSectionSubmodule d).smul_mem _ hf₁),
    fun p hp => mem_closedBall_zero_iff.1 ((convex_closedBall (0 : Fin d → ℂ) r)
      (mem_closedBall_zero_iff.2 (h₀ p hp)) (mem_closedBall_zero_iff.2 (h₁ p hp))
      (sub_nonneg.2 hτ.2) hτ.1 (sub_add_cancel _ _))⟩

/-- A combination of two values with small norms is small. -/
theorem norm_segment_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : E} {η : ℝ}
    (ha : ‖a‖ ≤ η) (hb : ‖b‖ ≤ η) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    ‖(1 - τ) • a + τ • b‖ ≤ η :=
  mem_closedBall_zero_iff.1 ((convex_closedBall (0 : E) η) (mem_closedBall_zero_iff.2 ha)
    (mem_closedBall_zero_iff.2 hb) (sub_nonneg.2 hτ.2) hτ.1 (sub_add_cancel _ _))

/-- The derivative within a set of a combination of two differentiable maps. -/
theorem fderivWithin_segment {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : E → F} {S : Set E} {q : E} (τ : ℝ)
    (hS : UniqueDiffWithinAt ℝ S q) (hf : DifferentiableWithinAt ℝ f S q)
    (hg : DifferentiableWithinAt ℝ g S q) :
    fderivWithin ℝ (fun q => (1 - τ) • f q + τ • g q) S q =
      (1 - τ) • fderivWithin ℝ f S q + τ • fderivWithin ℝ g S q :=
  ((hf.hasFDerivWithinAt.const_smul (1 - τ)).add (hg.hasFDerivWithinAt.const_smul τ)).fderivWithin
    hS

/-- **Decaying sections are small late at the ends**, with their derivatives in the coordinates
of the end. -/
theorem exists_norm_section_le {f : ℝ × ℝ → Fin d → ℂ} (hf : f ∈ triangleSections d) {ε : ℝ}
    (hε : 0 < ε) : ∃ T : ℝ, 1 ≤ T ∧
      (∀ p ∈ HeegaardFloer.strip, T ≤ |p.2| →
        ‖f p‖ ≤ ε ∧ ‖fderivWithin ℝ f HeegaardFloer.strip p‖ ≤ ε) ∧
      ∀ q ∈ HeegaardFloer.strip, q.2 ≤ -T →
        ‖f (cornerPoint q)‖ ≤ ε ∧
          ‖fderivWithin ℝ (f ∘ cornerPoint) HeegaardFloer.strip q‖ ≤ ε := by
  obtain ⟨-, hsm, he, hc⟩ := mem_triangleTargets_iff.1 hf.1
  obtain ⟨k₁, hk₁, K₁, -, h₁⟩ :=
    exists_decay_end (hsm.mono (endRegion_subset_triangleStrip 1)) (he 1) one_pos
  obtain ⟨k₂, hk₂, K₂, -, h₂⟩ :=
    exists_decay_end (hsm.mono (endRegion_subset_triangleStrip (-1))) (he (-1)) one_pos
  obtain ⟨k₃, hk₃, K₃, -, h₃⟩ := exists_decay_end (hsm.comp (contDiffOn_cornerPoint.mono
    fun q hq => by simpa using hq.2) mapsTo_cornerPoint) hc one_pos
  have small : ∀ C k : ℝ, 0 < k → ∀ᶠ t in atTop, C * Real.exp (-k * t) ≤ ε := fun C k hk =>
    (show Tendsto (fun t => C * Real.exp (-k * t)) atTop (𝓝 0) by
      simpa using (Real.tendsto_exp_atBot.comp
        ((tendsto_id (α := ℝ)).const_mul_atTop_of_neg (neg_neg_of_pos hk))).const_mul C)
      (Iic_mem_nhds hε)
  obtain ⟨T, hT⟩ := eventually_atTop.1 ((small K₁ k₁ hk₁).and ((small K₂ k₂ hk₂).and
    (small K₃ k₃ hk₃)))
  refine ⟨max T 1, le_max_right _ _, fun p hp hpT => ?_, fun q hq hqT => ?_⟩
  · obtain ⟨e₁, e₂, -⟩ := hT |p.2| ((le_max_left _ _).trans hpT)
    rcases le_abs.1 ((le_max_right T 1).trans hpT) with h | h
    · exact ⟨((h₁ p hp (by simpa using h)).1).trans e₁, ((h₁ p hp (by simpa using h)).2).trans e₁⟩
    · exact ⟨((h₂ p hp (by simpa using h)).1).trans e₂, ((h₂ p hp (by simpa using h)).2).trans e₂⟩
  · have habs : |q.2| = -q.2 := abs_of_nonpos (by linarith [le_max_right T 1])
    obtain ⟨-, -, e₃⟩ := hT |q.2| (by rw [habs]; linarith [le_max_left T 1])
    obtain ⟨a, b⟩ := h₃ q hq (by simp; linarith [le_max_right T 1])
    exact ⟨a.trans e₃, b.trans e₃⟩

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- Families late uniformly close to a fixed one with a uniform end have a uniform end. -/
theorem hasUniformEnd_of_close {r : ℝ → StripRep d X} {r₀ : StripRep d X} {z : X} {σ : ℤˣ}
    (h₀ : StripRep.HasUniformEnd (fun _ => r₀) z σ)
    (h : ∀ ε > 0, ∃ R : ℝ, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ p ∈ HeegaardFloer.strip,
      R ≤ ((σ : ℤ) : ℝ) * p.2 → (r τ).map p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source ∧
        ‖extChartAt 𝓘(ℝ, Fin d → ℂ) z ((r τ).map p) - extChartAt 𝓘(ℝ, Fin d → ℂ) z z‖ ≤ ε ∧
        ‖(r τ).frameInChart z p - r₀.frameInChart z p‖ ≤ ε ∧
        ‖(r τ).potential p - r₀.potential p‖ ≤ ε) :
    StripRep.HasUniformEnd r z σ := by
  intro ε hε
  obtain ⟨R₁, hR₁⟩ := h (ε / 3) (by positivity)
  obtain ⟨R₀, hR₀⟩ := h₀ (ε / 3) (by positivity)
  refine ⟨max R₁ R₀, fun τ hτ s hs t t' ht ht' => ?_⟩
  obtain ⟨hsrc, m, f, p⟩ := hR₁ τ hτ (s, t) ⟨hs, mem_univ _⟩ ((le_max_left _ _).trans ht)
  obtain ⟨-, m', f', p'⟩ := hR₁ τ hτ (s, t') ⟨hs, mem_univ _⟩ ((le_max_left _ _).trans ht')
  obtain ⟨-, -, f'', p''⟩ := hR₀ τ hτ s hs t t' ((le_max_right _ _).trans ht)
    ((le_max_right _ _).trans ht')
  have key : ∀ {E : Type} [NormedAddCommGroup E] {a b a₀ b₀ : E},
      ‖a - a₀‖ ≤ ε / 3 → ‖b - b₀‖ ≤ ε / 3 → ‖a₀ - b₀‖ < ε / 3 → ‖a - b‖ < ε :=
    fun {E} _ {a b a₀ b₀} h₁ h₂ h₃ => by
      rw [show a - b = (a - a₀) + (a₀ - b₀) + (b₀ - b) by abel]
      refine (norm_add₃_le).trans_lt ?_
      rw [norm_sub_rev b₀]
      linarith
  exact ⟨hsrc, key m m' (by simpa using by positivity), key f f' f'', key p p' p''⟩

/-- Structures late uniformly close to settling ones settle. -/
theorem hasUniformStructure_of_close {r : ℝ → StripRep d X} {r₀ : StripRep d X}
    {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {e : ℝ × ℝ → ℝ × ℝ} {σ : ℤˣ}
    (h₀ : HasUniformStructure (fun _ => r₀) (fun _ => K) e σ)
    (h : ∀ ε > 0, ∃ R : ℝ, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ p ∈ HeegaardFloer.strip,
      R ≤ ((σ : ℤ) : ℝ) * p.2 →
        ‖frameStructure (r τ) K (e p) - frameStructure r₀ K (e p)‖ ≤ ε) :
    HasUniformStructure r (fun _ => K) e σ := by
  intro ε hε
  obtain ⟨R₁, hR₁⟩ := h (ε / 3) (by positivity)
  obtain ⟨R₀, hR₀⟩ := h₀ (ε / 3) (by positivity)
  refine ⟨max R₁ R₀, fun τ hτ s hs t t' ht ht' => ?_⟩
  have a := hR₁ τ hτ (s, t) ⟨hs, mem_univ _⟩ ((le_max_left _ _).trans ht)
  have b := hR₁ τ hτ (s, t') ⟨hs, mem_univ _⟩ ((le_max_left _ _).trans ht')
  have c := hR₀ τ hτ s hs t t' ((le_max_right _ _).trans ht) ((le_max_right _ _).trans ht')
  rw [show frameStructure (r τ) K (e (s, t)) - frameStructure (r τ) K (e (s, t')) =
    (frameStructure (r τ) K (e (s, t)) - frameStructure r₀ K (e (s, t))) +
      (frameStructure r₀ K (e (s, t)) - frameStructure r₀ K (e (s, t'))) +
      (frameStructure r₀ K (e (s, t')) - frameStructure (r τ) K (e (s, t'))) by abel]
  refine (norm_add₃_le).trans_lt ?_
  rw [norm_sub_rev (frameStructure r₀ K (e (s, t'))) (frameStructure (r τ) K (e (s, t')))]
  linarith

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
  {Tα Tβ Tγ : Set X} {x y v : X} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}
  {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)}
  {R R' : ℝ} {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}

/-- The map and the frame of the representatives are continuous in the point, the value and the
vector. -/
theorem continuousOn_frame_triangleChart (hc : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R) :
    ContinuousOn (fun a : ((ℝ × ℝ) × (Fin d → ℂ)) × (Fin d → ℂ) =>
      (⟨Φ a.1, GLUB.fibreDeriv Φ a.1 a.2⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) X))
      ((FloerAnalysis.triangleStrip ×ˢ ball 0 ρ) ×ˢ univ) := by
  have hT := hc.contMDiffOn.continuousOn_tangentMapWithin (by simp) hc.isOpen_source.uniqueMDiffOn
  have hin : Continuous fun a : ((ℝ × ℝ) × (Fin d → ℂ)) × (Fin d → ℂ) =>
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ))).symm
        (a.1, ((0 : ℝ × ℝ), a.2)) :=
    (Homeomorph.continuous _).comp
      (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
  refine (hT.comp hin.continuousOn fun a ha => hc.subset_source ha.1).congr fun a ha => ?_
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  show GLUB.fibreDeriv Φ a.1 a.2 = mfderivWithin 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ)
    Φ V a.1 ((0 : ℝ × ℝ), a.2)
  rw [mfderivWithin_of_isOpen hc.isOpen_source (hc.subset_source ha.1)]
  rfl

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The potential is a continuous field of the point, the value and the derivative in time. -/
theorem continuousOn_potentialField_triangle
    (hab : Punctured.IsPuncturedCoeff {(0 : ℝ)} univ ρ R'
      (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => K)
      (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => K)) (η : Fin d → ℂ) :
    ContinuousOn (fun a : ((ℝ × ℝ) × (Fin d → ℂ)) × (Fin d → ℂ) =>
      fderiv ℝ (fun w => triangleLead Φ (fun _ : EuclideanSpace ℝ (Fin 0) => K) a.1.1 (0, w))
          a.1.2 η a.2 +
        fderiv ℝ (fun w => triangleZero Φ (fun _ : EuclideanSpace ℝ (Fin 0) => K) a.1.1 (0, w))
          a.1.2 η)
      ((FloerAnalysis.triangleStrip ×ˢ ball 0 ρ) ×ˢ univ) := by
  have hu : UniqueDiffOn ℝ (FloerAnalysis.triangleStrip ×ˢ ball (0 : Fin d → ℂ) ρ) :=
    (uniqueDiffOn_triangleStrip).prod isOpen_ball.uniqueDiffOn
  have hfib : ∀ {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
      {F : (ℝ × ℝ) × (Fin d → ℂ) → Z},
      ContDiffOn ℝ ∞ F (FloerAnalysis.triangleStrip ×ˢ ball 0 ρ) →
      ContinuousOn (fun q => fderiv ℝ (fun w => F (q.1, w)) q.2)
        (FloerAnalysis.triangleStrip ×ˢ ball 0 ρ) := by
    intro Z _ _ F hF
    refine (((hF.continuousOn_fderivWithin hu (by simp)).clm_comp (continuousOn_const
      (c := ContinuousLinearMap.inr ℝ (ℝ × ℝ) (Fin d → ℂ))))).congr fun q hq => ?_
    exact (((hF.differentiableOn (by simp) q hq).hasFDerivWithinAt.comp q.2
      (hasFDerivAt_prodMk_right q.1 q.2).hasFDerivWithinAt
      fun w hw => (⟨hq.1, hw⟩ : (q.1, w) ∈ FloerAnalysis.triangleStrip ×ˢ
        ball (0 : Fin d → ℂ) ρ)).hasFDerivAt (isOpen_ball.mem_nhds hq.2)).fderiv
  have hin : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × (Fin d → ℂ) =>
      (q.1, ((0 : EuclideanSpace ℝ (Fin 0)), q.2)) :=
    contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)
  have hmaps : MapsTo (fun q : (ℝ × ℝ) × (Fin d → ℂ) =>
      (q.1, ((0 : EuclideanSpace ℝ (Fin 0)), q.2))) (FloerAnalysis.triangleStrip ×ˢ ball 0 ρ)
      (Punctured.puncturedStrip {(0 : ℝ)} ×ˢ univ ×ˢ ball 0 ρ) := fun q hq =>
    ⟨puncturedStrip_zero ▸ hq.1, mem_univ _, hq.2⟩
  have hA := hfib (hab.contDiffOn_lead.comp hin.contDiffOn hmaps)
  have hB := hfib (hab.contDiffOn_zero.comp hin.contDiffOn hmaps)
  exact (((hA.comp continuousOn_fst fun a ha => ha.1).clm_apply continuousOn_const).clm_apply
    continuousOn_snd).add ((hB.comp continuousOn_fst fun a ha => ha.1).clm_apply continuousOn_const)

/-- **The representatives along a segment form a continuous family.** -/
theorem isContinuousTriangleFamily_segment (hc : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R)
    (hab : Punctured.IsPuncturedCoeff {(0 : ℝ)} univ ρ R'
      (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => K)
      (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => K))
    (hbase : IsContinuousTriangleFamily (fun _ => triangleRep Φ K fun _ => 0) (fun _ => K) x y v)
    (hf₀ : f₀ ∈ triangleSections d) (hf₁ : f₁ ∈ triangleSections d) (hr₀ : 0 ≤ r) (hr : r < ρ)
    (h₀ : ∀ p ∈ FloerAnalysis.triangleStrip, ‖f₀ p‖ ≤ r)
    (h₁ : ∀ p ∈ FloerAnalysis.triangleStrip, ‖f₁ p‖ ≤ r) :
    IsContinuousTriangleFamily (fun τ => triangleRep Φ K fun q => (1 - τ) • f₀ q + τ • f₁ q)
      (fun _ => K) x y v := by
  obtain ⟨-, -, hx, hv, hy, hsx, hsv, hsy⟩ := hbase
  obtain ⟨B, hB0, hB⟩ := exists_norm_potential_sub_le hab hr₀ hr
  obtain ⟨B', τ₀, hB'0, hB'⟩ := exists_norm_cornerRep_potential_sub_le hab hr₀ hr
  have hsm₀ := hf₀.1.2.1
  have hsm₁ := hf₁.1.2.1
  set f : ℝ → ℝ × ℝ → Fin d → ℂ := fun τ q => (1 - τ) • f₀ q + τ • f₁ q with hfdef
  have hsmall : ∀ η > 0, ∃ T : ℝ, 1 ≤ T ∧ ∀ τ ∈ Icc (0 : ℝ) 1,
      (∀ p ∈ HeegaardFloer.strip, T ≤ |p.2| →
        ‖f τ p‖ ≤ η ∧ ‖fderivWithin ℝ (f τ) HeegaardFloer.strip p‖ ≤ η) ∧
      ∀ q ∈ HeegaardFloer.strip, q.2 ≤ -T →
        ‖f τ (cornerPoint q)‖ ≤ η ∧
          DifferentiableWithinAt ℝ (f τ) HeegaardFloer.strip (cornerPoint q) ∧
          ‖fderivWithin ℝ (f τ ∘ cornerPoint) HeegaardFloer.strip q‖ ≤ η := by
    intro η hη
    obtain ⟨T₀, hT₀1, hT₀, hT₀'⟩ := exists_norm_section_le hf₀ hη
    obtain ⟨T₁, -, hT₁, hT₁'⟩ := exists_norm_section_le hf₁ hη
    refine ⟨max T₀ T₁, hT₀1.trans (le_max_left _ _), fun τ hτ =>
      ⟨fun p hp hpT => ?_, fun q hq hqT => ?_⟩⟩
    · obtain ⟨a₀, b₀⟩ := hT₀ p hp ((le_max_left _ _).trans hpT)
      obtain ⟨a₁, b₁⟩ := hT₁ p hp ((le_max_right _ _).trans hpT)
      have hpT' : p ∈ FloerAnalysis.triangleStrip := ⟨hp, fun h => by
        rw [mem_singleton_iff.1 h, Prod.snd_zero, abs_zero] at hpT
        linarith [hT₀1, le_max_left T₀ T₁]⟩
      refine ⟨norm_segment_le a₀ a₁ hτ, ?_⟩
      rw [fderivWithin_segment τ (TR.uniqueDiffOn_strip p hp)
        (differentiableWithinAt_strip hsm₀ hpT') (differentiableWithinAt_strip hsm₁ hpT')]
      exact norm_segment_le b₀ b₁ hτ
    · obtain ⟨a₀, b₀⟩ := hT₀' q hq (hqT.trans (neg_le_neg (le_max_left _ _)))
      obtain ⟨a₁, b₁⟩ := hT₁' q hq (hqT.trans (neg_le_neg (le_max_right _ _)))
      have hq0 : q.2 < 0 := by linarith [hT₀1, le_max_left T₀ T₁]
      have hp := (cornerPoint_mem hq hq0).1
      have hd₀ := differentiableWithinAt_strip hsm₀ hp
      have hd₁ := differentiableWithinAt_strip hsm₁ hp
      have hcp : ∀ {g : ℝ × ℝ → Fin d → ℂ},
          DifferentiableWithinAt ℝ g HeegaardFloer.strip (cornerPoint q) →
          DifferentiableWithinAt ℝ (g ∘ cornerPoint) HeegaardFloer.strip q := fun hg =>
        (differentiableWithinAt_inter ((isOpen_lt continuous_snd continuous_const).mem_nhds hq0)).1
          (hg.comp q (((contDiffOn_cornerPoint.contDiffAt ((isOpen_lt continuous_snd
            continuous_const).mem_nhds hq0)).differentiableAt (by simp)).differentiableWithinAt)
            fun w hw => (cornerPoint_mem hw.1 hw.2).1.1)
      refine ⟨norm_segment_le a₀ a₁ hτ, (hd₀.const_smul (1 - τ)).add (hd₁.const_smul τ), ?_⟩
      rw [show f τ ∘ cornerPoint = fun w => (1 - τ) • (f₀ ∘ cornerPoint) w +
          τ • (f₁ ∘ cornerPoint) w from rfl,
        fderivWithin_segment τ (TR.uniqueDiffOn_strip q hq) (hcp hd₀) (hcp hd₁)]
      exact norm_segment_le b₀ b₁ hτ
  have hline : ∀ (σ : ℤˣ) (z : X),
      StripRep.HasUniformEnd (fun _ : ℝ => triangleRep Φ K fun _ => 0) z σ →
      HasUniformStructure (fun _ : ℝ => triangleRep Φ K fun _ => 0) (fun _ => K) id σ →
      (∀ q : ℝ × ℝ, (q, (0 : Fin d → ℂ)) ∈ V → R < ((σ : ℤ) : ℝ) * q.2 → Φ (q, 0) = z) →
      (∀ (q : (ℝ × ℝ) × (Fin d → ℂ)) (t : ℝ), q ∈ V → R < ((σ : ℤ) : ℝ) * q.1.2 →
        R < ((σ : ℤ) : ℝ) * t → ((q.1.1, t), q.2) ∈ V ∧ Φ q = Φ ((q.1.1, t), q.2)) →
      StripRep.HasUniformEnd (fun τ => triangleRep Φ K (f τ)) z σ ∧
        HasUniformStructure (fun τ => triangleRep Φ K (f τ)) (fun _ => K) id σ := by
    intro σ z hu hsu hzero hstat
    obtain ⟨e, he, hem, hez, hest⟩ := exists_static_time hc σ hzero hstat
    have habs : ∀ t : ℝ, ((σ : ℤ) : ℝ) * t ≤ |t| := fun t => by
      rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [le_abs_self, neg_le_abs]
    have main : ∀ ε > 0, ∃ T : ℝ, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ p ∈ HeegaardFloer.strip,
        T ≤ ((σ : ℤ) : ℝ) * p.2 →
        ((triangleRep Φ K (f τ)).map p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source ∧
          ‖extChartAt 𝓘(ℝ, Fin d → ℂ) z ((triangleRep Φ K (f τ)).map p) -
            extChartAt 𝓘(ℝ, Fin d → ℂ) z z‖ ≤ ε ∧
          ‖(triangleRep Φ K (f τ)).frameInChart z p -
            (triangleRep Φ K fun _ => 0).frameInChart z p‖ ≤ ε ∧
          ‖(triangleRep Φ K (f τ)).potential p - (triangleRep Φ K fun _ => 0).potential p‖ ≤ ε) ∧
        ‖frameStructure (triangleRep Φ K (f τ)) K p -
          frameStructure (triangleRep Φ K fun _ => 0) K p‖ ≤ ε := by
      intro ε hε
      obtain ⟨η, hη, hch⟩ := exists_norm_chart_sub_le (K := K) hc he hem hez hε
      obtain ⟨T, hT1, hT⟩ := hsmall (min η (ε / (2 * (B + 1)))) (lt_min hη (by positivity))
      refine ⟨max T (R + 1), fun τ hτ p hp hpT => ?_⟩
      have hpabs : T ≤ |p.2| := ((le_max_left _ _).trans hpT).trans (habs _)
      obtain ⟨a, b⟩ := (hT τ hτ).1 p hp hpabs
      have hpT' : p ∈ FloerAnalysis.triangleStrip := ⟨hp, fun h => by
        rw [mem_singleton_iff.1 h, Prod.snd_zero, abs_zero] at hpabs
        linarith⟩
      obtain ⟨c₁, c₂, c₃⟩ := hch (f τ) p.1 hp.1 p hpT'
        (hest p hp ((le_max_right _ _).trans hpT)) (a.trans (min_le_left _ _))
      obtain ⟨d₁, d₂⟩ := hB (f τ) p hp (hT1.trans hpabs)
        ((segment_mem_triangleSections hf₀ hf₁ h₀ h₁ hτ).2 p hpT')
      have hε' : ∀ u, u ≤ 2 * min η (ε / (2 * (B + 1))) → B * u ≤ ε := fun u hu' => by
        refine (mul_le_mul_of_nonneg_left (hu'.trans (mul_le_mul_of_nonneg_left
          (min_le_right _ _) zero_le_two)) hB0).trans ?_
        rw [show B * (2 * (ε / (2 * (B + 1)))) = B / (B + 1) * ε by field_simp]
        exact mul_le_of_le_one_left hε.le ((div_le_one (by positivity)).2 (by linarith))
      refine ⟨⟨c₁, c₂, c₃, d₂.trans (hε' _ (by linarith))⟩, d₁.trans (hε' _ ?_)⟩
      linarith [lt_min hη (show 0 < ε / (2 * (B + 1)) by positivity)]
    refine ⟨hasUniformEnd_of_close hu fun ε hε => ?_,
      hasUniformStructure_of_close hsu fun ε hε => ?_⟩
    · exact (main ε hε).imp fun T hT τ hτ p hp hpT => (hT τ hτ p hp hpT).1
    · exact (main ε hε).imp fun T hT τ hτ p hp hpT => (hT τ hτ p hp hpT).2
  obtain ⟨ux, usx⟩ := hline (-1) x hx hsx
    (fun q hq hqR => hc.zero_neg q hq (by simp at hqR; linarith))
    fun q t hq hqR ht => hc.static_neg q t hq (by simp at hqR; linarith) (by simp at ht; linarith)
  obtain ⟨uv, usv⟩ := hline 1 v hv hsv
    (fun q hq hqR => hc.zero_pos q hq (by simpa using hqR))
    fun q t hq hqR ht => hc.static_pos q t hq (by simpa using hqR) (by simpa using ht)
  obtain ⟨e, he, hem, hez, hest⟩ := exists_static_corner hc
  have corner : ∀ ε > 0, ∃ T : ℝ, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ q ∈ HeegaardFloer.strip,
      T ≤ (((-1 : ℤˣ) : ℤ) : ℝ) * q.2 →
      ((cornerRep (triangleRep Φ K (f τ)) K).map q ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) y).source ∧
        ‖extChartAt 𝓘(ℝ, Fin d → ℂ) y ((cornerRep (triangleRep Φ K (f τ)) K).map q) -
          extChartAt 𝓘(ℝ, Fin d → ℂ) y y‖ ≤ ε ∧
        ‖(cornerRep (triangleRep Φ K (f τ)) K).frameInChart y q -
          (cornerRep (triangleRep Φ K fun _ => 0) K).frameInChart y q‖ ≤ ε ∧
        ‖(cornerRep (triangleRep Φ K (f τ)) K).potential q -
          (cornerRep (triangleRep Φ K fun _ => 0) K).potential q‖ ≤ ε) ∧
      ‖frameStructure (triangleRep Φ K (f τ)) K (cornerPoint q) -
        frameStructure (triangleRep Φ K fun _ => 0) K (cornerPoint q)‖ ≤ ε := by
    intro ε hε
    obtain ⟨η, hη, hch⟩ := exists_norm_chart_sub_le (K := K) hc he hem hez hε
    obtain ⟨T, hT1, hT⟩ := hsmall (min η (ε / (2 * (B' + 1)))) (lt_min hη (by positivity))
    refine ⟨max (max T (-τ₀)) (R + 4), fun τ hτ q hq hqT => ?_⟩
    have hqT' : max (max T (-τ₀)) (R + 4) ≤ -q.2 := by simpa using hqT
    simp only [max_le_iff] at hqT'
    have hp := (cornerPoint_mem hq (by linarith [hqT'.1.1])).1
    obtain ⟨a, hd, b⟩ := (hT τ hτ).2 q hq (by linarith [hqT'.1.1])
    obtain ⟨s, hs, hst⟩ := hest q hq (by linarith [hqT'.2])
    obtain ⟨c₁, c₂, c₃⟩ := hch (f τ) s hs (cornerPoint q) hp hst (a.trans (min_le_left _ _))
    obtain ⟨d₁, d₂⟩ := hB' (f τ) q hq (by linarith [hqT'.1.2])
      ((segment_mem_triangleSections hf₀ hf₁ h₀ h₁ hτ).2 _ hp) hd
    have hε' : ∀ u, u ≤ 2 * min η (ε / (2 * (B' + 1))) → B' * u ≤ ε := fun u hu' => by
      refine (mul_le_mul_of_nonneg_left (hu'.trans (mul_le_mul_of_nonneg_left
        (min_le_right _ _) zero_le_two)) hB'0).trans ?_
      rw [show B' * (2 * (ε / (2 * (B' + 1)))) = B' / (B' + 1) * ε by field_simp]
      exact mul_le_of_le_one_left hε.le ((div_le_one (by positivity)).2 (by linarith))
    refine ⟨⟨c₁, c₂, ?_, d₂.trans (hε' _ (by linarith))⟩, d₁.trans (hε' _ ?_)⟩
    · exact c₃
    · linarith [lt_min hη (show 0 < ε / (2 * (B' + 1)) by positivity)]
  refine ⟨?_, ?_, ux, uv, hasUniformEnd_of_close hy fun ε hε =>
      (corner ε hε).imp fun T hT τ hτ p hp hpT => (hT τ hτ p hp hpT).1,
    usx, usv, hasUniformStructure_of_close hsy fun ε hε =>
      (corner ε hε).imp fun T hT τ hτ p hp hpT => (hT τ hτ p hp hpT).2⟩
  · have hval : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => f a.1 a.2)
        (Icc 0 1 ×ˢ FloerAnalysis.triangleStrip) :=
      ((continuousOn_const.sub continuousOn_fst).smul
        (hsm₀.continuousOn.comp continuousOn_snd fun a ha => ha.2)).add
        (continuousOn_fst.smul (hsm₁.continuousOn.comp continuousOn_snd fun a ha => ha.2))
    exact (continuousOn_frame_triangleChart hc).comp
      (f := fun a : ℝ × (ℝ × ℝ) × (Fin d → ℂ) => ((a.2.1, f a.1 a.2.1), a.2.2))
      (((continuousOn_fst.comp continuousOn_snd (mapsTo_univ _ _)).prodMk
        (hval.comp (continuousOn_fst.prodMk
          (continuousOn_fst.comp continuousOn_snd (mapsTo_univ _ _)))
          fun a ha => ⟨ha.1, ha.2.1⟩)).prodMk
        (continuousOn_snd.comp continuousOn_snd (mapsTo_univ _ _)))
      fun a ha => ⟨⟨ha.2.1, mem_ball_zero_iff.2
        (((segment_mem_triangleSections hf₀ hf₁ h₀ h₁ ha.1).2 _ ha.2.1).trans_lt hr)⟩, mem_univ _⟩
  · have hd : ∀ {g : ℝ × ℝ → Fin d → ℂ}, ContDiffOn ℝ ∞ g FloerAnalysis.triangleStrip →
        ContinuousOn (fun a : ℝ × (ℝ × ℝ) => fderivWithin ℝ g HeegaardFloer.strip a.2 (0, 1))
          (Icc 0 1 ×ˢ FloerAnalysis.triangleStrip) := fun hg =>
      (((hg.continuousOn_fderivWithin uniqueDiffOn_triangleStrip (by simp)).congr fun p hp =>
        (fderivWithin_triangleStrip _ hp).symm).clm_apply continuousOn_const).comp continuousOn_snd
          fun a ha => ha.2
    refine continuousOn_clm_apply.2 fun η => ?_
    refine ((continuousOn_potentialField_triangle hab η).comp
      (f := fun a : ℝ × (ℝ × ℝ) => ((a.2, f a.1 a.2),
        (1 - a.1) • fderivWithin ℝ f₀ HeegaardFloer.strip a.2 (0, 1) +
          a.1 • fderivWithin ℝ f₁ HeegaardFloer.strip a.2 (0, 1)))
      ((continuousOn_snd.prodMk (((continuousOn_const.sub continuousOn_fst).smul
        (hsm₀.continuousOn.comp continuousOn_snd fun a ha => ha.2)).add
        (continuousOn_fst.smul (hsm₁.continuousOn.comp continuousOn_snd fun a ha => ha.2)))).prodMk
        (((continuousOn_const.sub continuousOn_fst).smul (hd hsm₀)).add
          (continuousOn_fst.smul (hd hsm₁))))
      fun a ha => ⟨⟨ha.2, mem_ball_zero_iff.2
        (((segment_mem_triangleSections hf₀ hf₁ h₀ h₁ ha.1).2 _ ha.2).trans_lt hr)⟩,
          mem_univ _⟩).congr fun a ha => ?_
    show (triangleRep Φ K (f a.1)).potential a.2 η = _
    rw [potential_triangleRep_apply, fderivWithin_segment a.1 (TR.uniqueDiffOn_strip a.2 ha.2.1)
      (differentiableWithinAt_strip hsm₀ ha.2) (differentiableWithinAt_strip hsm₁ ha.2)]
    rfl

end FarFloer.Signs

end
