/-
Regularity of a triangle does not depend on the chart family along it.
-/
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedConjugation
import Canon.Lemmas.FloerAnalysis.TRI.TriangleTransition

/-!
# Regularity of a triangle in two chart families

The change between two chart families along a triangle is bounded along the section of a triangle
that is smooth inside.  So a triangle that is regular is regular in every chart family in which it
is a section, and a triangle may be given the chart family that suits a gluing.

## Main results

* `FloerAnalysis.isBoundedChange_triangle`: the change along the section of a triangle.
* `FloerAnalysis.isRegularZero_triangleTransition`: regularity and kernel in two chart families.
* `FloerAnalysis.isRegularZero_of_isRegularTriangle`: a regular triangle is regular in every
  chart family in which it is a section.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory ContinuousLinearMap HeegaardFloer

noncomputable section

namespace FloerAnalysis

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {Tα Tβ Tγ : Set X} {x y v : X} {Φ Φ' : (ℝ × ℝ) × (Fin d → ℂ) → X}
  {Ψ Ψ' : (ℝ × ℝ) × X → Fin d → ℂ} {V V' : Set ((ℝ × ℝ) × (Fin d → ℂ))}
  {W W' : Set ((ℝ × ℝ) × X)} {ρ ρ' R R' : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {u : C(closedBall (0 : ℂ) 1, X)} {ξ ξ' : Punctured.PuncturedSections d isSpaced_zero p}

/-- The section of a triangle that is smooth inside is smooth inside. -/
theorem contDiffOn_rep_of_isTriangleSection
    (h : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R)
    (hu : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (diskExtension u) (ball 0 1))
    (hξ : IsTriangleSection Φ ρ (Punctured.rep ξ) u) :
    ContDiffOn ℝ ∞ (Punctured.rep ξ) (interior strip) := by
  have key : ∀ q ∈ interior strip, (q, stripForm u q) ∈ W ∧
      Ψ (q, stripForm u q) = Punctured.rep ξ q := fun q hq =>
    h.inverse_stripForm hξ (puncturedStrip_zero ▸ Punctured.interior_strip_subset hq)
  have hpair : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, Fin d → ℂ)) ∞
      (fun q => (q, stripForm u q)) (interior strip) :=
    contMDiffOn_id.prodMk ((StripDisc.contMDiffOn_stripForm hu).mono CR.interior_strip.subset)
  have hc : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ (Ψ ∘ fun q => (q, stripForm u q))
      (interior strip) := h.contMDiffOn_inverse.comp hpair fun q hq => (key q hq).1
  exact (contMDiffOn_iff_contDiffOn.1 hc).congr fun q hq => (key q hq).2.symm

/-- The values of a section of a triangle stay in a ball of radius less than that of the chart. -/
theorem exists_norm_rep_le_of_isTriangleSection
    (h : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R)
    (hξ : IsTriangleSection Φ ρ (Punctured.rep ξ) u) :
    ∃ r < ρ, ∀ q, ‖Punctured.rep ξ q‖ ≤ r := by
  obtain ⟨r, hr, hle⟩ := hξ.1
  refine ⟨max r 0, max_lt hr h.radius_pos, fun q => ?_⟩
  by_cases hq : q ∈ Punctured.puncturedStrip ({0} : Finset ℝ)
  · exact (hle q (puncturedStrip_zero ▸ hq)).trans (le_max_left _ _)
  · rw [Punctured.rep_of_notMem ξ hq, norm_zero]
    exact le_max_right _ _

/-- Along the section of a triangle the change to another chart family is bounded and gives the
section of that family. -/
theorem isBoundedChange_triangle (hp : 2 < p) (hp' : p ≠ ⊤)
    (h : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R)
    (h' : IsTriangleChart Tα Tβ Tγ x y v Φ' Ψ' V' W' ρ' R')
    (hξ : IsTriangleSection Φ ρ (Punctured.rep ξ) u)
    (hξ' : IsTriangleSection Φ' ρ' (Punctured.rep ξ') u) :
    Punctured.IsBoundedChange Φ Ψ' V W' ξ ξ' := by
  obtain ⟨r, hr, hle⟩ := hξ.1
  obtain ⟨r', hr', hle'⟩ := hξ'.1
  have hgraph : ∀ q ∈ triangleStrip,
      (q, Punctured.rep ξ q) ∈ GLUA.transitionDomain Φ V W' ∧
        GLUA.transition Φ Ψ' (q, Punctured.rep ξ q) = Punctured.rep ξ' q := fun q hq =>
    GLUA.transition_eq_of_eq h'.isChartFamily (q := (q, Punctured.rep ξ q))
      (h.subset_source ⟨hq, mem_ball_zero_iff.2 ((hle q hq).trans_lt hr)⟩)
      (h'.subset_source ⟨hq, mem_ball_zero_iff.2 ((hle' q hq).trans_lt hr')⟩)
      ((hξ'.2 q hq).symm.trans (hξ.2 q hq))
  have hcont : ContinuousOn (Punctured.rep ξ) triangleStrip :=
    puncturedStrip_zero ▸ Punctured.continuousOn_rep ξ
  have hend : ∀ ε > 0, ∃ T : ℝ, ∀ q ∈ triangleStrip,
      (T ≤ |q.2| ∨ (cornerCoord q).2 ≤ -T) → ‖Punctured.rep ξ q‖ ≤ ε := fun ε hε => by
    obtain ⟨T, hT⟩ := Punctured.exists_norm_rep_le_of_end hp hp' ξ hε
    refine ⟨T, fun q hq hh => hT q (puncturedStrip_zero ▸ hq) (hh.imp id fun hd =>
      ⟨0, Finset.mem_singleton_self 0, ?_⟩)⟩
    rw [← Punctured.exp_height_cornerMap (c := 0) (equivRealProd_symm_mem hq).2,
      Real.exp_le_exp]
    show 2 * Real.pi * (cornerCoord q).2 ≤ _
    nlinarith [Real.pi_pos]
  refine ⟨fun q hq => (hgraph q (puncturedStrip_zero ▸ hq)).1,
    fun q hq => (hgraph q (puncturedStrip_zero ▸ hq)).2,
    exists_bound_fibreField h h' hcont (fun q hq => (hgraph q hq).1) hend, ?_⟩
  rintro ⟨s, t⟩ hq he w hw
  have hq' : (s, t) ∈ triangleStrip := puncturedStrip_zero ▸ hq
  have hv : Punctured.rep ξ (s, t) ∈ ball (0 : Fin d → ℂ) ρ :=
    mem_ball_zero_iff.2 ((hle _ hq').trans_lt hr)
  have hv' : GLUA.transition Φ Ψ' ((s, t), Punctured.rep ξ (s, t)) ∈
      ball (0 : Fin d → ℂ) ρ' := by
    rw [(hgraph _ hq').2]
    exact mem_ball_zero_iff.2 ((hle' _ hq').trans_lt hr')
  have hvr : Punctured.rep ξ (s, t) ∈ realVectors d := Punctured.rep_mem_edge ξ he
  have key : ∀ S : Set X,
      (∀ v ∈ ball (0 : Fin d → ℂ) ρ, Φ ((s, t), v) ∈ S ↔ v ∈ realVectors d) →
      (∀ v ∈ ball (0 : Fin d → ℂ) ρ', Φ' ((s, t), v) ∈ S ↔ v ∈ realVectors d) →
      fderiv ℝ (GLUA.transition Φ Ψ') ((s, t), Punctured.rep ξ (s, t)) (0, w) ∈ realVectors d :=
    fun S hS hS' => GLUA.fderiv_transition_mem_realVectors h.isChartFamily h'.isChartFamily hS hS'
      hv hvr (hgraph _ hq').1 hv' hw
  rcases he with hs | hs <;> obtain rfl : s = _ := hs
  · rcases lt_trichotomy t 0 with ht | ht | ht
    · exact key Tβ (h.edge_lower t ht) (h'.edge_lower t ht)
    · exact absurd (mem_singleton_iff.2 (show ((0 : ℝ), t) = 0 from Prod.ext rfl ht)) hq'.2
    · exact key Tγ (h.edge_upper t ht) (h'.edge_upper t ht)
  · exact key Tα (h.edge_one t) (h'.edge_one t)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {U : Set P}
  {R₁ R₁' : ℝ} {J : P → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {c : P}

/-- **Regularity does not depend on the chart family.**  A triangle that is smooth inside and is a
section of two chart families, a regular zero in the first, is a regular zero in the second, and
the kernels of the two linearisations are isomorphic. -/
theorem isRegularZero_triangleTransition (hp : 2 < p) (hp' : p ≠ ⊤)
    (h : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R)
    (h' : IsTriangleChart Tα Tβ Tγ x y v Φ' Ψ' V' W' ρ' R')
    (hab : Punctured.IsPuncturedCoeff {0} U ρ R₁ (triangleLead Φ J) (triangleZero Φ J))
    (hab' : Punctured.IsPuncturedCoeff {0} U ρ' R₁' (triangleLead Φ' J) (triangleZero Φ' J))
    (hc : c ∈ U) (hu : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (diskExtension u) (ball 0 1))
    (hξ : IsTriangleSection Φ ρ (Punctured.rep ξ) u)
    (hξ' : IsTriangleSection Φ' ρ' (Punctured.rep ξ') u)
    (hreg : Punctured.IsRegularZero (triangleLead Φ J) (triangleZero Φ J) (c, ξ)) :
    Punctured.IsRegularZero (triangleLead Φ' J) (triangleZero Φ' J) (c, ξ') ∧
      Nonempty (((fderiv ℝ (Punctured.puncturedMap (triangleLead Φ' J) (triangleZero Φ' J))
            (c, ξ')).comp (inr ℝ P _)).ker ≃ₗ[ℝ]
        ((fderiv ℝ (Punctured.puncturedMap (triangleLead Φ J) (triangleZero Φ J))
            (c, ξ)).comp (inr ℝ P _)).ker) :=
  Punctured.isRegularZero_change hp hp' h.isChartFamily h'.isChartFamily
    (isBoundedChange_triangle hp hp' h h' hξ hξ') (isBoundedChange_triangle hp hp' h' h hξ' hξ)
    hab hab' hc (exists_norm_rep_le_of_isTriangleSection h hξ)
    (exists_norm_rep_le_of_isTriangleSection h' hξ')
    (contDiffOn_rep_of_isTriangleSection h hu hξ) (contDiffOn_rep_of_isTriangleSection h' hu hξ')
    (K := fun q _ => J c (trianglePoint q)) (fun _ _ _ => ⟨rfl, rfl⟩) (fun _ _ _ => ⟨rfl, rfl⟩)
    hreg

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] in
/-- A regular triangle is regular in every chart family in which it is a section, for a family of
structures that gives coefficients in every chart family. -/
theorem isRegularZero_of_isRegularTriangle (hp : 2 < p) (hp' : p ≠ ⊤)
    {J₀ : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
    (hcoeff : ∀ Φ Ψ V W ρ R, IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R →
      ∃ R₁, Punctured.IsPuncturedCoeff {0} univ ρ R₁
        (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => J₀)
        (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => J₀))
    (hu : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (diskExtension u) (ball 0 1))
    (hreg : IsRegularTriangle p J₀ Tα Tβ Tγ x y v u)
    (h' : IsTriangleChart Tα Tβ Tγ x y v Φ' Ψ' V' W' ρ' R')
    (hξ' : IsTriangleSection Φ' ρ' (Punctured.rep ξ') u) :
    Punctured.IsRegularZero (triangleLead Φ' fun _ : EuclideanSpace ℝ (Fin 0) => J₀)
      (triangleZero Φ' fun _ : EuclideanSpace ℝ (Fin 0) => J₀) (0, ξ') := by
  obtain ⟨Φ₁, Ψ₁, V₁, W₁, ρ₁, S₁, h₁, ξ₁, hξ₁, hreg₁⟩ := hreg
  obtain ⟨_, hab⟩ := hcoeff _ _ _ _ _ _ h₁
  obtain ⟨_, hab'⟩ := hcoeff _ _ _ _ _ _ h'
  exact (isRegularZero_triangleTransition hp hp' h₁ h' hab hab' (mem_univ _) hu hξ₁ hξ' hreg₁).1

end FloerAnalysis
