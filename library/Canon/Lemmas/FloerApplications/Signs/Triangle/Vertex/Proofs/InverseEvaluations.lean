/-
Lemmas only: evaluations at maps spliced near an approximate section have its sign.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Vertex.APriori
import Canon.Lemmas.FloerApplications.Signs.Triangle.Vertex.Proofs.Evaluations

/-!
# Evaluations near an approximate section

At a vertex the maps spliced from a configuration at nearby lengths have their readings near one
approximate section.  A triangle with readings near it is a section with small difference; where
the form completes the linearisation along the segment between the two, the sign of its border is
the one at the approximate section.  The segment is bijective where the linearisation completed at
the approximate section has a bounded inverse and the defect is small.

## Main results

* `FarFloer.Signs.exists_evaluations_of_inverse`: the evaluations at a vertex.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory HeegaardFloer FloerAnalysis
open FarFloer.ContactIndependence (TriangleOrientation triangleSections)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ : Set X}
  {𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {oab : CoherentOrientation 𝒥ab Tα Tβ} {obc : CoherentOrientation 𝒥bc Tβ Tγ}
  {oac : CoherentOrientation 𝒥ac Tα Tγ} {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)} {G : Set ↥(Tα ∩ Tβ)}
  (o : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G)
  {x : ↥(Tα ∩ Tβ)} {y : ↥(Tβ ∩ Tγ)} {v : ↥(Tα ∩ Tγ)}
  {A : Type*} [TopologicalSpace A] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {ψ : TriangleClass Tα Tβ Tγ (x : X) y v}
  {ev : A → C(closedBall (0 : ℂ) 1, X)}
  (hS : IsTriangleSetting Tα Tβ Tγ (x : X) y v Jab Jbc Jac K) (hA : IsTriangleSpace p K ψ ev)
  (hK : K ∈ 𝒦) (hp : 2 < p) (hp' : p ≠ ⊤)
  (hsec : ∀ (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) (Ψ : (ℝ × ℝ) × X → Fin d → ℂ)
    (V : Set ((ℝ × ℝ) × (Fin d → ℂ))) (W : Set ((ℝ × ℝ) × X)) (ρ R : ℝ),
    IsTriangleChart Tα Tβ Tγ (x : X) y v Φ Ψ V W ρ R → ∀ (a : A) (r : ℝ), r < ρ →
      (∀ q ∈ FloerAnalysis.triangleStrip,
        (q, stripForm (ev a) q) ∈ W ∧ ‖Ψ (q, stripForm (ev a) q)‖ ≤ r) →
      ∃ ξ : Punctured.PuncturedSections d isSpaced_zero p,
        IsTriangleSection Φ ρ (Punctured.rep ξ) (ev a))

include hS hA hK hp hp' hsec

/-- **Evaluations from approximate sections with bounded inverses.**  Let there be bounds such
that for every size `m`, for late lengths, there are a chart family, a point, a form and an
approximate section with the sign `s`, with defect at most `m` and an inverse of the completed
linearisation within the bounds, the maps spliced at nearby lengths being within `m` of it and
the form lower at the greater length.  Then at these maps the form completes the linearisation with
the sign `s`. -/
theorem exists_evaluations_of_inverse {k : Fin 3} {U D : C(closedBall (0 : ℂ) 1, X)} {s : ℤ}
    {M C B r₀ : ℝ} (hr₀ : 0 < r₀)
    (happ : ∀ m > 0, ∃ ε > 0, ∃ δ > 0, ∃ T₀ : ℝ, ∀ L₀ > T₀,
      ∃ (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) (Ψ : (ℝ × ℝ) × X → Fin d → ℂ)
        (V : Set ((ℝ × ℝ) × (Fin d → ℂ))) (W : Set ((ℝ × ℝ) × X)) (ρ R : ℝ) (q₀ : ℝ × ℝ)
        (ℓ : (Fin d → ℂ) →L[ℝ] ℝ) (g : Punctured.PuncturedSections d isSpaced_zero p)
        (c : GLUB.Coefficients (puncturedMeasure ({0} : Finset ℝ)) p (Fin d → ℂ))
        (E : Punctured.PuncturedSections d isSpaced_zero p ≃L[ℝ]
          Lp (Fin d → ℂ) p (puncturedMeasure ({0} : Finset ℝ)) × ℝ),
        IsTriangleChart Tα Tβ Tγ (x : X) y v Φ Ψ V W ρ R ∧
        q₀ ∈ ContactIndependence.triangleStrip ∧
        Punctured.rep g ∈ triangleSections d ∧
        o.sign ψ K (triangleRep Φ K (Punctured.rep g)) (Continuation.evalBorder q₀ ℓ) = s ∧
        (c.bound ≤ C ∧ c.radius < ρ ∧
          (∀ q w, c.a q w = triangleLead Φ (fun _ : EuclideanSpace ℝ (Fin 0) => K) q (0, w)) ∧
          ∀ q w, c.b q w = Punctured.scaledZero {(0 : ℝ)}
            (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => K) q (0, w)) ∧
        (‖g‖ ≤ B ∧ ‖ℓ‖ ≤ B ∧ ∀ q, ‖Punctured.rep g q‖ + r₀ ≤ c.radius) ∧
        (∀ w, E w = (fderiv ℝ (triangleEquation (p := p) Φ K) g w, ℓ (Punctured.rep w q₀))) ∧
        ‖(E.symm : Lp (Fin d → ℂ) p (puncturedMeasure ({0} : Finset ℝ)) × ℝ →L[ℝ]
          Punctured.PuncturedSections d isSpaced_zero p)‖ ≤ M ∧
        ‖triangleEquation (p := p) Φ K g‖ ≤ m ∧
        (∀ a, ∀ T ∈ Icc L₀ (L₀ + δ),
          GLUB.IsSplicedAt (fun s t => U (vertexReading k s t))
            (fun s t => D (GLUB.stripPointIn s t)) ε 0 T (fun s t => ev a (vertexReading k s t)) →
          ∀ q ∈ FloerAnalysis.triangleStrip, (q, stripForm (ev a) q) ∈ W ∧
            ‖Ψ (q, stripForm (ev a) q) - Punctured.rep g q‖ ≤ m) ∧
        ∀ a b,
          GLUB.IsSplicedAt (fun s t => U (vertexReading k s t))
            (fun s t => D (GLUB.stripPointIn s t)) ε 0 L₀ (fun s t => ev a (vertexReading k s t)) →
          GLUB.IsSplicedAt (fun s t => U (vertexReading k s t))
            (fun s t => D (GLUB.stripPointIn s t)) ε 0 (L₀ + δ)
            (fun s t => ev b (vertexReading k s t)) →
          triangleCoordinate Ψ q₀ ℓ (ev b) < triangleCoordinate Ψ q₀ ℓ (ev a)) :
    ∃ ε > 0, ∃ δ > 0, ∃ T₀ : ℝ, ∀ L₀ > T₀,
      ∃ (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) (Ψ : (ℝ × ℝ) × X → Fin d → ℂ)
        (V : Set ((ℝ × ℝ) × (Fin d → ℂ))) (W : Set ((ℝ × ℝ) × X)) (ρ R : ℝ) (q₀ : ℝ × ℝ)
        (ℓ : (Fin d → ℂ) →L[ℝ] ℝ),
        IsTriangleChart Tα Tβ Tγ (x : X) y v Φ Ψ V W ρ R ∧
        q₀ ∈ ContactIndependence.triangleStrip ∧
        (∀ a, ∀ T ∈ Icc L₀ (L₀ + δ),
          GLUB.IsSplicedAt (fun s t => U (vertexReading k s t))
            (fun s t => D (GLUB.stripPointIn s t)) ε 0 T (fun s t => ev a (vertexReading k s t)) →
          ∃ ξ : Punctured.PuncturedSections d isSpaced_zero p,
            IsTriangleSection Φ ρ (Punctured.rep ξ) (ev a) ∧
            (Function.Bijective fun w : Punctured.PuncturedSections d isSpaced_zero p =>
              (fderiv ℝ (triangleEquation (p := p) Φ K) ξ w, ℓ (Punctured.rep w q₀))) ∧
            o.sign ψ K (triangleRep Φ K (Punctured.rep ξ)) (Continuation.evalBorder q₀ ℓ) = s) ∧
        ∀ a b,
          GLUB.IsSplicedAt (fun s t => U (vertexReading k s t))
            (fun s t => D (GLUB.stripPointIn s t)) ε 0 L₀ (fun s t => ev a (vertexReading k s t)) →
          GLUB.IsSplicedAt (fun s t => U (vertexReading k s t))
            (fun s t => D (GLUB.stripPointIn s t)) ε 0 (L₀ + δ)
            (fun s t => ev b (vertexReading k s t)) →
          triangleCoordinate Ψ q₀ ℓ (ev b) < triangleCoordinate Ψ q₀ ℓ (ev a) := by
  obtain ⟨m, hm, hmr, hseg⟩ :=
    exists_bijective_segment_of_inverse (d := d) (p := p) hp hp' M C B hr₀
  obtain ⟨ε, hε, δ, hδ, T₀, h⟩ := happ m hm
  refine ⟨ε, hε, δ, hδ, T₀, fun L₀ hL => ?_⟩
  obtain ⟨Φ, Ψ, V, W, ρ, R, q₀, ℓ, g, c, E, hc, hq₀, hg, hs, ⟨hcC, hcρ, hca, hcb⟩,
    ⟨hgB, hℓB, hgr⟩, hE, hEn, hdef, hread, hends⟩ := h L₀ hL
  obtain ⟨R', hab⟩ := hS.coeff _ _ _ _ _ _ hc
  refine ⟨Φ, Ψ, V, W, ρ, R, q₀, ℓ, hc, hq₀, fun a T hT hsp => ?_, hends⟩
  have hread' := hread a T hT hsp
  obtain ⟨ξ, hξ⟩ := hsec _ _ _ _ _ _ hc a (c.radius - r₀ + m) (by linarith) fun q hq =>
    ⟨(hread' q hq).1, (norm_le_norm_add_norm_sub' _ _).trans
      (add_le_add (by linarith [hgr q]) (hread' q hq).2)⟩
  obtain ⟨hξs, hzero⟩ := hA.good _ _ _ _ _ _ hc a ξ hξ
  obtain ⟨hb, hsign⟩ := sign_eval_eq_of_segment (o := o) hS hA hK hp hp' hc hξ hg
    ⟨c.radius - r₀, by linarith, fun q => by linarith [hgr q]⟩ hq₀
    (hseg hab c hcC hcρ hca hcb g q₀ ℓ E hgB hℓB hgr hE hEn hdef (ξ - g)
      (by rwa [add_sub_cancel]) fun q => by
        rw [map_sub, Pi.sub_apply]
        by_cases hq : q ∈ FloerAnalysis.triangleStrip
        · rw [← (hc.inverse_stripForm hξ hq).2]
          exact (hread' q hq).2
        · rw [hξs.1.1 q hq, hg.1.1 q hq, sub_self, norm_zero]
          exact hm.le)
  exact ⟨ξ, hξ, hb, hsign.trans hs⟩

end FarFloer.Signs

end
