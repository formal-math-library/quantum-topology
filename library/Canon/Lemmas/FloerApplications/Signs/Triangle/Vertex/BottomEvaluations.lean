/-
Approximate sections and evaluations along the neck at the first vertex.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Vertex.BottomClose
import Canon.Lemmas.FloerApplications.Signs.Triangle.Vertex.BottomComparison
import Canon.Lemmas.FloerApplications.Signs.Triangle.Vertex.BottomNear
import Canon.Lemmas.FloerApplications.Signs.Triangle.Vertex.BottomReadings
import Canon.Lemmas.FloerApplications.Signs.Triangle.Vertex.TopEvaluations

/-!
# Evaluations at the first vertex

At a long neck `2 T` the spliced section, read in the frame of the triangle, approximates the
triangles spliced at the vertex `-i` at lengths near `2 T`.  So their sections are near it in norm,
where the evaluation at the disc has one sign.  A form that falls along the disc is lower at the
greater length, as the disc is moved later.

## Main results

* `FarFloer.Signs.exists_norm_rep_sol_end_le`: a piece is small at its infinite ends.
* `FarFloer.Signs.norm_rep_frame_gluedSection_le`: the bound of the spliced section in the frame.
* `FarFloer.Signs.sign_bottom_member`: the sign at members near the spliced section.
* `FarFloer.Signs.exists_bottom_approximations`: the approximations along the neck.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory
open FloerAnalysis FloerAnalysis.Punctured
open FarFloer.ContactIndependence (TriangleDeterminantOrientation triangleSections)
open HeegaardFloer (strip)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {C : Bool → Finset ℝ} {hC : ∀ k, IsSpaced (C k)} {G : Bool → Type*}
  [∀ k, NormedAddCommGroup (G k)] [∀ k, NormedSpace ℝ (G k)]
  {P : ∀ k, PuncturedPiece (CR.realSubspace d) (hC k) p (G k)} {r : ℝ}

/-- A section on a punctured strip is small at both infinite ends. -/
theorem exists_norm_rep_sol_end_le (hp : 2 < p) (hp' : p ≠ ⊤) (k : Bool) {δ : ℝ} (hδ : 0 < δ) :
    ∃ R', 0 < R' ∧ ∀ q ∈ puncturedStrip (C k), R' ≤ |q.2| → ‖rep (P k).sol q‖ ≤ δ := by
  obtain ⟨T, hT⟩ := exists_norm_rep_le_of_end hp hp' (P k).sol hδ
  exact ⟨max T 1, by positivity, fun q hq h => hT q hq (.inl ((le_max_left _ _).trans h))⟩

/-- The spliced section in the frame of the triangle is within half the radius. -/
theorem norm_rep_frame_gluedSection_le (hp : 2 < p) (hp' : p ≠ ⊤) (hC₁ : C false = ∅)
    (hrad : ∀ k, (P k).coeff.radius = r) {T : ℝ} (hN : IsLongNeck C T) (q : ℝ × ℝ) :
    ‖rep (frameSections (j := true) hC hC₁ hN (gluedSection P hN)) q‖ ≤ r / 2 := by
  obtain ⟨Jt, hJt⟩ := exists_jets (d := d) (hC := hN.isSpaced hC) hp hp'
  have hr0 : 0 < r := hrad false ▸ (P false).coeff.radius_pos
  rw [rep_frameSections]
  refine norm_rep_le_of_ae_norm_le _ (half_pos hr0).le ?_ _
  have hst : IsStoredJets Jt := fun η => by
    filter_upwards [hJt η, rep_ae_eq η] with q h₁ h₂
    exact ⟨h₁.1.trans h₂.symm, h₁.2⟩
  filter_upwards [ae_norm_val_gluedSection_le P hN hrad hst, hst (gluedSection P hN)] with x h₁ h₂
  rwa [← h₂.1]

variable {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ : Set X}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)}
  (o : TriangleDeterminantOrientation Tα Tβ Tγ 𝒦)
  {Jab Jbc Jac : HeegaardFloer.EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {x x' : ↥(Tα ∩ Tβ)} {y : ↥(Tβ ∩ Tγ)} {v : ↥(Tα ∩ Tγ)}
  {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ₁ Ψ₂ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V₁ V₂ : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W₁ W₂ : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}
  {u₀ D : C(closedBall (0 : ℂ) 1, X)} {A : Type*} [TopologicalSpace A]
  {ev : A → C(closedBall (0 : ℂ) 1, X)} {χ : TriangleClass Tα Tβ Tγ (x : X) y v}

/-- The good zeros of the space within `m` of the spliced section in the values are near it in
norm, so the evaluation at the disc completes the linearisation there with the sign `s`. -/
theorem sign_bottom_member (hp : 2 < p) (hp' : p ≠ ⊤) (hC₁ : C false = ∅) (hC₂ : C true = {0})
    (hrad : ∀ k, (P k).coeff.radius = r) {T : ℝ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))}
    {W : Set ((ℝ × ℝ) × X)} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {R : ℝ}
    (hc : IsTriangleChart Tα Tβ Tγ (x : X) y v (glueBottom T Φ₁ Φ₂) Ψ V W ρ R)
    (hA : IsTriangleSpace p K χ ev) (hN : IsLongNeck C T) {m mN δs : ℝ}
    (hnear : ∀ ξ : PuncturedSections d (hC true) p,
      puncturedMap (triangleLead (glueBottom T Φ₁ Φ₂) fun _ : EuclideanSpace ℝ (Fin 0) => K)
          (triangleZero (glueBottom T Φ₁ Φ₂) fun _ : EuclideanSpace ℝ (Fin 0) => K) (0, ξ) = 0 →
      (∀ q, ‖rep ξ q - rep (frameSections (j := true) hC hC₁ hN (gluedSection P hN)) q‖ ≤ mN) →
      ‖ξ - frameSections (j := true) hC hC₁ hN (gluedSection P hN)‖ ≤ δs)
    {q₀ : ℝ × ℝ} {ℓ : (Fin d → ℂ) →L[ℝ] ℝ} {s : ℤ}
    (hsign : ∀ ξ : PuncturedSections d (hC true) p, rep ξ ∈ triangleSections d →
      (∀ q, ‖rep ξ q‖ ≤ 3 * r / 4) →
      ‖ξ - frameSections (j := true) hC hC₁ hN (gluedSection P hN)‖ ≤ δs →
      ∀ (u : C(closedBall (0 : ℂ) 1, X)) (hu : IsWhitneyTriangle Tα Tβ Tγ (x : X) y v u),
      IsTriangleSection (glueBottom T Φ₁ Φ₂) ρ (rep ξ) u →
        (Function.Bijective fun w : PuncturedSections d (hC true) p =>
          (fderiv ℝ (fun η : PuncturedSections d (hC true) p => puncturedMap
              (triangleLead (glueBottom T Φ₁ Φ₂) fun _ : EuclideanSpace ℝ (Fin 0) => K)
              (triangleZero (glueBottom T Φ₁ Φ₂) fun _ : EuclideanSpace ℝ (Fin 0) => K) (0, η)) ξ w,
            ℓ (rep w q₀))) ∧
        o.sign (Quot.mk _ ⟨u, hu⟩) K (triangleRep (glueBottom T Φ₁ Φ₂) K (rep ξ))
            (Continuation.evalBorder q₀ ℓ) = s)
    (hmN : m ≤ mN) (hmr : m ≤ r / 4) (hm : 0 ≤ m) (a : A)
    (ξ : PuncturedSections d isSpaced_zero p)
    (hξ : IsTriangleSection (glueBottom T Φ₁ Φ₂) ρ (rep ξ) (ev a))
    (hξm : ∀ q ∈ triangleStrip,
      ‖rep ξ q - rep (frameSections (j := true) hC hC₁ hN (gluedSection P hN)) q‖ ≤ m) :
    (Function.Bijective fun w : PuncturedSections d isSpaced_zero p =>
      (fderiv ℝ (triangleEquation (p := p) (glueBottom T Φ₁ Φ₂) K) ξ w, ℓ (rep w q₀))) ∧
    o.sign χ K (triangleRep (glueBottom T Φ₁ Φ₂) K (rep ξ)) (Continuation.evalBorder q₀ ℓ) = s := by
  obtain ⟨hu, hχ⟩ := hA.class_eq a
  obtain ⟨hgood, hzero⟩ := hA.good _ _ _ _ _ _ hc a ξ hξ
  refine eval_of_puncture_eq (hC' := hC true) hC₂ (Q := fun f =>
    o.sign χ K (triangleRep (glueBottom T Φ₁ Φ₂) K f) (Continuation.evalBorder q₀ ℓ) = s)
    (fun ζ h₁ h₂ h₃ h₄ => ?_) ξ hξ hgood hzero hξm
  have hsup : ∀ q,
      ‖rep ζ q - rep (frameSections (j := true) hC hC₁ hN (gluedSection P hN)) q‖ ≤ m := fun q => by
    by_cases hq : q ∈ triangleStrip
    · exact h₄ q hq
    · have hq' : q ∉ puncturedStrip (C true) := by rwa [hC₂, puncturedStrip_zero]
      rw [rep_of_notMem _ hq', rep_of_notMem _ hq', sub_self, norm_zero]
      exact hm
  have hb : ∀ q, ‖rep ζ q‖ ≤ 3 * r / 4 := fun q => by
    linarith [hsup q, norm_rep_frame_gluedSection_le (P := P) hp hp' hC₁ hrad hN q,
      norm_le_norm_add_norm_sub' (rep ζ q)
        (rep (frameSections (j := true) hC hC₁ hN (gluedSection P hN)) q)]
  obtain ⟨hbij, hs⟩ := hsign ζ h₂ hb (hnear _ h₃ fun q => (hsup q).trans hmN) (ev a) hu h₁
  exact ⟨hbij, hχ ▸ hs⟩

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- In charts joined at the first vertex maps spliced there at lengths near `2 T` read within `m`
of the spliced section in the frame of the triangle. -/
theorem exists_readings_bottom
    (hJ : IsJoinedBottom Tα Tβ Tγ (x : X) x' y v Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R) (hr : r < ρ)
    (hp : 2 < p) (hp' : p ≠ ⊤) (hC₁ : C false = ∅) (hC₂ : C true = {0})
    (hrad : ∀ k, (P k).coeff.radius = r)
    (hu₀ : IsTriangleSection Φ₂ ρ (rep (P true).sol) u₀)
    (hsol₁ : ∀ q ∈ strip, stripForm D q = Φ₁ (q, rep (P false).sol q))
    (hnode : u₀ (vertexPoint 2) = D (vertexPoint 0)) {m : ℝ} (hm : 0 < m) (hmr : m ≤ r / 4) :
    ∃ ε > 0, ∃ δ > 0, ∃ T₀, ∀ T > T₀, ∀ hN : IsLongNeck C T,
      ∀ L ∈ Icc (2 * T - δ) (2 * T + δ), ∀ u : C(closedBall (0 : ℂ) 1, X),
      GLUB.IsSplicedAt (fun s t => u₀ (vertexReading 2 s t))
        (fun s t => Duality.halfTurn D (GLUB.stripPointIn s t)) ε 0 L
        (fun s t => u (vertexReading 2 s t)) →
      ∀ q ∈ triangleStrip, (q, stripForm u q) ∈ glueBottomSet T R W₁ W₂ ∧
        ‖glueBottom T Ψ₁ Ψ₂ (q, stripForm u q)‖ ≤ r ∧
        ‖glueBottom T Ψ₁ Ψ₂ (q, stripForm u q) -
          rep (frameSections (j := true) hC hC₁ hN (gluedSection P hN)) q‖ ≤ m := by
  have hr0 : 0 < r := hrad false ▸ (P false).coeff.radius_pos
  have hin₁ : ∀ q ∈ strip, q ∈ puncturedStrip (C false) := fun q hq =>
    ⟨hq, fun c hc => absurd hc (by simp [hC₁])⟩
  obtain ⟨ε₂, hε₂, Tc, hclose⟩ := hJ.exists_dist_preSection_le hr (ξ₁ := rep (P false).sol)
    (ξ₂ := rep (P true).sol) (w := stripForm D) (f := stripForm u₀)
    (fun q _ => (norm_rep_sol_le hrad false q).trans (by linarith))
    (fun q _ => (norm_rep_sol_le hrad true q).trans (by linarith))
    (fun δ hδ => by
      obtain ⟨R', -, h⟩ := exists_norm_rep_sol_end_le (P := P) hp hp' false hδ
      exact ⟨R', fun q hq hq' => h q (hin₁ q hq) (hq'.trans (le_abs_self _))⟩)
    (fun δ hδ => by
      obtain ⟨R', hR', h⟩ := exists_norm_rep_sol_end_le (P := P) hp hp' true hδ
      refine ⟨R', fun q hq hq' => h q ?_ ((le_neg.1 hq').trans (neg_le_abs _))⟩
      rw [hC₂, puncturedStrip_zero]
      exact ⟨hq, fun h0 => by
        rw [mem_singleton_iff.1 h0] at hq'
        linarith [show (0 : ℝ) ≤ -R' from hq']⟩)
    hsol₁ hu₀.2 hm
  obtain ⟨ε, hε, δ, hδ, Tr, hread⟩ := exists_dist_bottomReading_le hnode hε₂
  refine ⟨ε, hε, δ, hδ, max Tc Tr, fun T hT hN L hL u hu q hq => ?_⟩
  obtain ⟨hTc, hTr⟩ := max_lt_iff.1 hT
  obtain ⟨h₁, -, h₃⟩ := hclose T hTc (stripForm u) (hread T hTr L hL u hu) q hq
  replace h₃ : ‖glueBottom T Ψ₁ Ψ₂ (q, stripForm u q) -
      rep (frameSections (j := true) hC hC₁ hN (gluedSection P hN)) q‖ ≤ m := by
    rwa [rep_frame_gluedSection hC₁ hC₂ P hN hq]
  refine ⟨h₁, ?_, h₃⟩
  linarith [norm_le_norm_add_norm_sub' (glueBottom T Ψ₁ Ψ₂ (q, stripForm u q))
      (rep (frameSections (j := true) hC hC₁ hN (gluedSection P hN)) q),
    norm_rep_frame_gluedSection_le (P := P) hp hp' hC₁ hrad hN q]

/-- **The approximations at the first vertex.**  Where the evaluation at the disc completes the
linearisation near the spliced section with the sign `s` and falls along the disc, the spliced
sections approximate the maps spliced along short intervals of late lengths, with that sign, and
the value of the form is lower at the far end. -/
theorem exists_bottom_approximations [∀ k, CompleteSpace (G k)]
    (hS : IsTriangleSetting Tα Tβ Tγ (x : X) y v Jab Jbc Jac K)
    (hJ : IsJoinedBottom Tα Tβ Tγ (x : X) x' y v Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R) (hr : r < ρ)
    (hC₁ : C false = ∅) (hC₂ : C true = {0}) (hrad : ∀ k, (P k).coeff.radius = r)
    (hreg : ∀ k, (P k).IsNondegenerate)
    (ha₁ : ∀ q w, (P false).coeff.a q w =
      TR.chartLead Φ₁ (fun _ : EuclideanSpace ℝ (Fin 0) => Jab) q (0, w))
    (hb₁ : ∀ q w, (P false).coeff.b q w =
      scaledZero (C false) (TR.chartZero Φ₁ fun _ : EuclideanSpace ℝ (Fin 0) => Jab) q (0, w))
    (ha₂ : ∀ q w, (P true).coeff.a q w =
      triangleLead Φ₂ (fun _ : EuclideanSpace ℝ (Fin 0) => K) q (0, w))
    (hb₂ : ∀ q w, (P true).coeff.b q w =
      scaledZero (C true) (triangleZero Φ₂ fun _ : EuclideanSpace ℝ (Fin 0) => K) q (0, w))
    (hfun : ∀ k, ∃ L, 0 ≤ L ∧ ∀ ξ : PuncturedSections d (hC k) p, ∀ m : ℝ,
      (∀ q, ‖rep ξ q‖ ≤ m) → ‖(P k).functional ξ‖ ≤ L * m)
    (hu₀ : IsTriangleSection Φ₂ ρ (rep (P true).sol) u₀)
    (hsol₁ : ∀ q ∈ strip, stripForm D q = Φ₁ (q, rep (P false).sol q))
    (hnode : u₀ (vertexPoint 2) = D (vertexPoint 0))
    (hp : 2 < p) (hp' : p ≠ ⊤) (hA : IsTriangleSpace p K χ ev) {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ strip)
    {ℓ : (Fin d → ℂ) →L[ℝ] ℝ} {c₀ : ℝ} (hc₀ : c₀ < 0)
    (hder : HasDerivAt (fun h => ℓ (Ψ₁ (p₀, stripForm D (p₀.1, p₀.2 + h)))) c₀ 0) {s : ℤ}
    (hsign : ∃ δ > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∀ (hN : IsLongNeck C T)
      (ξ : PuncturedSections d (hC true) p), rep ξ ∈ triangleSections d →
      (∀ q, ‖rep ξ q‖ ≤ 3 * r / 4) →
      ‖ξ - frameSections (j := true) hC hC₁ hN (gluedSection P hN)‖ ≤ δ →
      ∀ (u : C(closedBall (0 : ℂ) 1, X)) (hu : IsWhitneyTriangle Tα Tβ Tγ (x : X) y v u),
      IsTriangleSection (glueBottom T Φ₁ Φ₂) ρ (rep ξ) u →
        (Function.Bijective fun w : PuncturedSections d (hC true) p =>
          (fderiv ℝ (fun η : PuncturedSections d (hC true) p => puncturedMap
              (triangleLead (glueBottom T Φ₁ Φ₂) fun _ : EuclideanSpace ℝ (Fin 0) => K)
              (triangleZero (glueBottom T Φ₁ Φ₂) fun _ : EuclideanSpace ℝ (Fin 0) => K) (0, η)) ξ w,
            ℓ (rep w (p₀.1, p₀.2 - 2 * T)))) ∧
        o.sign (Quot.mk _ ⟨u, hu⟩) K (triangleRep (glueBottom T Φ₁ Φ₂) K (rep ξ))
            (Continuation.evalBorder (p₀.1, p₀.2 - 2 * T) ℓ) = s) :
    ∃ ε > 0, ∃ δ > 0, ∃ T₀ : ℝ, ∀ L₀ > T₀,
      ∃ (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) (Ψ : (ℝ × ℝ) × X → Fin d → ℂ)
        (V : Set ((ℝ × ℝ) × (Fin d → ℂ))) (W : Set ((ℝ × ℝ) × X)) (ρ R : ℝ) (q₀ : ℝ × ℝ)
        (ℓ : (Fin d → ℂ) →L[ℝ] ℝ) (r m : ℝ) (g : ℝ × ℝ → Fin d → ℂ),
        IsTriangleChart Tα Tβ Tγ (x : X) y v Φ Ψ V W ρ R ∧
        q₀ ∈ ContactIndependence.triangleStrip ∧ r < ρ ∧
        (∀ a, ∀ T ∈ Icc L₀ (L₀ + δ),
          GLUB.IsSplicedAt (fun s t => u₀ (vertexReading 2 s t))
            (fun s t => Duality.halfTurn D (GLUB.stripPointIn s t)) ε 0 T
            (fun s t => ev a (vertexReading 2 s t)) →
          ∀ q ∈ triangleStrip, (q, stripForm (ev a) q) ∈ W ∧
            ‖Ψ (q, stripForm (ev a) q)‖ ≤ r ∧ ‖Ψ (q, stripForm (ev a) q) - g q‖ ≤ m) ∧
        (∀ a (ξ : PuncturedSections d isSpaced_zero p),
          IsTriangleSection Φ ρ (rep ξ) (ev a) →
          (∀ q ∈ triangleStrip, ‖rep ξ q - g q‖ ≤ m) →
          (Function.Bijective fun w : PuncturedSections d isSpaced_zero p =>
            (fderiv ℝ (triangleEquation (p := p) Φ K) ξ w, ℓ (rep w q₀))) ∧
          o.sign χ K (triangleRep Φ K (rep ξ)) (Continuation.evalBorder q₀ ℓ) = s) ∧
        ∀ a b,
          GLUB.IsSplicedAt (fun s t => u₀ (vertexReading 2 s t))
            (fun s t => Duality.halfTurn D (GLUB.stripPointIn s t)) ε 0 L₀
            (fun s t => ev a (vertexReading 2 s t)) →
          GLUB.IsSplicedAt (fun s t => u₀ (vertexReading 2 s t))
            (fun s t => Duality.halfTurn D (GLUB.stripPointIn s t)) ε 0 (L₀ + δ)
            (fun s t => ev b (vertexReading 2 s t)) →
          triangleCoordinate Ψ q₀ ℓ (ev b) < triangleCoordinate Ψ q₀ ℓ (ev a) := by
  have hr0 : 0 < r := hrad false ▸ (P false).coeff.radius_pos
  have hp₀W : (p₀, stripForm D p₀) ∈ W₁ := by
    rw [hsol₁ p₀ hp₀]
    exact (hJ.fst.left_inv (p₀, rep (P false).sol p₀) (hJ.fst.subset_source ⟨hp₀,
      mem_ball_zero_iff.2 ((norm_rep_sol_le hrad false p₀).trans_lt (by linarith))⟩)).1
  obtain ⟨δs, hδs, Ts, hsign⟩ := hsign
  obtain ⟨mN, hmN, TN, hnear⟩ := hJ.exists_norm_sub_frame_le_of_zero (P := P) hS hp hp'
    (lt_add_one R) hC₁ hC₂ hr hrad hreg ha₁ hb₁ ha₂ hb₂ hfun hδs
  set m := min mN (r / 4)
  have hm : 0 < m := lt_min hmN (by linarith)
  obtain ⟨εr, hεr, δr, hδr, Tr, hread⟩ :=
    exists_readings_bottom hJ hr hp hp' hC₁ hC₂ hrad hu₀ hsol₁ hnode hm (min_le_right _ _)
  obtain ⟨δ, ⟨εc, hεc, Tc, hcmp⟩, hδ, hδr'⟩ := ((eventually_bottom_coordinate_lt (Ψ₂ := Ψ₂)
    hnode hJ.fst hp₀ hp₀W hder hc₀.ne).and (Ioo_mem_nhdsGT hδr)).exists
  obtain ⟨Tl, hTl⟩ := eventually_atTop.1 ((eventually_isLongNeck C).and
    ((eventually_gt_atTop (max (max Ts TN) (max Tr Tc))).and
      (eventually_gt_atTop (max |p₀.2| (R + 1)))))
  refine ⟨min εr εc, lt_min hεr hεc, δ, hδ, 2 * Tl, fun L₀ hL₀ => ?_⟩
  obtain ⟨T, rfl⟩ : ∃ T, L₀ = 2 * T - δ / 2 := ⟨(L₀ + δ / 2) / 2, by ring⟩
  obtain ⟨hN, hTmax, hTmax'⟩ := hTl T (by linarith)
  obtain ⟨⟨hTs, hTN⟩, hTr, hTc⟩ : (Ts < T ∧ TN < T) ∧ Tr < T ∧ Tc < T := by
    simpa only [max_lt_iff] using hTmax
  obtain ⟨hTp, hTR⟩ := max_lt_iff.1 hTmax'
  have hq₀ : ((p₀.1, p₀.2 - 2 * T) : ℝ × ℝ) ∈ ContactIndependence.triangleStrip :=
    ⟨⟨hp₀.1, mem_univ _⟩, fun h => by
      have h2 : p₀.2 - 2 * T = 0 := congrArg Prod.snd (mem_singleton_iff.1 h)
      linarith [le_abs_self p₀.2, abs_nonneg p₀.2]⟩
  have hc := hJ.isTriangleChart_glue (T := T) hTR.le
  refine ⟨_, _, _, _, ρ, _, (p₀.1, p₀.2 - 2 * T), ℓ, r, m,
    rep (frameSections (j := true) hC hC₁ hN (gluedSection P hN)), hc, hq₀, hr,
    fun a T' hT' hs => ?_, fun a ξ hξ hξm => ?_, fun a b ha hb => ?_⟩
  · exact hread T hTr hN T' ⟨by linarith [hT'.1], by linarith [hT'.2]⟩ (ev a)
      (hs.mono (lt_min hεr hεc) (min_le_left _ _))
  · exact sign_bottom_member o hp hp' hC₁ hC₂ hrad hc hA hN (hnear T hTN hN) (hsign T hTs hN)
      (min_le_left _ _) (min_le_right _ _) hm.le a ξ hξ hξm
  · rw [show 2 * T - δ / 2 + δ = 2 * T + δ / 2 by ring] at hb
    have h := hcmp T hTc (ev a) (ev b) (ha.mono (lt_min hεr hεc) (min_le_right _ _))
      (hb.mono (lt_min hεr hεc) (min_le_right _ _))
    exact sub_neg.1 (neg_of_mul_pos_right h hc₀.le)

end FarFloer.Signs

end
