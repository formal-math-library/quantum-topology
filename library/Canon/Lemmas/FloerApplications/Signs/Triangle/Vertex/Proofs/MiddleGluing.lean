/-
Lemmas only: a rigid triangle and a regular disc at the middle vertex are glued with their sign.
-/
import Canon.Lemmas.FloerApplications.Signs.EvalDiscPiece
import Canon.Lemmas.FloerApplications.Signs.Triangle.Proofs.BottomPieces
import Canon.Lemmas.FloerApplications.Signs.Triangle.Vertex.Proofs.CornerSigned
import Canon.Lemmas.FloerApplications.Signs.Triangle.Vertex.Proofs.Direction

/-!
# Gluing with signs at the middle vertex

A rigid triangle and a regular disc of index one that arrives at its middle vertex are pieces in
joined chart families, the disc normalised by the value of a form that grows along it.  The
opposite form falls along the disc, so its value at the point moved down is lower at longer necks.
Where along late necks it completes the linearisation at approximate sections near the two, with
the sign of the disc times that of the triangle, turned by the degree of the first corner and
negated, the configuration is glued with that product not negated.

## Main results

* `FarFloer.Signs.exists_norm_rep_le_of_corner`: sections are small deep at the middle vertex.
* `FarFloer.Signs.isGluedWithSign_of_joinedCorner`: the configuration in joined chart families.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory HeegaardFloer HeegaardFloer.PathCoefficients SingularInstanton
open FloerAnalysis
open FloerAnalysis.Punctured (PuncturedPiece PuncturedSections rep)
open FarFloer.ContactIndependence (TriangleOrientation triangleSections cornerPoint
  cornerCoordinate)

noncomputable section

namespace FarFloer.Signs

/-- A section is small deep at the middle vertex. -/
theorem exists_norm_rep_le_of_corner {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    (ξ : PuncturedSections d isSpaced_zero p) {ε : ℝ} (hε : 0 < ε) :
    ∃ R, ∀ q ∈ FloerAnalysis.triangleStrip, (cornerCoord q).2 ≤ -R → ‖rep ξ q‖ ≤ ε := by
  obtain ⟨T, hT⟩ := Punctured.exists_norm_rep_le_of_end hp hp' ξ hε
  refine ⟨T, fun q hq hd => hT q (puncturedStrip_zero ▸ hq) (Or.inr
    ⟨0, Finset.mem_singleton_self 0, ?_⟩)⟩
  rw [← Punctured.exp_height_cornerMap (c := 0) (equivRealProd_symm_mem hq).2, Real.exp_le_exp]
  show 2 * Real.pi * (cornerCoord q).2 ≤ _
  nlinarith [Real.pi_pos]

variable {d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ : Set X}
  {𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {oab : CoherentOrientation 𝒥ab Tα Tβ} {obc : CoherentOrientation 𝒥bc Tβ Tγ}
  {oac : CoherentOrientation 𝒥ac Tα Tγ} {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)} {G : Set ↥(Tα ∩ Tβ)}
  (o : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G) {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {x : ↥(Tα ∩ Tβ)} {y' y : ↥(Tβ ∩ Tγ)} {v : ↥(Tα ∩ Tγ)}
  {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}

/-- **The configuration at the middle vertex.**  In joined chart families along the pieces of a
rigid triangle and of a disc arriving at its middle vertex, let the falling form complete, along
late necks, the linearisation at approximate sections within fixed bounds with minus the sign of
the configuration.  Then a gluable configuration of the two is glued with its sign. -/
theorem isGluedWithSign_of_joinedCorner (hK : K ∈ 𝒦) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hS : IsTriangleSetting Tα Tβ Tγ (x : X) y' v Jab Jbc Jac K)
    {A : Type*} [TopologicalSpace A] {ev : A → C(closedBall (0 : ℂ) 1, X)}
    {χ : TriangleClass Tα Tβ Tγ (x : X) y' v} (hA : IsTriangleSpace p K χ ev)
    (hchart : ∀ a : A, ∃ e : OpenPartialHomeomorph A ℝ, a ∈ e.source)
    {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ₁ Ψ₂ : (ℝ × ℝ) × X → Fin d → ℂ}
    {V₁ V₂ : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W₁ W₂ : Set ((ℝ × ℝ) × X)} {O₁ : Set (ℝ × ℝ)}
    {g : ℝ × ℝ → ℝ × ℝ} {ρ R r : ℝ}
    (hJ : IsJoinedCorner Tα Tβ Tγ (x : X) y' y v Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ O₁ g ρ R) (hr : r < ρ)
    {c : TriangleClass Tα Tβ Tγ (x : X) y v} {u : C(closedBall (0 : ℂ) 1, X)}
    (hu : u (vertexPoint 1) = (y : X)) {φ : WhitneyClass Tβ Tγ (y' : X) y}
    {w : C(closedBall (0 : ℂ) 1, X)} (hw : IsWhitneyDisk Tβ Tγ (y' : X) y w)
    {O : Set C(closedBall (0 : ℂ) 1, X)}
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂]
    [NormedSpace ℝ E₂] {Qt : PuncturedPiece (CR.realSubspace d) isSpaced_zero p E₁}
    {Qd : PuncturedPiece (CR.realSubspace d) Punctured.isSpaced_empty p E₂} {p₀ : ℝ × ℝ}
    {ℓ : (Fin d → ℂ) →L[ℝ] ℝ} {π : PuncturedSections d Punctured.isSpaced_empty p →L[ℝ] ℝ}
    {xD : PuncturedSections d Punctured.isSpaced_empty p}
    (hQt : IsRigidPiece o K c u Φ₁ ρ r Qt)
    (hQd : IsEvaluatedDisc obc φ O Jbc w Φ₂ Ψ₂ ρ r Qd p₀ ℓ π xD)
    (hglue : IsVertexGluable ev 1 u (Duality.halfTurn w))
    (hne₁ : ∃ s t, u (vertexReading 1 s t) ≠ u (vertexPoint (1 - 1)))
    (hne₂ : ∃ s t, Duality.halfTurn w (GLUB.stripPointIn s t) ≠
      Duality.halfTurn w (vertexPoint 0))
    (hsec : ∀ (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) (Ψ : (ℝ × ℝ) × X → Fin d → ℂ)
      (V : Set ((ℝ × ℝ) × (Fin d → ℂ))) (W : Set ((ℝ × ℝ) × X)) (ρ R : ℝ),
      IsTriangleChart Tα Tβ Tγ (x : X) y' v Φ Ψ V W ρ R → ∀ (a : A) (r : ℝ), r < ρ →
      (∀ q ∈ FloerAnalysis.triangleStrip,
        (q, stripForm (ev a) q) ∈ W ∧ ‖Ψ (q, stripForm (ev a) q)‖ ≤ r) →
      ∃ η : PuncturedSections d isSpaced_zero p, IsTriangleSection Φ ρ (rep η) (ev a))
    {M C B r₀ : ℝ} (hr₀ : 0 < r₀)
    (hcut : ∀ m > 0, ∃ N₁ : ℝ, ∀ N ≥ N₁, ∃ T₁ : ℝ, ∀ T > T₁,
      ∃ (g₀ : PuncturedSections d isSpaced_zero p)
        (cf : GLUB.Coefficients (puncturedMeasure ({0} : Finset ℝ)) p (Fin d → ℂ))
        (E : PuncturedSections d isSpaced_zero p ≃L[ℝ]
          Lp (Fin d → ℂ) p (puncturedMeasure ({0} : Finset ℝ)) × ℝ),
        rep g₀ ∈ triangleSections d ∧
        o.sign χ K (triangleRep (glueCornerChart N T g Φ₁ Φ₂) K (rep g₀))
          (Continuation.evalBorder (cornerPoint (p₀.1, p₀.2 - 2 * T)) (-ℓ)) =
          -((-1) ^ (o.degree x).val * (obc.diskSign Jbc φ O * o.triangleSign K c u)) ∧
        (cf.bound ≤ C ∧ cf.radius < ρ ∧
          (∀ q w, cf.a q w = triangleLead (glueCornerChart N T g Φ₁ Φ₂)
            (fun _ : EuclideanSpace ℝ (Fin 0) => K) q (0, w)) ∧
          ∀ q w, cf.b q w = Punctured.scaledZero {(0 : ℝ)}
            (triangleZero (glueCornerChart N T g Φ₁ Φ₂) fun _ : EuclideanSpace ℝ (Fin 0) => K)
              q (0, w)) ∧
        (‖g₀‖ ≤ B ∧ ∀ q, ‖rep g₀ q‖ + r₀ ≤ cf.radius) ∧
        (∀ η, E η = (fderiv ℝ (triangleEquation (p := p) (glueCornerChart N T g Φ₁ Φ₂) K) g₀ η,
          (-ℓ) (rep η (cornerPoint (p₀.1, p₀.2 - 2 * T))))) ∧
        ‖(E.symm : Lp (Fin d → ℂ) p (puncturedMeasure ({0} : Finset ℝ)) × ℝ →L[ℝ]
          PuncturedSections d isSpaced_zero p)‖ ≤ M ∧
        ‖triangleEquation (p := p) (glueCornerChart N T g Φ₁ Φ₂) K g₀‖ ≤ m ∧
        ∀ q ∈ FloerAnalysis.triangleStrip, ‖rep g₀ q -
          (if -T ≤ (cornerCoord q).2 then rep Qt.sol q
            else rep Qd.sol (cornerCoordinate q + (0, 2 * T)))‖ ≤ m) :
    IsGluedWithSign ev 1 u (Duality.halfTurn w) (positiveTriangleCoordinates o p K χ ev)
      ((-1) ^ (o.degree x).val * (obc.diskSign Jbc φ O * o.triangleSign K c u)) := by
  have hp₀ : p₀ ∈ HeegaardFloer.strip := ⟨Ioo_subset_Icc_self hQd.point.1, mem_univ _⟩
  obtain ⟨v₀, hv₀, hder⟩ := hQd.speed
  have hfall : HasDerivAt (fun h => (-ℓ) (Ψ₂ (p₀, stripForm w (p₀.1, p₀.2 + h)))) (-v₀) 0 := by
    refine hder.neg.congr_of_eventuallyEq (Eventually.of_forall fun h => ?_)
    show _ = -coordinate Ψ₂ p₀ ℓ h w
    simp [coordinate, Continuation.stripForm_translate h w hp₀]
  have hnode : Duality.halfTurn w (vertexPoint 2) = u (vertexPoint 1) :=
    ((Duality.isWhitneyDisk_halfTurn hw).1 _ rfl).trans hu.symm
  have hrad : r / 2 ≤ r := half_le_self
    (by linarith [(norm_nonneg (rep Qt.sol 0)), hQt.norm_le 0])
  have heval := exists_corner_evaluations o hS hA hK hp hp' hsec hJ hr
    (ξ₁ := rep Qt.sol) (ξ₂ := rep Qd.sol)
    (fun q _ => by linarith [hQt.norm_le q, norm_nonneg (rep Qt.sol q)])
    (fun q hq => (hQd.map_sol q hq).2.trans hrad)
    (fun ε hε => exists_norm_rep_le_of_corner hp hp' Qt.sol hε)
    hQt.isTriangleSection.2 (fun q hq => (hQd.map_sol q hq).1) hnode hp₀
    (neg_lt_zero.2 hv₀) hfall hr₀ hcut
  simpa using isGluedWithSign_of_evaluations hS hA hK hp hp' hchart hnode hne₁ hne₂ hglue heval

end FarFloer.Signs

end
