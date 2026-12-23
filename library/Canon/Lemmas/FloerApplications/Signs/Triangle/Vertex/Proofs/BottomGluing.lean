/-
Lemmas only: a rigid triangle and a regular disc at the first vertex are glued with their sign.
-/
import Canon.Lemmas.FloerApplications.Signs.FallingForm
import Canon.Lemmas.FloerApplications.Signs.Triangle.Proofs.BottomPieces
import Canon.Lemmas.FloerApplications.Signs.Triangle.Vertex.BottomEvaluations
import Canon.Lemmas.FloerApplications.Signs.Triangle.Vertex.BottomSign
import Canon.Lemmas.FloerApplications.Signs.Triangle.Vertex.BottomSlice
import Canon.Lemmas.FloerApplications.Signs.Triangle.Vertex.Proofs.Evaluations

/-!
# Gluing with signs at the first vertex

A rigid triangle and a regular disc of index one that arrives at its first vertex are pieces in
joined chart families, the disc normalised by the value of a form.  The opposite form falls along
the disc and completes the linearisation along the neck with minus the product of the two signs,
and its value is lower at longer necks.  So the configuration is glued with that product.

## Main results

* `FarFloer.Signs.isGluedWithSign_of_bottomPieces`: the configuration in joined chart families.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory HeegaardFloer HeegaardFloer.PathCoefficients SingularInstanton
open FloerAnalysis FloerAnalysis.Punctured
open FarFloer.ContactIndependence (TriangleOrientation)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ Tγ : Set X}
  {𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {oab : CoherentOrientation 𝒥ab Tα Tβ} {obc : CoherentOrientation 𝒥bc Tβ Tγ}
  {oac : CoherentOrientation 𝒥ac Tα Tγ} {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)} {G : Set ↥(Tα ∩ Tβ)}
  (o : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G)

variable {F : Orientation.FramedTori (d := d) Tα Tβ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {x x' : ↥(Tα ∩ Tβ)} {y : ↥(Tβ ∩ Tγ)} {v : ↥(Tα ∩ Tγ)}
  {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}

/-- **The configuration at the first vertex.**  A rigid piece of a triangle and an evaluated piece
of a disc arriving at its first vertex, in chart families joined there, form a gluable
configuration that is glued with the product of their signs. -/
theorem isGluedWithSign_of_bottomPieces (hK : K ∈ 𝒦) (hp : 2 < p) (hp' : p ≠ ⊤) {S : ℝ}
    (hI : Orientation.complexPath d X ∈ 𝒥ab) (hF : F.ExtendsLocally)
    (hL : Continuation.IsStraightJoining Tα Tβ (fun _ => Jab) S) (hJab : Jab ∈ 𝒥ab)
    (hs : ∀ t ∈ Icc (0 : ℝ) 1, Scaling.scaledPath (fun _ _ => t) Jab ∈ 𝒥ab)
    (hS₁ : IsTriangleSetting Tα Tβ Tγ (x' : X) y v Jab Jbc Jac K)
    (hS₂ : IsTriangleSetting Tα Tβ Tγ (x : X) y v Jab Jbc Jac K)
    {A : Type*} [TopologicalSpace A] {ev : A → C(closedBall (0 : ℂ) 1, X)}
    {χ : TriangleClass Tα Tβ Tγ (x : X) y v} (hA₂ : IsTriangleSpace p K χ ev)
    (hchart : ∀ a : A, ∃ e : OpenPartialHomeomorph A ℝ, a ∈ e.source)
    {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ₁ Ψ₂ : (ℝ × ℝ) × X → Fin d → ℂ}
    {V₁ V₂ : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W₁ W₂ : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}
    (hJ : IsJoinedBottom Tα Tβ Tγ (x : X) x' y v Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R)
    {c : TriangleClass Tα Tβ Tγ (x' : X) y v} {u : C(closedBall (0 : ℂ) 1, X)}
    (hu : u ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) K c)
    {φ : WhitneyClass Tα Tβ (x : X) x'} {w : C(closedBall (0 : ℂ) 1, X)}
    (hw : w ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) Jab Tα Tβ (x : X) x' φ)
    {O : Set C(closedBall (0 : ℂ) 1, X)} {m : ℕ}
    {P : ∀ k, PuncturedPiece (CR.realSubspace d) (isSpaced_vertexPunctures (!k)) p
      (Fin (bif k then 0 else m) → ℝ)}
    {p₀ : ℝ × ℝ} {ℓ : (Fin d → ℂ) →L[ℝ] ℝ}
    {π : PuncturedSections d isSpaced_empty p →L[ℝ] ℝ} {xD : PuncturedSections d isSpaced_empty p}
    (ht : IsRigidPiece o K c u Φ₂ ρ (ρ / 2) (P true))
    (hd : IsEvaluatedDisc oab φ O Jab w Φ₁ Ψ₁ ρ (ρ / 2) (P false) p₀ ℓ π xD)
    (hglue : IsVertexGluable ev 2 u (Duality.halfTurn w))
    (hneck : Duality.halfTurn w (vertexPoint 2) = u (vertexPoint 2))
    (hne₁ : ∃ s t, u (vertexReading 2 s t) ≠ u (vertexPoint (2 - 1)))
    (hne₂ : ∃ s t, Duality.halfTurn w (GLUB.stripPointIn s t) ≠
      Duality.halfTurn w (vertexPoint 0))
    (hsec : ∀ (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) (Ψ : (ℝ × ℝ) × X → Fin d → ℂ)
      (V : Set ((ℝ × ℝ) × (Fin d → ℂ))) (W : Set ((ℝ × ℝ) × X)) (ρ R : ℝ),
      IsTriangleChart Tα Tβ Tγ (x : X) y v Φ Ψ V W ρ R → ∀ (a : A) (r : ℝ), r < ρ →
      (∀ q ∈ FloerAnalysis.triangleStrip,
        (q, stripForm (ev a) q) ∈ W ∧ ‖Ψ (q, stripForm (ev a) q)‖ ≤ r) →
      ∃ η : PuncturedSections d isSpaced_zero p, IsTriangleSection Φ ρ (rep η) (ev a)) :
    IsGluedWithSign ev 2 u (Duality.halfTurn w) (positiveTriangleCoordinates o p K χ ev)
      (oab.diskSign Jab φ O * o.triangleSign K c u) := by
  obtain ⟨hW, hψ, -, -⟩ := id hu
  obtain ⟨-, hWw, hqw, -⟩ := id hw
  have hρ := hJ.fst.radius_pos
  have hr : ρ / 2 < ρ := half_lt_self hρ
  have hrad : ∀ k, (P k).coeff.radius = ρ / 2 := by
    intro k; cases k
    exacts [hd.radius_eq, ht.radius_eq]
  have hnd : ∀ k, (P k).IsNondegenerate := by
    intro k; cases k
    exacts [hd.nondegenerate, ht.nondegenerate]
  -- the falling form
  obtain ⟨ξD, hsol₁, hξD, hDsol, hbD, hsgn⟩ := hd.sign
  have hp₀ : p₀ ∈ HeegaardFloer.strip := ⟨Ioo_subset_Icc_self hd.point.1, mem_univ _⟩
  obtain ⟨hbD', hneg⟩ := familySign_neg_of_bijective (o := oab) (φ := φ) hI hF hp hp' hL hJ.fst
    hWw hqw hξD hDsol hp₀ hbD
  obtain ⟨s₀, hs₀, hder⟩ := hd.speed
  have hder' : HasDerivAt (fun h => (-ℓ) (Ψ₁ (p₀, stripForm w (p₀.1, p₀.2 + h)))) (-s₀) 0 :=
    hder.neg.congr_of_eventuallyEq (Eventually.of_forall fun h => by
      simp [coordinate, Continuation.stripForm_translate h w hp₀])
  have hfun : ∀ k, ∃ L, 0 ≤ L ∧ ∀ η : PuncturedSections d (isSpaced_vertexPunctures (!k)) p,
      ∀ b : ℝ, (∀ a, ‖rep η a‖ ≤ b) → ‖(P k).functional η‖ ≤ L * b := fun k => by
    cases k
    · exact exists_functional_le_eval (P false).functional hd.value_eq hd.functional hd.normalised
    · exact ⟨0, le_rfl, fun η b _ => by
        rw [show (P true).functional η = 0 from funext fun a => a.elim0, norm_zero, zero_mul]⟩
  have hts : o.sign (Quot.mk _ ⟨u, hW⟩) K (triangleRep Φ₂ K (rep (P true).sol))
      (Orientation.noBorder d) = o.triangleSign K c u :=
    (congrArg (fun ψ => o.sign ψ K (triangleRep Φ₂ K (rep (P true).sol))
      (Orientation.noBorder d)) hψ).trans ht.sign_eq
  have hxD : (-ℓ) (rep xD p₀) ≠ 0 := by
    simp [← hd.value_eq, hd.normalised]
  have : Subsingleton (Fin (bif true then 0 else m) → ℝ) :=
    ⟨fun f g => funext fun a => a.elim0⟩
  obtain ⟨δs, hδs, Ts, hsign⟩ := exists_sign_bottom_slice (P := P) (ℓ := -ℓ)
    o.toTriangleDeterminantOrientation o.hasIncomingLaw hJab hK hS₁ hS₂
    hJ hr rfl rfl hrad hp hp' hp₀
    (hJ.exists_bottom_slice (P := P) hS₂ hp hp' rfl rfl hr hrad hnd hd.lead_eq hd.zero_eq
      ht.lead_eq ht.zero_eq hd.functional hd.kernel hd.normalised hp₀ hxD)
    hW ht.isTriangleSection ht.good ht.bijective hI hF hL hs
    hξD ⟨w, hWw⟩ hDsol hqw hsol₁ hbD'
  have hmain := isGluedWithSign_of_approximations (s := -(oab.diskSign Jab φ O *
      o.triangleSign K c u)) hS₂ hA₂ hK hp hp' hchart hneck hne₁ hne₂ hglue hsec
    (exists_bottom_approximations (P := P) o.toTriangleDeterminantOrientation hS₂ hJ hr rfl rfl
      hrad hnd hd.lead_eq hd.zero_eq ht.lead_eq ht.zero_eq hfun ht.isTriangleSection
      (fun q hq => (hd.map_sol q hq).1)
      ((hW.apply_vertexPoint 2).trans (hWw.2.1 _ rfl).symm) hp hp' hA₂ hp₀
      (neg_neg_of_pos hs₀) hder' ⟨δs, hδs, Ts,
        fun T' hT' hN η h₁ h₂ h₃ z hz hsec => ⟨(hsign T' hT' hN η h₁ h₂ h₃ z hz hsec).1,
          (hsign T' hT' hN η h₁ h₂ h₃ z hz hsec).2.trans
            ((congrArg₂ (· * ·) (hneg.trans (congrArg (-·) hsgn)) hts).trans (neg_mul _ _))⟩⟩)
  rwa [neg_neg] at hmain

end FarFloer.Signs

end
