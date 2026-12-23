/-
Lemmas only: approximate sections with the sign of a configuration at the middle vertex.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Vertex.CornerCutChoice
import Canon.Lemmas.FloerApplications.Signs.Triangle.Vertex.CornerJoinedInverse
import Canon.Lemmas.FloerApplications.Signs.Triangle.Vertex.CornerPair
import Canon.Lemmas.FloerApplications.Signs.Triangle.Vertex.Proofs.CornerClass
import Canon.Lemmas.FloerApplications.Signs.Triangle.Vertex.Proofs.CornerCutSigns
import Canon.Lemmas.FloerApplications.Signs.Triangle.Vertex.Proofs.MiddleGluing

/-!
# Cuts at the middle vertex

A rigid triangle and an evaluated disc at its middle vertex that glue into a space of triangles of a
class have, in the glued chart families at high levels and late necks, bounded approximate sections
as near the two as wished at which the opposite form completes the linearisation with one bound of
the inverse and with minus the sign of the configuration.

## Main results

* `FarFloer.Signs.exists_corner_cut`: these approximate sections.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory HeegaardFloer HeegaardFloer.PathCoefficients SingularInstanton
open FloerAnalysis
open FloerAnalysis.Punctured (PuncturedPiece PuncturedSections rep isSpaced_empty
  isSpaced_vertexPunctures)
open FarFloer.ContactIndependence (TriangleOrientation triangleSections cornerPoint
  cornerCoordinate)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ Tγ : Set X}
  {𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {oab : CoherentOrientation 𝒥ab Tα Tβ} {obc : CoherentOrientation 𝒥bc Tβ Tγ}
  {oac : CoherentOrientation 𝒥ac Tα Tγ} {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)} {G : Set ↥(Tα ∩ Tβ)}
  (o : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G) {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {x : ↥(Tα ∩ Tβ)} {y' y : ↥(Tβ ∩ Tγ)} {v : ↥(Tα ∩ Tγ)}
  {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {F : Orientation.FramedTori (d := d) Tβ Tγ}

/-- **The cuts at the middle vertex.**  A gluable configuration of a rigid triangle and of an
evaluated disc at its middle vertex has approximate sections with minus its sign. -/
theorem exists_corner_cut (hK : K ∈ 𝒦) (hp : 2 < p) (hp' : p ≠ ⊤) {S : ℝ}
    (hI : Orientation.complexPath d X ∈ 𝒥bc) (hF : F.ExtendsLocally)
    (hL : Continuation.IsStraightJoining Tβ Tγ (fun _ => Jbc) S) (hJbc : Jbc ∈ 𝒥bc)
    (hs : ∀ t ∈ Icc (0 : ℝ) 1, Scaling.scaledPath (fun _ _ => t) Jbc ∈ 𝒥bc)
    (hS₁ : IsTriangleSetting Tα Tβ Tγ (x : X) y v Jab Jbc Jac K)
    (hS : IsTriangleSetting Tα Tβ Tγ (x : X) y' v Jab Jbc Jac K)
    {A : Type*} [TopologicalSpace A] {ev : A → C(closedBall (0 : ℂ) 1, X)}
    {χ : TriangleClass Tα Tβ Tγ (x : X) y' v} (hA : IsTriangleSpace p K χ ev)
    {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ₁ Ψ₂ : (ℝ × ℝ) × X → Fin d → ℂ}
    {V₁ V₂ : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W₁ W₂ : Set ((ℝ × ℝ) × X)} {D : Set (ℝ × ℝ)}
    {g : ℝ × ℝ → ℝ × ℝ} {ρ R r : ℝ}
    (hJ : IsJoinedCorner Tα Tβ Tγ (x : X) y' y v Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ D g ρ R) (hr : r < ρ)
    {c : TriangleClass Tα Tβ Tγ (x : X) y v} {u : C(closedBall (0 : ℂ) 1, X)}
    (hu : IsWhitneyTriangle Tα Tβ Tγ (x : X) y v u) (hc : Quot.mk _ ⟨u, hu⟩ = c)
    {φ : WhitneyClass Tβ Tγ (y' : X) y} {w : C(closedBall (0 : ℂ) 1, X)}
    (hw : IsWhitneyDisk Tβ Tγ (y' : X) y w) (hφ : Quot.mk _ ⟨w, hw⟩ = φ)
    (hglue : IsVertexGluable ev 1 u (Duality.halfTurn w))
    {O : Set C(closedBall (0 : ℂ) 1, X)} {m : ℕ}
    {Qt : PuncturedPiece (CR.realSubspace d) isSpaced_zero p (Fin 0 → ℝ)}
    {Qd : PuncturedPiece (CR.realSubspace d) isSpaced_empty p (Fin m → ℝ)} {p₀ : ℝ × ℝ}
    {ℓ : (Fin d → ℂ) →L[ℝ] ℝ} {π : PuncturedSections d isSpaced_empty p →L[ℝ] ℝ}
    {xD : PuncturedSections d isSpaced_empty p}
    (hQt : IsRigidPiece o K c u Φ₁ ρ r Qt)
    (hQd : IsEvaluatedDisc obc φ O Jbc w Φ₂ Ψ₂ ρ r Qd p₀ ℓ π xD) :
    ∃ M C B r₀ : ℝ, 0 < r₀ ∧ ∀ ε > 0, ∃ N₁ : ℝ, ∀ N ≥ N₁, ∃ T₁ : ℝ, ∀ T > T₁,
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
        ‖triangleEquation (p := p) (glueCornerChart N T g Φ₁ Φ₂) K g₀‖ ≤ ε ∧
        ∀ q ∈ FloerAnalysis.triangleStrip, ‖rep g₀ q -
          (if -T ≤ (cornerCoord q).2 then rep Qt.sol q
            else rep Qd.sol (cornerCoordinate q + (0, 2 * T)))‖ ≤ ε := by
  have hr0 : 0 < r := hQd.radius_eq ▸ Qd.coeff.radius_pos
  have hp₀ : p₀ ∈ HeegaardFloer.strip := ⟨Ioo_subset_Icc_self hQd.point.1, mem_univ _⟩
  have hnode : Duality.halfTurn w (vertexPoint 2) = u (vertexPoint 1) :=
    ((Duality.isWhitneyDisk_halfTurn hw).1 _ rfl).trans (hu.apply_vertexPoint 1).symm
  have hwit := hJ.exists_section_glueCorner hr hA hglue hnode (ξ₁ := rep Qt.sol) (ξ₂ := rep Qd.sol)
    (fun q _ => by linarith [hQt.norm_le q, norm_nonneg (rep Qt.sol q)])
    (fun q hq => (hQd.map_sol q hq).2.trans (by linarith))
    (fun ε hε => exists_norm_rep_le_of_corner hp hp' Qt.sol hε) hQt.isTriangleSection.2
    fun q hq => (hQd.map_sol q hq).1
  obtain ⟨R', hab⟩ := hS₁.coeff _ _ _ _ _ _ hJ.fst
  obtain ⟨P, hPd, hreg, hrad, hback, B₀, hturn, hb0⟩ := exists_middle_pair hp hp' hr
    (mem_univ (0 : EuclideanSpace ℝ (Fin 0))) hab Qt hQt.nondegenerate hQt.radius_eq hQt.lead_eq
    hQt.zero_eq Qd hQd.nondegenerate hQd.radius_eq
  subst hPd
  have hpos : 0 < (-ℓ) (rep (-xD) p₀) := by
    rw [_root_.map_neg rep xD, Pi.neg_apply]
    simp [← hQd.value_eq, hQd.normalised]
  have : Subsingleton (Fin (bif true then 0 else m) → ℝ) :=
    ⟨fun f g => funext fun a => a.elim0⟩
  obtain ⟨M, C, δ₀, hδ₀, N₀, hinv⟩ := hJ.exists_corner_inverse (P := P) hp hp' hS hr hrad hreg
    hQd.lead_eq hQd.zero_eq hturn hQt.lead_eq hQt.zero_eq hb0 (π₀ := -π) (xD := -xD)
    (fun ξ => (hQd.functional ξ).trans neg_eq_zero.symm)
    ((_root_.map_neg _ xD).trans (neg_eq_zero.2 hQd.kernel))
    ((neg_eq_iff_eq_neg.2 (_root_.map_neg π xD)).trans hQd.normalised) hp₀ (ℓ := -ℓ) hpos
  obtain ⟨B, hB⟩ := exists_corner_approximations o.toTriangleDeterminantOrientation P hp hp' hS₁ hS
    hJ hr (hrad false) hQd.lead_eq hQd.zero_eq hback (p₀ := p₀) (ℓ := -ℓ) hδ₀ hinv
    fun δ hδ => exists_corner_cuts o hK hp hp' hI hF hL hJbc hs hS₁ hS hJ hr hwit hu hc hw hφ hQt
      hQd M hδ
  exact ⟨M, C, B, r / 2, half_pos hr0, hB⟩

end FarFloer.Signs

end
