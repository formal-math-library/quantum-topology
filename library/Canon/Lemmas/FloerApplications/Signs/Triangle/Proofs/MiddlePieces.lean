/-
Lemmas only: the two pieces of a configuration at the middle vertex of a diagram.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Proofs.BottomPieces
import Canon.Lemmas.FloerApplications.Signs.Triangle.Proofs.MiddleCharts

/-!
# The pieces of a configuration at the middle vertex

Over regular paths and a regular family a triangle of index zero and a counted disc that ends at its
middle vertex are, in chart families joined there, a rigid piece on the triangle and a piece on
the strip normalised by an evaluation.  The empty border has at the first the sign of the triangle
and the evaluation has at the second the sign of the disc.

## Main results

* `FarFloer.Signs.exists_middlePieces`: both pieces in joined chart families.
-/

open Set Metric Filter MeasureTheory HeegaardFloer Manifold3 FloerAnalysis
open FarFloer.ContactIndependence (TriangleOrientation)
open FloerAnalysis.Punctured (PuncturedPiece PuncturedSections)
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FarFloer.Signs

variable {n : ℕ} {N : MultiDiagram n} (Δ : MultiAnalyticData N) {i j l : Fin n} (hij : i ≠ j)
  (hjl : j ≠ l) (hil : i ≠ l) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
  {J : Fin n → Fin n → N.PathOn} (hJij : Δ.IsRegularPath p i j hij (J i j))
  (hJjl : Δ.IsRegularPath p j l hjl (J j l)) (hJil : Δ.IsRegularPath p i l hil (J i l))
  {K : N.FamilyOn} (hK : Δ.IsRegularFamily p J i j l K)

include hij hjl hil hp hp' hJij hJjl hJil hK

/-- **The pieces at the middle vertex.**  A triangle of index zero and a counted disc that ends at
its middle vertex are two nondegenerate pieces in joined chart families, of radius half of that of
the families: the triangle with the sign of its empty border, the disc normalised by an evaluation
that is one on a kernel vector, grows along the translates and has the sign of the disc. -/
theorem exists_middlePieces {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {e : SymmetricProductSpace N.Surface N.d → W}
    (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin N.d → ℂ) (torus (range ∘ N.curve b))
      (torus (range ∘ N.curve a)) e)
    {oab : CoherentOrientation {P | (Δ.pairData i j hij).IsPath P}
      (torus (range ∘ N.curve i)) (torus (range ∘ N.curve j))}
    {obc : CoherentOrientation {P | (Δ.pairData j l hjl).IsPath P}
      (torus (range ∘ N.curve j)) (torus (range ∘ N.curve l))}
    {oac : CoherentOrientation {P | (Δ.pairData i l hil).IsPath P}
      (torus (range ∘ N.curve i)) (torus (range ∘ N.curve l))}
    {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin N.d → ℂ) (SymmetricProductSpace N.Surface N.d))}
    {G : Set (N.Generator i j)}
    (o : TriangleOrientation oab obc oac (J i j) (J j l) (J i l) 𝒦 G) (hK𝒦 : K ∈ 𝒦)
    {x : N.Generator i j} {y y' : N.Generator j l} {v : N.Generator i l}
    {c' : N.TriClass x y' v}
    (hc' : IsTriangleIndex (range ∘ N.curve i) (range ∘ N.curve j) (range ∘ N.curve l) c' 0)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace N.Surface N.d)}
    (hu : u ∈ triangleModuli 𝓘(ℝ, Fin N.d → ℂ) K c') {φ : N.DiscClass y y'}
    (hφ : IsMaslovIndex (range ∘ N.curve j) (range ∘ N.curve l) φ 1)
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace N.Surface N.d)}
    (hw : w ∈ moduliSpace 𝓘(ℝ, Fin N.d → ℂ) (J j l) (torus (range ∘ N.curve j))
      (torus (range ∘ N.curve l)) y.1 y'.1 φ)
    {O : Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace N.Surface N.d)}
    (hO : O ∈ unparametrizedModuli 𝓘(ℝ, Fin N.d → ℂ) (J j l) (torus (range ∘ N.curve j))
      (torus (range ∘ N.curve l)) y.1 y'.1 φ) (hwO : w ∈ O) :
    letI : MetricSpace (SymmetricProductSpace N.Surface N.d) :=
      (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
    ∃ Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ D g ρ R, IsJoinedCorner (torus (range ∘ N.curve i))
        (torus (range ∘ N.curve j)) (torus (range ∘ N.curve l)) x.1 y.1 y'.1 v.1
        Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ D g ρ R ∧
      ∃ (m : ℕ) (Qt : PuncturedPiece (CR.realSubspace N.d) isSpaced_zero p (Fin 0 → ℝ))
          (Qd : PuncturedPiece (CR.realSubspace N.d) Punctured.isSpaced_empty p (Fin m → ℝ))
          (p₀ : ℝ × ℝ) (ℓ : (Fin N.d → ℂ) →L[ℝ] ℝ)
          (π : PuncturedSections N.d Punctured.isSpaced_empty p →L[ℝ] ℝ)
          (xD : PuncturedSections N.d Punctured.isSpaced_empty p),
        IsRigidPiece o K c' u Φ₁ ρ (ρ / 2) Qt ∧
        IsEvaluatedDisc obc φ O (J j l) w Φ₂ Ψ₂ ρ (ρ / 2) Qd p₀ ℓ π xD := by
  let : MetricSpace (SymmetricProductSpace N.Surface N.d) :=
    (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
  obtain ⟨-, T, -, hfam⟩ := id hK
  obtain ⟨-, hWw, -, hhol⟩ := id hw
  obtain ⟨hwsm, hwends⟩ := isSmoothUpToBoundary_and_hasExponentialEnds_of_isPath
    (Δ.pairData j l hjl) hJjl.path (x := y) (y := y') hWw hhol
  obtain ⟨husm, Ku, hKu, hpc⟩ :=
    Δ.exists_isPieceTriangle_of_mem hij hjl hil hJij.path hJjl.path hJil.path (he i l hil) hfam hu
  obtain ⟨Φ₁, Φ₂, Ψ₁, Ψ₂, V₁, V₂, W₁, W₂, D, g, ρ, R, hJ, ⟨ξ, hξ, hξρ⟩, hnear⟩ :=
    exists_joinedCorner Δ hij hjl hil hJjl.path (he i l hil) (p := p) hp' hu.choose husm hKu hpc
      hWw y.2 y'.2 hwsm hwends
  have hρ := hJ.fst.radius_pos
  obtain ⟨Qt, hQt, hQtr, hQta, hQtb, hQts, hQtg, hQtl, hQtbij⟩ :=
    exists_rigidTriangle_piece Δ hij hjl hil hp hp' hJij hJjl hJil hK he hc' hu hJ.fst
      (half_pos hρ) (half_lt_self hρ) hξ fun q => by linarith [hξρ q]
  have hzero := ((isTriangleSpace_triangleModuli Δ hij hjl hil hp hp' hJij.path hJjl.path hJil.path
    hfam he c').good _ _ _ _ _ _ hJ.fst ⟨u, hu⟩ _ hQts).2
  obtain ⟨m, Qd, p₀, ℓ, π, xD, hdisc⟩ :=
    exists_bottomDisc_piece Δ hjl hp hp' hJjl he obc hφ hw hO hwO hJ.snd
      (half_pos hρ) (half_lt_self hρ)
      fun q hq => ⟨(hnear q hq).1, (hnear q hq).2.trans_eq (by ring)⟩
  exact ⟨Φ₁, Φ₂, Ψ₁, Ψ₂, V₁, V₂, W₁, W₂, D, g, ρ, R, hJ, m, Qt, Qd, p₀, ℓ, π, xD,
    ⟨hQt, hQtr, hQta, hQtb, hQts, hQtg, hQtl, hQtbij, sign_noBorder_eq_triangleSign o rfl
      (isTriangleSetting_family Δ hij hjl hJij.path hJjl.path hJil.path hfam he) hK𝒦 hp hp' hu
      hJ.fst hQts hQtg hzero hQtbij⟩, hdisc⟩

end FarFloer.Signs

end
