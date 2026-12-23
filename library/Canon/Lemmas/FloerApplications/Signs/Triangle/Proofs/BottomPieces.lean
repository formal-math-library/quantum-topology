/-
Lemmas only: the two pieces of a configuration at the first vertex of a diagram.
-/
import Canon.Lemmas.FloerApplications.Signs.EvalDiscPiece
import Canon.Lemmas.FloerApplications.Signs.Proofs.DiskSignUnit
import Canon.Lemmas.FloerApplications.Signs.Triangle.Cut.TopUnits
import Canon.Lemmas.FloerApplications.Signs.Triangle.Proofs.BottomCharts
import Canon.Lemmas.FloerApplications.Signs.Triangle.Proofs.DiagramSpace
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.EvenBreakingsTop

/-!
# The pieces of a configuration at the first vertex

Over regular paths and a regular family a triangle of index zero and a counted disc that arrives at
its first vertex are, in chart families joined there, a rigid piece on the triangle and a piece on
the strip normalised by an evaluation.  The empty border has at the first the sign of the triangle
and the evaluation has at the second the sign of the disc.

## Main results

* `FarFloer.Signs.IsRigidPiece`: a rigid triangle as a piece.
* `FarFloer.Signs.exists_rigidTriangle_piece`: the piece of the triangle.
* `FarFloer.Signs.exists_bottomDisc_piece`: the piece of the disc.
* `FarFloer.Signs.exists_bottomPieces`: both pieces in joined chart families.
-/

open Set Metric Filter MeasureTheory HeegaardFloer Manifold3 FloerAnalysis
open FarFloer.ContactIndependence (TriangleOrientation triangleSections)
open FloerAnalysis.Punctured (PuncturedPiece PuncturedSections isSpaced_vertexPunctures)
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FarFloer.Signs

/-- The piece `Q` is the triangle `u` of the class `c` in the chart family `Φ`, with the
coefficients of the equation, good, rigid, the empty border having the sign of the triangle. -/
structure IsRigidPiece {d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X]
    [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ : Set X}
    {𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
    {oab : CoherentOrientation 𝒥ab Tα Tβ} {obc : CoherentOrientation 𝒥bc Tβ Tγ}
    {oac : CoherentOrientation 𝒥ac Tα Tγ} {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)} {G : Set ↥(Tα ∩ Tβ)}
    (o : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G) (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)
    {x : ↥(Tα ∩ Tβ)} {y : ↥(Tβ ∩ Tγ)} {v : ↥(Tα ∩ Tγ)}
    (c : TriangleClass Tα Tβ Tγ (x : X) y v) (u : C(closedBall (0 : ℂ) 1, X))
    (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) (ρ r : ℝ) {p : ℝ≥0∞} [Fact (1 ≤ p)] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : PuncturedPiece (CR.realSubspace d) isSpaced_zero p E) : Prop where
  nondegenerate : Q.IsNondegenerate
  radius_eq : Q.coeff.radius = r
  lead_eq : ∀ q w, Q.coeff.a q w =
    triangleLead Φ (fun _ : EuclideanSpace ℝ (Fin 0) => K) q (0, w)
  zero_eq : ∀ q w, Q.coeff.b q w = Punctured.scaledZero {(0 : ℝ)}
    (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => K) q (0, w)
  isTriangleSection : IsTriangleSection Φ ρ (Punctured.rep Q.sol) u
  good : Punctured.rep Q.sol ∈ triangleSections d
  norm_le : ∀ q, 2 * ‖Punctured.rep Q.sol q‖ ≤ r
  bijective : Function.Bijective (fderiv ℝ (triangleEquation (p := p) Φ K) Q.sol)
  sign_eq : o.sign c K (triangleRep Φ K (Punctured.rep Q.sol)) (Orientation.noBorder d) =
    o.triangleSign K c u

variable {n : ℕ} {N : MultiDiagram n} (Δ : MultiAnalyticData N) {i j l : Fin n} (hij : i ≠ j)
  (hjl : j ≠ l) (hil : i ≠ l) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
  {J : Fin n → Fin n → N.PathOn} (hJij : Δ.IsRegularPath p i j hij (J i j))
  (hJjl : Δ.IsRegularPath p j l hjl (J j l)) (hJil : Δ.IsRegularPath p i l hil (J i l))
  {K : N.FamilyOn} (hK : Δ.IsRegularFamily p J i j l K)

include hij hjl hil hp hp' hJij hJjl hJil hK

/-- **The piece of a rigid triangle.**  A triangle of index zero that is a small section of a chart
family is there a nondegenerate piece, good, with bijective linearisation. -/
theorem exists_rigidTriangle_piece {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {e : SymmetricProductSpace N.Surface N.d → W}
    (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin N.d → ℂ) (torus (range ∘ N.curve b))
      (torus (range ∘ N.curve a)) e)
    {x : N.Generator i j} {y : N.Generator j l} {v : N.Generator i l} {c : N.TriClass x y v}
    (hc : IsTriangleIndex (range ∘ N.curve i) (range ∘ N.curve j) (range ∘ N.curve l) c 0)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace N.Surface N.d)}
    (hu : u ∈ triangleModuli 𝓘(ℝ, Fin N.d → ℂ) K c)
    {Φ : (ℝ × ℝ) × (Fin N.d → ℂ) → SymmetricProductSpace N.Surface N.d}
    {Ψ : (ℝ × ℝ) × SymmetricProductSpace N.Surface N.d → Fin N.d → ℂ}
    {V : Set ((ℝ × ℝ) × (Fin N.d → ℂ))} {W₀ : Set ((ℝ × ℝ) × SymmetricProductSpace N.Surface N.d)}
    {ρ R r : ℝ} (hΦ : IsTriangleChart (torus (range ∘ N.curve i)) (torus (range ∘ N.curve j))
      (torus (range ∘ N.curve l)) x.1 y.1 v.1 Φ Ψ V W₀ ρ R)
    (hr₀ : 0 < r) (hr : r < ρ) {ξ : PuncturedSections N.d isSpaced_zero p}
    (hξ : IsTriangleSection Φ ρ (Punctured.rep ξ) u) (hξr : ∀ q, 2 * ‖Punctured.rep ξ q‖ ≤ r) :
    letI : MetricSpace (SymmetricProductSpace N.Surface N.d) :=
      (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
    ∃ Q : PuncturedPiece (CR.realSubspace N.d) isSpaced_zero p (Fin 0 → ℝ),
      Q.IsNondegenerate ∧ Q.coeff.radius = r ∧
      (∀ q w, Q.coeff.a q w =
        triangleLead Φ (fun _ : EuclideanSpace ℝ (Fin 0) => K) q (0, w)) ∧
      (∀ q w, Q.coeff.b q w = Punctured.scaledZero {(0 : ℝ)}
        (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => K) q (0, w)) ∧
      IsTriangleSection Φ ρ (Punctured.rep Q.sol) u ∧
      Punctured.rep Q.sol ∈ triangleSections N.d ∧
      (∀ q, 2 * ‖Punctured.rep Q.sol q‖ ≤ r) ∧
      Function.Bijective (fderiv ℝ (triangleEquation (p := p) Φ K) Q.sol) := by
  let : MetricSpace (SymmetricProductSpace N.Surface N.d) :=
    (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
  obtain ⟨hreg, T, hT, hfam⟩ := id hK
  obtain ⟨R', hab⟩ : ∃ R', Punctured.IsPuncturedCoeff {(0 : ℝ)} univ ρ R'
      (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => K)
      (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => K) :=
    (Δ.hasTriangleCoefficients hij hjl _ _ _ T).exists_const hΦ ⟨K, hfam⟩ 0
  have hsm := Δ.isSmoothTriangle_of_mem (J := ⟨K, hfam⟩) hij hjl hil hJij.path hJjl.path hJil.path
    hu
  obtain ⟨-, -, husm, -⟩ := id hu
  have hbij := Δ.bijective_linearisation_of_index_zero hij hjl hil hp hp' hJij
    hJjl hJil
    (fun T' _ => Δ.hasTriangleFredholm hij hjl hil hJij.path hJjl.path hJil.path hp hp' T')
    (fun T' _ => Δ.hasTriangleFredholmIndex hij hjl hil hJij.path hJjl.path hJil.path hp hp' T')
    hK hc hu hΦ hξ
  have hS := isTriangleSetting_family Δ hij hjl hJij.path hJjl.path hJil.path hfam he (x := x)
    (y := y) (v := v)
  obtain ⟨hgood, hzero⟩ := (isTriangleSpace_triangleModuli Δ hij hjl hil hp hp' hJij.path
    hJjl.path hJil.path hfam he c).good _ _ _ _ _ _ hΦ ⟨u, hu⟩ ξ hξ
  obtain ⟨Q, hQ, hQsol, hQr, hQa, hQb, -⟩ :=
    Punctured.exists_piece_of_bijective hp hp' hab (mem_univ 0) hr₀ hr hξr hzero hbij
  refine ⟨Q, hQ, hQr, hQa, hQb, by rw [hQsol]; exact hξ, by rw [hQsol]; exact hgood,
    by rw [hQsol]; exact hξr, ?_⟩
  rw [hQsol, (contDiffAt_triangleEquation hS hp hp' hΦ
    ⟨r, hr, fun q => by linarith [hξr q, norm_nonneg (Punctured.rep ξ q)]⟩).2]
  exact hbij

omit hjl hil hJjl hJil hK in
/-- **The piece of a counted disc.**  A counted disc near the zero section of a chart family is
there a piece normalised by an evaluation with the sign of the disc. -/
theorem exists_bottomDisc_piece {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {e : SymmetricProductSpace N.Surface N.d → W}
    (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin N.d → ℂ) (torus (range ∘ N.curve b))
      (torus (range ∘ N.curve a)) e)
    (oab : CoherentOrientation {P | (Δ.pairData i j hij).IsPath P}
      (torus (range ∘ N.curve i)) (torus (range ∘ N.curve j)))
    {x x' : N.Generator i j} {φ : N.DiscClass x x'}
    (hφ : IsMaslovIndex (range ∘ N.curve i) (range ∘ N.curve j) φ 1)
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace N.Surface N.d)}
    (hw : w ∈ moduliSpace 𝓘(ℝ, Fin N.d → ℂ) (J i j) (torus (range ∘ N.curve i))
      (torus (range ∘ N.curve j)) x.1 x'.1 φ)
    {O : Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace N.Surface N.d)}
    (hO : O ∈ unparametrizedModuli 𝓘(ℝ, Fin N.d → ℂ) (J i j) (torus (range ∘ N.curve i))
      (torus (range ∘ N.curve j)) x.1 x'.1 φ) (hwO : w ∈ O)
    {Φ : (ℝ × ℝ) × (Fin N.d → ℂ) → SymmetricProductSpace N.Surface N.d}
    {Ψ : (ℝ × ℝ) × SymmetricProductSpace N.Surface N.d → Fin N.d → ℂ}
    {V : Set ((ℝ × ℝ) × (Fin N.d → ℂ))} {W₁ : Set ((ℝ × ℝ) × SymmetricProductSpace N.Surface N.d)}
    {ρ R r : ℝ} (hΦ : TR.IsDiscChart (torus (range ∘ N.curve i)) (torus (range ∘ N.curve j))
      x.1 x'.1 Φ Ψ V W₁ ρ R) (hr₀ : 0 < r) (hr : r < ρ)
    (hnear : ∀ q ∈ strip, (q, stripForm w q) ∈ W₁ ∧ ‖Ψ (q, stripForm w q)‖ ≤ r / 2) :
    letI : MetricSpace (SymmetricProductSpace N.Surface N.d) :=
      (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
    ∃ (m : ℕ) (Q : PuncturedPiece (CR.realSubspace N.d) Punctured.isSpaced_empty p (Fin m → ℝ))
      (p₀ : ℝ × ℝ) (ℓ : (Fin N.d → ℂ) →L[ℝ] ℝ)
      (π : PuncturedSections N.d Punctured.isSpaced_empty p →L[ℝ] ℝ)
      (xD : PuncturedSections N.d Punctured.isSpaced_empty p),
      IsEvaluatedDisc oab φ O (J i j) w Φ Ψ ρ r Q p₀ ℓ π xD := by
  let : MetricSpace (SymmetricProductSpace N.Surface N.d) :=
    (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
  obtain ⟨-, hWw, hqw, hhol⟩ := id hw
  let A := Δ.pairData i j hij
  have hpath : A.IsPath (J i j) := hJij.path
  obtain ⟨hwsm, hwends⟩ :=
    isSmoothUpToBoundary_and_hasExponentialEnds_of_isPath A hpath (x := x) (y := x') hWw hhol
  have hne := GLUA.exists_ne_of_isMaslovIndex (N.pair i j hij).isCurveFamily_lower
    (N.pair i j hij).isCurveFamily_upper (N.pair i j hij).crosses x.2 hφ one_ne_zero hWw hqw
  have hnx : ∃ z, w z ≠ x.1 := by
    obtain ⟨z₁, z₂, hz⟩ := hne
    by_contra! h
    exact hz ((h z₁).trans (h z₂).symm)
  obtain ⟨F, hF⟩ := Orientation.exists_framedTori (a := (N.pair i j hij).lower)
    (b := (N.pair i j hij).upper) (N.pair i j hij).isCurveFamily_lower
    (N.pair i j hij).isCurveFamily_upper (N.pair i j hij).crosses
    (fun k => ((N.pair i j hij).lower_isSmoothEmbedding k).contMDiff.comp contMDiff_circleExp)
    (fun k => ((N.pair i j hij).upper_isSmoothEmbedding k).contMDiff.comp contMDiff_circleExp)
  have hscaled := fun t (ht : t ∈ Icc (0 : ℝ) 1) =>
    A.toNearlySymmetricData.isPath_scaledPath hpath ht
  have hI : Orientation.complexPath N.d (SymmetricProductSpace N.Surface N.d) ∈
      {P | A.IsPath P} :=
    Orientation.scaledPath_zero (d := N.d) (X := SymmetricProductSpace N.Surface N.d) (J i j) ▸
      hscaled 0 (left_mem_Icc.2 zero_le_one)
  obtain ⟨Kj, hjs⟩ := GLUA.exists_isJetSpace_stripBoundarySpace (V := Fin N.d → ℂ) hp hp'
    (CR.realSubspace N.d) (CR.realSubspace N.d)
  have hab : TR.IsStripCoeff (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ (R + 1)
      (TR.chartLead Φ fun _ => J i j) (TR.chartZero Φ fun _ => J i j) :=
    TR.isStripCoeff_chart hΦ isOpen_univ (fun _ => J i j) (fun _ _ => hpath.1)
      (fun x₀ => ((isAlmostComplexPath_iff_contDiffOn_coefficients.1 hpath.1).2
        x₀).comp contDiff_snd.contDiffOn fun b hb => hb.2)
      (fun _ _ _ hq => TorusChart.exists_straightening_upper A.toNearlySymmetricData hpath hq)
      fun _ _ _ hq => TorusChart.exists_straightening_lower A.toNearlySymmetricData hpath hq
  have hwreg := hJij.regular hJij.path x x' w ⟨hWw, hhol⟩ hne
  exact
    exists_isEvaluatedDisc (o := oab) hI hF hp hp'
      (isStraightJoining_const A.toNearlySymmetricData hpath 0) hpath hscaled hw hwsm
      hwends hnx hO hwO hΦ hab hr₀ hr
      hnear hjs
      fun cf hcf ha hb w' h hw' => GLUA.surjective_and_finrank_ker_deriv_of_isRegularDisc
        (A := A) (J := ⟨J i j, hpath⟩) (n := 1) hp hp' (A.hasDiscIndex hp hp')
        (by exact_mod_cast hφ) hw hwreg hΦ hjs cf (hcf.trans_lt hr)
        (fun q _ v' _ => ha q v') (fun q _ v' _ => hb q v')
        (fun q hq => hcf.symm ▸ hnear q hq) w' h hw'

/-- **The pieces at the first vertex.**  A counted disc and a triangle of index zero at whose first
vertex it arrives are two nondegenerate pieces in joined chart families, of radius half of that of
the families: the triangle with the sign of its empty border, the disc normalised by an evaluation
that is one on a kernel vector, grows along the translates and has the sign of the disc. -/
theorem exists_bottomPieces {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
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
    {x x' : N.Generator i j} {y : N.Generator j l} {v : N.Generator i l}
    {c : N.TriClass x' y v}
    (hc : IsTriangleIndex (range ∘ N.curve i) (range ∘ N.curve j) (range ∘ N.curve l) c 0)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace N.Surface N.d)}
    (hu : u ∈ triangleModuli 𝓘(ℝ, Fin N.d → ℂ) K c) {φ : N.DiscClass x x'}
    (hφ : IsMaslovIndex (range ∘ N.curve i) (range ∘ N.curve j) φ 1)
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace N.Surface N.d)}
    (hw : w ∈ moduliSpace 𝓘(ℝ, Fin N.d → ℂ) (J i j) (torus (range ∘ N.curve i))
      (torus (range ∘ N.curve j)) x.1 x'.1 φ)
    {O : Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace N.Surface N.d)}
    (hO : O ∈ unparametrizedModuli 𝓘(ℝ, Fin N.d → ℂ) (J i j) (torus (range ∘ N.curve i))
      (torus (range ∘ N.curve j)) x.1 x'.1 φ) (hwO : w ∈ O) :
    letI : MetricSpace (SymmetricProductSpace N.Surface N.d) :=
      (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
    ∃ Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R, IsJoinedBottom (torus (range ∘ N.curve i))
        (torus (range ∘ N.curve j)) (torus (range ∘ N.curve l)) x.1 x'.1 y.1 v.1 Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂
        W₁ W₂ ρ R ∧
      ∃ (m : ℕ) (P : ∀ k, PuncturedPiece (CR.realSubspace N.d) (isSpaced_vertexPunctures (!k)) p
          (Fin (bif k then 0 else m) → ℝ)) (p₀ : ℝ × ℝ) (ℓ : (Fin N.d → ℂ) →L[ℝ] ℝ)
          (π : PuncturedSections N.d Punctured.isSpaced_empty p →L[ℝ] ℝ)
          (xD : PuncturedSections N.d Punctured.isSpaced_empty p),
        IsRigidPiece o K c u Φ₂ ρ (ρ / 2) (P true) ∧
        IsEvaluatedDisc oab φ O (J i j) w Φ₁ Ψ₁ ρ (ρ / 2) (P false) p₀ ℓ π xD := by
  let : MetricSpace (SymmetricProductSpace N.Surface N.d) :=
    (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
  obtain ⟨-, T, -, hfam⟩ := id hK
  obtain ⟨-, hWw, hqw, hhol⟩ := id hw
  let A := Δ.pairData i j hij
  have hpath : A.IsPath (J i j) := hJij.path
  obtain ⟨hwsm, hwends⟩ :=
    isSmoothUpToBoundary_and_hasExponentialEnds_of_isPath A hpath (x := x) (y := x') hWw hhol
  obtain ⟨husm, Ku, hKu, hpc⟩ :=
    Δ.exists_isPieceTriangle_of_mem hij hjl hil hJij.path hJjl.path hJil.path (he i l hil) hfam hu
  obtain ⟨Φ₁, Φ₂, Ψ₁, Ψ₂, V₁, V₂, W₁, W₂, ρ, R, hJ, ⟨ξ, hξ, hξρ⟩, hnear⟩ :=
    exists_joinedBottom Δ hij hjl hil hJij.path (he i l hil) hp' hu.1 husm hKu hpc hWw x.2 x'.2
      hwsm hwends
  have hρ := hJ.fst.radius_pos
  obtain ⟨Qt, hQt, hQtr, hQta, hQtb, hQts, hQtg, hQtl, hQtbij⟩ :=
    exists_rigidTriangle_piece Δ hij hjl hil hp hp' hJij hJjl hJil hK he hc hu hJ.snd
      (half_pos hρ) (half_lt_self hρ) hξ fun q => by linarith [hξρ q]
  have hsign : o.sign c K (triangleRep Φ₂ K (Punctured.rep Qt.sol)) (Orientation.noBorder N.d) =
      o.triangleSign K c u := by
    refine sign_noBorder_eq_triangleSign o rfl
      (isTriangleSetting_family Δ hij hjl hJij.path hJjl.path hJil.path hfam he) hK𝒦 hp hp' hu
      hJ.snd hQts hQtg ?_ hQtbij
    exact ((isTriangleSpace_triangleModuli Δ hij hjl hil hp hp' hJij.path hJjl.path hJil.path hfam
      he c).good _ _ _ _ _ _ hJ.snd ⟨u, hu⟩ _ hQts).2
  obtain ⟨m, Qd, p₀, ℓ, π, xD, hdisc⟩ :=
    exists_bottomDisc_piece Δ hij hp hp' hJij he oab hφ hw hO hwO hJ.fst
      (half_pos hρ) (half_lt_self hρ)
      fun q hq => ⟨(hnear q hq).1, (hnear q hq).2.trans_eq (by ring)⟩
  exact ⟨Φ₁, Φ₂, Ψ₁, Ψ₂, V₁, V₂, W₁, W₂, ρ, R, hJ, m, fun k => match k with
    | false => Qd
    | true => Qt, p₀, ℓ, π, xD, ⟨hQt, hQtr, hQta, hQtb, hQts, hQtg, hQtl, hQtbij, hsign⟩, hdisc⟩

end FarFloer.Signs

end
