/-
Lemmas only: the two pieces of a configuration at the middle vertex of a based diagram.
-/
import Canon.Lemmas.FloerApplications.Based.Signs.Proofs.PairFraming
import Canon.Lemmas.FloerApplications.Based.Signs.Triangle.Proofs.DiagramSpace
import Canon.Lemmas.FloerApplications.Based.Signs.Triangle.Proofs.MiddleCharts
import Canon.Lemmas.FloerApplications.Based.TRI.Proofs.EvenBreakingsTop
import Canon.Lemmas.FloerApplications.Signs.EvalDiscPiece
import Canon.Lemmas.FloerApplications.Signs.Triangle.Proofs.BottomPieces

/-!
# The pieces at the middle vertex, for based multi-diagrams

Over good paths and a regular family of a based multi-diagram a triangle of index zero and a
counted disc that arrives at its middle vertex are, in chart families joined there, a rigid piece
with the sign of the triangle and a piece normalised by an evaluation with the sign of the disc.

## Main results

* `FarFloer.Based.exists_middlePieces`: both pieces in joined chart families.
-/

open Set Metric HeegaardFloer HeegaardFloer.PathCoefficients
open SingularInstanton FloerAnalysis
open FarFloer.ContactIndependence (TriangleOrientation)
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FarFloer.Based

variable {n : ℕ} {N : MultiDiagram n} (Δ : MultiAnalyticData N) {i j l : Fin n} (hij : i ≠ j)
  (hjl : j ≠ l) (hil : i ≠ l) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
  {J : Fin n → Fin n → N.PathOn} (hJij : Δ.IsGoodPath p i j hij (J i j))
  (hJjl : Δ.IsGoodPath p j l hjl (J j l)) (hJil : Δ.IsGoodPath p i l hil (J i l))
  {K : N.FamilyOn} (hK : Δ.IsRegularFamily p J i j l K)
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {e : SymmetricProductSpace N.Surface N.d → W}
  (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin N.d → ℂ) (torus (range ∘ N.curve b))
    (torus (range ∘ N.curve a)) e)
  {oab : Systems (Δ.pairData i j hij)} {obc : Systems (Δ.pairData j l hjl)}
  {oac : Systems (Δ.pairData i l hil)}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin N.d → ℂ) (SymmetricProductSpace N.Surface N.d))}
  {G : Set (N.Generator i j)} (o : TriangleOrientation oab obc oac (J i j) (J j l) (J i l) 𝒦 G)
  (hK𝒦 : K ∈ 𝒦)
include hp hp' hJij hJjl hJil hK hK𝒦

/-- **The pieces at the middle vertex.**  A counted disc and a triangle of index zero at whose
middle vertex it arrives are in joined chart families a rigid piece and an evaluated piece, of
radius half of that of the families. -/
theorem exists_middlePieces {x : N.Generator i j} {y y' : N.Generator j l}
    {v : N.Generator i l} {c : N.TriClass x y' v}
    (hc : IsTriangleIndex (range ∘ N.curve i) (range ∘ N.curve j) (range ∘ N.curve l) c 0)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace N.Surface N.d)}
    (hu : u ∈ triangleModuli 𝓘(ℝ, Fin N.d → ℂ) K c) {φ : N.DiscClass y y'}
    (hμ : IsMaslovIndex (range ∘ N.curve j) (range ∘ N.curve l) φ 1)
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace N.Surface N.d)}
    (hw : w ∈ moduliSpace 𝓘(ℝ, Fin N.d → ℂ) (J j l) (torus (range ∘ N.curve j))
      (torus (range ∘ N.curve l)) y.1 y'.1 φ)
    {O : Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace N.Surface N.d)}
    (hO : O ∈ unparametrizedModuli 𝓘(ℝ, Fin N.d → ℂ) (J j l) (torus (range ∘ N.curve j))
      (torus (range ∘ N.curve l)) y.1 y'.1 φ) (hwO : w ∈ O) :
    letI : MetricSpace (SymmetricProductSpace N.Surface N.d) :=
      (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
    ∃ Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ O₁ g ρ R, Signs.IsJoinedCorner (torus (range ∘ N.curve i))
        (torus (range ∘ N.curve j)) (torus (range ∘ N.curve l)) x.1 y.1 y'.1 v.1 Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂
        W₁ W₂ O₁ g ρ R ∧
      ∃ (Qt : Punctured.PuncturedPiece (CR.realSubspace N.d) isSpaced_zero p (Fin 0 → ℝ)) (m : ℕ)
        (Qd : Punctured.PuncturedPiece (CR.realSubspace N.d) Punctured.isSpaced_empty p
          (Fin m → ℝ)) (p₀ : ℝ × ℝ) (ℓ : (Fin N.d → ℂ) →L[ℝ] ℝ)
        (π : Punctured.PuncturedSections N.d Punctured.isSpaced_empty p →L[ℝ] ℝ)
        (xD : Punctured.PuncturedSections N.d Punctured.isSpaced_empty p),
        Signs.IsRigidPiece o K c u Φ₁ ρ (ρ / 2) Qt ∧
        Signs.IsEvaluatedDisc obc φ O (J j l) w Φ₂ Ψ₂ ρ (ρ / 2) Qd p₀ ℓ π xD := by
  let : MetricSpace (SymmetricProductSpace N.Surface N.d) :=
    (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
  obtain ⟨-, T, -, hfam⟩ := id hK
  have hpath : (Δ.pairData j l hjl).IsPath (J j l) := hJjl.path
  obtain ⟨hW, -, -, -⟩ := id hu
  obtain ⟨-, hWw, hqw, hhol⟩ := id hw
  obtain ⟨F, hF, hI, hL, hs⟩ := exists_framing_of_pair (Δ.pairData j l hjl) hpath
  obtain ⟨hwsm, hwends⟩ := isSmoothUpToBoundary_and_hasExponentialEnds_of_isPath
    (Δ.pairData j l hjl) hpath (x := y) (y := y') hWw hhol
  obtain ⟨z₁, z₂, hwne⟩ := GLUA.exists_ne_of_isMaslovIndex (N.isCurveFamily_curve j)
    (N.isCurveFamily_curve l) (N.transverse j l hjl) y.2 hμ one_ne_zero hWw hqw
  have hnx : ∃ z, w z ≠ y.1 := by
    by_contra! h
    exact hwne ((h z₁).trans (h z₂).symm)
  obtain ⟨hsm, Ku, hKu, hpc⟩ := Δ.exists_isPieceTriangle_of_mem hij hjl hil hJij.path hJjl.path
    hJil.path (he i l hil) hfam hu
  obtain ⟨Φ₁, Φ₂, Ψ₁, Ψ₂, V₁, V₂, W₁, W₂, O₁, g, ρ, R, hJ, ⟨ξ, hξ, hξρ⟩, hnear⟩ :=
    exists_joinedCorner (p := p) Δ hij hjl hil hJil.path (he i l hil) hp' hW hsm hKu hpc hWw
      y.2 y'.2 hwsm hwends
  have hρ := hJ.fst.radius_pos
  have hr : ρ / 2 < ρ := half_lt_self hρ
  -- the triangle
  have hS := isTriangleSetting Δ hij hjl hil hJij hJjl hJil hK he x y' v
  obtain ⟨R', hab⟩ := hS.coeff _ _ _ _ _ _ hJ.fst
  obtain ⟨hgood, hzero⟩ := (isTriangleSpace Δ hij hjl hil hp hp' hJij hJjl hJil hK he x y' v
    c).good _ _ _ _ _ _ hJ.fst ⟨u, hu⟩ ξ hξ
  have hbij := Δ.bijective_linearisation_of_index_zero hij hjl hil hp hp' hJij.toIsRegularPath
    hJjl.toIsRegularPath hJil.toIsRegularPath
    (fun T' _ => Δ.hasTriangleFredholm hij hjl hil hJij.path hJjl.path hJil.path hp hp' T')
    (fun T' _ => Δ.hasTriangleFredholmIndex hij hjl hil hJij.path hJjl.path hJil.path hp hp' T')
    hK hc hu hJ.fst hξ
  have hξr : ∀ q, 2 * ‖Punctured.rep ξ q‖ ≤ ρ / 2 := fun q => by linarith [hξρ q]
  obtain ⟨Qt, hQt, hQtsol, hQtr, hQta, hQtb, -⟩ := Punctured.exists_piece_of_bijective hp hp'
    hab (mem_univ 0) (half_pos hρ) hr hξr hzero hbij
  have hb : Function.Bijective (fderiv ℝ (Signs.triangleEquation (p := p) Φ₁ K) ξ) := by
    rw [(Signs.contDiffAt_triangleEquation hS hp hp' hJ.fst
      (exists_norm_rep_le_of_isTriangleSection hJ.fst hξ)).2]
    exact hbij
  have hsign := Signs.sign_noBorder_eq_triangleSign o rfl hS hK𝒦 hp hp' hu hJ.fst hξ hgood hzero hb
  -- the disc
  obtain ⟨Kj, hjs⟩ := GLUA.exists_isJetSpace_stripBoundarySpace (V := Fin N.d → ℂ) hp hp'
    (CR.realSubspace N.d) (CR.realSubspace N.d)
  have hnear' : ∀ q ∈ strip, (q, stripForm w q) ∈ W₂ ∧ ‖Ψ₂ (q, stripForm w q)‖ ≤ ρ / 2 / 2 :=
    fun q hq => ⟨(hnear q hq).1, (hnear q hq).2.trans_eq (by ring)⟩
  obtain ⟨m, Qd, p₀, ℓ, π, xD, hQd⟩ :=
    Signs.exists_isEvaluatedDisc (d := N.d) (o := obc) hI hF hp hp' hL hpath hs hw hwsm hwends hnx
      hO hwO hJ.snd
      (TR.isStripCoeff_const (A := Δ.pairData j l hjl) hJ.snd (EuclideanSpace ℝ (Fin 0))
        ⟨J j l, hpath⟩)
      (half_pos hρ) hr hnear' hjs fun c' hc' ha hb' w' h hw' =>
      GLUA.surjective_and_finrank_ker_deriv_of_isRegularDisc (A := Δ.pairData j l hjl)
        (J := ⟨J j l, hpath⟩) (n := 1) hp hp' ((Δ.pairData j l hjl).hasDiscIndex hp hp')
        (by exact_mod_cast hμ) hw (hJjl.regular hpath y y' w ⟨hWw, hhol⟩ ⟨z₁, z₂, hwne⟩) hJ.snd
        hjs c' (hc'.trans_lt hr) (fun q _ v' _ => ha q v') (fun q _ v' _ => hb' q v')
        (fun q hq => hc'.symm ▸ hnear' q hq) w' h hw'
  subst hQtsol
  exact ⟨Φ₁, Φ₂, Ψ₁, Ψ₂, V₁, V₂, W₁, W₂, O₁, g, ρ, R, hJ, Qt, m, Qd, p₀, ℓ, π, xD,
    ⟨hQt, hQtr, hQta, hQtb, hξ, hgood, hξr, hb, hsign⟩, hQd⟩

end FarFloer.Based

end
