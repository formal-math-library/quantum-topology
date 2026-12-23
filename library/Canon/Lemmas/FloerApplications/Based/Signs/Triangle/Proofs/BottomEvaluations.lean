/-
Lemmas only: the configurations of a based diagram at the first vertex are glued with their signs.
-/
import Canon.Lemmas.FloerApplications.Based.Signs.Proofs.PairFraming
import Canon.Lemmas.FloerApplications.Based.Signs.Triangle.Proofs.SmallReadings
import Canon.Lemmas.FloerApplications.Based.Signs.Triangle.Proofs.VertexGluing
import Canon.Lemmas.FloerApplications.Based.TRI.JoinedBottomCharts
import Canon.Lemmas.FloerApplications.Signs.Triangle.Vertex.Proofs.BottomGluing

/-!
# Gluing with signs at the first vertex, for based multi-diagrams

A counted disc of a based multi-diagram that arrives at the first vertex of a triangle of index
zero of a regular family is, with that triangle, an evaluated disc and a rigid piece in chart
families joined there, so by `FarFloer.Signs.isGluedWithSign_of_bottomPieces` the two are glued
with the product of their signs, which is the sign of the configuration.

## Main results

* `FarFloer.Based.isGluedWithSign_bottom`: one configuration at the first vertex.
* `FarFloer.Based.hasHatGluedSigns_bottom`: gluing with signs at the first vertex.
-/

open Set Metric HeegaardFloer HeegaardFloer.PathCoefficients
open SingularInstanton FloerAnalysis FloerAnalysis.Punctured
open FarFloer.ContactIndependence (TriangleOrientation)
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FarFloer.Based

variable {n : ℕ} {D : MultiDiagram n} (Δ : MultiAnalyticData D) {i j l : Fin n} (hij : i ≠ j)
  (hjl : j ≠ l) (hil : i ≠ l) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
  {J : Fin n → Fin n → D.PathOn} (hJij : Δ.IsGoodPath p i j hij (J i j))
  (hJjl : Δ.IsGoodPath p j l hjl (J j l)) (hJil : Δ.IsGoodPath p i l hil (J i l))
  {K : D.FamilyOn} (hK : Δ.IsRegularFamily p J i j l K)
  {oab : Systems (Δ.pairData i j hij)} {obc : Systems (Δ.pairData j l hjl)}
  {oac : Systems (Δ.pairData i l hil)}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
  {G : Set (D.Generator i j)}
  (o : TriangleOrientation oab obc oac (J i j) (J j l) (J i l) 𝒦 G) (hKmem : K ∈ 𝒦)
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {e : SymmetricProductSpace D.Surface D.d → W}
  (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
    (torus (range ∘ D.curve a)) e)
include hp hp' hJij hJjl hJil hK hKmem

/-- **One configuration at the first vertex.**  A counted disc that arrives at the first vertex of
a triangle of index zero of a regular family is glued with it with the product of their signs. -/
theorem isGluedWithSign_bottom {x x' : D.Generator i j} {y : D.Generator j l}
    {v : D.Generator i l} {φ : D.DiscClass x x'}
    (hμ : IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve j) φ 1)
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hw : w ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J i j) (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve j)) x.1 x'.1 φ)
    {O : Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hO : O ∈ unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) (J i j) (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve j)) x.1 x'.1 φ) (hwO : w ∈ O)
    {c₀ : D.TriClass x' y v}
    (hc₀ : IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) c₀ 0)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K c₀)
    (hc : IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      (spliceFirst φ c₀) 1)
    (hne : letI : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
      (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
      (∃ s t, u (vertexReading 2 s t) ≠ u (vertexPoint (2 - 1))) ∧
        ∃ s t, Duality.halfTurn w (GLUB.stripPointIn s t) ≠ Duality.halfTurn w (vertexPoint 0)) :
    letI : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
      (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
    Signs.IsGluedWithSign (Subtype.val : triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K (spliceFirst φ c₀) →
        C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)) 2 u (Duality.halfTurn w)
      (Signs.positiveTriangleCoordinates o p K (spliceFirst φ c₀) Subtype.val)
      (oab.diskSign (x := x) (y := x') (J i j) φ O * o.triangleSign K c₀ u) := by
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
    (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
  obtain ⟨-, T, hT, hfam⟩ := id hK
  obtain ⟨hW, hcls, -, -⟩ := id hu
  obtain ⟨-, hwW, hwq, hwhol⟩ := id hw
  have hpath : (Δ.pairData i j hij).IsPath (J i j) := hJij.path
  obtain ⟨F, hF, hI, hL, hs⟩ := exists_framing_of_pair (Δ.pairData i j hij) hpath
  obtain ⟨hwsm, hwends⟩ := isSmoothUpToBoundary_and_hasExponentialEnds_of_isPath
    (Δ.pairData i j hij) hpath (x := x) (y := x') hwW hwhol
  obtain ⟨z₁, z₂, hwne⟩ := GLUA.exists_ne_of_isMaslovIndex (D.isCurveFamily_curve i)
    (D.isCurveFamily_curve j) (D.transverse i j hij) x.2 hμ one_ne_zero hwW hwq
  have hnx : ∃ z, w z ≠ x.1 := by
    by_contra! h
    exact hwne ((h z₁).trans (h z₂).symm)
  obtain ⟨hsm, Ku, hKu, hpc⟩ := Δ.exists_isPieceTriangle_of_mem hij hjl hil hJij.path hJjl.path
    hJil.path (he i l hil) hfam hu
  obtain ⟨Φ₁, Φ₂, Ψ₁, Ψ₂, V₁, V₂, W₁, W₂, ρ, R, hJ, ⟨ξw, hξw, hξwρ⟩, ξ, hξ, hξρ⟩ :=
    Δ.exists_joinedBottom hij hjl hil hJij.path (he i l hil) hp' hW hsm hKu hpc hwW hwsm hwends
  have hr0 : 0 < ρ / 2 := half_pos hJ.fst.radius_pos
  have hr : ρ / 2 < ρ := half_lt_self hJ.fst.radius_pos
  have hS₁ := isTriangleSetting Δ hij hjl hil hJij hJjl hJil hK he x' y v
  have hS₂ := isTriangleSetting Δ hij hjl hil hJij hJjl hJil hK he x y v
  have hA₁ := isTriangleSpace Δ hij hjl hil hp hp' hJij hJjl hJil hK he x' y v c₀
  -- the piece of the disc
  obtain ⟨Kj, hjs⟩ := GLUA.exists_isJetSpace_stripBoundarySpace (V := Fin D.d → ℂ) hp hp'
    (CR.realSubspace D.d) (CR.realSubspace D.d)
  have hnear : ∀ q ∈ HeegaardFloer.strip, (q, stripForm w q) ∈ W₁ ∧
      ‖Ψ₁ (q, stripForm w q)‖ ≤ ρ / 2 / 2 := fun q hq => by
    obtain ⟨h₁, h₂⟩ := hξw.eq_inverse hJ.fst hq
    exact ⟨h₁, h₂ ▸ (hξwρ q).trans_eq (by ring)⟩
  obtain ⟨N, Q, p₀, ℓ, π, xD, hd⟩ := Signs.exists_isEvaluatedDisc (o := oab) hI hF hp hp' hL hpath
    hs hw hwsm hwends hnx hO hwO hJ.fst
    (TR.isStripCoeff_const (A := Δ.pairData i j hij) hJ.fst (EuclideanSpace ℝ (Fin 0))
      ⟨J i j, hpath⟩)
    hr0 hr hnear hjs fun c hc' ha hb w' h hw' =>
      GLUA.surjective_and_finrank_ker_deriv_of_isRegularDisc (A := Δ.pairData i j hij)
        (J := ⟨J i j, hpath⟩) (n := 1) hp hp' ((Δ.pairData i j hij).hasDiscIndex hp hp')
        (by exact_mod_cast hμ) hw
        (hJij.regular hJij.path x x' w ⟨hwW, hwhol⟩ ⟨z₁, z₂, hwne⟩) hJ.fst hjs c
        (hc'.trans_lt hr) (fun q _ v' _ => ha q v') (fun q _ v' _ => hb q v')
        (fun q hq => hc'.symm ▸ hnear q hq) w' h hw'
  -- the piece of the triangle
  obtain ⟨R₂, hab₂⟩ := (Δ.hasTriangleCoefficients hij hjl _ _ _ T).exists_const hJ.snd ⟨K, hfam⟩ 0
  obtain ⟨hgood, hzero⟩ := hA₁.good _ _ _ _ _ _ hJ.snd ⟨u, hu⟩ ξ hξ
  have hξr : ∀ q, 2 * ‖rep ξ q‖ ≤ ρ / 2 := fun q => by linarith [hξρ q]
  have hbij := Δ.bijective_linearisation_of_index_zero hij hjl hil hp hp' hJij.toIsRegularPath
    hJjl.toIsRegularPath hJil.toIsRegularPath
    (fun T _ => Δ.hasTriangleFredholm hij hjl hil hJij.path hJjl.path hJil.path hp hp' T)
    (fun T _ => Δ.hasTriangleFredholmIndex hij hjl hil hJij.path hJjl.path hJil.path hp hp' T)
    hK hc₀ hu hJ.snd hξ
  obtain ⟨Q₀, hQn, hQsol, hQr, hQa, hQb, -⟩ :=
    exists_piece_of_bijective hp hp' hab₂ (mem_univ 0) hr0 hr hξr hzero hbij
  subst hQsol
  rw [← (Signs.contDiffAt_triangleEquation hS₁ hp hp' hJ.snd
    (exists_norm_rep_le_of_isTriangleSection hJ.snd hξ)).2] at hbij
  have ht : Signs.IsRigidPiece o K c₀ u Φ₂ ρ (ρ / 2) Q₀ :=
    ⟨hQn, hQr, hQa, hQb, hξ, hgood, hξr, hbij, Signs.sign_noBorder_eq_triangleSign o rfl hS₁
      hKmem hp hp' hu hJ.snd hξ hgood hzero hbij⟩
  let P : ∀ k, PuncturedPiece (CR.realSubspace D.d) (isSpaced_vertexPunctures (!k)) p
      (Fin (bif k then 0 else N) → ℝ) := fun k => match k with
    | false => Q
    | true => Q₀
  exact Signs.isGluedWithSign_of_bottomPieces (P := P) o hKmem hp hp' hI hF hL hpath hs hS₁ hS₂
    (isTriangleSpace Δ hij hjl hil hp hp' hJij hJjl hJil hK he x y v (spliceFirst φ c₀))
    (exists_chart_triangleModuli Δ hij hjl hil hp hp' hJij hJjl hJil hK he hc) hJ hu hw ht hd
    (Δ.isVertexGluable_breaking_first hij hjl hil hp hp' hJij.toIsRegularPath hJjl.toIsRegularPath
      hJil.toIsRegularPath
      (fun T _ => Δ.hasTriangleFredholm hij hjl hil hJij.path hJjl.path hJil.path hp hp' T)
      (fun T _ => Δ.hasTriangleFredholmIndex hij hjl hil hJij.path hJjl.path hJil.path hp hp' T)
      hK he hc₀ hu hμ hw)
    ((Duality.isWhitneyDisk_halfTurn hwW).1 _ rfl |>.trans (hW.apply_vertexPoint 2).symm)
    hne.1 hne.2
    fun Φ Ψ V₀ W₀ ρ R h a r hr' hread => exists_section_of_readings Δ hij hjl hil hp' hJij hJjl
      hJil hK _ h a hr' hread

omit hp hp' hJij hJjl hJil hK hKmem in
/-- **Gluing with signs at the first vertex.** -/
theorem hasHatGluedSigns_bottom : HasHatGluedSigns 2 := by
  intro _ n D Δ i j l hij hjl hil J hJij hJjl hJil K hK oab obc oac 𝒦 G o hKmem m e he x y v c
    _ hc t ht hk
  obtain ⟨-, hne₁, hne₂⟩ := breakingDisc_neck hij hjl hil he t
  rcases t with ((⟨q, O, ⟨⟨c₀, hc₀⟩, a⟩⟩ | ⟨q, O, A⟩) | ⟨q, A, O⟩)
  · obtain ⟨hw, hwO⟩ := D.discRep_spec O
    subst ht
    exact isGluedWithSign_bottom Δ hij hjl hil (by norm_num) (by norm_num) hJij hJjl hJil hK o
      hKmem he O.1.2.2 hw O.2.2 (hwO.symm ▸ IsTranslate.refl _) hc₀.2.1 a.2 hc ⟨hne₁, hne₂⟩
  · simp [MultiDiagram.breakingVertex] at hk
  · simp [MultiDiagram.breakingVertex] at hk

end FarFloer.Based

end
