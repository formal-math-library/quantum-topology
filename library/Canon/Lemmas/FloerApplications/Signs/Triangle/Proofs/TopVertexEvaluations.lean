/-
Lemmas only: the configurations of a diagram at the top vertex are glued with their signs.
-/
import Canon.Lemmas.FloerApplications.Signs.Proofs.PairFraming
import Canon.Lemmas.FloerApplications.Signs.Triangle.Proofs.DiagramSpace
import Canon.Lemmas.FloerApplications.Signs.Triangle.Proofs.GluedSigns
import Canon.Lemmas.FloerApplications.Signs.Triangle.Proofs.VertexGluing
import Canon.Lemmas.FloerApplications.Signs.Triangle.Vertex.Proofs.TopGluing
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.EvenBreakingsIncoming

/-!
# Gluing with signs at the top vertex

A triangle of index zero of a regular family and a regular disc of index one that leaves its top
vertex are pieces in joined chart families, the disc normalised by the value of a form that grows
along it.  Along the neck that value completes the linearisation with the sign of the triangle
times that of the disc, and it is lower at longer necks.  So the configuration is glued with minus
that product, which is its sign.

## Main results

* `FarFloer.Signs.isGluedWithSign_top`: one configuration at the top vertex.
* `FarFloer.Signs.hasGluedSigns_top`: gluing with signs at the top vertex.
-/

open Set Metric HeegaardFloer HeegaardFloer.PathCoefficients Manifold3
open SingularInstanton FloerAnalysis
open FarFloer.ContactIndependence (TriangleOrientation)
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FarFloer.Signs

variable {n : ℕ} {N : MultiDiagram n} (Δ : MultiAnalyticData N) {i j l : Fin n} (hij : i ≠ j)
  (hjl : j ≠ l) (hil : i ≠ l) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
  {J : Fin n → Fin n → N.PathOn} (hJij : Δ.IsRegularPath p i j hij (J i j))
  (hJjl : Δ.IsRegularPath p j l hjl (J j l)) (hJil : Δ.IsRegularPath p i l hil (J i l))
  {K : N.FamilyOn} (hK : Δ.IsRegularFamily p J i j l K)
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {e : SymmetricProductSpace N.Surface N.d → W}
  (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin N.d → ℂ) (torus (range ∘ N.curve b))
    (torus (range ∘ N.curve a)) e)
  {oab : CoherentOrientation {P | (Δ.pairData i j hij).IsPath P}
    (torus (range ∘ N.curve i)) (torus (range ∘ N.curve j))}
  {obc : CoherentOrientation {P | (Δ.pairData j l hjl).IsPath P}
    (torus (range ∘ N.curve j)) (torus (range ∘ N.curve l))}
  {oac : CoherentOrientation {P | (Δ.pairData i l hil).IsPath P}
    (torus (range ∘ N.curve i)) (torus (range ∘ N.curve l))}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin N.d → ℂ) (SymmetricProductSpace N.Surface N.d))}
  {G : Set (N.Generator i j)} (o : TriangleOrientation oab obc oac (J i j) (J j l) (J i l) 𝒦 G)
  (hK𝒦 : K ∈ 𝒦)
include hp hp' hJij hJjl hJil hK hK𝒦

/-- **One configuration at the top vertex.**  A triangle of index zero of a regular family and a
counted disc that leaves its top vertex are glued with minus the product of their signs. -/
theorem isGluedWithSign_top {x : N.Generator i j} {y : N.Generator j l}
    {q v : N.Generator i l} {c₀ : N.TriClass x y q}
    (hc₀ : IsTriangleIndex (range ∘ N.curve i) (range ∘ N.curve j) (range ∘ N.curve l) c₀ 0)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace N.Surface N.d)}
    (hu : u ∈ triangleModuli 𝓘(ℝ, Fin N.d → ℂ) K c₀) {φ : N.DiscClass q v}
    (hμ : IsMaslovIndex (range ∘ N.curve i) (range ∘ N.curve l) φ 1)
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace N.Surface N.d)}
    (hw : w ∈ moduliSpace 𝓘(ℝ, Fin N.d → ℂ) (J i l) (torus (range ∘ N.curve i))
      (torus (range ∘ N.curve l)) q.1 v.1 φ)
    {O : Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace N.Surface N.d)}
    (hO : O ∈ unparametrizedModuli 𝓘(ℝ, Fin N.d → ℂ) (J i l) (torus (range ∘ N.curve i))
      (torus (range ∘ N.curve l)) q.1 v.1 φ) (hwO : w ∈ O)
    (hc : IsTriangleIndex (range ∘ N.curve i) (range ∘ N.curve j) (range ∘ N.curve l)
      (spliceThird c₀ φ) 1)
    (hne : letI : MetricSpace (SymmetricProductSpace N.Surface N.d) :=
      (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
      (∃ s t, u (vertexReading 0 s t) ≠ u (vertexPoint (0 - 1))) ∧
        ∃ s t, w (GLUB.stripPointIn s t) ≠ w (vertexPoint 0)) :
    letI : MetricSpace (SymmetricProductSpace N.Surface N.d) :=
      (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
    IsGluedWithSign (Subtype.val : triangleModuli 𝓘(ℝ, Fin N.d → ℂ) K (spliceThird c₀ φ) →
        C(closedBall (0 : ℂ) 1, SymmetricProductSpace N.Surface N.d)) 0 u w
      (positiveTriangleCoordinates o p K (spliceThird c₀ φ) Subtype.val)
      (-(o.triangleSign K c₀ u * oac.diskSign (x := q) (y := v) (J i l) φ O)) := by
  let : MetricSpace (SymmetricProductSpace N.Surface N.d) :=
    (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
  obtain ⟨hreg, T, hT, hfam⟩ := id hK
  have hpath : (Δ.pairData i l hil).IsPath (J i l) := hJil.path
  obtain ⟨hW, hq₀, -, -⟩ := id hu
  obtain ⟨-, hWw, hqw, hhol⟩ := id hw
  obtain ⟨F, hF, hI, hL, hs⟩ := exists_framing_of_pair (Δ.pairData i l hil) hpath
  obtain ⟨hwsm, hwends⟩ := isSmoothUpToBoundary_and_hasExponentialEnds_of_isPath
    (Δ.pairData i l hil) hpath (x := q) (y := v) hWw hhol
  obtain ⟨z₁, z₂, hwne⟩ := GLUA.exists_ne_of_isMaslovIndex (N.isCurveFamily_curve i)
    (N.isCurveFamily_curve l) (N.transverse i l hil) q.2 hμ one_ne_zero hWw hqw
  have hnx : ∃ z, w z ≠ q.1 := by
    by_contra! h
    exact hwne ((h z₁).trans (h z₂).symm)
  obtain ⟨hsm, Ku, hKu, hpc⟩ := Δ.exists_isPieceTriangle_of_mem hij hjl hil hJij.path hJjl.path
    hJil.path (he i l hil) hfam hu
  obtain ⟨Φ₁, Φ₂, Ψ₁, Ψ₂, V₁, V₂, W₁, W₂, ρ, R, hJ, ⟨ξ, hξ, hξρ⟩, hnear⟩ :=
    Δ.exists_joinedTop (p := p) hij hjl hil hJil.path (he i l hil) hp' hW hsm hKu hpc hWw q.2 v.2
      hwsm hwends
  obtain ⟨Kj, hjs⟩ := GLUA.exists_isJetSpace_stripBoundarySpace (V := Fin N.d → ℂ) hp hp'
    (CR.realSubspace N.d) (CR.realSubspace N.d)
  have hfred := fun T (_ : (1 : ℝ) ≤ T) =>
    Δ.hasTriangleFredholm hij hjl hil hJij.path hJjl.path hJil.path hp hp' T
  have hindex := fun T (_ : (1 : ℝ) ≤ T) =>
    Δ.hasTriangleFredholmIndex hij hjl hil hJij.path hJjl.path hJil.path hp hp' T
  exact isGluedWithSign_of_joinedTop o hK𝒦 hp hp' hI hF hL hpath hs
    (isTriangleSetting_family Δ hij hjl hJij.path hJjl.path hJil.path hfam he)
    (isTriangleSetting_family Δ hij hjl hJij.path hJjl.path hJil.path hfam he)
    (isTriangleSpace_triangleModuli Δ hij hjl hil hp hp' hJij.path hJjl.path hJil.path hfam he c₀)
    (isTriangleSpace_triangleModuli Δ hij hjl hil hp hp' hJij.path hJjl.path hJil.path hfam he _)
    (exists_chart_triangleModuli Δ hij hjl hil hp hp' hJij hJjl hJil hK he hc) hJ
    (TR.isStripCoeff_const (A := Δ.pairData i l hil) hJ.snd
      (EuclideanSpace ℝ (Fin 0)) ⟨J i l, hpath⟩)
    hu hξ hξρ
    (fun η hη => Δ.bijective_linearisation_of_index_zero hij hjl hil hp hp' hJij
      hJjl hJil hfred hindex hK hc₀ hu hJ.fst hη)
    hw hwsm hwends hnx hO hwO hnear hjs
    (fun c hc' ha hb w' h hw' => GLUA.surjective_and_finrank_ker_deriv_of_isRegularDisc
      (A := Δ.pairData i l hil) (J := ⟨J i l, hpath⟩) (n := 1) hp hp'
      ((Δ.pairData i l hil).hasDiscIndex hp hp') (by exact_mod_cast hμ) hw
      (hJil.regular hpath q v w ⟨hWw, hhol⟩ ⟨z₁, z₂, hwne⟩) hJ.snd hjs c
      (hc'.trans_lt (half_lt_self hJ.fst.radius_pos)) (fun a _ z _ => ha a z)
      (fun a _ z _ => hb a z)
      (fun a ha => hc'.symm ▸ ⟨(hnear a ha).1, (hnear a ha).2.trans_eq (by ring)⟩) w' h hw')
    (Δ.isVertexGluable_breaking_top hij hjl hil hp hp' hJij hJjl
      hJil hfred hindex hK (he i l hil) hc₀ hu hμ hw) hne.1 hne.2
    fun Φ Ψ V₀ W₀ ρ R h a r hr' hread => exists_section_triangleModuli Δ hij hjl hil hp'
      hJij.path hJjl.path hJil.path hfam he h a hr' hread

omit hp hp' hJij hJjl hJil hK hK𝒦 in
/-- **Gluing with signs at the top vertex.** -/
theorem hasGluedSigns_top : HasGluedSigns 0 := by
  intro _ n N Δ i j l hij hjl hil J hJij hJjl hJil K hK oab obc oac 𝒦 G o hK𝒦 m e he x y v c
    _ hc t ht hk
  obtain ⟨-, hne₁, hne₂⟩ := breakingDisc_neck hij hjl hil he t
  rcases t with ((⟨q, O, A⟩ | ⟨q, O, A⟩) | ⟨q, ⟨⟨c₀, hc₀⟩, a⟩, O⟩)
  · simp [MultiDiagram.breakingVertex] at hk
  · simp [MultiDiagram.breakingVertex] at hk
  obtain ⟨hw, hwO⟩ := N.discRep_spec O
  subst ht
  exact isGluedWithSign_top Δ hij hjl hil (by norm_num) (by norm_num) hJij.toIsRegularPath
      hJjl.toIsRegularPath hJil.toIsRegularPath hK he o hK𝒦
    hc₀.2.1 a.2 O.1.2.2 hw O.2.2 (hwO.symm ▸ IsTranslate.refl _) hc ⟨hne₁, hne₂⟩

end FarFloer.Signs

end
