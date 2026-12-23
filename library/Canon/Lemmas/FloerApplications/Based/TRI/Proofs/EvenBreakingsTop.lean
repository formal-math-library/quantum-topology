/-
Lemmas on holomorphic discs for diagrams without a count of circles.
-/
import Canon.Lemmas.FloerApplications.Based.TRI.HomotopyGluedTop
import Canon.Lemmas.FloerApplications.Based.TRI.Proofs.EvenBreakings
import Canon.Lemmas.FloerApplications.Based.TRI.Proofs.TopVertexGlue
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.EvenBreakingsTop

/-!
# Breakings at the top vertex, for based diagrams

The results of
`Canon.Lemmas.FloerAnalysis.TRI.Proofs.EvenBreakingsTop`
that concern the diagram, for a
`FarFloer.Based.BasedDiagram`, whose circles need not be `genus + k - 1` in number.
-/

open Set Metric Filter HeegaardFloer
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FarFloer.Based.MultiAnalyticData

open FloerAnalysis

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N}
  (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
  {J : Fin N → Fin N → D.PathOn} (hJij : Δ.IsRegularPath p i j hij (J i j))
  (hJjl : Δ.IsRegularPath p j l hjl (J j l)) (hJil : Δ.IsRegularPath p i l hil (J i l))
  (hfred : ∀ T, 1 ≤ T → HasTriangleFredholm (range ∘ D.curve i) (range ∘ D.curve j)
    (range ∘ D.curve l) Δ.marked Δ.nearDiagonal Δ.metric (J i j) (J j l) (J i l) T p)
  (hindex : ∀ T, 1 ≤ T → HasTriangleFredholmIndex (range ∘ D.curve i) (range ∘ D.curve j)
    (range ∘ D.curve l) Δ.marked Δ.nearDiagonal Δ.metric (J i j) (J j l) (J i l) T p)
  {K : D.FamilyOn} (hK : Δ.IsRegularFamily p J i j l K)

include hij hjl hil hp hp' hJij hJjl hJil hfred hindex hK

/-- **The linearisation at a regular triangle of index zero is bijective** in every chart
family. -/
theorem bijective_linearisation_of_index_zero {x y v : SymmetricProductSpace D.Surface D.d}
    {c : TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x y v}
    (hc : IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) c 0)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K c)
    {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
    {Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
    {V : Set ((ℝ × ℝ) × (Fin D.d → ℂ))}
    {W : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)} {ρ R : ℝ}
    (h : IsTriangleChart (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x y v Φ Ψ V W ρ R)
    {ξ : Punctured.PuncturedSections D.d isSpaced_zero p}
    (hξ : IsTriangleSection Φ ρ (Punctured.rep ξ) u) :
    Function.Bijective ((fderiv ℝ (Punctured.puncturedMap
      (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => K)
      (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => K)) (0, ξ)).comp
        (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 0))
          (Punctured.PuncturedSections D.d isSpaced_zero p))) := by
  obtain ⟨hreg, T, hT, hfam⟩ := hK
  have hsm := Δ.isSmoothTriangle_of_mem (J := ⟨K, hfam⟩) hij hjl hil hJij.path hJjl.path hJil.path
    hu
  obtain ⟨hW, hq, husm, -⟩ := id hu
  refine Punctured.bijective_of_surjective_of_index_eq_zero
    (isRegularZero_of_isRegularTriangle hp hp' (fun _ _ _ _ _ _ h' =>
      (Δ.hasTriangleCoefficients hij hjl _ _ _ T).exists_const h' ⟨K, hfam⟩ 0) husm
      (hreg x y v c u hu) h hξ).2
    (hfred T hT ⟨K, hfam⟩ x y v u hsm Φ Ψ V W ρ R h ξ hξ)
    (hindex T hT ⟨K, hfam⟩ x y v u hsm hW 0 (by rw [hq]; exact hc) Φ Ψ V W ρ R h ξ hξ)

/-- **Gluing at the top vertex.**  A triangle of index zero of a regular family and a counted disc
of the good path that leaves its top vertex are gluable in the spliced class. -/
theorem isVertexGluable_breaking_top
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {e : SymmetricProductSpace D.Surface D.d → W}
    (he : IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve l))
      (torus (range ∘ D.curve i)) e)
    {x : D.Generator i j} {y : D.Generator j l} {v z : D.Generator i l} {c : D.TriClass x y v}
    (hc : IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) c 0)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K c) {d : D.DiscClass v z}
    (hd : IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve l) d 1)
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hw : w ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J i l) (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve l)) v.1 z.1 d) :
    letI : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
      he.isClosedEmbedding.isEmbedding.comapMetricSpace e
    IsVertexGluable (Subtype.val : triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K (spliceThird c d) →
      C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)) 0 u w := by
  obtain ⟨hreg, T, hT, hfam⟩ := id hK
  obtain ⟨-, hWw, hqw, hhol⟩ := id hw
  obtain ⟨husm, Ku, hKu, hpc⟩ :=
    Δ.exists_isPieceTriangle_of_mem hij hjl hil hJij.path hJjl.path hJil.path he hfam hu
  have hsq : ∀ q ∈ ball (0 : ℂ) 1, ∀ (a : SymmetricProductSpace D.Surface D.d)
      (t : TangentSpace 𝓘(ℝ, Fin D.d → ℂ) a), K q a (K q a t) = -t := fun q hq =>
    (hfam.2.1 q (mem_puncturedTriangle_of_mem_ball hq)).1.2.1.1 0 ⟨le_rfl, zero_le_one⟩
  have htop : ∀ q ∈ triangleStrip, T < q.2 → K (trianglePoint q) = J i l q.1 := fun q hq hqT => by
    have hre : ((q.1 : ℂ) + q.2 * Complex.I).re ∈ Icc (0 : ℝ) 1 := by simpa using hq.1.1
    have hsc : stripCoordinate (trianglePoint q) = q.1 := by
      simpa [discChart, trianglePoint] using
        stripCoordinate_inv_mul_discChart (r := 1) norm_one hre
    rw [hfam.2.2.2.2 _ (trianglePoint_mem hq)
      (stripMap_mem_outgoingEnd hre (by simpa using hqT)), hsc]
  exact Δ.isVertexGluable_top hij hjl hil he hp hp' hJil.path hsq (η := Prod.fst) (T₀ := T)
    continuousOn_fst (fun q hq _ => hq.1.1) htop (fun ε hε => ⟨T, fun q _ _ => by simpa using
      hε.le⟩)
    (fun _ _ _ _ _ _ _ _ _ h =>
      (Δ.hasTriangleCoefficients hij hjl _ _ _ T).exists_const h ⟨K, hfam⟩ 0)
    hu husm hKu hpc
    (fun _ _ _ _ _ _ h _ hξ => Δ.bijective_linearisation_of_index_zero hij hjl hil hp hp' hJij
      hJjl hJil hfred hindex hK hc hu h hξ)
    hd hw
    (hJil.regular hJil.path v z w ⟨hWw, hhol⟩
      (GLUA.exists_ne_of_isMaslovIndex (D.isCurveFamily_curve i) (D.isCurveFamily_curve l)
        (D.transverse i l hil) v.2 hd one_ne_zero hWw hqw))
    fun a ha =>
      Δ.exists_isPieceTriangle_of_mem hij hjl hil hJij.path hJjl.path hJil.path he hfam ha

end FarFloer.Based.MultiAnalyticData
