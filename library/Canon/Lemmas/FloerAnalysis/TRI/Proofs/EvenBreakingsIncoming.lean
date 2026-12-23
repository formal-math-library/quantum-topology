/-
The breakings of regular families of triangles are evenly many.
-/
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.EvenBreakingsTop
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.GenericAssembly
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.VertexGluingRotated
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRotationRegular

/-!
# The breakings of a regular family

A regular triangle of index zero has bijective linearisation, and so do the two triangles that
the automorphisms of the disc make of it.  Its configurations with counted discs of good paths can
therefore be glued at every vertex, and the breakings of a regular family are evenly many.

## Main results

* `FloerAnalysis.MultiAnalyticData.bijective_linearisation_rotate`,
  `FloerAnalysis.MultiAnalyticData.bijective_linearisation_rotate_two`: the linearisations of the
  rotated triangles.
* `FloerAnalysis.MultiAnalyticData.isVertexGluable_breaking_first`,
  `FloerAnalysis.MultiAnalyticData.isVertexGluable_breaking_second`: gluing at the incoming
  vertices.
* `FloerAnalysis.MultiAnalyticData.hasEvenBreakings_of_regular`: the parity.
-/

open Set Metric Filter HeegaardFloer
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FloerAnalysis

namespace MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N}
  (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
  {J : Fin N → Fin N → D.PathOn} (hJij : Δ.IsRegularPath p i j hij (J i j))
  (hJjl : Δ.IsRegularPath p j l hjl (J j l)) (hJil : Δ.IsRegularPath p i l hil (J i l))
  (hfred : ∀ T, 1 ≤ T → HasTriangleFredholm (range ∘ D.curve i) (range ∘ D.curve j)
    (range ∘ D.curve l) Δ.marked Δ.nearDiagonal Δ.metric (J i j) (J j l) (J i l) T p)
  (hindex : ∀ T, 1 ≤ T → HasTriangleFredholmIndex (range ∘ D.curve i) (range ∘ D.curve j)
    (range ∘ D.curve l) Δ.marked Δ.nearDiagonal Δ.metric (J i j) (J j l) (J i l) T p)
  {K : D.FamilyOn} (hK : Δ.IsRegularFamily p J i j l K)
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {e : SymmetricProductSpace D.Surface D.d → W}
  (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
    (torus (range ∘ D.curve a)) e)
  {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l} {c : D.TriClass x y v}
  (hc : IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) c 0)
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
  (hu : u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K c)

include hij hjl hil hp hp' hJij hJjl hJil hfred hindex hK he hc hu

/-- **The linearisation at the rotated triangle is a zero with bijective derivative** in every
chart family of the rotated tori. -/
theorem bijective_linearisation_rotate {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) →
      SymmetricProductSpace D.Surface D.d}
    {Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
    {V : Set ((ℝ × ℝ) × (Fin D.d → ℂ))}
    {W' : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)} {ρ R : ℝ}
    (h : IsTriangleChart (torus (range ∘ D.curve l)) (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve j)) v.1 x.1 y.1 Φ Ψ V W' ρ R)
    {ξ : Punctured.PuncturedSections D.d isSpaced_zero p}
    (hξ : IsTriangleSection Φ ρ (Punctured.rep ξ) (rotateTriangle u)) :
    Punctured.puncturedMap (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => rotateFamily K)
        (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => rotateFamily K) (0, ξ) = 0 ∧
      Function.Bijective ((fderiv ℝ (Punctured.puncturedMap
        (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => rotateFamily K)
        (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => rotateFamily K)) (0, ξ)).comp
          (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 0))
            (Punctured.PuncturedSections D.d isSpaced_zero p))) := by
  obtain ⟨hreg, T, hT, hfam⟩ := id hK
  obtain ⟨hsm, Ku, hKu, hpc⟩ := Δ.exists_isPieceTriangle_of_mem hij hjl hil hJij.path hJjl.path
    hJil.path (he i l hil) hfam hu
  obtain ⟨hW, -, husm, -⟩ := id hu
  obtain ⟨Φ₀, Ψ₀, V₀, W₀, ρ₀, R₀, h₀, ξ₀, hξ₀, -⟩ :=
    Δ.exists_sectionChart_triangle hij hjl hil hJij.path (he i l hil) hp' hW hsm hKu hpc
  have hcoef : ∀ Φ Ψ V W' ρ R, IsTriangleChart (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) x.1 y.1 v.1 Φ Ψ V W' ρ R →
      ∃ R₁, Punctured.IsPuncturedCoeff {0} univ ρ R₁
        (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => K)
        (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => K) := fun _ _ _ _ _ _ h =>
    (Δ.hasTriangleCoefficients hij hjl _ _ _ T).exists_const h ⟨K, hfam⟩ 0
  obtain ⟨_, hab⟩ := hcoef _ _ _ _ _ _ h₀
  obtain ⟨_, hab'⟩ := Δ.exists_isPuncturedCoeff_rotateFamily (P := EuclideanSpace ℝ (Fin 0))
    (F := fun _ => ⟨K, hfam⟩)
    hij hjl h isOpen_univ fun x₀ =>
      (contDiffOn_coefficients_family hfam.1 x₀).comp contDiff_snd.contDiffOn fun _ hq => hq.2
  exact bijective_fderiv_rotateTriangle hp hp' h₀ h hab hab' (mem_univ 0)
    (fun _ _ => Δ.sq_of_isTriangleFamily hfam) husm hξ₀ hξ
    (isRegularZero_of_isRegularTriangle hp hp' hcoef husm (hreg _ _ _ c u hu) h₀ hξ₀).1
    (Δ.bijective_linearisation_of_index_zero hij hjl hil hp hp' hJij hJjl hJil hfred hindex hK hc
      hu h₀ hξ₀)

/-- **The linearisation at the triangle rotated twice is a zero with bijective derivative** in
every chart family of the tori rotated twice. -/
theorem bijective_linearisation_rotate_two {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) →
      SymmetricProductSpace D.Surface D.d}
    {Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
    {V : Set ((ℝ × ℝ) × (Fin D.d → ℂ))}
    {W' : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)} {ρ R : ℝ}
    (h : IsTriangleChart (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))
      (torus (range ∘ D.curve i)) y.1 v.1 x.1 Φ Ψ V W' ρ R)
    {ξ : Punctured.PuncturedSections D.d isSpaced_zero p}
    (hξ : IsTriangleSection Φ ρ (Punctured.rep ξ) (rotateTriangle (rotateTriangle u))) :
    Punctured.puncturedMap
        (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => rotateFamily (rotateFamily K))
        (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => rotateFamily (rotateFamily K))
        (0, ξ) = 0 ∧
      Function.Bijective ((fderiv ℝ (Punctured.puncturedMap
        (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => rotateFamily (rotateFamily K))
        (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => rotateFamily (rotateFamily K)))
          (0, ξ)).comp (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 0))
            (Punctured.PuncturedSections D.d isSpaced_zero p))) := by
  obtain ⟨-, T, hT, hfam⟩ := id hK
  obtain ⟨hsm, Ku, hKu, hpc⟩ := Δ.exists_isPieceTriangle_of_mem hij hjl hil hJij.path hJjl.path
    hJil.path (he i l hil) hfam hu
  obtain ⟨K₁, hK₁, hpc₁⟩ := hpc.exists_rotate (he i l hil).contMDiff hsm hKu
  have hu₁ := rotateTriangle_mem_triangleModuli (Δ.sq_of_isTriangleFamily hfam) hu
  have hsm₁ := contMDiffOn_rotateTriangle hsm
  obtain ⟨hW₁, -, husm₁, -⟩ := id hu₁
  obtain ⟨Φ₁, Ψ₁, V₁, W₁, ρ₁, R₁, h₁, ξ₁, hξ₁, -⟩ :=
    Δ.exists_sectionChart_triangle (i := l) (j := i) (l := j) hil.symm hij hjl.symm hJij.path
      (he l j hjl.symm) hp' hW₁ hsm₁ hK₁ hpc₁
  obtain ⟨_, hab⟩ := Δ.exists_isPuncturedCoeff_rotateFamily (P := EuclideanSpace ℝ (Fin 0))
    (F := fun _ => ⟨K, hfam⟩)
    hij hjl h₁ isOpen_univ fun x₀ =>
      (contDiffOn_coefficients_family hfam.1 x₀).comp contDiff_snd.contDiffOn fun _ hq => hq.2
  obtain ⟨_, hab'⟩ := Δ.exists_isPuncturedCoeff_rotateFamily_two (P := EuclideanSpace ℝ (Fin 0))
    (F := fun _ => ⟨K, hfam⟩) hij hjl h isOpen_univ fun x₀ =>
      (contDiffOn_coefficients_family hfam.1 x₀).comp contDiff_snd.contDiffOn fun _ hq => hq.2
  obtain ⟨hzero, hbij⟩ := Δ.bijective_linearisation_rotate hij hjl hil hp hp' hJij hJjl hJil
    hfred hindex hK he hc hu h₁ hξ₁
  exact bijective_fderiv_rotateTriangle hp hp' h₁ h hab hab' (mem_univ 0)
    (fun _ _ z hz => Δ.sq_of_isTriangleFamily hfam _
      (mem_ball_zero_iff.2 (norm_vertexShiftFun_lt (mem_ball_zero_iff.1 hz))))
    husm₁ hξ₁ hξ hzero hbij

omit hc hu

/-- **Gluing at the first vertex.**  A triangle of index zero of a regular family and a counted
disc of the good path that ends at its vertex `-i` are gluable in the spliced class. -/
theorem isVertexGluable_breaking_first {x' : D.Generator i j} {c' : D.TriClass x' y v}
    (hc' : IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) c' 0)
    (hu' : u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K c') {d : D.DiscClass x x'}
    (hd : IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve j) d 1)
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hw : w ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J i j) (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve j)) x.1 x'.1 d) :
    letI : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
      (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
    IsVertexGluable (Subtype.val : triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K (spliceFirst d c') →
      C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)) 2 u (Duality.halfTurn w) := by
  obtain ⟨-, T, hT, hfam⟩ := id hK
  exact Δ.isVertexGluable_first he hp hp' hij hjl hil hJjl.path hJil.path hfam hJij hu'
    (fun _ _ _ _ _ _ h ξ hξ => (Δ.bijective_linearisation_rotate_two hij hjl hil hp hp' hJij hJjl
      hJil hfred hindex hK he hc' hu' h hξ).2) hd hw

/-- **Gluing at the second vertex.**  A triangle of index zero of a regular family and a counted
disc of the good path that ends at its vertex `-1` are gluable in the spliced class. -/
theorem isVertexGluable_breaking_second {y' : D.Generator j l} {c' : D.TriClass x y' v}
    (hc' : IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) c' 0)
    (hu' : u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K c') {d : D.DiscClass y y'}
    (hd : IsMaslovIndex (range ∘ D.curve j) (range ∘ D.curve l) d 1)
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hw : w ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J j l) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) y.1 y'.1 d) :
    letI : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
      (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
    IsVertexGluable (Subtype.val : triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K (spliceSecond d c') →
      C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)) 1 u (Duality.halfTurn w) := by
  obtain ⟨-, T, hT, hfam⟩ := id hK
  exact Δ.isVertexGluable_second he hp hp' hij hjl hil hJij.path hJil.path hfam hJjl hu'
    (fun _ _ _ _ _ _ h ξ hξ => (Δ.bijective_linearisation_rotate hij hjl hil hp hp' hJij hJjl
      hJil hfred hindex hK he hc' hu' h hξ).2) hd hw

omit he hJij hJjl hJil

/-- **The breakings of a regular family are evenly many.** -/
theorem hasEvenBreakings_of_regular (hJij : Δ.IsGoodPath p i j hij (J i j))
    (hJjl : Δ.IsGoodPath p j l hjl (J j l)) (hJil : Δ.IsGoodPath p i l hil (J i l)) :
    HasEvenBreakings J i j l K := by
  obtain ⟨m, e, he⟩ := Δ.exists_isStripTarget
  exact Δ.hasEvenBreakings_of_gluable_incoming hij hjl hil hp hp' hfred hindex hK hJij hJjl hJil he
    (fun x x' y v c hc u hu d hd w hw => Δ.isVertexGluable_breaking_first hij hjl hil hp hp'
      hJij.toIsRegularPath hJjl.toIsRegularPath hJil.toIsRegularPath hfred hindex hK he (c' := c)
      hc hu hd hw)
    fun x y y' v c hc u hu d hd w hw => Δ.isVertexGluable_breaking_second hij hjl hil hp hp'
      hJij.toIsRegularPath hJjl.toIsRegularPath hJil.toIsRegularPath hfred hindex hK he (c' := c)
      hc hu hd hw

end MultiAnalyticData

end FloerAnalysis
