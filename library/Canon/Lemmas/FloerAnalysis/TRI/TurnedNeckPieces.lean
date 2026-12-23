/-
Two regular rigid triangles of the second kind as pieces of a turned rectangle.
-/
import Canon.Lemmas.FloerAnalysis.TRI.DiagramTriangleCharts
import Canon.Lemmas.FloerAnalysis.TRI.RectangleNeckPieces
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRotationFamily
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRotationModuli
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRotationPieces
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRotationRegular

/-!
# Pieces of turned rectangles

A pair of the second kind consists of a triangle `(j, l, o)` and a triangle `(i, j, o)` with a
common vertex.  In the turned rectangle `(j, l, o, i)` it is a pair of the first kind whose upper
triangle is the second one rotated twice: a triangle `(j, o, i)` of the family rotated twice.  When
both triangles are regular of index zero they are therefore two nondegenerate pieces in joined
chart families.

## Main results

* `FloerAnalysis.MultiAnalyticData.exists_turnedNeckPieces`: the pieces.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter HeegaardFloer

noncomputable section

namespace FloerAnalysis

namespace MultiAnalyticData

open Punctured (PuncturedPiece PuncturedSections rep)

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l o : Fin N}
  {Jij Jjl Jjo Jlo Jio : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {T : ℝ}

/-- **The pieces of a neck at small heights.**  Two regular triangles of index zero of the second
kind, the upper one rotated twice, are nondegenerate pieces in joined chart families.

Route: bijectivity at the upper triangle is carried by two rotations. -/
theorem exists_turnedNeckPieces (hij : i ≠ j) (hjl : j ≠ l) (hjo : j ≠ o) (hlo : l ≠ o)
    (hio : i ≠ o)
    (hJij : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jij)
    (hJjl : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jjl)
    (hJjo : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jjo)
    (hJlo : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jlo)
    (hJio : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jio)
    {F₃ : TriangleFamilySpace (range ∘ D.curve j) (range ∘ D.curve l) (range ∘ D.curve o)
      Δ.marked Δ.nearDiagonal Δ.metric Jjl Jlo Jjo T}
    {F₄ : TriangleFamilySpace (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve o)
      Δ.marked Δ.nearDiagonal Δ.metric Jij Jjo Jio T}
    (hp : 2 < p) (hp' : p ≠ ⊤)
    (hcoef₃ : HasTriangleCoefficients (range ∘ D.curve j) (range ∘ D.curve l) (range ∘ D.curve o)
      Δ.marked Δ.nearDiagonal Δ.metric Jjl Jlo Jjo T)
    (hcoef₄ : HasTriangleCoefficients (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve o)
      Δ.marked Δ.nearDiagonal Δ.metric Jij Jjo Jio T)
    (hfred₃ : HasTriangleFredholm (range ∘ D.curve j) (range ∘ D.curve l) (range ∘ D.curve o)
      Δ.marked Δ.nearDiagonal Δ.metric Jjl Jlo Jjo T p)
    (hfred₄ : HasTriangleFredholm (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve o)
      Δ.marked Δ.nearDiagonal Δ.metric Jij Jjo Jio T p)
    (hindex₃ : HasTriangleFredholmIndex (range ∘ D.curve j) (range ∘ D.curve l)
      (range ∘ D.curve o) Δ.marked Δ.nearDiagonal Δ.metric Jjl Jlo Jjo T p)
    (hindex₄ : HasTriangleFredholmIndex (range ∘ D.curve i) (range ∘ D.curve j)
      (range ∘ D.curve o) Δ.marked Δ.nearDiagonal Δ.metric Jij Jjo Jio T p)
    {x y z v w : SymmetricProductSpace D.Surface D.d}
    {k₃ : TriangleClass (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))
      (torus (range ∘ D.curve o)) y z w}
    {k₄ : TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve o)) x w v}
    (hμ₃ : IsTriangleIndex (range ∘ D.curve j) (range ∘ D.curve l) (range ∘ D.curve o) k₃ 0)
    (hμ₄ : IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve o) k₄ 0)
    {U U' : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hU : U ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) F₃.1 k₃)
    (hU' : U' ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) F₄.1 k₄)
    (hreg₃ : IsRegularTriangle p F₃.1 (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))
      (torus (range ∘ D.curve o)) y z w U)
    (hreg₄ : IsRegularTriangle p F₄.1 (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve o)) x w v U') :
    ∃ Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R,
    ∃ P : Bool → PuncturedPiece (CR.realSubspace D.d) isSpaced_zero p (Fin 0 → ℝ),
      IsNeckPieces (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))
        (torus (range ∘ D.curve o)) (torus (range ∘ D.curve i)) y z w v x F₃.1
        (rotateFamily (rotateFamily F₄.1)) U (rotateTriangle (rotateTriangle U'))
        Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R P := by
  obtain ⟨n, e, he⟩ := Δ.exists_isStripTarget
  have hs₃ := Δ.isSmoothTriangle_of_mem hjl hlo hjo hJjl hJlo hJjo hU
  have hs₄ := Δ.isSmoothTriangle_of_mem hij hjo hio hJij hJjo hJio hU'
  obtain ⟨K₃, hK₃, hpc₃⟩ := Δ.exists_pieceTriangle_of_mem hjl hlo hjo hJjl hJlo hJjo
    (he l j hjl.symm) hU
  obtain ⟨K₄, hK₄, hpc₄⟩ := Δ.exists_pieceTriangle_of_mem hij hjo hio hJij hJjo hJio
    (he j i hij.symm) hU'
  obtain ⟨hW, hk₃, -⟩ := id hU
  obtain ⟨hW', hk₄, -⟩ := id hU'
  subst hk₃ hk₄
  -- the upper triangle rotated once and twice
  have hsq : ∀ ζ ∈ ball (0 : ℂ) 1, ∀ (q : SymmetricProductSpace D.Surface D.d)
      (t : TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q), F₄.1 ζ q (F₄.1 ζ q t) = -t := fun ζ hζ =>
    (F₄.2.2.1 ζ (mem_puncturedTriangle_of_mem_ball hζ)).1.2.1.1 0 ⟨le_rfl, zero_le_one⟩
  have hshift : ∀ ζ ∈ ball (0 : ℂ) 1, vertexShiftFun ζ ∈ ball (0 : ℂ) 1 := fun ζ hζ =>
    mem_ball_zero_iff.2 (norm_vertexShiftFun_lt (mem_ball_zero_iff.1 hζ))
  have hu₁ := rotateTriangle_mem_triangleModuli hsq hU'
  have hsm₁ := contMDiffOn_rotateTriangle hs₄.2.1
  have hsm₂ := contMDiffOn_rotateTriangle hsm₁
  obtain ⟨hW₁, -, hb₁, -⟩ := id hu₁
  obtain ⟨hW₂, -⟩ := rotateTriangle_mem_triangleModuli
    (J := rotateFamily F₄.1) (fun ζ hζ => hsq _ (hshift ζ hζ)) hu₁
  obtain ⟨K', hK', hpc'⟩ := hpc₄.exists_rotate (he i o hio).contMDiff hs₄.2.1 hK₄
  obtain ⟨K'', hK'', hpc''⟩ := hpc'.exists_rotate (he i o hio).contMDiff hsm₁ hK'
  obtain ⟨Φ₁, Φ₂, Ψ₁, Ψ₂, V₁, V₂, W₁, W₂, ρ, R, -, h, ⟨ξ₁, hξ₁, hr₁⟩, ξ₂, hξ₂, hr₂⟩ :=
    Δ.exists_joinedPair hjl hlo hjo hio.symm hij.symm hJjo (he j o hjo) (he j i hij.symm)
      (p := p) hp' hs₃.1 hs₃.2.1 hK₃ hpc₃ hW₂ hsm₂ hK'' hpc'' T
  -- the linearisation at the rotated triangles
  obtain ⟨Φ', Ψ', V', W', ρ', R', h', ξ', hξ', -⟩ :=
    Δ.exists_sectionChart_triangle hij hjo hio hJio (he i o hio) (p := p) hp' hs₄.1 hs₄.2.1
      hK₄ hpc₄
  obtain ⟨Φr, Ψr, Vr, Wr, ρr, Rr, hr', ξr, hξr, -⟩ :=
    Δ.exists_sectionChart_triangle (i := o) (j := i) (l := j) hio.symm hij hjo.symm hJjo
      (he o j hjo.symm) (p := p) hp' hW₁ hsm₁ hK' hpc'
  obtain ⟨_, hab'⟩ := hcoef₄.exists_const h' F₄ 0
  obtain ⟨_, habr⟩ := Δ.exists_isPuncturedCoeff_rotateFamily (P := EuclideanSpace ℝ (Fin 0))
    (F := fun _ => F₄) hij hjo hr' isOpen_univ fun x₀ =>
      (contDiffOn_coefficients_family F₄.2.1 x₀).comp contDiff_snd.contDiffOn fun _ hq => hq.2
  obtain ⟨_, hab₂⟩ := Δ.exists_isPuncturedCoeff_rotateFamily_two (P := EuclideanSpace ℝ (Fin 0))
    (F := fun _ => F₄) hij hjo h.snd isOpen_univ fun x₀ =>
      (contDiffOn_coefficients_family F₄.2.1 x₀).comp contDiff_snd.contDiffOn fun _ hq => hq.2
  have hball : ball (0 : ℂ) 1 ⊆ puncturedTriangle := fun _ => mem_puncturedTriangle_of_mem_ball
  obtain ⟨hzero', hbij'⟩ := bijective_fderiv_rotateTriangle hp hp' h' hr' hab' habr (mem_univ 0)
    (fun _ _ => hsq) (hs₄.2.1.mono hball) hξ' hξr
    (puncturedMap_eq_zero_of_section h' hsq hs₄.2.1 hs₄.2.2 hξ')
    (bijective_fderiv_of_regular_triangle hp hp' hcoef₄ hfred₄ hindex₄ F₄ hs₄ hreg₄ hμ₄ h' hξ')
  obtain ⟨hzero₂, hbij₂⟩ := bijective_fderiv_rotateTriangle hp hp' hr' h.snd habr hab₂ (mem_univ 0)
    (fun _ _ ζ hζ => hsq _ (hshift ζ hζ)) hb₁ hξr hξ₂ hzero' hbij'
  obtain ⟨Q₂, hQ₂, hsol, hrad₂, ha₂, hb₂, -⟩ := Punctured.exists_piece_of_bijective hp hp' hab₂
    (mem_univ 0) (half_pos h.snd.radius_pos) (half_lt_self h.snd.radius_pos)
    (fun q => by linarith [hr₂ q]) hzero₂ hbij₂
  obtain ⟨Q₁, hQ₁, hrad₁, ha₁, hz₁, hsol₁⟩ := exists_piece_of_regular_triangle hp hp' hcoef₃
    hfred₃ hindex₃ F₃ hs₃ hreg₃ hμ₃ h.fst hξ₁ hr₁
  exact ⟨Φ₁, Φ₂, Ψ₁, Ψ₂, V₁, V₂, W₁, W₂, ρ, R, fun k => match k with
    | false => Q₁
    | true => Q₂, h, fun k => by cases k <;> assumption, fun k => by cases k <;> assumption,
    ha₁, hz₁, ha₂, hb₂, hsol₁, fun q hq => hsol.symm ▸ hξ₂.2 q hq⟩

end MultiAnalyticData

end FloerAnalysis
