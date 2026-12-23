/-
The chart of the drawing of the pairing.
-/
import Canon.Homfly.GraphBasis.Proofs.Pairing.DrawnValue
import Canon.Homfly.GraphBasis.Proofs.Pairing.Picture
import Canon.Homfly.GraphBasis.Proofs.Pairing.Slices

/-!
# The chart of the drawing

The drawing has the abscissa, the tilted height and the normal as coordinates, scaled so that the
picture fills the cube `[-1, 1]³`.  This chart and the reading in space are affine, and so are all
charts between them, so the two graphs of the picture are isotopic.

## Main definitions

* `SkeinStructure.GraphBasis.Pairing.drawingChart`: the chart.

## Main results

* `SkeinStructure.GraphBasis.Pairing.drawingChart_tiltCube`, `fderiv_drawingChart_tiltLinear`
* `SkeinStructure.GraphBasis.Pairing.isEmbeddingOn_drawingChart`
* `SkeinStructure.GraphBasis.Pairing.isIsotopic_drawingChart`
-/

noncomputable section

open CategoryTheory MonoidalCategory RibbonGraphB Set
open Canon Canon.Skein
open DGGPR.Spanning (rowObj)
open scoped Manifold ContDiff

universe v u v' u'

namespace SkeinStructure.GraphBasis.Pairing

/-- The point of the drawing at a point of the cube. -/
def drawingChart (q : ℝ × ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[2 * q.2.1 - 1, 2 * q.2.2 - 1, 2 * q.1 - 1]

/-- The linear part of the chart of the drawing. -/
def drawingLinear : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (2 : ℝ) • Skein.ofCoords3.comp
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
      (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
        (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))))

/-- The chart of the drawing is affine. -/
theorem drawingChart_eq (q : ℝ × ℝ × ℝ) :
    drawingChart q = drawingLinear q + !₂[(-1 : ℝ), -1, -1] := by
  ext i
  fin_cases i <;> simp [drawingChart, drawingLinear, Skein.ofCoords3_apply] <;> ring

/-- Its derivative is its linear part. -/
theorem hasFDerivAt_drawingChart (q : ℝ × ℝ × ℝ) :
    HasFDerivAt drawingChart drawingLinear q := by
  rw [funext drawingChart_eq]
  exact drawingLinear.hasFDerivAt.add_const _

variable (G : ℕ) (c : ℝ)

/-- The chart takes a point of the tilted cube to the point of the drawing. -/
theorem drawingChart_tiltCube (p : ℝ × ℝ × ℝ) :
    drawingChart (tiltCube G c p) = drawPoint G c p := by
  ext i
  fin_cases i <;> simp [drawingChart, tiltCube, drawPoint] <;> ring

/-- The derivative of the chart on a tilted vector. -/
theorem fderiv_drawingChart_tiltLinear (q v : ℝ × ℝ × ℝ) :
    fderiv ℝ drawingChart q (tiltLinear G c v) =
      !₂[v.1 / tiltScale G, (v.2.1 + c * v.2.2) / tiltScale G, v.2.2 / tiltScale G] := by
  rw [(hasFDerivAt_drawingChart q).fderiv]
  ext i
  fin_cases i <;> simp [drawingLinear, tiltLinear_apply, Skein.ofCoords3_apply] <;> ring

/-- The linear part of the reading in space. -/
def spaceLinear : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (2 * tiltScale G) • Skein.ofCoords3.comp
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
      ((((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) -
          c • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
        (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))))

/-- The reading in space is affine. -/
theorem ofCoords3_tiltSpace (q : ℝ × ℝ × ℝ) :
    Skein.ofCoords3 (tiltSpace G c q) =
      spaceLinear G c q + Skein.ofCoords3 (tiltSpace G c 0) := by
  ext i
  fin_cases i <;> simp [tiltSpace, spaceLinear, Skein.ofCoords3_apply] <;> ring

/-- All charts between the two are injective. -/
theorem injective_combination {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Function.Injective ((1 - t) • spaceLinear G c + t • drawingLinear) := by
  have hK := tiltScale_pos G
  have ha : (1 - t) * (2 * tiltScale G) + t * 2 ≠ 0 := ne_of_gt (by
    rcases eq_or_lt_of_le ht.1 with h | h
    · subst h; simpa using hK
    · nlinarith [ht.2])
  intro p q h
  obtain ⟨p0, p1, p2⟩ := p
  obtain ⟨q0, q1, q2⟩ := q
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
  simp [drawingLinear, spaceLinear, Skein.ofCoords3_apply] at h0 h1 h2
  have e0 : p0 = q0 := mul_left_cancel₀ ha (by linarith)
  subst e0
  have e1 : p1 = q1 := mul_left_cancel₀ ha (by linarith)
  have e2 : p2 = q2 := mul_left_cancel₀ ha (by linarith)
  rw [e1, e2]

/-- The chart of the drawing embeds. -/
theorem isEmbeddingOn_drawingChart : IsEmbeddingOn (𝓡 3) drawingChart univ := by
  rw [funext drawingChart_eq]
  refine isEmbeddingOn_affine ?_ _
  simpa using injective_combination 0 0 (right_mem_Icc.2 zero_le_one)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] {G c}
  {κ : Type u'} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v'}

/-- **The picture in space is isotopic to the picture of the drawing.** -/
theorem isIsotopic_drawingChart {row : List (C × Bool)} {l m : Fin G → C}
    {φ : 𝟙_ C ⟶ rowObj (row ++ footEnds false l)} {ψ : rowObj (row ++ footEnds true m) ⟶ 𝟙_ C}
    {hc : c ∈ Icc (0 : ℝ) 1} (R : (pictureDrawing G row l m φ ψ c hc).diagram.Realisation)
    (Λ : (pictureDrawing G row l m φ ψ c hc).diagram.graph.Labelling κ Coupon) :
    (R.embedded Λ (isEmbeddingOn_ofCoords3_comp (pictureDrawing G row l m φ ψ c hc))
      (pictureDrawing G row l m φ ψ c hc).support_subset_nhd
      (pictureDrawing G row l m φ ψ c hc).diagram.not_isFree_empty).IsIsotopic
    (R.embedded Λ isEmbeddingOn_drawingChart (subset_univ _)
      (pictureDrawing G row l m φ ψ c hc).diagram.not_isFree_empty) := by
  have h0 : IsEmbeddingOn (𝓡 3)
      (fun q => spaceLinear G c q + Skein.ofCoords3 (tiltSpace G c 0)) univ :=
    isEmbeddingOn_affine (by simpa using injective_combination G c (left_mem_Icc.2 zero_le_one)) _
  have h1 : IsEmbeddingOn (𝓡 3) (fun q => drawingLinear q + !₂[(-1 : ℝ), -1, -1]) univ :=
    isEmbeddingOn_affine (by simpa using injective_combination G c (right_mem_Icc.2 zero_le_one)) _
  have key := isIsotopic_affineChart R Λ (fun t ht => injective_combination G c ht) h0 h1
  have e : ∀ {χ χ' : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {U : Set (ℝ × ℝ × ℝ)} (_ : χ = χ')
      (_ : U = univ) (h : IsEmbeddingOn (𝓡 3) χ U) (h' : IsEmbeddingOn (𝓡 3) χ' univ)
      (hs : (pictureDrawing G row l m φ ψ c hc).diagram.support ⊆ U),
      R.embedded Λ h hs (pictureDrawing G row l m φ ψ c hc).diagram.not_isFree_empty =
        R.embedded Λ h' (subset_univ _)
          (pictureDrawing G row l m φ ψ c hc).diagram.not_isFree_empty := by
    rintro χ _ U rfl rfl _ _ _
    rfl
  have a := e (show Skein.ofCoords3 ∘ (pictureDrawing G row l m φ ψ c hc).chart = _ from
      funext (ofCoords3_tiltSpace G c)) rfl
    (isEmbeddingOn_ofCoords3_comp (pictureDrawing G row l m φ ψ c hc)) h0
    (pictureDrawing G row l m φ ψ c hc).support_subset_nhd
  have b := e (funext drawingChart_eq) rfl isEmbeddingOn_drawingChart h1 (subset_univ _)
  exact Eq.mpr (congr (congrArg _ a) b) key

end SkeinStructure.GraphBasis.Pairing

end
