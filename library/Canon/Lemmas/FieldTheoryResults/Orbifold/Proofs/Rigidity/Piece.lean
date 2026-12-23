/-
The pieces of a dual graph in the model tetrahedron.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.LegCoordinates

/-!
# Pieces of a dual graph in the model

In smooth coordinates a dual graph shows in each tetrahedron a square and four framed legs.  The
square is seen from the front as an embedded square, spread over the four quarters by the ports;
its legs start straight in the prism over the square along the front, stay each in its quarter,
approach their faces with no turning back, pass beside the square and agree with the legs of the
model near the faces.  The conditions are those that remain of a dual graph, and the piece of the
model satisfies them.

## Main definitions

* `FieldTheoryResults.Orbifold.Rigidity.frontView`: a point seen from the front.
* `FieldTheoryResults.Orbifold.Rigidity.prism`: the chart around a square along the front.
* `FieldTheoryResults.Orbifold.Rigidity.portLine`: a leg near its port, in the prism.
* `FieldTheoryResults.Orbifold.Rigidity.IsSpread`: squares spread across the model tetrahedron.
* `FieldTheoryResults.Orbifold.Rigidity.IsPieceLeg`: legs of such squares.

## Main results

* `FieldTheoryResults.Orbifold.Rigidity.square_isSpread`: the square of the model is spread.
-/

open Set Filter RibbonGraphB DefectTQFT DefectTQFT.DualModel
open scoped ContDiff Topology

noncomputable section

namespace FieldTheoryResults.Orbifold.Rigidity

/-- A point of the model seen from the front: to the right `x + y`, upwards the height. -/
def frontView : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
  ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) +
      (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))

/-- The front view in coordinates. -/
theorem frontView_apply (p : ℝ × ℝ × ℝ) : frontView p = (p.1 + p.2.1, p.2.2) :=
  rfl

/-- The prism over a square along the front of the middle of the model. -/
def prism (β : ℝ × ℝ → ℝ × ℝ × ℝ) (w : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  β (w.1, w.2.1) + w.2.2 • front 0

/-- A prism over a smooth square is smooth. -/
theorem contDiff_prism {β : ℝ × ℝ → ℝ × ℝ × ℝ} (hβ : ContDiff ℝ ∞ β) :
    ContDiff ℝ ∞ (prism β) :=
  (hβ.comp (contDiff_fst.prodMk contDiff_snd.fst)).add (contDiff_snd.snd.smul contDiff_const)

/-- The port of a leg on its base. -/
def portPoint (j : Fin 4) : ℝ × ℝ :=
  (port j, level (isUpper j))

/-- The beginning of a leg in the prism: straight out of its port, as fast as in the model. -/
def portLine (j : Fin 4) (u : ℝ) : ℝ × ℝ × ℝ :=
  (port j, level (isUpper j) + outward (isUpper j) * (17 / 6 * u), 0)

/-- A square **spread** across the model tetrahedron: seen from the front it is embedded with its
orientation, its ports lie in their quarters, and at no port does the outward direction point
straight back. -/
structure IsSpread (β : ℝ × ℝ → ℝ × ℝ × ℝ) : Prop where
  /-- The square is smooth. -/
  contDiff : ContDiff ℝ ∞ β
  /-- The square lies in the open tetrahedron. -/
  mem : ∀ q ∈ unitSquare, β q ∈ openTetrahedron
  /-- The front view is injective. -/
  injOn : InjOn (fun q => frontView (β q)) unitSquare
  /-- The front view keeps the orientation. -/
  det_pos : ∀ q ∈ unitSquare, 0 < (frontView.comp (fderiv ℝ β q)).det
  /-- The ports lie in their quarters. -/
  port_mem : ∀ j, 0 < (legCoord j (β (portPoint j))).1 ∧
    0 < (legCoord j (β (portPoint j))).2.1
  /-- The outward direction does not point straight back. -/
  port_out : ∀ j,
    side j * (frontView (fderiv ℝ β (portPoint j) (0, outward (isUpper j)))).1 ≠ 0 ∨
      0 < outward (isUpper j) *
        (frontView (fderiv ℝ β (portPoint j) (0, outward (isUpper j)))).2

/-- A framed leg of the spread square `β` to the face opposite `j`. -/
structure IsPieceLeg (β : ℝ × ℝ → ℝ × ℝ × ℝ) (j : Fin 4) (γ f : ℝ → ℝ × ℝ × ℝ) : Prop where
  /-- The leg is smooth. -/
  contDiff : ContDiff ℝ ∞ γ
  /-- The framing is smooth. -/
  contDiff_framing : ContDiff ℝ ∞ f
  /-- The leg starts straight in the prism, framed by the front. -/
  start : ∀ᶠ u in 𝓝[≥] (0 : ℝ), γ u = prism β (portLine j u) ∧ f u = front 0
  /-- The leg ends as that of the model. -/
  finish : ∀ᶠ u in 𝓝[≤] (1 : ℝ), γ u = leg j u ∧ f u = legFraming j u
  /-- The leg stays in the open tetrahedron until its end. -/
  mem : ∀ u ∈ Ico (0 : ℝ) 1, γ u ∈ openTetrahedron
  /-- The leg stays in its quarter. -/
  quarter : ∀ u ∈ Icc (0 : ℝ) 1, 0 < (legCoord j (γ u)).1 ∧ 0 < (legCoord j (γ u)).2.1
  /-- The leg approaches its face with no turning back. -/
  approach : ∀ u ∈ Icc (0 : ℝ) 1, deriv (fun v => (legCoord j (γ v)).2.2) u < 0
  /-- Where the leg is seen on the square it is at the port or nearer to its face. -/
  beside : ∀ u ∈ Icc (0 : ℝ) 1, ∀ q ∈ unitSquare, frontView (γ u) = frontView (β q) →
    (u = 0 ∧ q = portPoint j) ∨
      ∀ q' ∈ unitSquare, (legCoord j (γ u)).2.2 < (legCoord j (β q')).2.2
  /-- The framing never points against that at the face. -/
  framed : ∀ u ∈ Icc (0 : ℝ) 1, ∀ r ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ
    ![deriv (fun v => legCoord j (γ v)) u,
      (1 - r) • fderiv ℝ (legCoord j) (γ u) (f u) + r • faceFraming j]
  /-- At the port the front is up. -/
  frontUp :
    outward (isUpper j) * det3 (deriv (fun v => legCoord j (γ v)) 0) (sheet j)
      (0, 0, faceSide j / 4) < 0

/-- The square of the model seen from the front. -/
theorem frontView_square (q : ℝ × ℝ) :
    frontView (square q) = (3 / 5 * Real.sqrt 2 * (q.1 - 1 / 2), (q.2 - 1 / 2) / 10) := by
  simp [frontView_apply, square]
  ring

/-- The ports lie on the square. -/
theorem portPoint_mem (j : Fin 4) : portPoint j ∈ unitSquare := by
  refine ⟨?_, ?_⟩
  · show port j ∈ Icc (0 : ℝ) 1
    fin_cases j <;> norm_num [port, side]
  · show level (isUpper j) ∈ Icc (0 : ℝ) 1
    fin_cases j <;> norm_num [isUpper, level]

/-- The derivative of the front view of the square of the model. -/
theorem hasFDerivAt_frontView_square (q : ℝ × ℝ) :
    HasFDerivAt (fun q => frontView (square q))
      (((3 / 5 * Real.sqrt 2) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((1 / 10 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)) q := by
  rw [funext frontView_square]
  refine ((hasFDerivAt_fst.sub_const (1 / 2 : ℝ)).const_mul (3 / 5 * Real.sqrt 2)).prodMk
    (HasFDerivAt.congr_fderiv ?_ rfl)
  simpa [div_eq_mul_inv, mul_comm] using
    (hasFDerivAt_snd.sub_const (1 / 2 : ℝ)).mul_const (10 : ℝ)⁻¹

/-- **The square of the model is spread.** -/
theorem square_isSpread : IsSpread square where
  contDiff := contDiff_square
  mem _ h := square_mem_openTetrahedron h
  injOn := fun q _ q' _ h => by
    simp only [frontView_square] at h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    have hs : (0 : ℝ) < Real.sqrt 2 := by positivity
    exact Prod.ext (by simpa [hs.ne'] using h1) (by linarith)
  det_pos q hq := by
    have e : frontView.comp (fderiv ℝ square q) =
        ((3 / 5 * Real.sqrt 2) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          ((1 / 10 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) :=
      (frontView.hasFDerivAt.comp q
        (contDiff_square.differentiable (by simp) q).hasFDerivAt).unique
          (hasFDerivAt_frontView_square q)
    rw [e, ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ),
      Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply]
  port_mem j := by
    have h := frontView_square (portPoint j)
    rw [frontView_apply] at h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    have hs : (0 : ℝ) < Real.sqrt 2 := by positivity
    simp only [legCoord]
    rw [show (square (portPoint j)).1 + (square (portPoint j)).2.1 = _ from h1,
      show (square (portPoint j)).2.2 = _ from h2]
    fin_cases j <;> simp [portPoint, port, side, isUpper, outward, level] <;> constructor <;>
      nlinarith
  port_out j := by
    refine Or.inr ?_
    have e : frontView.comp (fderiv ℝ square (portPoint j)) = _ :=
      (frontView.hasFDerivAt.comp (portPoint j)
        (contDiff_square.differentiable (by simp) _).hasFDerivAt).unique
          (hasFDerivAt_frontView_square (portPoint j))
    rw [← ContinuousLinearMap.comp_apply, e]
    fin_cases j <;> simp [isUpper, outward]

end FieldTheoryResults.Orbifold.Rigidity

end
