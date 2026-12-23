/-
The SO(3) number of a surgery diagram depends on the oriented manifold alone.
-/
import Canon.Bridge.Proofs.Surface.ClosedModel
import Canon.Bridge.Proofs.Surgery.Converse
import Canon.Bridge.Proofs.WRT.SO3Bracket
import Canon.Lemmas.Kirby.SurgeryExamples
import Canon.Other.Proofs.Lemmas.Manifold.OrientedHomeomorphTrans
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SO3.ManifoldInvariance
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SurgeryValue

/-!
# The SO(3) number of a surgery diagram

Let `r ≥ 3` be odd, `A = exp(π i / r)` and `μ = sin(2π/r) / √r`.  The number of a framed link
diagram is `2μ κ^(-σ) ⟨μω, …, μω⟩`, with the Kirby colour `ω` of all colours.  It is the number that
the other development computes with the even colours, so by Kirby's theorem two diagrams on which
surgery gives the same oriented manifold have the same number.

## Main results

* `WRT.exists_isSO3RTValue_of_isFramedDiagramOfSphere`: the number in the other development.
* `WRT.IsSurgeryDiagram.so3Number_eq`: the number is an invariant of the oriented manifold.
-/

noncomputable section

open scoped Manifold ContDiff
open Metric Canon Canon.LinkDiagram Diagram

namespace WRT

variable {r : ℕ} {a : ℂˣ} {μ : ℝ}

/-- The number `exp(π i / r)` is a primitive `2r`-th root of unity. -/
theorem isPrimitiveRoot_of_eq_exp (h3 : 3 ≤ r)
    (ha : (a : ℂ) = Complex.exp (Real.pi * Complex.I / r)) : IsPrimitiveRoot (a : ℂ) (2 * r) := by
  rw [ha, show (Real.pi : ℂ) * Complex.I / r = 2 * Real.pi * Complex.I / (2 * r : ℕ) by
    push_cast; field_simp]
  exact Complex.isPrimitiveRoot_exp _ (by omega)

/-- The number of a framed link diagram at `A = exp(π i / r)`, with all colours, is the value
`⟨·⟩'_r` of a framed link of period one with the same link and framings. -/
theorem exists_isSO3RTValue_of_isFramedDiagramOfSphere (hr : Odd r) (h3 : 3 ≤ r)
    (ha : (a : ℂ) = Complex.exp (Real.pi * Complex.I / r))
    (hμ : μ = Real.sin (2 * Real.pi / r) / Real.sqrt r) {n : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {P : PD}
    {o : P.Orientation} {f : P.Component → ℤ} (hP : P.IsFramedDiagramOfSphere o f L) :
    ∃ (F : SpatialFramedLink) (e : Fin n ≃ Fin F.numComponents),
      L.IsotopicB (Knot.IntFramedLink.ofPeriodOne F e).toSphere ∧
      F.IsSO3RTValue r a (((2 * μ : ℝ) : ℂ) *
        ((μ : ℂ) * colouredStabilizer a (Finset.range (r - 1)) 1) ^
          (-((framedLinkingMatrix P o f).map (Int.cast : ℤ → ℝ)).signature) *
        ((μ : ℂ) ^ Fintype.card P.Component * colouredSum a (Finset.range (r - 1)) P o f)) := by
  obtain ⟨F, e, D', hiso, hfr, hD', hsum, hp, hq⟩ := exists_colouredSum_and_inertia_eq hP
  refine ⟨F, e, Knot.IntFramedLink.isotopicB_of_toLink hiso hfr, D', hD', ?_⟩
  have ha' := isPrimitiveRoot_of_eq_exp h3 ha
  have hcard : Fintype.card P.Component = n := by
    obtain ⟨-, -, -, -, e', -⟩ := hP
    simpa using Fintype.card_congr e'
  have hn : D'.numComponents = n := by
    rw [hD'.represents.numComponents_eq]
    simpa using (Fintype.card_congr e).symm
  have hF : F.numComponents = n := by simpa using (Fintype.card_congr e).symm
  have hη : so3Eta r a = ((2 * μ : ℝ) : ℂ) := by
    rw [so3Eta_of_eq_exp ha, hμ]
    congr 1
    ring
  have hcurl : bracketEval a (curl.kirbyBracket (r - 1)) =
      2 * bracketEval a (curl.evenKirbyBracket r) := by
    have hproj := KnotExample.curlMirror_isProjectionOf_curlKnot.mirror
    rw [LinkDiagram.mirror_mirror] at hproj
    obtain ⟨K, hK⟩ : ∃ K : Canon.Link, curl.IsProjectionOf K ∧ K.numComponents = 1 :=
      ⟨_, hproj, rfl⟩
    have hR : curl.RepresentsFramed (K.blackboard hK.1.1.immersed) :=
      ⟨K, hK.1, SpatialFramedLink.isIsotopic_refl _⟩
    rw [hR.bracketEval_kirbyBracket_eq_two_pow hr h3 ha',
      show (K.blackboard hK.1.1.immersed).numComponents = 1 from hK.2]
    norm_num
  rw [so3RTValue, hn, hcard, hsum, hD'.bracketEval_kirbyBracket_eq_two_pow hr h3 ha', hF,
    (colouredStabilizer_eq_kirbyBracket_curl _ _).1, hcurl, hη]
  rw [show (Matrix.map (framedLinkingMatrix P o f) (Int.cast : ℤ → ℝ)).signature =
    (D'.positiveIndex : ℤ) - D'.negativeIndex by rw [← hp, ← hq]; rfl]
  have hμ' : ∀ x : ℂ, ((2 * μ : ℝ) : ℂ) * x = (μ : ℂ) * (2 * x) := fun x => by push_cast; ring
  rw [hμ' (bracketEval _ (curl.evenKirbyBracket r)), pow_add, pow_one]
  push_cast
  rw [mul_pow]
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M] {oM : Manifold.Orientation I M}

/-- **The number of a surgery diagram is an invariant of the oriented manifold.** Two framed link
diagrams on which surgery gives the same oriented 3-manifold have the same number
`2μ κ^(-σ) ⟨μω, …, μω⟩` at `A = exp(π i / r)`, for odd `r ≥ 3` and `μ = sin(2π/r) / √r`. -/
theorem IsSurgeryDiagram.so3Number_eq (hr : Odd r) (h3 : 3 ≤ r)
    (ha : (a : ℂ) = Complex.exp (Real.pi * Complex.I / r))
    (hμ : μ = Real.sin (2 * Real.pi / r) / Real.sqrt r) {P P' : PD} {o : P.Orientation}
    {o' : P'.Orientation} {f : P.Component → ℤ} {f' : P'.Component → ℤ}
    (h : IsSurgeryDiagram P o f M oM) (h' : IsSurgeryDiagram P' o' f' M oM) :
    ((2 * μ : ℝ) : ℂ) * ((μ : ℂ) * colouredStabilizer a (Finset.range (r - 1)) 1) ^
          (-((framedLinkingMatrix P o f).map (Int.cast : ℤ → ℝ)).signature) *
        ((μ : ℂ) ^ Fintype.card P.Component * colouredSum a (Finset.range (r - 1)) P o f) =
      ((2 * μ : ℝ) : ℂ) * ((μ : ℂ) * colouredStabilizer a (Finset.range (r - 1)) 1) ^
          (-((framedLinkingMatrix P' o' f').map (Int.cast : ℤ → ℝ)).signature) *
        ((μ : ℂ) ^ Fintype.card P'.Component * colouredSum a (Finset.range (r - 1)) P' o' f') := by
  obtain ⟨n, L, hD, hL⟩ := h
  obtain ⟨n', L', hD', hL'⟩ := h'
  have := hL.compactSpace
  obtain ⟨T, Φ, hΦ⟩ := oM.exists_closedOrientedManifold_other hL.finrank_eq
  have key : ∀ {n : ℕ} {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
      {P : PD} {o : P.Orientation} {f : P.Component → ℤ}, P.IsFramedDiagramOfSphere o f L →
      Kirby.IsSurgery L M oM → T.IsSO3RTInvariant r a (((2 * μ : ℝ) : ℂ) *
        ((μ : ℂ) * colouredStabilizer a (Finset.range (r - 1)) 1) ^
          (-((framedLinkingMatrix P o f).map (Int.cast : ℤ → ℝ)).signature) *
        ((μ : ℂ) ^ Fintype.card P.Component * colouredSum a (Finset.range (r - 1)) P o f)) := by
    intro n L P o f hD hL
    obtain ⟨F, e, hiso, hv⟩ := exists_isSO3RTValue_of_isFramedDiagramOfSphere hr h3 ha hμ hD
    obtain ⟨N, hN, -⟩ := Kirby.exists_isSurgery_and_isSurgeryPresentation hiso
    have hNT := (hL.of_diffeomorphic ⟨Φ, hΦ⟩).areOrientedHomeomorphic_of_isSurgeryPresentation
      hN hiso
    rw [Manifold.Orientation.toOther_ofOther] at hNT
    exact ⟨⟨h3, hr, isPrimitiveRoot_of_eq_exp h3 ha⟩, F, ⟨N, hN, hNT.symm⟩, hv⟩
  exact (key hD hL).eq (key hD' hL')

end WRT

end
