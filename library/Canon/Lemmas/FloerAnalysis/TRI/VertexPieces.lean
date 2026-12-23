/-
The pieces of a regular triangle and a regular disc at a vertex.
-/
import Canon.Lemmas.FloerAnalysis.GLUA.RegularInChart
import Canon.Lemmas.FloerAnalysis.GLUB.PieceOfDisc
import Canon.Lemmas.FloerAnalysis.GLUB.SplicedRep
import Canon.Lemmas.FloerAnalysis.TR.StripCoeffBridge
import Canon.Lemmas.FloerAnalysis.TRI.DiscPiece
import Canon.Lemmas.FloerAnalysis.TRI.GlueZeroPiece
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRegular

/-!
# The pieces at a vertex

A zero in a chart along a triangle with bijective linearisation, and a disc in a chart whose
linearisation is onto with kernel spanned by its translations, are two nondegenerate pieces.  The
coefficients are those of the equations in the two charts, and the normalisation of the disc
vanishes exactly when the pairing of a given weight with the values does.

## Main results

* `FloerAnalysis.Punctured.exists_piece_of_strip_disc`: the piece of the disc.
* `FloerAnalysis.Punctured.exists_vertexPieces`: both pieces as one family.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory
open HeegaardFloer (strip IsAlmostComplexPath IsWhitneyDisk IsHolomorphicDisk EndomorphismPath)

noncomputable section

namespace FloerAnalysis.Punctured

/-- A surjective Fredholm map of index zero is bijective. -/
theorem bijective_of_surjective_of_index_eq_zero {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {L : E →L[ℝ] F}
    (hL : Function.Surjective L) (hF : L.IsFredholm) (h : L.toLinearMap.index = 0) :
    Function.Bijective L := by
  have : FiniteDimensional ℝ L.toLinearMap.ker := hF.finite_ker
  rw [LinearMap.index_of_surjective (f := L.toLinearMap) hL, Int.natCast_eq_zero,
    Submodule.finrank_eq_zero] at h
  exact ⟨LinearMap.ker_eq_bot.1 h, hL⟩

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {p : ℝ≥0∞} [Fact (1 ≤ p)] {Tα Tβ : Set X} {x y : X}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R R' r : ℝ}
  {K : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {D : C(closedBall (0 : ℂ) 1, X)}

/-- The piece of a holomorphic disc in a chart family, with the coefficients of the path of
structures in the chart: when its linearisation is onto with kernel of dimension one and a weight
in a window pairs non-trivially with the velocity of the translates, it is nondegenerate. -/
theorem exists_piece_of_strip_disc (hp : 2 < p) (hp' : p ≠ ⊤)
    (hD : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hab : TR.IsStripCoeff (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ R'
      (TR.chartLead Φ fun _ => K) (TR.chartZero Φ fun _ => K))
    (hr0 : 0 < r) (hr : r < ρ) (hK : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) K)
    (hu : IsWhitneyDisk Tα Tβ x y D) (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) K D)
    (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) D)
    (hends : HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) D x y)
    (hnear : ∀ q ∈ strip, (q, stripForm D q) ∈ W ∧ ‖Ψ (q, stripForm D q)‖ ≤ r / 2)
    {L : ℝ} (hW : GLUA.IsJetSpace (TR.StripSections d p) GLUA.isTimeInvariant_strip L)
    (hreg : ∀ c : GLUB.Coefficients (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) p
        (Fin d → ℂ), c.radius = r →
      (∀ q v, c.a q v = GLUB.chartA Φ K (q, v)) → (∀ q v, c.b q v = GLUB.chartB Φ K (q, v)) →
      ∀ (w : TR.StripSections d p) (h : c.InBall hW.jets w),
      (⇑(hW.jets.val w) =ᵐ[volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))]
        fun q => Ψ (q, stripForm D q)) →
      Function.Surjective (c.deriv hW.jets h) ∧ Module.finrank ℝ (c.deriv hW.jets h).ker = 1)
    {ψ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] ℝ}
    (hψ : Integrable ψ (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)))) {T : ℝ}
    (hsupp : ∀ q : ℝ × ℝ, T < |q.2| → ψ q = 0)
    (hne : ∫ q in Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      ψ q (GLUB.chartVelocity Ψ (stripForm D) q) ≠ 0) :
    ∃ (n : ℕ) (Q : PuncturedPiece (CR.realSubspace d) isSpaced_empty p (Fin n → ℝ)),
      Q.IsNondegenerate ∧ Q.coeff.radius = r ∧
      (∀ q w, Q.coeff.a q w = TR.chartLead Φ (fun _ : EuclideanSpace ℝ (Fin 0) => K) q (0, w)) ∧
      (∀ q w, Q.coeff.b q w =
        scaledZero ∅ (TR.chartZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => K) q (0, w)) ∧
      (∀ q ∈ strip, stripForm D q = Φ (q, rep Q.sol q) ∧ ‖rep Q.sol q‖ ≤ r / 2) ∧
      ∀ ξ, Q.functional ξ = 0 ↔ ∫ q in strip, ψ q (rep ξ q) = 0 := by
  obtain ⟨c, hcr, hca, hcb, -⟩ :=
    TR.exists_coefficients_of_isStripCoeff p hab (mem_univ 0) hr0 hr
  obtain ⟨P, rfl, -, hfun, hjet, -⟩ := GLUB.exists_piece_of_disc hp hp' hD hK hu hhol hsm hends hW
    c (hcr ▸ hr) (fun q _ v _ => hca q v) (fun q _ v _ => hcb q v)
    (fun q hq => hcr.symm ▸ hnear q hq) (hreg c hcr hca hcb) hψ hsupp hne
  obtain ⟨Q, ⟨hQr, -, hQa, hQb, -, -⟩, hQ, -, hQsol, hQfun⟩ :=
    exists_puncturedPiece_of_piece hp hp' P
  refine ⟨P.rank, Q, hQ, hQr.trans hcr, fun q w => by rw [hQa, hca],
    fun q w => by rw [hQb, hcb, scaledZero, scale_empty, one_smul], fun q hq => ?_, fun ξ => ?_⟩
  · obtain ⟨h₁, h₂⟩ := GLUB.rep_eqOn_chart hD (fun a ha => (hnear a ha).1) P.sol
      (hjet.mono fun a ha => congrArg Prod.fst ha) q hq
    rw [hQsol q hq]
    exact ⟨h₂, h₁ ▸ (hnear q hq).2⟩
  · rw [hQfun, hfun, GLUA.localPairing_apply]
    refine iff_of_eq (congrArg (fun t : ℝ => t = 0) (integral_congr_ae ?_))
    filter_upwards [hW.coeFn_jets (stripEquiv ξ), CR.rep_ae_eq (stripEquiv ξ),
      ae_restrict_mem CR.measurableSet_strip] with q h₁ h₂ hq
    rw [h₁.1, h₂, rep_eq_rep_stripEquiv ξ hq]

variable {Φ₁ : (ℝ × ℝ) × (Fin d → ℂ) → X} {R₁ : ℝ}
  {J : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {u : C(closedBall (0 : ℂ) 1, X)}

/-- The punctures of a triangle and a disc glued at the top vertex: the origin and none. -/
def vertexPunctures : Bool → Finset ℝ :=
  fun k => bif k then ∅ else {0}

/-- The punctures at a vertex are spaced. -/
theorem isSpaced_vertexPunctures : ∀ k, IsSpaced (vertexPunctures k)
  | false => isSpaced_zero
  | true => isSpaced_empty

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- **The pieces at a vertex.**  A zero with bijective linearisation in a chart along a triangle
and a piece of a disc are the two pieces that gluing at the top vertex takes. -/
theorem exists_vertexPieces (hp : 2 < p) (hp' : p ≠ ⊤)
    (hab : IsPuncturedCoeff {0} (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ R₁
      (triangleLead Φ₁ fun _ => J) (triangleZero Φ₁ fun _ => J))
    (hr0 : 0 < r) (hr : r < ρ) {ξ : PuncturedSections d isSpaced_zero p}
    (hξ : ∀ q, 2 * ‖rep ξ q‖ ≤ r) (hu : IsTriangleSection Φ₁ ρ (rep ξ) u)
    (hzero : puncturedMap (triangleLead Φ₁ fun _ : EuclideanSpace ℝ (Fin 0) => J)
      (triangleZero Φ₁ fun _ => J) (0, ξ) = 0)
    (hbij : Function.Bijective ((fderiv ℝ (puncturedMap
      (triangleLead Φ₁ fun _ : EuclideanSpace ℝ (Fin 0) => J) (triangleZero Φ₁ fun _ => J))
        (0, ξ)).comp (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 0))
          (PuncturedSections d isSpaced_zero p))))
    {n : ℕ} (Q : PuncturedPiece (CR.realSubspace d) isSpaced_empty p (Fin n → ℝ))
    (hQ : Q.IsNondegenerate) (hQr : Q.coeff.radius = r) :
    ∃ P : ∀ k, PuncturedPiece (CR.realSubspace d) (isSpaced_vertexPunctures k) p
        (Fin (bif k then n else 0) → ℝ),
      (∀ k, (P k).IsNondegenerate ∧ (P k).coeff.radius = r) ∧ P true = Q ∧
      (∀ q w, (P false).coeff.a q w =
        triangleLead Φ₁ (fun _ : EuclideanSpace ℝ (Fin 0) => J) q (0, w)) ∧
      (∀ q w, (P false).coeff.b q w = scaledZero (vertexPunctures false)
        (triangleZero Φ₁ fun _ : EuclideanSpace ℝ (Fin 0) => J) q (0, w)) ∧
      ∀ q ∈ triangleStrip, stripForm u q = Φ₁ (q, rep (P false).sol q) := by
  obtain ⟨Q₀, hQ₀, hsol, hQ₀r, hQ₀a, hQ₀b, -⟩ :=
    exists_piece_of_bijective hp hp' hab (mem_univ 0) hr0 hr hξ hzero hbij
  refine ⟨fun k => match k with
    | false => Q₀
    | true => Q, fun k => ?_, rfl, hQ₀a, hQ₀b, fun q hq => ?_⟩
  · cases k
    exacts [⟨hQ₀, hQ₀r⟩, ⟨hQ, hQr⟩]
  · show stripForm u q = Φ₁ (q, rep Q₀.sol q)
    rw [hsol]
    exact hu.2 q hq

end FloerAnalysis.Punctured
