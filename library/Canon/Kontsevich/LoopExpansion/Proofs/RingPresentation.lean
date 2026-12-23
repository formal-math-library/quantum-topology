import Canon.Lemmas.SkeinStructure.Interface.OpenIntegral
import Canon.Lemmas.SkeinStructure.LoopExpansion.PairedValue
import Canon.Lemmas.SkeinStructure.LoopExpansion.Rational.OpenIntegral
import Canon.Lemmas.SkeinStructure.LoopExpansion.ZeroFramed

/-!
# The open integral from a presentation with rings

If pairing the rings of a series on circles gives the value at framing zero of a diagram of a
knot, then the open integral of the knot is the image of the pairing, over the rings, of the open
diagrams behind that series.

## Main results

* `SkeinStructure.LoopExpansion.component_openIntegral_eq_baseChange_zeroFramed`: the open
  integral from the value at framing zero.
* `SkeinStructure.LoopExpansion.component_openIntegral_eq_baseChange_ringPairing`: from a
  presentation with rings.
-/

open scoped Manifold
open Jacobi Kontsevich StrandChord GradedCompletion

noncomputable section

namespace SkeinStructure.LoopExpansion

variable {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {w : Fin 1 → ℤ}
  {D₀ : ParenthesizedDiagram 1} {Φ : CompletedChordAlgebra ℚ (Fin 3)}
  (hD : D₀.Presents ⟨K, w⟩) (hK : K.IsMorse) (hΦ : IsAssociator ℚ Φ)
  (h1 : component (ChordAlgebra.degreePart ℚ (Fin 3)) 1 Φ = 0)
  (hcs : CompletedChordAlgebra.IsComulSquare ℂ
    (CompletedChordAlgebra.baseChange (algebraMap ℚ ℂ) Φ))

include hD hK hΦ h1 hcs in
/-- **The open integral from the value at framing zero** of any diagram of the knot: open diagrams
with rational coefficients behind a term of that value give the term of the open integral. -/
theorem component_openIntegral_eq_baseChange_zeroFramed {d : ℕ} {g : OpenSpace ℚ}
    (hg : symmetrizationAt ℚ () (fun _ : Unit => SiteKind.asterisk)
        (fun _ : Unit => SiteKind.circle) (Or.inr ⟨Or.inl rfl, rfl⟩)
        (fun t ht => absurd (Subsingleton.elim t ()) ht) g =
      ofChordSpace ℚ (zeroFramedValue D₀ Φ d : ChordDiagram.Space ℚ 1)) :
    component _ d (openIntegral K) = baseChange (algebraMap ℚ ℂ) _ g := by
  have e : finalFramedIntegral K 0 =
      ChordDiagram.Space.Completed.mapCoeff (algebraMap ℚ ℂ) (zeroFramedValue D₀ Φ) := by
    rw [mapCoeff_zeroFramedValue hD hΦ h1 hcs]
    exact finalFramedIntegral_eq_of_isotopic_of_isMorse hK
      (framedLinkIntegral.morsePosition ⟨K, 0⟩).2.2 (framedLinkIntegral.morsePosition ⟨K, 0⟩).2.1 0
  rw [SkeinStructure.openIntegral_eq K hK]
  refine (symmetrizationAt_bijective_of_circle (k := ℂ) (s := ())
    (κ := fun _ : Unit => SiteKind.asterisk) (κ' := fun _ : Unit => SiteKind.circle)
    ⟨Or.inl rfl, rfl⟩ (fun t ht => absurd (Subsingleton.elim t ()) ht)
    (fun t ht => absurd (Subsingleton.elim t ()) ht)).1 ?_
  refine (symmetrizationAt_component_symmetrizationInverse _ d).trans ?_
  rw [← baseChange_symmetrizationAt, hg, baseChange_ofChordSpace, e,
    ChordDiagram.Space.Completed.mapCoeff_apply]

include hD hK hΦ h1 hcs in
/-- **The open integral from a presentation with rings.**  A series `c` on the circles of the
knot and of the rings that comes from open diagrams `G`, and whose pairing over the rings is the
value at framing zero of a diagram of the knot, gives the open integral as the image of the
pairing of `G`. -/
theorem component_openIntegral_eq_baseChange_ringPairing {m : ℕ} (a : Fin m → ℚ)
    {c : ℕ → TangleSpace ℚ (allCircles (Fin (m + 1)))}
    {G : ℕ → TangleSpace ℚ (ringKinds m SiteKind.asterisk SiteKind.asterisk)}
    (hG : ∀ e, closedSymmetrization ℚ m (G e) = c e)
    (hc : ∀ N d, d ≤ N → circlesPairing a N d c =
      circleClass ℚ 1 (zeroFramedValue D₀ Φ d : ChordDiagram.Space ℚ 1))
    {N d : ℕ} (hN : d ≤ N) :
    component _ d (openIntegral K) = baseChange (algebraMap ℚ ℂ) _
      (ringPairing SiteKind.asterisk (Or.inl rfl) a N d G) := by
  obtain ⟨g, hg⟩ := exists_symmetrizationAt_eq fun d =>
    ofChordSpace ℚ (zeroFramedValue D₀ Φ d : ChordDiagram.Space ℚ 1)
  rw [component_openIntegral_eq_baseChange_zeroFramed hD hK hΦ h1 hcs (hg d),
    eq_ringPairing_of_circlesPairing a N d (hg d) hG (hc N d hN)]

end SkeinStructure.LoopExpansion

end
