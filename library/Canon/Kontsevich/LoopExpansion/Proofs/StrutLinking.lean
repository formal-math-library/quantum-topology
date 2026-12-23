import Canon.Kontsevich.LoopExpansion.Proofs.DegreeOne
import Canon.Lemmas.SkeinStructure.LoopExpansion.BeadedLink.ConnectedSeries
import Canon.Lemmas.SkeinStructure.LoopExpansion.BlowDown.StrutCount
import Canon.Lemmas.SkeinStructure.LoopExpansion.ZeroFramed

/-!
# No struts in degree one without linking

If all linking numbers of a presented link vanish, its value at framing zero has no term of degree
one.  So the series of rings with free legs that is behind this value has in degree one no strut,
and neither has the connected part from the chord diagrams of degree one.

## Main results

* `SkeinStructure.LoopExpansion.zeroFramedValue_one_eq_zero`: the term of degree one vanishes.
* `SkeinStructure.LoopExpansion.chordCount_connectedTerm_one_eq_zero`: the connected part of
  degree one has no strut.
-/

open scoped Manifold
open Jacobi Kontsevich StrandChord GradedCompletion

noncomputable section

namespace SkeinStructure.LoopExpansion

variable {n : ℕ} {D : ParenthesizedDiagram n} {Φ : CompletedChordAlgebra ℚ (Fin 3)}
  {L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- **Without linking the value at framing zero has no term of degree one.** -/
theorem zeroFramedValue_one_eq_zero (hD : D.Presents L) (hΦ : IsAssociator ℚ Φ)
    (h1 : component (ChordAlgebra.degreePart ℚ (Fin 3)) 1 Φ = 0)
    (hcs : CompletedChordAlgebra.IsComulSquare ℂ
      (CompletedChordAlgebra.baseChange (algebraMap ℚ ℂ) Φ))
    (hl : ∀ a b, a ≠ b → L.toLink.linkingNumber a b = 0) :
    (zeroFramedValue D Φ 1 : ChordDiagram.Space ℚ n) = 0 := by
  have h : (framedLinkIntegral ⟨L.toLink, 0⟩ 1 : ChordDiagram.Space ℂ n) = 0 :=
    framedLinkIntegral_one_eq_zero (L := ⟨L.toLink, 0⟩) rfl hl
  rw [← mapCoeff_zeroFramedValue hD hΦ h1 hcs, ChordDiagram.Space.Completed.mapCoeff_apply] at h
  obtain ⟨ρ, hρ⟩ := exists_rat_linear_form_complex
  exact mapCoeff_space_injective ρ hρ (h.trans (map_zero _).symm)

variable {m : ℕ}

/-- Reading the rings beside the colour of the beads keeps the coefficient of a strut. -/
theorem chordCount_castKinds {S : Type} [Fintype S] [DecidableEq S] {k : Type*} [CommRing k]
    {κ κ' : S → SiteKind} (h : κ = κ') (a b : S) (x : TangleSpace k κ) :
    TangleSpace.chordCount k κ' a b (TangleSpace.castKinds k h x) =
      TangleSpace.chordCount k κ a b x := by
  subst h
  rfl

variable {Dr : ParenthesizedDiagram (m + 1)}
  {Lr : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (m + 1)} {ι : Type} [Fintype ι]
  [DecidableEq ι] {c : Fin m → List ι} (hc : IsCutting c) (P : ι → ℚ)
  {y : ℕ → TangleSpace ℚ fun _ : ι => SiteKind.interval}
  (hy : ∀ j, y j ∈ TangleSpace.degreePart ℚ _ j)
  (hDr : Dr.Presents Lr) (hΦ : IsAssociator ℚ Φ)
  (h1 : component (ChordAlgebra.degreePart ℚ (Fin 3)) 1 Φ = 0)
  (hcs : CompletedChordAlgebra.IsComulSquare ℂ
    (CompletedChordAlgebra.baseChange (algebraMap ℚ ℂ) Φ))
  (hl : ∀ a b, a ≠ b → Lr.toLink.linkingNumber a b = 0)
  (hx : closedSymmetrization ℚ m (TangleSpace.castKinds ℚ
      (ringKinds_asterisk (m := m) SiteKind.asterisk).symm
      (component _ 1 (freeSeries ℚ hc P hy))) =
    circleClass ℚ (m + 1) (zeroFramedValue Dr Φ 1 : ChordDiagram.Space ℚ (m + 1)))

include hDr hΦ h1 hcs hl hx in
/-- The series with free legs behind such a value has in degree one no strut. -/
theorem chordCount_freeSeries_one_eq_zero (a b : Option (Fin m)) :
    TangleSpace.chordCount ℚ (Beads.withColour fun _ : Fin m => SiteKind.asterisk) a b
      (component _ 1 (freeSeries ℚ hc P hy)) = 0 := by
  rw [zeroFramedValue_one_eq_zero hDr hΦ h1 hcs hl, map_zero] at hx
  rw [← chordCount_castKinds (ringKinds_asterisk (m := m) SiteKind.asterisk).symm]
  exact chordCount_eq_zero_of_closedSymmetrization hx a b

include hDr hΦ h1 hcs hl hx in
/-- **The connected part of degree one has no strut.** -/
theorem chordCount_connectedTerm_one_eq_zero
    (h0 : y 0 = TangleSpace.of ℚ _ (TangleDiagram.empty ι)) (hys : IsSplitSquare ℚ y)
    (a b : Option (Fin m)) :
    TangleSpace.chordCount ℚ (Beads.withColour fun _ : Fin m => SiteKind.asterisk) a b
      (connectedTerm ℚ hc P y 1 1) = 0 := by
  have h := component_log_freeSeries ℚ hc P hy h0 hys 1
  rw [component_one_log, Finset.sum_range_succ, Finset.sum_range_one, connectedTerm_zero,
    Pi.zero_apply, zero_add] at h
  rw [← h]
  exact chordCount_freeSeries_one_eq_zero hc P hy hDr hΦ h1 hcs hl hx a b

end SkeinStructure.LoopExpansion

end
