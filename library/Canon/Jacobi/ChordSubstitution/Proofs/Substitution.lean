/-
The comparison with the anomaly as a series of chord substitutions: the proof.
-/
import Canon.Jacobi.ChordSubstitution.Coefficients
import Canon.Jacobi.ChordSubstitution.Proofs.RealDescent
import Canon.Lemmas.Jacobi.ChordSubstitution.Clauses
import Canon.Lemmas.Jacobi.EdgeSubstitution.Lescop
import Canon.Lemmas.Jacobi.EdgeSubstitution.OneStrut
import Canon.Lemmas.Knot.MorsePosition

/-!
# The comparison with real coefficients: proof

* `Jacobi.exists_chordSubstitution_anomalyCorrectedSeries_proved`
-/

open scoped Manifold

open StatementNotions

-- The statements are elaborated with `ℝ³` charted over itself and with `ℂ` a normed ring as a
-- field; the imports of the proof offer other paths to both.
attribute [local instance 2000] chartedSpaceSelf
attribute [local instance 10] CommCStarAlgebra.toNormedCommRing

namespace Jacobi

/-- The terms of a series with changed coefficients. -/
theorem component_circleSeriesBaseChange
    (z : GradedCompletion (TangleSpace.degreePart ℝ fun _ : Unit => SiteKind.circle)) (d : ℕ) :
    GradedCompletion.component (TangleSpace.degreePart ℂ fun _ : Unit => SiteKind.circle) d
        (circleSeriesBaseChange Complex.ofRealHom z) =
      SkeinStructure.LoopExpansion.baseChange Complex.ofRealHom _
        (GradedCompletion.component
          (TangleSpace.degreePart ℝ fun _ : Unit => SiteKind.circle) d z) := by
  simp only [circleSeriesBaseChange, GradedCompletion.component_apply, LinearMap.coe_mk,
    AddHom.coe_mk, PowerSeries.coeff_mk]

/-- **The comparison with real coefficients**, for
`Jacobi.exists_chordSubstitution_anomalyCorrectedSeries`.

Route: Poirier and Lescop take limits of configuration space integrals of tangles.  Departure: the
comparison over `ℂ` before the one-term relation, `exists_anomaly_comparison`, takes the limit of
the series of knots in thin rings around an unknot (`ThinRing.exists_ring_limit`).  This limit is
made of a solution of the pentagon and the hexagon (`Strands.pentagon_associatorSeries`,
`Strands.hexagon_associatorSeries`), which is the image of an associator under a substitution for
chords (`StrandChord.exists_isAssociator_subst_eq`), and the Kontsevich integral of a closed braid
is one by an associator (`exists_kontsevich_closedBraid`).  That the anomaly consists of diagrams
with two legs, a theorem of Lescop, comes out of the comparison (`exists_real_anomaly_series`).  The
comparison descends to `ℝ` (`anomalyCorrectedSeries_real_eq`), as the change of coefficients is
injective and commutes with the substitution for chords and the Kontsevich integral is rational
(`exists_real_kontsevichSeries`).  A series in the edges does not depend on the edges
(`cutValue_seriesAtCuts_eq`), which gives Lescop's map (`Jacobi.existsUnique_isEdgeInsertion`); the
map puts the series in the place of each strut (`IsEdgeInsertion.map_openStrut_mul`), and the
automorphism is the substitution for chords (`isLescopAutomorphism_iff`), the identity when the
series is the strut (`IsPerChordSubstitution.eq_id`).  The isotopy to a Morse knot is
`Knot.Link.exists_isotopic_isMorse`. -/
theorem exists_chordSubstitution_anomalyCorrectedSeries_proved :
    (∀ K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      ∃ K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
        K.IsotopicB K' ∧ K'.IsMorse) ∧
    (∀ β : GradedCompletion (TangleSpace.degreePart ℝ fun _ : Unit => SiteKind.asterisk),
      IsTwoLegged ℝ β →
        (∃! Ψ, IsEdgeInsertion ℝ β Ψ) ∧
        (∀ Ψ, IsEdgeInsertion ℝ β Ψ → ∀ x, Ψ (openStrut ℝ * x) = β * Ψ x) ∧
        (∃! ψ, IsLescopAutomorphism ℝ β ψ) ∧
        ∃ c : ℝ, β - c • openStrut ℝ ∈ GradedCompletion.degreeGE
            (TangleSpace.degreePart ℝ fun _ : Unit => SiteKind.asterisk) 2 ∧
          ∀ ψ, IsLescopAutomorphism ℝ β ψ →
            (c ≠ 0 → Function.Bijective ψ) ∧
            (c = 1 → ∀ N, ∀ x ∈ GradedCompletion.degreeGE
                (TangleSpace.degreePart ℝ fun _ : Unit => SiteKind.circle) N,
              ψ x - x ∈ GradedCompletion.degreeGE
                (TangleSpace.degreePart ℝ fun _ : Unit => SiteKind.circle) (N + 1))) ∧
    (∃! β : GradedCompletion (TangleSpace.degreePart ℝ fun _ : Unit => SiteKind.asterisk),
      IsTwoLegged ℝ β ∧ completedSymmetrization ℝ β = bottTaubesAnomaly ℝ) ∧
    ∀ (β : GradedCompletion (TangleSpace.degreePart ℝ fun _ : Unit => SiteKind.asterisk)) ψ,
      IsTwoLegged ℝ β → completedSymmetrization ℝ β = bottTaubesAnomaly ℝ →
      IsLescopAutomorphism ℝ β ψ →
      β - openStrut ℝ ∈ GradedCompletion.degreeGE
          (TangleSpace.degreePart ℝ fun _ : Unit => SiteKind.asterisk) 2 ∧
      (∀ K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
        K.IsotopicB K' → K'.IsMorse →
          ∃ z : GradedCompletion (TangleSpace.degreePart ℝ fun _ : Unit => SiteKind.circle),
            circleSeriesBaseChange Complex.ofRealHom z =
                ofCompletedChordSpace ℂ (Kontsevich.finalFramedIntegral K' 0) ∧
              anomalyCorrectedSeries ℝ K = ψ z ∧
              (gaussSelfLinking K = 0 → knotConfigurationSeries ℝ K = ψ z)) ∧
      ((∀ i, 2 ≤ i →
          GradedCompletion.component (TangleSpace.degreePart ℝ fun _ : Unit => SiteKind.circle) i
            (bottTaubesAnomaly ℝ) = 0) →
        ψ = LinearMap.id ∧
        ∀ K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
          K.IsotopicB K' → K'.IsMorse →
            circleSeriesBaseChange Complex.ofRealHom (anomalyCorrectedSeries ℝ K) =
              ofCompletedChordSpace ℂ (Kontsevich.finalFramedIntegral K' 0)) := by
  obtain ⟨β', hβ', h', -⟩ := exists_anomaly_comparison
  obtain ⟨β₀, hβ₀, hα, -⟩ := exists_real_anomaly_series hβ' h'
  refine ⟨fun K => K.exists_isotopic_isMorse, fun β hβ => ⟨existsUnique_isEdgeInsertion hβ,
    fun Ψ hΨ => hΨ.map_openStrut_mul hβ, existsUnique_isLescopAutomorphism hβ, ?_⟩,
    ⟨β₀, ⟨hβ₀, hα⟩, fun β hβ => (completedSymmetrization_bijective ℝ).1 (hβ.2.trans hα.symm)⟩,
    fun β ψ hβ h2 hψ => ?_⟩
  · obtain ⟨c, hc⟩ := hβ.exists_component_one
    refine ⟨c, hβ.sub_smul_openStrut_mem hc, fun ψ hψ => ⟨fun h0 =>
      ((isLescopAutomorphism_iff hβ).mp hψ).bijective hβ.component_zero hc h0, ?_⟩⟩
    rintro rfl N x hx
    have hΦ := (isLescopAutomorphism_iff hβ).mp hψ
    refine GradedCompletion.mem_degreeGE.mpr fun d hd => ?_
    rw [component_sub_completion, sub_eq_zero]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hd with hd | rfl
    · rw [GradedCompletion.mem_degreeGE.mp (hΦ.1 N x hx) d hd,
        GradedCompletion.mem_degreeGE.mp hx d hd]
    · exact hΦ.component_eq_of_mem_degreeGE hβ (hc.trans (one_smul _ _)) hx
  · have hΦ := (isLescopAutomorphism_iff hβ).mp hψ
    have h1 := component_one_eq_strut h2
    refine ⟨?_, fun K K' hK hK' => ?_, fun h0 => ?_⟩
    · have h := hβ.sub_smul_openStrut_mem (h1.trans (one_smul ℝ _).symm)
      rwa [one_smul] at h
    · obtain ⟨z, hz⟩ := exists_real_kontsevichSeries hK'
      have e := anomalyCorrectedSeries_real_eq h2 hΦ hK hK' hz
      refine ⟨z, GradedCompletion.ext fun d => (component_circleSeriesBaseChange z d).trans (hz d),
        e, fun h0 => ?_⟩
      rw [← e, anomalyCorrectedSeries, correctByAnomaly, h0, neg_zero, zero_div, map_zero,
        zero_smul, GradedCompletion.exp_zero, mul_one]
    · obtain rfl : β = openStrut ℝ := GradedCompletion.ext fun d => by
        rw [component_openStrut]
        rcases d with _ | _ | d
        · exact hβ.component_zero
        · exact h1
        · refine component_eq_zero_of_completedSymmetrization ℝ ?_
          rw [h2]
          exact h0 (d + 2) (by omega)
      have hid := hΦ.eq_id
      refine ⟨hid, fun K K' hK hK' => ?_⟩
      obtain ⟨z, hz⟩ := exists_real_kontsevichSeries hK'
      rw [anomalyCorrectedSeries_real_eq h2 hΦ hK hK' hz, hid]
      exact GradedCompletion.ext fun d => (component_circleSeriesBaseChange z d).trans (hz d)

end Jacobi
