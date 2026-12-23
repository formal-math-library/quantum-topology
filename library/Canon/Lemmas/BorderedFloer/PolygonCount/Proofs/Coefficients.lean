/-
The coefficients of the type D structure of a nice diagram.
-/
import Canon.Lemmas.FloerTheory.BorderedTwist.Monotone
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Nice.Cap
import Canon.Lemmas.FurtherProofs.BorderedInvariance.Proofs.NearModules

/-!
# The type D structure of a nice diagram

In a nice diagram the type D structure of every admissible almost complex structure is read off the
rigid domains: those without chords, and those with one chord between different arcs.  A curve with
a chord from an arc to itself may be counted, but its element vanishes on the idempotent of the
first generator, which occupies that arc.

## Main results

* `BorderedFloer.PolygonCount.typeDCoefficient_eq`: the coefficients count rigid domains.
* `BorderedFloer.PolygonCount.typeDCoefficient_torusCircle`: the same for torus boundary.
-/

open BorderedFloer.MatchedAlgebra BorderedFloer.AnalyticBorderedDiagram FloerTheory.BorderedPairing
  FloerTheory.BorderedTwist FurtherProofs FurtherProofs.BorderedInvariance

namespace BorderedFloer.PolygonCount

section

variable {k : ℕ} [NeZero k] {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {J : H.StructureFamily}

open Classical in
/-- **The coefficients of the type D structure of a nice diagram** count the rigid domains without
chords and those with one chord between different arcs. -/
theorem typeDCoefficient_eq (L : AnalyticBorderedDiagram Z.reverse)
    (hnice : Gluing.IsNiceBordered H) (hJ : J ∈ H.admissibleStructures) (x y : H.Generator) :
    H.typeDCoefficient J x y = idempotent Z.reverse (H.occupied x)ᶜ *
      (((rigidDomains H x y []).ncard : ZMod 2) • (1 : MatchedAlgebra Z.reverse) +
        ∑ c with c ∈ properChords Z, ((rigidDomains H x y [{c}]).ncard : ZMod 2) •
          chordElement Z.reverse {(c.2.rev, c.1.rev)}) *
      idempotent Z.reverse (H.occupied y)ᶜ := by
  obtain ⟨V, hV, hJ⟩ := hJ
  rw [typeDCoefficient_of_short fun y y' cs hcs => not_lt.1 fun h => hcs <|
      FloerTheory.BorderedNice.curveCount_eq_zero_of_two_le hnice hV hJ <| by rwa [List.length_map],
    curveCount_eq_ncard_of_isNiceBordered L hnice hV hJ (Or.inl rfl)]
  refine congrArg (· * _) ?_
  simp only [mul_add, Finset.mul_sum]
  refine congrArg₂ _ rfl ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun c _ => ?_
  split_ifs with hc
  · rw [curveCount_eq_ncard_of_isNiceBordered L hnice hV hJ (Or.inr ⟨c, hc, rfl⟩)]
  · by_cases h0 : H.curveCount J x y [{c}] = 0
    · rw [h0, zero_smul, mul_zero]
    · obtain ⟨hlt, hmem, -⟩ := countsStepwise hV (fun s hs a ha w => (hJ.2 s hs).2 a ha w)
        x y [c] h0
      have he : Z.matching c.1 = Z.matching c.2 := by
        by_contra h
        exact hc ⟨hlt, h⟩
      rw [mul_smul_comm, idempotent_mul_eq_zero (Finset.mem_singleton_self _), smul_zero]
      simpa [PointedMatchedCircle.reverse, ← he] using hmem

end

section

variable {H : AnalyticBorderedDiagram AnalyticDiagramTest.torusCircle} {J : H.StructureFamily}

open Classical in
/-- **The coefficients for torus boundary** count the rigid domains without chords and those with
one of the four chords between different arcs. -/
theorem typeDCoefficient_torusCircle (hnice : Gluing.IsNiceBordered H)
    (hJ : J ∈ H.admissibleStructures) (x y : H.Generator) :
    H.typeDCoefficient J x y = idempotent _ (H.occupied x)ᶜ *
      (((rigidDomains H x y []).ncard : ZMod 2) • 1 +
        ∑ c ∈ {((0 : Fin 4), (1 : Fin 4)), (1, 2), (2, 3), (0, 3)},
          ((rigidDomains H x y [{c}]).ncard : ZMod 2) • chordElement _ {(c.2.rev, c.1.rev)}) *
      idempotent _ (H.occupied y)ᶜ := by
  rw [typeDCoefficient_eq FloerTheory.BorderedUniqueness.Nice.cap hnice hJ]
  have : Finset.univ.filter (· ∈ properChords AnalyticDiagramTest.torusCircle) =
      {((0 : Fin 4), (1 : Fin 4)), (1, 2), (2, 3), (0, 3)} := by
    ext c
    rw [Finset.mem_filter_univ]
    revert c
    unfold properChords
    decide
  rw [this]

end

end BorderedFloer.PolygonCount
