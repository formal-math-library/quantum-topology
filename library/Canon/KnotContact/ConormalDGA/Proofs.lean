/-
The conormal Legendrian algebra and the combinatorial knot DGA: proof.
-/
import Canon.KnotContact.ConormalDGA.Statements
import Canon.Lemmas.Knot.ConormalR3.AmbientIsotopy
import Canon.Lemmas.KnotContact.BoundaryOrder.Invariance
import Canon.Lemmas.KnotContact.ChordGrading
import Canon.Lemmas.FurtherTheorems.ConormalAugmentation.Reversal
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.LocalStrips
import Canon.Lemmas.FurtherProofs.KnotContact.Top.Proofs.ConormalKnot

/-!
# Conormal contact homology: proof

The Legendrian algebra of the conormal of a knot is the framed knot DGA of every braid that closes
to the knot.
-/

noncomputable section

attribute [local instance 0] TopCat.of.chartedSpace

namespace KnotContact

open scoped Manifold

/-- **Conormal contact homology agrees with the framed knot DGA.**

Route: as in the source, the knot is the closure of a braid (Alexander's theorem,
`Braid.exists_isClosure_even`) in a thin tube around a circle, and its Legendrian algebra does not
change under isotopies (the theorem of Ekholm, Etnyre and Sullivan,
`isStableTameIsomorphic_of_relations`). In place of Ekholm's theorem on flow trees, of the source's
theorem on multiscale flow trees and of the neighbourhood theorem for Legendrian surfaces,
`Thin.KnotFamily.eventually_hasFamilyWords` lists the punctures that rigid discs over thin knots can
have. Departures: the trees of the source are not counted, nor are the discs and their signs one by
one. The numbers of the shortest discs are found by comparing knots that agree near them
(`Thin.KnotFamily.exists_hasLocalStrips`), and the other numbers follow from `d ∘ d = 0` and from an
unknot whose algebra has no generators of degree zero
(`Thin.exists_isFramedDifferential_differentialGen`). This is done for words on an even number of
strands; all words that close to the knot have the same algebra up to stable tame isomorphism by
Ng's invariance under Markov moves (`stableEquiv_differentialGen_reverse`). Signs are found with
equations that carry the orientations of capping operators (`ComplementaryLemmas.hasDiscSums_iff_framed`),
and the weights of discs are turns of frames along the capping paths throughout; the same
differentials come from intersection numbers with the rays of a dual field
(`IsConormalDifferential.exists_isFramedDifferential`). A structure that is lifted from the
cotangent bundle of the sphere is replaced by one that is standard far away and has the same discs
(`IsRegularStructure.exists_isStandardRegular`). All this is done with the boundary of the half
plane run along the real line. In the order of the source words are read backwards, and `λ` and `μ`
become `U / λ` and `U / μ`; the framed knot DGA of a knot is stable tame isomorphic to itself in
this way (`Supplements.isStableTameIsomorphic_turnWords_differentialGen`). The Maslov indices are
computed from the curvatures of the knot at the ends of the chords (`ReebChord.hasGrading_iff`). -/
theorem isStableTameIsomorphic_conormalDifferential_proved
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    (∃ φ : Circle × Circle → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
      IsLegendrianEmbedding φ ∧ Set.range φ = unitConormal K) ∧
    (∃ (K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
        (J : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) →
          EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) →L[ℝ]
            EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
        (d : ReebChord K' → FreeAlgebra (AddMonoidAlgebra ℤ (Fin 3 →₀ ℤ)) (ReebChord K')),
      K'.IsotopicB K ∧ IsRegularStructure K' J ∧ IsConormalDifferential K' J d) ∧
    ∀ (K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
      (J : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) →
          EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) →L[ℝ]
            EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
      (d : ReebChord K' → FreeAlgebra (AddMonoidAlgebra ℤ (Fin 3 →₀ ℤ)) (ReebChord K')),
      K'.IsotopicB K → IsRegularStructure K' J → IsConormalDifferential K' J d →
      (∀ c : ReebChord K', c.HasGrading c.degree) ∧
      ∀ (n : ℕ) (w : List (Fin (n - 1) × Bool)),
        Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) K →
        let t : Fin 3 → (AddMonoidAlgebra ℤ (Fin 3 →₀ ℤ))ˣ := fun i =>
          Units.map (AddMonoidAlgebra.of ℤ (Fin 3 →₀ ℤ))
            (toUnits (Multiplicative.ofAdd (Finsupp.single i 1)))
        IsStableTameIsomorphic ReebChord.degree d Generator.degree fun g =>
          differential n (-t 0) (-t 1) (t 2) 1 w.reverse
            (FreeAlgebra.ι (AddMonoidAlgebra ℤ (Fin 3 →₀ ℤ)) g) := by
  obtain ⟨⟨K₀, J₀, -, h₀, hJ₀, -⟩, h⟩ := isStableTameIsomorphic_differential_of_words
    (fun hn hn4 hw => Thin.exists_isFramedDifferential_differentialGen (fun _ _ hn hM _ hδ =>
      Thin.KnotFamily.exists_hasLocalStrips hn hM hδ) hn hn4 hw) K
  obtain ⟨d₀, hd₀⟩ := hJ₀.exists_isConormalDifferential
  refine ⟨exists_isLegendrianEmbedding_range_eq K, ⟨K₀, J₀, d₀, h₀, hJ₀.isRegularStructure, hd₀⟩,
    fun K' J d hK' hJ hd => ⟨fun c =>
      ReebChord.hasGrading_iff.2 ⟨hJ.transverse.1.det_ne_zero c, rfl⟩, fun n w hw => ?_⟩⟩
  obtain ⟨J', hd'⟩ := hd.exists_isFramedDifferential
  have h1 := h K' J' _ hK' hd' n w hw
  simp only [differential, NgDGA.signedDer_ι] at h1 ⊢
  exact Supplements.isStableTameIsomorphic_differentialGen_of_turnWords hd
    (FurtherTheorems.ConormalAugmentation.isKnotWord_reverse
      ⟨one_le_of_isClosure hw, hw.sameCycle_toPerm⟩) h1

end KnotContact
