import Canon.Algebra.AugmentationIdeal
import Canon.Braid.Pure
import Canon.ChordDiagram.Horizontal
import Canon.Lemmas.Braid.Magnus.Canonical

/-!
# The canonical map from chord diagrams to the graded pieces of the pure braid group algebra

Let `I` be the augmentation ideal of the group algebra of the pure braid group on `m` strands.
A horizontal chord diagram with `n` chords on `m` strands is the diagram of a singular pure
braid with `n` double points, one for each chord, and the class of that singular braid in
`I ^ n / I ^ (n + 1)` depends only on the diagram. This gives the canonical map from the
diagrams with `n` chords to `I ^ n / I ^ (n + 1)`.

## Main definitions

* `Braid.wordDiagram`, `Braid.wordClass`: the two maps on formal combinations of words of
  chords that the canonical map links.
* `Braid.diagramClass R m n`: the canonical map from the diagrams with `n` chords on `m`
  strands to `I ^ n / I ^ (n + 1)`.
-/

namespace Braid

open ChordDiagram MonoidAlgebra GroupAlgebra

variable (R : Type*) [CommRing R] (m n : ℕ)

/-- The diagram of a word of `n` chords is a diagram with `n` chords. -/
theorem ofWord_mem_gradedPart_of_length (w : List (Chord m)) (hw : w.length = n) :
    HorizontalAlgebra.ofWord R w ∈ HorizontalAlgebra.gradedPart R m n :=
  Submodule.subset_span ⟨w, hw, rfl⟩

/-- The linear map from the formal combinations of the words of `n` chords on `m` strands onto
the diagrams with `n` chords: a word goes to its diagram. -/
noncomputable def wordDiagram :
    ({w : List (Chord m) // w.length = n} →₀ R) →ₗ[R] ↥(HorizontalAlgebra.gradedPart R m n) :=
  Finsupp.linearCombination R fun w =>
    (⟨HorizontalAlgebra.ofWord R w.1, ofWord_mem_gradedPart_of_length R m n w.1 w.2⟩ :
      ↥(HorizontalAlgebra.gradedPart R m n))

/-- The product of the elements `A s t - 1` attached to the chords of a word of `n` chords
lies in the `n`-th power of the augmentation ideal. -/
theorem wordResolution_mem_pow (w : List (Chord m)) (hw : w.length = n) :
    wordResolution R w ∈ (augmentationIdealB R ↥(PureBraidGroup m) ^ n).restrictScalars R := by
  rw [augmentationIdeal_pow_restrictScalars, ← hw]
  exact wordResolution_mem w

/-- The product of the elements `A s t - 1` attached to the chords of a word of `n` chords
lies in the `n`-th power of the augmentation ideal, written as a submodule. -/
theorem wordResolution_mem_augPow (w : List (Chord m)) (hw : w.length = n) :
    wordResolution R w ∈ augPow R ↥(PureBraidGroup m) n := by
  rw [← hw]
  exact wordResolution_mem w

/-- The linear map from the formal combinations of the words of `n` chords on `m` strands to
`I ^ n / I ^ (n + 1)`: a word goes to the class of the product of the elements `A s t - 1`
attached to its chords `{s, t}`, in the order of the word. -/
noncomputable def wordClass :
    ({w : List (Chord m) // w.length = n} →₀ R) →ₗ[R]
      ↥((augmentationIdealB R ↥(PureBraidGroup m) ^ n).restrictScalars R) ⧸
        ((augmentationIdealB R ↥(PureBraidGroup m) ^ (n + 1)).restrictScalars R).submoduleOf
          ((augmentationIdealB R ↥(PureBraidGroup m) ^ n).restrictScalars R) :=
  Submodule.mkQ _ ∘ₗ Finsupp.linearCombination R fun w =>
    (⟨wordResolution R w.1, wordResolution_mem_pow R m n w.1 w.2⟩ :
      ↥((augmentationIdealB R ↥(PureBraidGroup m) ^ n).restrictScalars R))

/-- Every combination of diagrams with `n` chords is the image of a formal combination of
words of `n` chords. -/
theorem wordDiagram_surjective : Function.Surjective (wordDiagram R m n) := by
  rw [← LinearMap.range_eq_top]
  apply Submodule.map_injective_of_injective
    (HorizontalAlgebra.gradedPart R m n).injective_subtype
  have h : (HorizontalAlgebra.gradedPart R m n).subtype ∘ₗ wordDiagram R m n =
      Finsupp.linearCombination R fun w : {w : List (Chord m) // w.length = n} =>
        HorizontalAlgebra.ofWord R w.1 := by
    refine Finsupp.lhom_ext fun w a => ?_
    simp [wordDiagram]
  rw [Submodule.map_subtype_top, ← LinearMap.range_comp, h, Finsupp.range_linearCombination,
    HorizontalAlgebra.gradedPart]
  congr 1
  ext D
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨w.1, w.2, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨⟨w, hw⟩, rfl⟩

/-- The image under the canonical algebra map to the associated graded ring of the diagram of a
formal combination of words is the class of the corresponding combination of products of the
elements `A s t - 1`. -/
theorem canonical_wordDiagram (f : {w : List (Chord m) // w.length = n} →₀ R) :
    canonical R m (wordDiagram R m n f : HorizontalAlgebra R m) =
      cls R ↥(PureBraidGroup m) n
        (Finsupp.linearCombination R (fun w : {w : List (Chord m) // w.length = n} =>
          (⟨wordResolution R w.1, wordResolution_mem_augPow R m n w.1 w.2⟩ :
            ↥(augPow R ↥(PureBraidGroup m) n))) f) := by
  have h : (canonical R m).toLinearMap ∘ₗ (HorizontalAlgebra.gradedPart R m n).subtype ∘ₗ
        wordDiagram R m n =
      cls R ↥(PureBraidGroup m) n ∘ₗ
        Finsupp.linearCombination R (fun w : {w : List (Chord m) // w.length = n} =>
          (⟨wordResolution R w.1, wordResolution_mem_augPow R m n w.1 w.2⟩ :
            ↥(augPow R ↥(PureBraidGroup m) n))) := by
    refine Finsupp.lhom_ext fun w a => ?_
    obtain ⟨w, rfl⟩ := w
    simp only [LinearMap.comp_apply, wordDiagram, Finsupp.linearCombination_single, map_smul,
      Submodule.subtype_apply, AlgHom.toLinearMap_apply]
    rw [canonical_ofWord]
  exact LinearMap.congr_fun h f

/-- The element of the group algebra that a formal combination of words determines in the
`n`-th power of the augmentation ideal does not depend on the form in which that power is
written. -/
theorem coe_linearCombination_wordResolution
    (f : {w : List (Chord m) // w.length = n} →₀ R) :
    ((Finsupp.linearCombination R (fun w : {w : List (Chord m) // w.length = n} =>
        (⟨wordResolution R w.1, wordResolution_mem_pow R m n w.1 w.2⟩ :
          ↥((augmentationIdealB R ↥(PureBraidGroup m) ^ n).restrictScalars R))) f :
        ↥((augmentationIdealB R ↥(PureBraidGroup m) ^ n).restrictScalars R)) :
        MonoidAlgebra R ↥(PureBraidGroup m)) =
      ((Finsupp.linearCombination R (fun w : {w : List (Chord m) // w.length = n} =>
        (⟨wordResolution R w.1, wordResolution_mem_augPow R m n w.1 w.2⟩ :
          ↥(augPow R ↥(PureBraidGroup m) n))) f : ↥(augPow R ↥(PureBraidGroup m) n)) :
        MonoidAlgebra R ↥(PureBraidGroup m)) := by
  rw [← Submodule.subtype_apply, ← Submodule.subtype_apply,
    LinearMap.map_finsupp_linearCombination, LinearMap.map_finsupp_linearCombination]
  rfl

/-- A formal combination of words of `n` chords whose diagram vanishes has a class that
vanishes: the corresponding combination of products of the elements `A s t - 1` lies in
`I ^ (n + 1)`. -/
theorem ker_wordDiagram_le :
    LinearMap.ker (wordDiagram R m n) ≤ LinearMap.ker (wordClass R m n) := by
  intro f hf
  have h1 := canonical_wordDiagram R m n f
  rw [LinearMap.mem_ker.1 hf, ZeroMemClass.coe_zero, map_zero] at h1
  have h2 := (cls_eq_zero_iff _).1 h1.symm
  rw [LinearMap.mem_ker, wordClass, LinearMap.comp_apply, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero]
  change (_ : MonoidAlgebra R ↥(PureBraidGroup m)) ∈
    (augmentationIdealB R ↥(PureBraidGroup m) ^ (n + 1)).restrictScalars R
  rw [augmentationIdeal_pow_restrictScalars, Submodule.subtype_apply,
    coe_linearCombination_wordResolution]
  exact h2

/-- The canonical map from the horizontal chord diagrams with `n` chords on `m` strands to the
quotient `I ^ n / I ^ (n + 1)` of the powers of the augmentation ideal `I` of the group algebra
of the pure braid group on `m` strands. It is the linear map that sends the diagram whose
chords, from the top, are `{s₁, t₁}`, …, `{sₙ, tₙ}` to the class of the product
`(A s₁ t₁ - 1) * ⋯ * (A sₙ tₙ - 1)`; it sends the chord diagram of a singular pure braid with
`n` double points to the class of that singular braid.

See more: cdm-vassiliev-book p.363
Convention: coefficients lie in any commutative ring `R` (the source takes the integers); as for paths in its Section 12.2, the chord joining the strands `s` and `t` corresponds to the class of `A s t - 1`, and a product of diagrams, the first factor on top, to the product of the classes in the same order. -/
noncomputable def diagramClass :
    ↥(HorizontalAlgebra.gradedPart R m n) →ₗ[R]
      ↥((augmentationIdealB R ↥(PureBraidGroup m) ^ n).restrictScalars R) ⧸
        ((augmentationIdealB R ↥(PureBraidGroup m) ^ (n + 1)).restrictScalars R).submoduleOf
          ((augmentationIdealB R ↥(PureBraidGroup m) ^ n).restrictScalars R) :=
  (LinearMap.ker (wordDiagram R m n)).liftQ (wordClass R m n) (ker_wordDiagram_le R m n) ∘ₗ
    ((wordDiagram R m n).quotKerEquivOfSurjective
      (wordDiagram_surjective R m n)).symm.toLinearMap

end Braid
