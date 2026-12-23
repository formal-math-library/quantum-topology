/-
Equivalence at integer levels from injectivity at compatible rational levels.
-/
import Canon.Lemmas.FloerAnalysis.HS.GradedCone

/-!
# From rational levels to integer ones

The levels of a quadruple of families are rational, those of a single complex integers.  Along
the differentials and along the pairs joined by the triangle map their differences agree, so
the associated graded maps agree, and so do filtration and injectivity.

## Main results

* `FloerAnalysis.HS.sameLevel_eq_of_difference`: the associated graded depends on differences.
* `FloerAnalysis.HS.areFilteredHomotopyEquivalent_of_rationalLevels`: the equivalence.
-/

noncomputable section

namespace FloerAnalysis.HS

open HeegaardFloer

variable {G G' : Type*}

/-- Levels with the same differences along the entries that are not zero give one associated
graded. -/
theorem sameLevel_eq_of_difference {A : G → ℤ} {A' : G' → ℤ} {L : G → ℚ} {L' : G' → ℚ}
    {F : (G →₀ ZMod 2) →ₗ[ZMod 2] (G' →₀ ZMod 2)}
    (h : ∀ x, ∀ y ∈ (F (Finsupp.single x 1)).support, ((A x - A' y : ℤ) : ℚ) = L x - L' y) :
    sameLevel A A' F = sameLevel L L' F :=
  projEntries_congr fun x y hxy => by
    have he := h x y (Finsupp.mem_support_iff.2 hxy)
    constructor
    · intro e
      rw [e, sub_self, Int.cast_zero] at he
      exact (sub_eq_zero.1 he.symm).symm
    · intro e
      rw [e, sub_self] at he
      exact (sub_eq_zero.1 (Int.cast_eq_zero.1 he)).symm

variable {d : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)} {deg : G → G → ℤ → Prop} {A : G → ℤ}
  {d' : (G' →₀ ZMod 2) →ₗ[ZMod 2] (G' →₀ ZMod 2)} {deg' : G' → G' → ℤ → Prop} {A' : G' → ℤ}
  {f : (G →₀ ZMod 2) →ₗ[ZMod 2] (G' →₀ ZMod 2)} {R : G → G' → Prop} {L : G → ℚ} {L' : G' → ℚ}

/-- **Transfer of levels.**  A filtered chain map, injective on associated graded homology at
rational levels, is an equivalence at integer levels with the same differences along the
differentials and along the pairs of the map, when the target is no larger. -/
theorem areFilteredHomotopyEquivalent_of_rationalLevels [Finite G] [Finite G']
    (h : IsRelativelyGradedComplex d deg A) (h' : IsRelativelyGradedComplex d' deg' A')
    (hd : ∀ x, ∀ y ∈ (d (Finsupp.single x 1)).support, ((A x - A y : ℤ) : ℚ) = L x - L y)
    (hd' : ∀ x, ∀ y ∈ (d' (Finsupp.single x 1)).support, ((A' x - A' y : ℤ) : ℚ) = L' x - L' y)
    (hf : f ∘ₗ d = d' ∘ₗ f)
    (hR : ∀ x, ∀ x' ∈ (f (Finsupp.single x 1)).support, R x x')
    (hle : ∀ x, ∀ x' ∈ (f (Finsupp.single x 1)).support, L' x' ≤ L x)
    (hlev : ∀ x x', R x x' → ((A x - A' x' : ℤ) : ℚ) = L x - L' x')
    (hdeg : ∀ x x' y y' m, R x x' → R y y' → (deg x y m ↔ deg' x' y' m))
    (hcomm : sameLevel L L' f ∘ₗ sameLevel L L d = sameLevel L' L' d' ∘ₗ sameLevel L L' f)
    (hinj : Function.Injective (homologyMap (sameLevel L L' f) hcomm))
    (hdim : Module.finrank (ZMod 2) (differentialHomology (sameLevel L' L' d')) ≤
      Module.finrank (ZMod 2) (differentialHomology (sameLevel L L d))) :
    AreFilteredHomotopyEquivalent d deg A d' deg' A' := by
  have hfilt : ∀ x, ∀ x' ∈ (f (Finsupp.single x 1)).support, A' x' ≤ A x := fun x x' hx => by
    have h0 := sub_nonneg.2 (hle x x' hx)
    rw [← hlev x x' (hR x x' hx), Int.cast_nonneg_iff] at h0
    omega
  have ed := sameLevel_eq_of_difference hd
  have ed' := sameLevel_eq_of_difference hd'
  have ef := sameLevel_eq_of_difference fun x y hy => hlev x y (hR x y hy)
  refine areFilteredHomotopyEquivalent_of_injective h h' hf
    (fun x x' hx => ⟨hR x x' hx, hfilt x x' hx⟩) hdeg ?_ (by rwa [ed, ed'])
  rw [injective_iff_map_eq_zero] at hinj ⊢
  intro a ha
  obtain ⟨⟨c, hc⟩, rfl⟩ := homologyMk_surjective _ a
  rw [homologyMap_homologyMk, homologyMk_eq_zero_iff] at ha
  rw [homologyMk_eq_zero_iff]
  obtain ⟨e, he⟩ := ha
  have he' : sameLevel A' A' d' e = sameLevel A A' f c := he
  rw [ed', ef] at he'
  have hc' : sameLevel L L d c = 0 := by
    rw [← ed]
    exact hc
  have h0 := hinj (homologyMk _ ⟨c, hc'⟩) (by
    rw [homologyMap_homologyMk, homologyMk_eq_zero_iff]
    exact ⟨e, he'⟩)
  rw [homologyMk_eq_zero_iff] at h0
  show c ∈ LinearMap.range (sameLevel A A d)
  rw [ed]
  exact h0

end FloerAnalysis.HS
