import Canon.Lemmas.ComplementaryLemmas.PeriodRing.Coordinate
import Mathlib.RingTheory.Localization.Basic

/-!
# A coordinate stays one after localisation

If `x` is a coordinate of `C` over `B` and a multiplicative set of `B` is inverted in both rings,
then the image of `x` is a coordinate of the localised rings.
-/

namespace ComplementaryLemmas.PeriodRing

variable {B C : Type*} [CommRing B] [CommRing C]

/-- A coordinate of `C` over `B` stays a coordinate after inverting a multiplicative set of `B`
in both rings. -/
theorem IsCoordinate.localization {f : B →+* C} {x : C} (hx : IsCoordinate f x) (M : Submonoid B)
    {B' C' : Type*} [CommRing B'] [CommRing C'] [Algebra B B'] [Algebra C C']
    [IsLocalization M B'] [IsLocalization (M.map f) C'] (f' : B' →+* C')
    (hf' : ∀ b, f' (algebraMap B B' b) = algebraMap C C' (f b)) :
    IsCoordinate f' (algebraMap C C' x) := by
  have hunit (s : M) : IsUnit (algebraMap C C' (f s)) :=
    IsLocalization.map_units C' (⟨f s, Submonoid.mem_map_of_mem f s.2⟩ : M.map f)
  have hmk (b : B) (s : M) : f' (IsLocalization.mk' B' b s) * algebraMap C C' (f s) =
      algebraMap C C' (f b) := by
    rw [← hf', ← hf', ← map_mul, IsLocalization.mk'_spec]
  constructor
  · intro c'
    obtain ⟨⟨c, ⟨_, s, hs, rfl⟩⟩, h⟩ := IsLocalization.surj (M.map f) c'
    dsimp only at h
    obtain ⟨b, d, rfl⟩ := hx.exists_eq c
    obtain ⟨u, hu⟩ := hunit ⟨s, hs⟩
    refine ⟨IsLocalization.mk' B' b (⟨s, hs⟩ : M), algebraMap C C' d * ((u⁻¹ : C'ˣ) : C'), ?_⟩
    refine (hunit ⟨s, hs⟩).mul_right_cancel ?_
    have h2 : ((u⁻¹ : C'ˣ) : C') * algebraMap C C' (f s) = 1 := by
      rw [← hu, Units.inv_mul]
    change c' * algebraMap C C' (f s) = _ * algebraMap C C' (f s)
    rw [add_mul, hmk b ⟨s, hs⟩, mul_assoc, mul_assoc, h2, mul_one, ← map_mul, ← map_add]
    exact h
  · intro b' c' h
    obtain ⟨b, s, rfl⟩ := IsLocalization.exists_mk'_eq M b'
    obtain ⟨⟨c, ⟨_, t, ht, rfl⟩⟩, hc⟩ := IsLocalization.surj (M.map f) c'
    change c' * algebraMap C C' (f t) = algebraMap C C' c at hc
    have h3 : algebraMap C C' (f (b * t) + x * (f s * c)) = 0 := by
      rw [map_add, map_mul, map_mul, map_mul, map_mul, ← hmk b s, ← hc]
      linear_combination (algebraMap C C' (f s)) * (algebraMap C C' (f t)) * h
    rw [IsLocalization.map_eq_zero_iff (M.map f)] at h3
    obtain ⟨⟨_, u, hu, rfl⟩, h4⟩ := h3
    change f u * (f (b * t) + x * (f s * c)) = 0 at h4
    obtain ⟨h5, h6⟩ := hx.eq_zero (b := u * (b * t)) (c := f u * (f s * c))
      (by rw [map_mul]; linear_combination h4)
    constructor
    · rw [IsLocalization.mk'_eq_zero_iff]
      exact ⟨⟨u, hu⟩ * ⟨t, ht⟩, by
        change u * t * b = 0
        linear_combination h5⟩
    · have h7 := congrArg (algebraMap C C') h6
      rw [map_mul, map_mul, map_zero, ← hc] at h7
      have h8 : algebraMap C C' (f u) * (algebraMap C C' (f s) *
          (algebraMap C C' (f t))) * c' = 0 := by linear_combination h7
      exact ((hunit ⟨u, hu⟩).mul ((hunit s).mul (hunit ⟨t, ht⟩))).mul_right_eq_zero.mp h8

end ComplementaryLemmas.PeriodRing
