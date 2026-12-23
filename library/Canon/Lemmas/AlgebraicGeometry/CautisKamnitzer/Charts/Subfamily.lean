/-
Intersections with some of the charts of an overlap family.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Charts.ChartRatios

/-!
# Intersections with some of the charts of an overlap family

The intersection of an intersection of charts with further ones is the localisation at the product
of their ratios to a chart of the first.

## Main results

* `IsLocalization.Away.of_dvd_pow`: functions dividing powers of each other give one localisation.
* `CautisKamnitzer.isLocalizationAway_overlapRatio_image`: the localisation.
-/

noncomputable section

/-- If each of two elements divides a power of the other, they give the same localisation. -/
theorem IsLocalization.Away.of_dvd_pow {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {g h : R} [IsLocalization.Away h S] {a b : ℕ} (hg : g ∣ h ^ a) (hh : h ∣ g ^ b) :
    IsLocalization.Away g S := by
  let M : Submonoid R := Submonoid.powers g ⊔ Submonoid.powers h
  have hM : IsLocalization M S := by
    refine IsLocalization.of_le (Submonoid.powers h) M le_sup_right fun r hr => ?_
    obtain ⟨_, ⟨m, rfl⟩, _, ⟨k, rfl⟩, rfl⟩ := Submonoid.mem_sup.1 hr
    simp only [map_mul, map_pow]
    exact ((isUnit_of_dvd_unit (map_dvd _ hg) (by
      rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit h).pow a)).pow m).mul
        ((IsLocalization.Away.algebraMap_isUnit h).pow k)
  refine (IsLocalization.iff_of_le_of_exists_dvd (S := S) (Submonoid.powers g) M le_sup_left
    fun r hr => ?_).2 hM
  obtain ⟨_, ⟨m, rfl⟩, _, ⟨k, rfl⟩, rfl⟩ := Submonoid.mem_sup.1 hr
  refine ⟨g ^ (m + b * k), ⟨_, rfl⟩, ?_⟩
  simp only [pow_add, pow_mul]
  exact mul_dvd_mul_left _ (pow_dvd_pow_of_dvd hh k)

namespace CautisKamnitzer

open Chain

variable {N n : ℕ} {ι : Type} [DecidableEq ι] [DecidableEq (Frame N n)] {fr : ι → Frame N n}
  {R : Finset ι → Type} [∀ S, CommRing (R S)] [∀ S, Algebra ℂ (R S)]
  {U : ∀ S, Chain (R S) N n}

/-- **The intersection with some further charts is the localisation at the product of their
ratios.** -/
theorem isLocalizationAway_overlapRatio_image (hU : IsOverlapFamily fr U) {S T : Finset ι} {j : ι}
    (hj : j ∈ S) (hST : S ⊆ T) {κ : Type} (t : Finset κ) (f : κ → ι)
    (hT : T ⊆ S ∪ t.image f) (hT' : t.image f ⊆ T) {φ : R S →ₐ[ℂ] R T}
    (hφ : (U S).map φ.toRingHom = U T) :
    letI := φ.toRingHom.toAlgebra
    IsLocalization.Away (∏ k ∈ t, overlapRatio hU S j (f k)) (R T) := by
  let := φ.toRingHom.toAlgebra
  have h := (hU.2 S ⟨j, hj⟩).isLocalizationAway (hU.2 T ⟨j, hST hj⟩)
    (Finset.image_subset_image hST) hφ (map_overlapHom hU hj)
  rw [Finset.prod_image hU.1.injOn, map_prod,
    ← Finset.prod_congr rfl fun l _ => overlapRatio_of_mem hU hj l] at h
  have hfac : ∀ k ∈ t, overlapRatio hU S j (f k) ∣ ∏ l ∈ T, overlapRatio hU S j l :=
    fun k hk => Finset.dvd_prod_of_mem _ (hT' (Finset.mem_image_of_mem f hk))
  have hsplit : ∀ l ∈ T, overlapRatio hU S j l ∣ ∏ k ∈ t, overlapRatio hU S j (f k) := by
    intro l hl
    rcases Finset.mem_union.1 (hT hl) with hl | hl
    · exact (IsUnit.of_mul_eq_one _ ((overlapRatio_mul hU j hj hl).trans
        (overlapRatio_self hU hj))).dvd
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hl
      exact Finset.dvd_prod_of_mem (fun k => overlapRatio hU S j (f k)) hk
  exact IsLocalization.Away.of_dvd_pow (S := R T) (a := t.card) (b := T.card)
    ((Finset.prod_dvd_prod_of_dvd _ _ hfac).trans (by rw [Finset.prod_const]))
    ((Finset.prod_dvd_prod_of_dvd _ _ hsplit).trans (by rw [Finset.prod_const]))

end CautisKamnitzer

end
