/-
The Euler measure of a domain as a sum over the zeros of a section.
-/
import Canon.Lemmas.FloerAnalysis.CLS.CrossingChart
import Canon.Lemmas.FurtherNotions.BoundaryCrossing

/-!
# The Euler measure as a sum over signed points

Let `Z` be a finite set of points off the curves, with an integer at each, such that on every
region `R` the integers sum to `4 χ(R) - c(R)`, where `c(R)` is the number of corners of `R`.
For a function `f` that is constant on the regions only finitely many regions contribute to the
Euler measure, those that meet `Z`, and four times the Euler measure is the sum over `Z` of the
integers times the values of `f`.  The number of corners of a region can be read in any family of
crossing charts.

## Main results

* `FloerAnalysis.IND.cornerCount_eq_ncard`: the corners of a region in any crossing charts.
* `FloerAnalysis.IND.sum_mul_eq_four_mul_eulerMeasure`: the sum over the points.
-/

open Set Manifold3

namespace FloerAnalysis.IND

variable {S : Type*} [TopologicalSpace S] {d : ℕ} {a b : Fin d → Set S}

/-- A point off the curves lies in a region exactly when this region is its component. -/
theorem mem_region_iff {R : Set S} (hR : R ∈ regions a b) {q : S} (hq : q ∈ offCurves a b) :
    q ∈ R ↔ connectedComponentIn (offCurves a b) q = R := by
  obtain ⟨p, -, rfl⟩ := hR
  exact ⟨fun h => (connectedComponentIn_eq h).symm, fun h => h ▸ mem_connectedComponentIn hq⟩

/-- The quarter flips are involutions. -/
theorem involutive_quarterFlip {e₁ e₂ : ℤ} (h₁ : e₁ = 1 ∨ e₁ = -1) (h₂ : e₂ = 1 ∨ e₂ = -1) :
    Function.Involutive (CornerChart.quarterFlip e₁ e₂) := by
  rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> intro j <;> revert j <;> decide

/-- The number of corners of a region does not depend on the crossing charts: it is the number of
pairs of a crossing and a quarter of an arbitrary chart there whose middle lies in the region. -/
theorem cornerCount_eq_ncard [ChartedSpace ℂ S] {R : Set S} (hR : R ∈ regions a b)
    (w : {p : S // IsCrossing a b p} → OpenPartialHomeomorph (univ : Set S) ℂ)
    (hw : ∀ p : {p : S // IsCrossing a b p},
      IsCrossingChart univ (curveUnion a) (curveUnion b) p.1 (w p)) :
    cornerCount a b R =
      {e : {p : S // IsCrossing a b p} × ZMod 4 | quadrantPoint (w e.1) e.2 ∈ R}.ncard := by
  classical
  set χ : S → ℤ := fun s => if s ∈ R then 1 else 0
  have hχ : ∀ x ∉ curveUnion a ∪ curveUnion b,
      ∀ y ∈ connectedComponentIn (curveUnion a ∪ curveUnion b)ᶜ x, χ y = χ x := by
    intro x hx y hy
    have hiff : y ∈ R ↔ x ∈ R := by
      rw [mem_region_iff hR (connectedComponentIn_subset _ _ hy), mem_region_iff hR hx]
      exact Eq.congr_left (connectedComponentIn_eq hy).symm
    simp only [χ, hiff]
  choose e₁ e₂ h₁ h₂ h using fun p : {p : S // IsCrossing a b p} =>
    CornerChart.exists_quarterFlip hχ (Classical.choose_spec p.2) (hw p)
  have hmem : ∀ p j, quadrantPoint (crossingChart p.2) j ∈ R ↔
      quadrantPoint (w p) (CornerChart.quarterFlip (e₁ p) (e₂ p) j) ∈ R := by
    intro p j
    have h' : χ (quadrantPoint (crossingChart p.2) j) =
        χ (quadrantPoint (w p) (CornerChart.quarterFlip (e₁ p) (e₂ p) j)) := h p j
    by_cases hl : quadrantPoint (crossingChart p.2) j ∈ R <;>
      by_cases hr : quadrantPoint (w p) (CornerChart.quarterFlip (e₁ p) (e₂ p) j) ∈ R <;>
      simp [χ, hl, hr] at h' ⊢
  let E := Equiv.prodCongrRight fun p => (involutive_quarterFlip (h₁ p) (h₂ p)).toPerm
  rw [FurtherNotions.cornerCount_eq_ncard_crossings, ← ncard_image_of_injective _ E.injective,
    E.image_eq_preimage_symm]
  congr 1
  ext ⟨p, j⟩
  simp only [mem_preimage, mem_ofPred_eq, E, Equiv.prodCongrRight_symm]
  refine (hmem _ _).trans ?_
  simp [involutive_quarterFlip (h₁ p) (h₂ p) j]

open scoped Classical in
/-- For integers at finitely many points off the curves that sum to `4 χ(R) - c(R)` on every
region `R`, four times the Euler measure of a function that is constant on the regions is the sum
of the integers times the values of the function. -/
theorem sum_mul_eq_four_mul_eulerMeasure {f : S → ℤ}
    (hf : ∀ R ∈ regions a b, ∀ s ∈ R, f s = regionValue f R) {Z : Finset S}
    (hZ : ↑Z ⊆ offCurves a b) {sgn : S → ℤ}
    (hsum : ∀ R ∈ regions a b, ∑ q ∈ Z with q ∈ R, sgn q =
      4 * AlgebraicTopology.eulerCharacteristic ↥R - cornerCount a b R) :
    ((∑ q ∈ Z, sgn q * f q : ℤ) : ℚ) = 4 * eulerMeasure a b f := by
  set g : S → Set S := connectedComponentIn (offCurves a b)
  have hreg : ∀ q ∈ Z, g q ∈ regions a b := fun q hq => ⟨q, hZ hq, rfl⟩
  have hterm : ∀ R ∈ regions a b,
      (regionValue f R : ℚ) *
        ((AlgebraicTopology.eulerCharacteristic ↥R : ℚ) - (cornerCount a b R : ℚ) / 4) =
      ((∑ q ∈ Z with g q = R, sgn q * f q : ℤ) : ℚ) / 4 := by
    intro R hR
    have hfil : {q ∈ Z | g q = R} = {q ∈ Z | q ∈ R} :=
      Finset.filter_congr fun q hq => (mem_region_iff hR (hZ hq)).symm
    have : ∑ q ∈ Z with g q = R, sgn q * f q =
        (4 * AlgebraicTopology.eulerCharacteristic ↥R - cornerCount a b R) * regionValue f R := by
      rw [hfil, ← hsum R hR, Finset.sum_mul]
      exact Finset.sum_congr rfl fun q hq => by rw [hf R hR q (Finset.mem_filter.1 hq).2]
    rw [this]
    push_cast
    ring
  rw [eulerMeasure, finsum_mem_congr rfl hterm,
    finsum_mem_eq_sum_of_subset _ (t := Z.image g) ?_ ?_, ← Finset.sum_div, ← Int.cast_sum,
    Finset.sum_fiberwise_of_maps_to fun q hq => Finset.mem_image_of_mem g hq]
  · ring
  · rintro R ⟨-, hR⟩
    rw [Finset.coe_image]
    by_contra hne
    refine hR ?_
    simp only
    rw [Finset.sum_eq_zero fun q hq => ?_]
    · simp
    · obtain ⟨hqZ, hgq⟩ := Finset.mem_filter.1 hq
      exact absurd (hgq ▸ mem_image_of_mem g (Finset.mem_coe.2 hqZ)) hne
  · rw [Finset.coe_image]
    exact image_subset_iff.2 hreg

end FloerAnalysis.IND
