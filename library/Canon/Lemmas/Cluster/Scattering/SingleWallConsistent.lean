import Canon.Cluster.Scattering.ClassicalConsistent
import Canon.Lemmas.Cluster.Scattering.ConsistentFamily

/-!
# A diagram of one wall is consistent for all multipliers

A scattering diagram whose only wall is a whole hyperplane is consistent for all multipliers, also
for those that the form of its fixed data does not have: all its crossings are of one wall, so the
multipliers only change the power to which the wall function occurs.
-/

namespace Supplements

open Cluster Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι} {B : Matrix ι ex ℤ}
variable {k : Type*} [CommRing k]

/-- With multipliers, a wall acts on a monomial as it does without them on any monomial whose height
is the value of the first one on the generator of the normal direction. -/
theorem classicalCrossing_eq_crossing_of_height (W : Wall B k) (d : ι → ℕ+) (σ : SignType)
    {m m' : ι → ℤ} (h : dualNormalPairing d W.normal m = wallHeight W.normal m') :
    W.classicalCrossing d σ m = W.crossing 1 σ m' := by
  ext ν
  change (∑ j ∈ Finset.range (ν.degree + 1), if ν = j • W.normal then _ else 0) =
    ∑ j ∈ Finset.range (ν.degree + 1), if ν = j • W.normal then _ else 0
  simp only [h, one_zpow, Units.val_one, one_mul]

/-- The same for the product along a list of crossings of one wall. -/
theorem classicalPathOrderedProduct_eq_of_height {W : Wall B k} (d : ι → ℕ+) (γ : ℝ → ι → ℝ)
    (l : List (ℝ × Wall B k)) (hl : ∀ x ∈ l, x.2 = W) {m m' : ι → ℤ}
    (h : dualNormalPairing d W.normal m = wallHeight W.normal m') :
    classicalPathOrderedProduct d γ l m = pathOrderedProduct 1 γ l m' := by
  induction l generalizing m m' with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨t, V⟩ := x
    obtain rfl : V = W := hl _ List.mem_cons_self
    ext ν
    change MvPowerSeries.coeff ν (crossingComp B _ _ m) =
      MvPowerSeries.coeff ν (crossingComp B _ _ m')
    rw [coeff_crossingComp, coeff_crossingComp]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [classicalCrossing_eq_crossing_of_height V d _ h]
    by_cases hp : ∃ j : ℕ, p.1 = j • V.normal
    · obtain ⟨j, hj⟩ := hp
      rw [ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)) (m := m + wallExponent B p.1)
        (m' := m' + wallExponent B p.1)]
      rw [hj, wallHeight_add_nsmul V.skew, ← h, dualNormalPairing, wallHeight_add_nsmul V.skew]
      rfl
    · rw [V.coeff_crossing_eq_zero 1 _ m' fun j hj => hp ⟨j, hj⟩, zero_mul, zero_mul]

/-- **A diagram of one wall is consistent for all multipliers.** -/
theorem isConsistent_of_walls_eq_singleton (𝔇 : ScatteringDiagram B k) (d : ι → ℕ+) {W : Wall B k}
    (h𝔇 : 𝔇.walls = {W}) (hsupp : W.support = wallHyperplane W.normal) : 𝔇.IsConsistent d := by
  intro γ γ' hγ hγ' h0 h1 ν l l' hl hl' m _
  obtain ⟨e, he⟩ := exists_wallHeight_eq_one (ι := ι) W.normal_primitive
  have hm : dualNormalPairing d W.normal m =
      wallHeight W.normal (dualNormalPairing d W.normal m • e) := by
    rw [wallHeight, smul_dotProduct, ← wallHeight, he, smul_eq_mul, mul_one]
  have hW : ∀ {γ : ℝ → ι → ℝ} {l : List (ℝ × Wall B k)}, 𝔇.IsCrossingList γ ν.degree l →
      ∀ x ∈ l, x.2 = W := fun hl x hx => by
    simpa [h𝔇] using ((hl.2.2 x).1 hx).2.2.1
  rw [classicalPathOrderedProduct_eq_of_height d γ l (hW hl) hm,
    classicalPathOrderedProduct_eq_of_height d γ' l' (hW hl') hm]
  exact 𝔇.isQuantumConsistent_of_walls_eq_singleton 1 h𝔇 hsupp γ γ' hγ hγ' h0 h1 ν l l' hl hl' _

end Supplements
