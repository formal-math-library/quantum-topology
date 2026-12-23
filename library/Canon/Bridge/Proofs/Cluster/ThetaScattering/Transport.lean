import Canon.Bridge.Proofs.Cluster.ThetaScattering.Factor
import Canon.Lemmas.Cluster.Scattering.TruncSeries
import Canon.Other.Proofs.Lemmas.QuantumGroup.Theta.SeriesAlgebra

/-!
# Transport as conjugation automorphisms

The series that transports `z ^ m * P` by a series `a`, read in the coefficients of the monomials
`z ^ (m + p*(ν))`, is the value at `z ^ m * P` of the automorphism of conjugation by `a`. The
transport by a product is the composite of the transports.

## Main definitions

* `Cluster.transportFamily`: the coefficients of the transported series, for every exponent.

## Main statements

* `Cluster.IsScalarCompatible.transportFamily_mul`;
* `Cluster.IsScalarCompatible.exists_crossingComp_transportFamily_eq_one`.
-/

noncomputable section

namespace Cluster

open Matrix Finset
open Canon.QuantumSeed (qUnit seriesPairing seriesExponent seriesMul seriesOne seriesTwist
  transported transported_spec eq_transported transported_congr_le one_seriesMul seriesMul_one
  seriesMul_assoc exists_seriesMul_eq_one seriesMul_zero_apply seriesTwist_one)

variable {ι : Type*} [Fintype ι] {ex : Finset ι}
  (B : Matrix ι ex ℤ) (Λ : Matrix ι ι ℤ) (d : ℤ)

/-- The quantum parameter `v ^ d` of the scattering diagram in `ℚ(v)`. -/
abbrev qPow : (RatFunc ℚ)ˣ := qUnit ^ d

/-- The truncation of a series. -/
def toTrunc (N : ℕ) (f : (ex →₀ ℕ) → RatFunc ℚ) : Trunc B (qPow d) N :=
  Trunc.mk' f

/-- For every exponent `m` the coefficients on the monomials `z ^ (m + p*(ν))` of the series
`z ^ m * P` transported by `a`. -/
def transportFamily (a P : (ex →₀ ℕ) → RatFunc ℚ) (m : ι → ℤ) :
    MvPowerSeries ex (RatFunc ℚ) :=
  fun ν => ((qUnit ^ seriesPairing B Λ ν m : (RatFunc ℚ)ˣ) : RatFunc ℚ) *
    transported B Λ m a P ν

/-- The coefficients of the transported series. -/
theorem coeff_transportFamily (a P : (ex →₀ ℕ) → RatFunc ℚ) (m : ι → ℤ) (ν : ex →₀ ℕ) :
    MvPowerSeries.coeff ν (transportFamily B Λ a P m) =
      ((qUnit ^ seriesPairing B Λ ν m : (RatFunc ℚ)ˣ) : RatFunc ℚ) * transported B Λ m a P ν :=
  rfl

/-- Transport by series that agree up to a degree agrees up to it. -/
theorem agreeTo_transportFamily {a a' P P' : (ex →₀ ℕ) → RatFunc ℚ} (ha : a 0 = 1)
    (ha' : a' 0 = 1) {N : ℕ} (haa : ∀ ν : ex →₀ ℕ, ν.degree ≤ N → a ν = a' ν)
    (hP : ∀ ν : ex →₀ ℕ, ν.degree ≤ N → P ν = P' ν) :
    AgreeTo N (transportFamily B Λ a P) (transportFamily B Λ a' P') := fun m ν hν => by
  rw [coeff_transportFamily, coeff_transportFamily,
    transported_congr_le B Λ m ha ha' (n := ν)
      (fun k hk => haa k ((Finsupp.degree_mono hk).trans hν))
      (fun k hk => hP k ((Finsupp.degree_mono hk).trans hν)) ν le_rfl]

/-- Transport by `1` changes nothing. -/
theorem transported_seriesOne (m : ι → ℤ) (P : (ex →₀ ℕ) → RatFunc ℚ) :
    transported B Λ m seriesOne P = P := by
  classical
  refine (eq_transported B Λ m (by simp [seriesOne]) ?_).symm
  rw [seriesTwist_one, one_seriesMul, seriesMul_one]

/-- Transporting the monomials by `1` is the identity. -/
theorem transportFamily_one :
    transportFamily B Λ seriesOne seriesOne = fun _ : ι → ℤ => (1 : MvPowerSeries ex _) := by
  classical
  funext m
  ext ν
  rw [coeff_transportFamily, transported_seriesOne, MvPowerSeries.coeff_one, seriesOne]
  split_ifs with h
  · simp [h]
  · simp

namespace IsScalarCompatible

variable [DecidableEq ι] {B Λ d}

/-- The truncation takes the product to the product. -/
theorem toTrunc_mul (h : IsScalarCompatible B Λ d) (N : ℕ) (f g : (ex →₀ ℕ) → RatFunc ℚ) :
    toTrunc B d N (seriesMul B Λ f g) = toTrunc B d N f * toTrunc B d N g := by
  refine Trunc.ext_of_le fun n hn => ?_
  rw [Trunc.coeff_mul _ _ hn, toTrunc, Trunc.coeff_mk' _ hn, seriesMul]
  refine Finset.sum_congr (by ext; simp [mem_antidiagonal]) fun p hp => ?_
  obtain ⟨h1, h2⟩ := Trunc.degree_le_of_mem_antidiagonal hp
  rw [toTrunc, toTrunc, Trunc.coeff_mk' _ (h1.trans hn), Trunc.coeff_mk' _ (h2.trans hn),
    h.seriesPairing_eq, zpow_mul]
  rfl

omit [Fintype ι] [DecidableEq ι] in
/-- The truncation of `1`. -/
theorem toTrunc_one (N : ℕ) : toTrunc B d N (seriesOne : (ex →₀ ℕ) → RatFunc ℚ) = 1 := by
  classical
  refine Trunc.ext_of_le fun n hn => ?_
  rw [toTrunc, Trunc.coeff_mk' _ hn, Trunc.coeff_one, seriesOne]

/-- The truncation takes twists to twists. -/
theorem toTrunc_twist (h : IsScalarCompatible B Λ d) (N : ℕ) (m : ι → ℤ)
    (f : (ex →₀ ℕ) → RatFunc ℚ) :
    toTrunc B d N (seriesTwist B Λ m f) = Trunc.twist m (toTrunc B d N f) := by
  refine Trunc.ext_of_le fun n hn => ?_
  rw [Trunc.coeff_twist, toTrunc, toTrunc, Trunc.coeff_mk' _ hn, Trunc.coeff_mk' _ hn,
    seriesTwist, h.seriesPairing_eq, ← zpow_mul]
  congr 3
  ring

omit [Fintype ι] [DecidableEq ι] in
/-- A truncation with constant term one, as a unit. -/
theorem coeff_toTrunc_zero (N : ℕ) {a : (ex →₀ ℕ) → RatFunc ℚ} (ha : a 0 = 1) :
    (toTrunc B d N a).coeff 0 = 1 := by
  rw [toTrunc, Trunc.coeff_mk' _ (by simp), ha]

/-- The truncation of a transported series is the conjugate. -/
theorem toTrunc_transported (h : IsScalarCompatible B Λ d) (N : ℕ) (m : ι → ℤ)
    {a : (ex →₀ ℕ) → RatFunc ℚ} (ha : a 0 = 1) (P : (ex →₀ ℕ) → RatFunc ℚ) :
    toTrunc B d N (transported B Λ m a P) =
      Trunc.act m (Trunc.unit (toTrunc B d N a) (coeff_toTrunc_zero N ha)) (toTrunc B d N P) := by
  set u := Trunc.unit (toTrunc B d N a) (coeff_toTrunc_zero (B := B) (d := d) N ha) with hu
  have hspec := congrArg (toTrunc B d N) (transported_spec B Λ m ha P)
  rw [h.toTrunc_mul, h.toTrunc_mul, h.toTrunc_twist] at hspec
  have hinv : Trunc.twist m ((u⁻¹ : (Trunc B (qPow d) N)ˣ) : Trunc B (qPow d) N) *
      Trunc.twist m (toTrunc B d N a) = 1 := by
    rw [← map_mul, show toTrunc B d N a = (u : Trunc B (qPow d) N) from rfl, Units.inv_mul,
      map_one]
  calc toTrunc B d N (transported B Λ m a P)
      = Trunc.twist m ((u⁻¹ : (Trunc B (qPow d) N)ˣ) : Trunc B (qPow d) N) *
          (Trunc.twist m (toTrunc B d N a) * toTrunc B d N (transported B Λ m a P)) := by
        rw [← mul_assoc, hinv, one_mul]
    _ = _ := by rw [hspec, Trunc.act, ← mul_assoc]; rfl

/-- The coefficients of the transported series are those of the conjugate. -/
theorem coeff_transportFamily_eq (h : IsScalarCompatible B Λ d) {N : ℕ} (m : ι → ℤ)
    {a : (ex →₀ ℕ) → RatFunc ℚ} (ha : a 0 = 1) (P : (ex →₀ ℕ) → RatFunc ℚ) {ν : ex →₀ ℕ}
    (hν : ν.degree ≤ N) :
    MvPowerSeries.coeff ν (transportFamily B Λ a P m) =
      MvPowerSeries.coeff ν (Trunc.toPowerSeries m (Trunc.act m
        (Trunc.unit (toTrunc B d N a) (coeff_toTrunc_zero N ha)) (toTrunc B d N P))) := by
  rw [Trunc.coeff_toPowerSeries, ← h.toTrunc_transported N m ha, coeff_transportFamily, toTrunc,
    Trunc.coeff_mk' _ hν, h.seriesPairing_eq, zpow_mul]

/-- Transport by a product is the composite of the transports, the left factor first. -/
theorem transportFamily_mul (h : IsScalarCompatible B Λ d) {a b : (ex →₀ ℕ) → RatFunc ℚ}
    (ha : a 0 = 1) (hb : b 0 = 1) (P : (ex →₀ ℕ) → RatFunc ℚ) :
    transportFamily B Λ (seriesMul B Λ a b) P =
      crossingComp B (transportFamily B Λ b seriesOne) (transportFamily B Λ a P) := by
  funext m
  ext ν
  have hab : seriesMul B Λ a b 0 = 1 := by simp [seriesMul_zero_apply, ha, hb]
  set N := ν.degree
  have hu : Trunc.unit (toTrunc B d N (seriesMul B Λ a b)) (coeff_toTrunc_zero N hab) =
      Trunc.unit (toTrunc B d N a) (coeff_toTrunc_zero N ha) *
        Trunc.unit (toTrunc B d N b) (coeff_toTrunc_zero N hb) := Units.ext (h.toTrunc_mul N a b)
  rw [h.coeff_transportFamily_eq m hab P (N := N) le_rfl, hu, Trunc.act_mul,
    Trunc.coeff_toPowerSeries_act h.skew m _ _ le_rfl, coeff_crossingComp]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨h1, h2⟩ := Trunc.degree_le_of_mem_antidiagonal hp
  rw [h.coeff_transportFamily_eq m ha P (N := N) h1,
    h.coeff_transportFamily_eq _ hb seriesOne (N := N) h2, toTrunc_one]
  rfl

/-- Transport by a series with constant term one has an inverse. -/
theorem exists_crossingComp_transportFamily_eq_one (h : IsScalarCompatible B Λ d)
    {a : (ex →₀ ℕ) → RatFunc ℚ} (ha : a 0 = 1) :
    ∃ G, crossingComp B (transportFamily B Λ a seriesOne) G = fun _ : ι → ℤ => 1 := by
  obtain ⟨i, hi0, -, hi⟩ := exists_seriesMul_eq_one B Λ ha
  exact ⟨transportFamily B Λ i seriesOne,
    by rw [← h.transportFamily_mul hi0 ha, hi, transportFamily_one]⟩

end IsScalarCompatible

end Cluster
