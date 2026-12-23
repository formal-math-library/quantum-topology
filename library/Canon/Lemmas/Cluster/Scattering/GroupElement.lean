import Canon.Lemmas.Cluster.Scattering.TruncSeries
import Canon.Lemmas.Cluster.Scattering.WallAutomorphism
import Canon.Lemmas.Links3.Cluster.PathProduct
import Canon.Lemmas.Links3.Cluster.WallCrossing
import Canon.Published3.Cluster.QuantumDilogarithm

/-!
# Quantum scattering diagrams by elements of the quantum torus

In the work of Davison and Mandel a wall carries an element `Ψ` of the completed quantum torus, a
series with constant term `1` in the monomial of exponent `p*(n)`, for the normal `n` of the wall.
Crossing the wall conjugates by `Ψ` or its inverse, a diagram is consistent when the product of
these elements along a path depends only on the end points of the path, and the initial walls carry
quantum dilogarithms. The walls of `Cluster.Wall` carry a series `f` instead, by which the monomials
that cross the wall are multiplied. The two forms agree when `q` is not a root of unity: the element
is the series `Ψ` with constant term `1` and `Ψ (q² x) = f (q x) Ψ (x)`.

## Main results

* `Cluster.existsUnique_groupSeries_eq`: every such series belongs to exactly one function.
* `Cluster.Wall.agreeTo_crossing`: crossing a wall is conjugation by its element.
* `Cluster.ScatteringDiagram.isQuantumConsistent_iff_elementProduct`: consistency.
* `Cluster.ScatteringDiagram.isQuantumClusterDiagram_iff_elementProduct`: the quantum scattering
  diagrams of a seed.
-/

noncomputable section

namespace Cluster

open Finset

/-! ### The series of an element of the quantum torus -/

section Series

variable {K : Type*} [Field K]

/-- The coefficients of the series `Ψ` with constant term `1` and `Ψ (q² x) = f (q x) Ψ (x)`. -/
def groupCoeff (q : Kˣ) (f : PowerSeries K) : ℕ → K
  | 0 => 1
  | n + 1 => ((q : K) ^ (2 * (n + 1)) - 1)⁻¹ * ∑ i : Fin (n + 1),
      (q : K) ^ (n + 1 - i) * PowerSeries.coeff (n + 1 - i) f * groupCoeff q f i

/-- The series `Ψ` with constant term `1` and `Ψ (q² x) = f (q x) Ψ (x)`, when `q` is not a root of
unity and the constant term of `f` is `1`. -/
def groupSeries (q : Kˣ) (f : PowerSeries K) : PowerSeries K :=
  PowerSeries.mk (groupCoeff q f)

/-- The constant term is `1`. -/
theorem constantCoeff_groupSeries (q : Kˣ) (f : PowerSeries K) :
    PowerSeries.constantCoeff (groupSeries q f) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, groupSeries, PowerSeries.coeff_mk,
    groupCoeff]

/-- The difference relation of the series. -/
theorem rescale_groupSeries {q : Kˣ} (hq : ∀ n : ℕ, 0 < n → (q : K) ^ n ≠ 1) {f : PowerSeries K}
    (hf : PowerSeries.constantCoeff f = 1) :
    PowerSeries.rescale ((q : K) ^ 2) (groupSeries q f) =
      PowerSeries.rescale (q : K) f * groupSeries q f := by
  ext n
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_mul, ← Finset.Nat.sum_antidiagonal_swap]
  refine Eq.trans ?_ (Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun b a =>
    PowerSeries.coeff a (PowerSeries.rescale (q : K) f) *
      PowerSeries.coeff b (groupSeries q f)) n).symm
  rw [Finset.sum_range_succ, Nat.sub_self, PowerSeries.coeff_rescale, pow_zero, one_mul,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, hf, one_mul, ← sub_eq_iff_eq_add, ← sub_one_mul]
  rcases n with _ | n
  · simp
  · have h : (q : K) ^ (2 * (n + 1)) - 1 ≠ 0 := sub_ne_zero.2 (hq _ (by omega))
    rw [← pow_mul, groupSeries, PowerSeries.coeff_mk, groupCoeff, mul_inv_cancel_left₀ h,
      Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [PowerSeries.coeff_rescale, PowerSeries.coeff_mk]

/-- A series with constant term `1` is determined by its difference relation. -/
theorem eq_groupSeries {q : Kˣ} (hq : ∀ n : ℕ, 0 < n → (q : K) ^ n ≠ 1) {f Ψ : PowerSeries K}
    (hf : PowerSeries.constantCoeff f = 1) (hΨ : PowerSeries.constantCoeff Ψ = 1)
    (h : PowerSeries.rescale ((q : K) ^ 2) Ψ = PowerSeries.rescale (q : K) f * Ψ) :
    Ψ = groupSeries q f := by
  have hg := constantCoeff_groupSeries q f
  have hu : groupSeries q f * (groupSeries q f)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by rw [hg]; exact one_ne_zero)
  have hu' := congrArg (PowerSeries.rescale ((q : K) ^ 2)) hu
  rw [map_mul, map_one] at hu'
  have hc : PowerSeries.rescale ((q : K) ^ 2) (Ψ * (groupSeries q f)⁻¹) =
      Ψ * (groupSeries q f)⁻¹ := by
    have h1 := rescale_groupSeries hq hf
    rw [map_mul, h]
    linear_combination (Ψ * (groupSeries q f)⁻¹) * hu' -
      (Ψ * (groupSeries q f)⁻¹ * PowerSeries.rescale ((q : K) ^ 2) (groupSeries q f)⁻¹) * h1 -
      (PowerSeries.rescale (q : K) f * Ψ * PowerSeries.rescale ((q : K) ^ 2) (groupSeries q f)⁻¹) *
        hu
  have h1 : Ψ * (groupSeries q f)⁻¹ = 1 := by
    ext n
    rcases n with _ | n
    · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, hΨ, one_mul,
        PowerSeries.constantCoeff_inv, hg, inv_one, PowerSeries.coeff_zero_eq_constantCoeff_apply,
        map_one]
    · have h2 := congrArg (PowerSeries.coeff (n + 1)) hc
      rw [PowerSeries.coeff_rescale, ← pow_mul, ← sub_eq_zero, ← sub_one_mul] at h2
      rw [PowerSeries.coeff_one, if_neg n.succ_ne_zero]
      exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 (hq _ (by omega)))
  linear_combination (groupSeries q f) * h1 - Ψ * hu

/-- The series of the function `1 + x` is the quantum dilogarithm. -/
theorem isQuantumDilogarithm_groupSeries_iff {q : Kˣ} (hq : ∀ n : ℕ, 0 < n → (q : K) ^ n ≠ 1)
    {f : PowerSeries K} (hf : PowerSeries.constantCoeff f = 1) :
    Published3.IsQuantumDilogarithm (q : K) (groupSeries q f) ↔ f = 1 + PowerSeries.X := by
  have hX : PowerSeries.rescale (q : K) (1 + PowerSeries.X) =
      1 + PowerSeries.C (q : K) * PowerSeries.X := by
    rw [map_add, map_one, PowerSeries.rescale_X]
  refine ⟨fun h => ?_, ?_⟩
  · have h1 := (rescale_groupSeries hq hf).symm.trans h.2
    rw [← hX] at h1
    have h2 := mul_right_cancel₀ (fun h0 => one_ne_zero (α := K) (by
      rw [← h.1, h0, map_zero])) h1
    ext n
    have h3 := congrArg (PowerSeries.coeff n) h2
    rw [PowerSeries.coeff_rescale, PowerSeries.coeff_rescale] at h3
    exact mul_left_cancel₀ (pow_ne_zero n q.ne_zero) h3
  · rintro rfl
    refine ⟨constantCoeff_groupSeries q _, ?_⟩
    rw [rescale_groupSeries hq hf, hX]

/-- Every series with constant term `1` belongs to exactly one function with constant term `1`. -/
theorem existsUnique_groupSeries_eq {q : Kˣ} (hq : ∀ n : ℕ, 0 < n → (q : K) ^ n ≠ 1)
    {Ψ : PowerSeries K} (hΨ : PowerSeries.constantCoeff Ψ = 1) :
    ∃! f : PowerSeries K, PowerSeries.constantCoeff f = 1 ∧ groupSeries q f = Ψ := by
  have h0 : PowerSeries.constantCoeff Ψ ≠ 0 := by rw [hΨ]; exact one_ne_zero
  have hr : ∀ g : PowerSeries K, PowerSeries.rescale (q : K)
      (PowerSeries.rescale ((q⁻¹ : Kˣ) : K) g) = g := fun g => by
    rw [PowerSeries.rescale_rescale, Units.inv_mul, PowerSeries.rescale_one, RingHom.id_apply]
  have hc : ∀ (a : K) (g : PowerSeries K), PowerSeries.constantCoeff (PowerSeries.rescale a g) =
      PowerSeries.constantCoeff g := fun a g => by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale, pow_zero,
      one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have h1 : PowerSeries.constantCoeff (PowerSeries.rescale ((q⁻¹ : Kˣ) : K)
      (PowerSeries.rescale ((q : K) ^ 2) Ψ * Ψ⁻¹)) = 1 := by
    rw [hc, map_mul, hc, hΨ, PowerSeries.constantCoeff_inv, hΨ, inv_one, one_mul]
  refine ⟨_, ⟨h1, (eq_groupSeries hq h1 hΨ ?_).symm⟩, fun f hf => ?_⟩
  · rw [hr, mul_assoc, PowerSeries.inv_mul_cancel _ h0, mul_one]
  · have h2 := rescale_groupSeries hq hf.1
    rw [hf.2] at h2
    rw [h2, mul_assoc, PowerSeries.mul_inv_cancel _ h0, mul_one, PowerSeries.rescale_rescale,
      Units.mul_inv, PowerSeries.rescale_one, RingHom.id_apply]

end Series

/-! ### The element of a wall -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι} {B : Matrix ι ex ℤ}
variable {K : Type*} [Field K] {q : Kˣ} {N : ℕ}

omit [Fintype ι] [DecidableEq ι] in
/-- A crossing towards the negative side multiplies a monomial of height `s` by
`Ψ (x) / Ψ (q ^ (-2 s) x)`, for the series `Ψ` of the wall. -/
theorem crossingSeries_mul_rescale_groupSeries (hq : ∀ n : ℕ, 0 < n → (q : K) ^ n ≠ 1)
    {f : PowerSeries K} (hf : PowerSeries.constantCoeff f = 1) (s : ℤ) :
    crossingSeries q f s (-1) *
      PowerSeries.rescale ((q ^ (-(2 * s)) : Kˣ) : K) (groupSeries q f) = groupSeries q f := by
  have hr : ∀ (a b : ℤ) (g : PowerSeries K), PowerSeries.rescale ((q ^ a : Kˣ) : K)
      (PowerSeries.rescale ((q ^ b : Kˣ) : K) g) =
        PowerSeries.rescale ((q ^ (a + b) : Kˣ) : K) g := fun a b g => by
    rw [PowerSeries.rescale_rescale, ← Units.val_mul, ← zpow_add, add_comm]
  have e2 : (q : K) ^ 2 = ((q ^ (2 : ℤ) : Kˣ) : K) := by simp
  have e1 : (q : K) = ((q ^ (1 : ℤ) : Kˣ) : K) := by simp
  have h0 : crossingSeries q f 1 (-1) = PowerSeries.rescale ((q ^ (-1 : ℤ) : Kˣ) : K) f := by
    simp [crossingSeries, wallFactor]
  have h1 : crossingSeries q f 1 (-1) *
      PowerSeries.rescale ((q ^ (-2 : ℤ) : Kˣ) : K) (groupSeries q f) = groupSeries q f := by
    have h := congrArg (PowerSeries.rescale ((q ^ (-2 : ℤ) : Kˣ) : K))
      (rescale_groupSeries hq hf)
    rw [e2, e1, map_mul, hr, hr] at h
    rw [h0]
    refine h.symm.trans ?_
    simp
  have hadd := fun s t => crossingSeries_add q hf s t (σ := -1) (by decide)
  have hstep : ∀ s : ℤ, crossingSeries q f (s + 1) (-1) *
      PowerSeries.rescale ((q ^ (-(2 * (s + 1))) : Kˣ) : K) (groupSeries q f) =
        crossingSeries q f s (-1) *
          PowerSeries.rescale ((q ^ (-(2 * s)) : Kˣ) : K) (groupSeries q f) := fun s => by
    have h := congrArg (PowerSeries.rescale ((q ^ (-(2 * s)) : Kˣ) : K)) h1
    rw [map_mul, hr, show -(2 * s) + -2 = -(2 * (s + 1)) by ring] at h
    rw [add_comm s 1, hadd, mul_right_comm, mul_comm, add_comm 1 s, ← h]
  induction s using Int.induction_on with
  | zero => simp [crossingSeries, wallFactor]
  | succ n ih => rw [hstep, ih]
  | pred n ih => rw [← hstep, sub_add_cancel, ih]

namespace Trunc

open Classical in
/-- The element `F (e n)` of the truncated quantum torus, for a power series `F` in one variable:
the coefficient of the monomial of degree `j • n` is the coefficient of `F` at `j`. -/
def ray (B : Matrix ι ex ℤ) (q : Kˣ) (N : ℕ) (n : ex →₀ ℕ) (F : PowerSeries K) : Trunc B q N :=
  mk' fun ν => ∑ j ∈ range (ν.degree + 1), if ν = j • n then PowerSeries.coeff j F else 0

/-- The coefficients of `z ^ m * F (e n)` on the monomials `z ^ (m + p*(ν))`. -/
theorem coeff_toPowerSeries_ray (n : ex →₀ ℕ) (F : PowerSeries K) (m : ι → ℤ) {ν : ex →₀ ℕ}
    (hν : ν.degree ≤ N) : MvPowerSeries.coeff ν (toPowerSeries m (ray B q N n F)) =
      MvPowerSeries.coeff ν (monomialAutomorphism q n (fun _ => F) m) := by
  rw [coeff_toPowerSeries, ray, coeff_mk' _ hν, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with h
  · rw [h, wallHeight, wallNormal_nsmul, dotProduct_smul, smul_eq_mul, wallHeight]
  · exact mul_zero _

omit [DecidableEq ι] in
/-- The coefficients of a series at the exponent zero. -/
theorem coeff_toPowerSeries_zero (P : Trunc B q N) (ν : ex →₀ ℕ) :
    MvPowerSeries.coeff ν (toPowerSeries (0 : ι → ℤ) P) = P.coeff ν := by
  rw [coeff_toPowerSeries, wallHeight_zero_right, zpow_zero, Units.val_one, one_mul]

/-- The series in one monomial multiply as power series. -/
theorem ray_mul (hB : ∀ i j : ex, B i j = -B j i) {n : ex →₀ ℕ} (hn : n ≠ 0)
    (F G : PowerSeries K) : ray B q N n F * ray B q N n G = ray B q N n (F * G) := by
  refine ext_of_le fun ν hν => ?_
  rw [← coeff_toPowerSeries_zero (ray B q N n (F * G)), coeff_toPowerSeries_ray _ _ _ hν,
    ← crossingComp_monomialAutomorphism hB q hn (fun _ => F) fun _ => G, coeff_crossingComp,
    coeff_mul _ _ hν]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp' := degree_le_of_mem_antidiagonal hp
  rw [← coeff_toPowerSeries_ray (B := B) (N := N) _ _ _ (hp'.1.trans hν),
    ← coeff_toPowerSeries_ray (B := B) (N := N) _ _ _ (hp'.2.trans hν), coeff_toPowerSeries_zero,
    coeff_toPowerSeries, zero_add, degreePairing]
  ring

omit [Fintype ι] in
/-- The constant term. -/
theorem coeff_ray_zero (n : ex →₀ ℕ) (F : PowerSeries K) :
    (ray B q N n F).coeff 0 = PowerSeries.constantCoeff F := by
  rw [ray, coeff_mk' _ (by simp)]
  simp

/-- The series `1`. -/
theorem ray_one {n : ex →₀ ℕ} (hn : n ≠ 0) : ray B q N n 1 = 1 := by
  refine ext_of_le fun ν hν => ?_
  rw [← coeff_toPowerSeries_zero (ray B q N n 1), coeff_toPowerSeries_ray _ _ _ hν,
    monomialAutomorphism_one q hn, MvPowerSeries.coeff_one, coeff_one]

/-- Moving a series across a monomial of height `s` rescales its variable by `q ^ (-2 s)`. -/
theorem twist_ray (m : ι → ℤ) (n : ex →₀ ℕ) (F : PowerSeries K) :
    twist m (ray B q N n F) = ray B q N n
      (PowerSeries.rescale ((q ^ (-(2 * wallHeight n m)) : Kˣ) : K) F) := by
  refine ext_of_le fun ν hν => ?_
  rw [coeff_twist, ray, ray, coeff_mk' _ hν, coeff_mk' _ hν, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with h
  · rw [PowerSeries.coeff_rescale, h, wallHeight, wallNormal_nsmul, dotProduct_smul,
      smul_eq_mul, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul, wallHeight]
    congr 3
    ring
  · exact mul_zero _

/-- The automorphisms of conjugation compose, the left factor first. -/
theorem agreeTo_automorphism_mul (hB : ∀ i j : ex, B i j = -B j i) (g h : (Trunc B q N)ˣ) :
    AgreeTo N (automorphism (g * h)) (crossingComp B (automorphism h) (automorphism g)) :=
  fun m ν hν => by
    rw [automorphism, act_mul, coeff_toPowerSeries_act hB m h _ hν, coeff_crossingComp]
    rfl

/-- The constant term of a product. -/
theorem coeff_mul_zero (f g : Trunc B q N) : (f * g).coeff 0 = f.coeff 0 * g.coeff 0 := by
  rw [coeff_mul _ _ (by simp), Finset.HasAntidiagonal.antidiagonal_zero, Finset.sum_singleton,
    degreePairing_zero_left, zpow_zero, Units.val_one, one_mul]

/-- Elements with constant term `1` that conjugate all monomials alike are equal, when `q` is not a
root of unity. -/
theorem eq_of_agreeTo_automorphism (hq : ∀ n : ℕ, 0 < n → (q : K) ^ n ≠ 1) {g h : (Trunc B q N)ˣ}
    (hg : (g : Trunc B q N).coeff 0 = 1) (hh : (h : Trunc B q N).coeff 0 = 1)
    (H : AgreeTo N (automorphism g) (automorphism h)) : g = h := by
  have h1 : ∀ m : ι → ℤ, twist m ((g⁻¹ : (Trunc B q N)ˣ) : Trunc B q N) * g =
      twist m ((h⁻¹ : (Trunc B q N)ˣ) : Trunc B q N) * h := fun m => by
    refine ext_of_le fun ν hν => ?_
    have h2 := H m ν hν
    rw [automorphism, automorphism, coeff_toPowerSeries, coeff_toPowerSeries, act, act, mul_one,
      mul_one] at h2
    exact mul_left_cancel₀ (Units.ne_zero _) h2
  have h2 : ∀ m : ι → ℤ, twist m (h * (g⁻¹ : (Trunc B q N)ˣ) : Trunc B q N) =
      h * (g⁻¹ : (Trunc B q N)ˣ) := fun m => by
    have h3 := congrArg (fun x => twist m (h : Trunc B q N) * x * (g⁻¹ : (Trunc B q N)ˣ)) (h1 m)
    simp only [← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul] at h3
    rwa [mul_assoc _ (g : Trunc B q N), Units.mul_inv, mul_one] at h3
  have h4 : (h * (g⁻¹ : (Trunc B q N)ˣ) : Trunc B q N).coeff 0 = 1 := by
    have h5 := coeff_mul_zero (h * (g⁻¹ : (Trunc B q N)ˣ) : Trunc B q N) g
    rwa [mul_assoc, Units.inv_mul, mul_one, hh, hg, mul_one, eq_comm] at h5
  have h5 : (h * (g⁻¹ : (Trunc B q N)ˣ) : Trunc B q N) = 1 := by
    refine Trunc.ext (funext fun ν => ?_)
    rcases eq_or_ne ν 0 with rfl | hν
    · rw [h4, coeff_one_zero]
    · obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 hν
      have h6 := congrArg (fun x : Trunc B q N => x.coeff ν) (h2 (Pi.single (j : ι) 1))
      have h7 : wallHeight ν (Pi.single (j : ι) 1) = (ν j : ℤ) := by
        rw [wallHeight, single_dotProduct, one_mul, wallNormal_coe]
      rw [coeff_one_of_ne hν]
      refine by_contra fun h8 => hq (2 * ν j) (by simp at hj; omega) ?_
      have h9 : ((q ^ (-2 * (ν j : ℤ)) : Kˣ) : K) = 1 := by
        rw [← h7]
        exact mul_right_cancel₀ h8 (h6.trans (one_mul _).symm)
      have h10 : q ^ (-2 * (ν j : ℤ)) = 1 := Units.ext h9
      rw [neg_mul, zpow_neg, inv_eq_one] at h10
      have h11 : q ^ (2 * ν j) = 1 := by exact_mod_cast h10
      rw [← Units.val_pow_eq_pow_val, h11, Units.val_one]
  exact (mul_inv_eq_one.1 (Units.ext h5)).symm

end Trunc

/-- The **element of the quantum torus** that belongs to a wall with the normal `n` and the function
`f`, to the order `N`: the series `Ψ` with constant term `1` and `Ψ (q² x) = f (q x) Ψ (x)`, at the
monomial `x = z ^ p*(n)`. -/
def Wall.groupElement (W : Wall B K) (q : Kˣ) (N : ℕ) : (Trunc B q N)ˣ :=
  Trunc.unit (Trunc.ray B q N W.normal (groupSeries q W.series))
    ((Trunc.coeff_ray_zero _ _).trans (constantCoeff_groupSeries q _))

/-- **Crossing a wall is conjugation by its element**, when `q` is not a root of unity: for a
velocity on which the normal is positive, `z ^ m` is mapped to `Ψ * z ^ m * Ψ⁻¹`, and to
`Ψ⁻¹ * z ^ m * Ψ` for the other sign. -/
theorem Wall.agreeTo_crossing (hq : ∀ n : ℕ, 0 < n → (q : K) ^ n ≠ 1) (W : Wall B K) {σ : SignType}
    (hσ : σ ≠ 0) : AgreeTo N (W.crossing q σ)
      (Trunc.automorphism (W.groupElement q N ^ (-(σ : ℤ)))) := by
  intro m ν hν
  have hn := W.normal_ne_zero'
  set g := W.groupElement q N with hg
  have hgc : (g : Trunc B q N) = Trunc.ray B q N W.normal (groupSeries q W.series) := rfl
  have key : ((Trunc.twist m (((g ^ (-(σ : ℤ)))⁻¹ : (Trunc B q N)ˣ) : Trunc B q N)) *
      ((g ^ (-(σ : ℤ)) : (Trunc B q N)ˣ) : Trunc B q N)) = Trunc.ray B q N W.normal
        (crossingSeries q W.series (wallHeight W.normal m) σ) := by
    have h0 := crossingSeries_mul_rescale_groupSeries hq W.series_constantCoeff
      (wallHeight W.normal m)
    have h1 : Trunc.twist m (g : Trunc B q N) * Trunc.twist m ((g⁻¹ : (Trunc B q N)ˣ)) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    have h2 : Trunc.twist m ((g⁻¹ : (Trunc B q N)ˣ) : Trunc B q N) *
        Trunc.twist m (g : Trunc B q N) = 1 := by
      rw [← map_mul, Units.inv_mul, map_one]
    rcases σ with _ | _ | _
    · exact (hσ rfl).elim
    · have h3 : Trunc.twist m (g : Trunc B q N) * Trunc.ray B q N W.normal
          (crossingSeries q W.series (wallHeight W.normal m) (-1)) = g := by
        rw [hgc, Trunc.twist_ray, Trunc.ray_mul W.skew hn, mul_comm, h0]
      have h4 := congrArg (Trunc.twist m ((g⁻¹ : (Trunc B q N)ˣ) : Trunc B q N) * ·) h3
      simp only [← mul_assoc, h2, one_mul] at h4
      have e : g ^ (-((SignType.neg : SignType) : ℤ)) = g := by
        rw [show (-((SignType.neg : SignType) : ℤ)) = 1 from rfl, zpow_one]
      rw [e]
      exact h4.symm
    · have h3 : Trunc.ray B q N W.normal
          (crossingSeries q W.series (wallHeight W.normal m) 1) * (g : Trunc B q N) =
            Trunc.twist m (g : Trunc B q N) := by
        rw [hgc, Trunc.twist_ray, Trunc.ray_mul W.skew hn]
        congr 1
        have h5 := crossingSeries_mul_neg q W.series_constantCoeff (wallHeight W.normal m)
          (σ := 1) (by decide)
        nth_rw 1 [← h0]
        rw [← mul_assoc, h5, one_mul]
      have e : g ^ (-((SignType.pos : SignType) : ℤ)) = g⁻¹ := by
        rw [show (-((SignType.pos : SignType) : ℤ)) = -1 from rfl, zpow_neg_one]
      rw [e, inv_inv, ← h3, Units.mul_inv_cancel_right]
      rfl
  rw [Trunc.automorphism, Trunc.act, mul_one, key, Trunc.coeff_toPowerSeries_ray _ _ _ hν]
  rfl

/-! ### Products along paths -/

/-- The product of the elements of a list of crossings along a path, in the order of the list: the
element of a wall enters with the exponent `-1` when the path crosses the wall with a velocity on
which the normal is positive, and with the exponent `1` in the other direction. -/
def elementProduct (q : Kˣ) (N : ℕ) (γ : ℝ → ι → ℝ) (l : List (ℝ × Wall B K)) : (Trunc B q N)ˣ :=
  (l.map fun x => x.2.groupElement q N ^
    (-(SignType.sign (intPairing (wallNormal x.2.normal) (deriv γ x.1)) : ℤ))).prod

/-- The path-ordered product of a list of crossings is conjugation by the product of the
elements. -/
theorem agreeTo_pathOrderedProduct_automorphism (hq : ∀ n : ℕ, 0 < n → (q : K) ^ n ≠ 1)
    (γ : ℝ → ι → ℝ) (l : List (ℝ × Wall B K))
    (hl : ∀ x ∈ l, intPairing (wallNormal x.2.normal) (deriv γ x.1) ≠ 0) :
    AgreeTo N (pathOrderedProduct q γ l) (Trunc.automorphism (elementProduct q N γ l)) := by
  induction l with
  | nil =>
    intro m ν _
    rw [elementProduct, List.map_nil, List.prod_nil, Trunc.automorphism, Trunc.coeff_toPowerSeries,
      Trunc.act, inv_one, Units.val_one, map_one, one_mul, one_mul, pathOrderedProduct_nil,
      MvPowerSeries.coeff_one, Trunc.coeff_one]
    split_ifs with h
    · rw [h, wallHeight_zero, zpow_zero, Units.val_one, one_mul]
    · rw [mul_zero]
  | cons x l ih =>
    have h1 := ih fun y hy => hl y (List.mem_cons_of_mem _ hy)
    have h2 := x.2.agreeTo_crossing (N := N) hq (sign_ne_zero.2 (hl x List.mem_cons_self))
    rw [pathOrderedProduct_cons]
    refine (h1.crossingComp h2).trans (AgreeTo.symm ?_)
    rw [elementProduct, List.map_cons, List.prod_cons]
    exact Trunc.agreeTo_automorphism_mul x.2.skew _ _

/-- The constant term of a product of elements is `1`. -/
theorem coeff_elementProduct_zero (γ : ℝ → ι → ℝ) (l : List (ℝ × Wall B K)) :
    (elementProduct q N γ l : Trunc B q N).coeff 0 = 1 := by
  let S : Subgroup (Trunc B q N)ˣ :=
    { carrier := {g | (g : Trunc B q N).coeff 0 = 1}
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        rw [Units.val_mul, Trunc.coeff_mul_zero, ha, hb, one_mul]
      one_mem' := Trunc.coeff_one_zero
      inv_mem' := fun {a} ha => by
        simp only [Set.mem_ofPred_eq] at ha ⊢
        have h := Trunc.coeff_mul_zero (a : Trunc B q N) ((a⁻¹ : (Trunc B q N)ˣ) : Trunc B q N)
        rw [Units.mul_inv, Trunc.coeff_one_zero, ha, one_mul] at h
        exact h.symm }
  refine S.list_prod_mem fun g hg => ?_
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 hg
  exact S.zpow_mem ((Trunc.coeff_ray_zero _ _).trans (constantCoeff_groupSeries q _)) _

namespace ScatteringDiagram

/-- **Consistency by elements of the quantum torus.** When `q` is not a root of unity, a scattering
diagram is consistent exactly when, to every order, the product of the elements of the walls along a
path depends only on the end points of the path. -/
theorem isQuantumConsistent_iff_elementProduct (hq : ∀ n : ℕ, 0 < n → (q : K) ^ n ≠ 1)
    (𝔇 : ScatteringDiagram B K) :
    𝔇.IsQuantumConsistent q ↔ ∀ γ γ' : ℝ → ι → ℝ, 𝔇.IsAdmissiblePath γ → 𝔇.IsAdmissiblePath γ' →
      γ 0 = γ' 0 → γ 1 = γ' 1 → ∀ (N : ℕ) (l l' : List (ℝ × Wall B K)),
        𝔇.IsCrossingList γ N l → 𝔇.IsCrossingList γ' N l' →
          elementProduct q N γ l = elementProduct q N γ' l' := by
  have hne : ∀ {γ : ℝ → ι → ℝ} {N : ℕ} {l : List (ℝ × Wall B K)}, 𝔇.IsAdmissiblePath γ →
      𝔇.IsCrossingList γ N l →
        ∀ x ∈ l, intPairing (wallNormal x.2.normal) (deriv γ x.1) ≠ 0 := fun hγ hl x hx => by
    obtain ⟨h0, h1, hW, -, hs⟩ := (hl.2.2 x).1 hx
    exact hγ.2.2.2.2.2 x.1 ⟨h0.le, h1.le⟩ x.2 hW hs
  constructor
  · intro h γ γ' hγ hγ' h0 h1 N l l' hl hl'
    have hp := (Published3.Cluster.isQuantumConsistent_iff_pathProduct 𝔇 q).1 h γ γ' hγ hγ' h0 h1
    refine Trunc.eq_of_agreeTo_automorphism hq (coeff_elementProduct_zero γ l)
      (coeff_elementProduct_zero γ' l') ?_
    have e := Published3.Cluster.agreeTo_pathProduct hγ q hl
    have e' := Published3.Cluster.agreeTo_pathProduct hγ' q hl'
    rw [← hp] at e'
    exact (agreeTo_pathOrderedProduct_automorphism hq γ l (hne hγ hl)).symm.trans
      (e.symm.trans (e'.trans (agreeTo_pathOrderedProduct_automorphism hq γ' l' (hne hγ' hl'))))
  · intro h γ γ' hγ hγ' h0 h1 ν l l' hl hl' m
    have e := h γ γ' hγ hγ' h0 h1 ν.degree l l' hl hl'
    rw [agreeTo_pathOrderedProduct_automorphism hq γ l (hne hγ hl) m ν le_rfl, e,
      agreeTo_pathOrderedProduct_automorphism hq γ' l' (hne hγ' hl') m ν le_rfl]

end ScatteringDiagram

/-- The wall is the initial wall of the exchangeable index `j` by its element: its normal is the
basis vector `e j`, its support is the whole hyperplane of `e j`, and its element is the quantum
dilogarithm of the monomial of exponent `p*(e j)`. -/
def Wall.IsDilogarithmic (W : Wall B K) (q : Kˣ) (j : ex) : Prop :=
  W.normal = Finsupp.single j 1 ∧ W.support = wallHyperplane (Finsupp.single j 1) ∧
    Published3.IsQuantumDilogarithm (q : K) (groupSeries q W.series)

omit [DecidableEq ι] in
/-- The initial walls are those that carry the quantum dilogarithm. -/
theorem Wall.isDilogarithmic_iff (hq : ∀ n : ℕ, 0 < n → (q : K) ^ n ≠ 1) (W : Wall B K) (j : ex) :
    W.IsDilogarithmic q j ↔ W.IsInitial j := by
  rw [IsDilogarithmic, IsInitial, isQuantumDilogarithm_groupSeries_iff hq W.series_constantCoeff]

/-- **The quantum scattering diagrams of a seed by elements of the quantum torus**, when `q` is not
a root of unity. They are the scattering diagrams for which the product of the elements of the walls
along a path depends only on the end points of the path, and which contain, for every exchangeable
index `j`, the hyperplane `e j ^⊥` with the quantum dilogarithm of the monomial of exponent
`p*(e j)`, all their other walls being outgoing. -/
theorem ScatteringDiagram.isQuantumClusterDiagram_iff_elementProduct
    (hq : ∀ n : ℕ, 0 < n → (q : K) ^ n ≠ 1) (𝔇 : ScatteringDiagram B K) :
    𝔇.IsQuantumClusterDiagram q ↔
      (∀ γ γ' : ℝ → ι → ℝ, 𝔇.IsAdmissiblePath γ → 𝔇.IsAdmissiblePath γ' → γ 0 = γ' 0 →
        γ 1 = γ' 1 → ∀ (N : ℕ) (l l' : List (ℝ × Wall B K)), 𝔇.IsCrossingList γ N l →
          𝔇.IsCrossingList γ' N l' → elementProduct q N γ l = elementProduct q N γ' l') ∧
      (∀ j : ex, ∃ W ∈ 𝔇.walls, W.IsDilogarithmic q j) ∧
        ∀ W ∈ 𝔇.walls, (∀ j : ex, ¬ W.IsDilogarithmic q j) → ¬ W.IsIncoming := by
  simp only [Wall.isDilogarithmic_iff hq]
  rw [IsQuantumClusterDiagram, isQuantumConsistent_iff_elementProduct hq]

end Cluster
