/-
Coefficients over Noetherian rings: truncated chain maps lift, and units rescale the generators.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.LevelMapLaws
import Canon.Lemmas.FloerAnalysis.Fix.PolynomialHomologyMap
import Mathlib.RingTheory.PowerSeries.Ideal
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.LinearAlgebra.Matrix.Module
import Mathlib.LinearAlgebra.Finsupp.VectorSpace

/-!
# Signed coefficients

Over the integers chain maps known only up to each multiplicity have no compactness limit.  But
read as matrices of power series in the multiplicity, the maps that commute with two differentials
are the kernel of a linear map of finite modules over a Noetherian ring, so by the lemma of Artin
and Rees there is a multiplicity `k` such that a map that commutes up to `k` agrees in
multiplicity zero with one that commutes in every multiplicity.  A change of the signs of the
generators, or their rescaling by units, changes the homology of no flavour.

## Main definitions

* `FloerAnalysis.FlavourLevels.coeffSeries a`: the coefficients as a matrix of power series.

## Main results

* `FloerAnalysis.FlavourLevels.exists_forall_exists_convolve_eq`: the lift of a truncated chain
  map.
* `FloerAnalysis.FlavourLevels.nonempty_linearEquiv_of_units`: rescaled generators.
-/

open HeegaardFloer
open scoped Polynomial PowerSeries

noncomputable section

namespace FloerAnalysis.FlavourLevels

variable {R : Type*} [CommRing R] {G G' G'' : Type*}

/-- The coefficients of the multiplicities `n ≥ 0` as a matrix of power series. -/
def coeffSeries (a : G → G' → ℤ → R) : Matrix G G' R⟦X⟧ :=
  .of fun x y => .mk fun j => a x y j

/-- The product of the matrices of power series is the matrix of the convolution. -/
theorem coeff_coeffSeries_mul [Fintype G'] (a : G → G' → ℤ → R) (b : G' → G'' → ℤ → R) (x : G)
    (z : G'') (j : ℕ) :
    PowerSeries.coeff j ((coeffSeries a * coeffSeries b) x z) = convolve a b x z j := by
  rw [Matrix.mul_apply, map_sum, convolve, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_nbij' (fun i => (i : ℤ)) Int.toNat ?_ ?_ ?_ ?_ ?_
  all_goals intro i hi; simp only [Finset.mem_range, Finset.mem_Icc] at hi ⊢
  · omega
  · omega
  · omega
  · omega
  · simp [coeffSeries, Nat.cast_sub (Nat.lt_succ_iff.1 hi)]

/-- **A truncated chain map lifts.**  Over a Noetherian ring some `k` has the property that
coefficients that commute with `c` and `c'` in the multiplicities up to `k` agree in multiplicity
zero with coefficients that commute with them in every multiplicity. -/
theorem exists_forall_exists_convolve_eq [IsNoetherianRing R] [Finite G] [Finite G']
    (c : G → G → ℤ → R) (c' : G' → G' → ℤ → R) :
    ∃ k : ℕ, ∀ f : G → G' → ℤ → R,
      (∀ x y (n : ℤ), n ≤ k → convolve f c' x y n = convolve c f x y n) →
      ∃ g : G → G' → ℤ → R, (∀ x y n, n < 0 → g x y n = 0) ∧ (∀ x y, g x y 0 = f x y 0) ∧
        convolve g c' = convolve c g := by
  classical
  have := Fintype.ofFinite G
  have := Fintype.ofFinite G'
  let δ : Matrix G G' R⟦X⟧ →ₗ[R⟦X⟧] Matrix G G' R⟦X⟧ :=
    { toFun := fun F => F * coeffSeries c' - coeffSeries c * F
      map_add' := fun F F' => by rw [Matrix.add_mul, Matrix.mul_add]; abel
      map_smul' := fun r F => by
        rw [Matrix.smul_mul, Matrix.mul_smul, RingHom.id_apply, smul_sub] }
  have hδ : ∀ (f : G → G' → ℤ → R) x y (j : ℕ),
      PowerSeries.coeff j (δ (coeffSeries f) x y) =
        convolve f c' x y j - convolve c f x y j := fun f x y j => by
    simp only [δ, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sub_apply, map_sub,
      coeff_coeffSeries_mul]
  set I : Ideal R⟦X⟧ := Ideal.span {PowerSeries.X}
  obtain ⟨k, hk⟩ := I.exists_pow_inf_eq_pow_smul (LinearMap.range δ)
  refine ⟨k, fun f hf => ?_⟩
  have hdvd : ∀ x y, PowerSeries.X ^ (k + 1) ∣ δ (coeffSeries f) x y := fun x y =>
    PowerSeries.X_pow_dvd_iff.2 fun j hj => by rw [hδ, hf x y j (by omega), sub_self]
  choose Q hQ using hdvd
  have hQ' : δ (coeffSeries f) = (PowerSeries.X ^ (k + 1) : R⟦X⟧) • Matrix.of Q :=
    Matrix.ext fun x y => by rw [hQ x y]; rfl
  have hmem : δ (coeffSeries f) ∈ I ^ (k + 1) • (⊤ : Submodule R⟦X⟧ (Matrix G G' R⟦X⟧)) ⊓
      LinearMap.range δ :=
    ⟨hQ' ▸ Submodule.smul_mem_smul
      (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) _) trivial,
      LinearMap.mem_range_self δ _⟩
  rw [hk (k + 1) (Nat.le_succ k), Nat.add_sub_cancel_left, pow_one] at hmem
  replace hmem := Submodule.smul_mono le_rfl inf_le_right hmem
  rw [Submodule.ideal_span_singleton_smul] at hmem
  obtain ⟨_, ⟨F, rfl⟩, hF⟩ := hmem
  set F' := coeffSeries f - (PowerSeries.X : R⟦X⟧) • F with hF'
  let g : G → G' → ℤ → R := fun x y n =>
    if n < 0 then 0 else PowerSeries.coeff n.toNat (F' x y)
  have hg : coeffSeries g = F' := Matrix.ext fun x y => PowerSeries.ext fun j => by
    simp [coeffSeries, g]
  refine ⟨g, fun x y n hn => if_pos hn, fun x y => ?_, funext₃ fun x y n => ?_⟩
  · simp [g, hF', coeffSeries, PowerSeries.coeff_zero_X_mul]
  · rcases lt_or_ge n 0 with hn | hn
    · simp [convolve, Finset.Icc_eq_empty (by omega : ¬ (0 : ℤ) ≤ n)]
    · lift n to ℕ using hn
      have hF0 : δ F' = 0 := by
        rw [map_sub, map_smul]
        exact sub_eq_zero.2 hF.symm
      rw [← sub_eq_zero, ← hδ, hg, hF0]
      simp

/-- **Rescaled generators.**  A bijection of generators that carries the coefficients to their
rescalings by units, for example by signs, gives isomorphic homology on any levels. -/
theorem nonempty_linearEquiv_of_units {L : Set ℤ} {c : G → G → ℤ → R} {c' : G' → G' → ℤ → R}
    (e : G ≃ G') (u : G → Rˣ)
    (h : ∀ x y n, (u x : R) * c' (e x) (e y) n = c x y n * u y) :
    Nonempty (levelHomology c L ≃ₗ[R[X]] levelHomology c' L) := by
  classical
  let b : Module.Basis (G' × L) R (G' × L →₀ R) :=
    Finsupp.basisSingleOne.unitsSMul fun p => u (e.symm p.1)
  let E : (G × L →₀ R) ≃ₗ[R] (G' × L →₀ R) :=
    Finsupp.basisSingleOne.equiv b (Equiv.prodCongrLeft fun _ => e)
  have hE : ∀ (p : G × L) (r : R),
      E (Finsupp.single p r) = Finsupp.single (e p.1, p.2) (r * u p.1) := fun p r => by
    have : E (Finsupp.single p 1) = Finsupp.single (e p.1, p.2) (u p.1 : R) := by
      have := Module.Basis.equiv_apply Finsupp.basisSingleOne p b
        (Equiv.prodCongrLeft fun _ => e)
      simpa [E, b, Module.Basis.unitsSMul_apply, Units.smul_def, Equiv.prodCongrLeft] using this
    rw [← mul_one r, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, this, Finsupp.smul_single,
      smul_eq_mul, smul_eq_mul, mul_one]
  refine nonempty_polynomialHomology_equiv E
    (fun v => LinearMap.congr_fun (f := E.toLinearMap ∘ₗ lowerLevel R G L)
      (g := lowerLevel R G' L ∘ₗ E.toLinearMap) (Finsupp.lhom_ext fun p r => ?_) v)
    (fun v => LinearMap.congr_fun (f := E.toLinearMap ∘ₗ levelDifferential c L)
      (g := levelDifferential c' L ∘ₗ E.toLinearMap) (Finsupp.lhom_ext fun p r => ?_) v)
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, lowerLevel,
      Finsupp.linearCombination_single, hE, map_smul]
    by_cases hp : (p.2 : ℤ) - 1 ∈ L
    · simp [dif_pos hp, hE]
    · simp [dif_neg hp]
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, levelDifferential,
      Finsupp.linearCombination_single, hE, map_smul]
    rw [mul_smul]
    congr 1
    rw [show E (∑ᶠ p' : G × L, Finsupp.single p' (c p.1 p'.1 ((p.2 : ℤ) - p'.2))) =
        ∑ᶠ p' : G × L, E (Finsupp.single p' (c p.1 p'.1 ((p.2 : ℤ) - p'.2))) from
        E.toAddEquiv.map_finsum _,
      ← finsum_comp_equiv (Equiv.prodCongrLeft fun _ : L => e)]
    refine Eq.trans (finsum_congr fun p' => ?_)
      ((DistribMulAction.toAddEquiv _ (u p.1)).map_finsum _).symm
    simp [hE, Units.smul_def, Equiv.prodCongrLeft, h]

end FloerAnalysis.FlavourLevels
