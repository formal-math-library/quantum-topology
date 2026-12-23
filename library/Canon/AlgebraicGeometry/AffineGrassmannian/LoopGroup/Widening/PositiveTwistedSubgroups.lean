import Canon.AlgebraicGeometry.AffineGrassmannian.LoopGroup
import Mathlib.NumberTheory.Padics.PadicNumbers

noncomputable section

namespace PositiveTwistedWidening

open Matrix Matrix.GeneralLinearGroup

/-- The valuation subring `ℤ_(2)` of `ℚ`: the rationals with odd denominator.
See more: fgkv-geometric-whittaker, §2.4, prose.

Catalogue: rt-con-integral-positive-twisted-subgroups-t-j-b-j-p-j-their-adelic. -/
def twoAdicIntegers : ValuationSubring ℚ := (Rat.padicValuation 2).valuationSubring

/-- Membership in `ℤ_(2)`: an odd denominator.
See more: fgkv-geometric-whittaker, §2.4, prose.

Catalogue: rt-con-integral-positive-twisted-subgroups-t-j-b-j-p-j-their-adelic. -/
theorem mem_twoAdicIntegers_iff (x : ℚ) : x ∈ twoAdicIntegers ↔ ¬ 2 ∣ x.den :=
  Rat.padicValuation_le_one_iff

/-- `ℤ_(2)` is a proper valuation subring of `ℚ`: `1/2 ∉ ℤ_(2)`.
See more: fgkv-geometric-whittaker, §2.4, prose.
Catalogue: rt-con-integral-positive-twisted-subgroups-t-j-b-j-p-j-their-adelic. -/
theorem half_not_mem_twoAdicIntegers : (1 / 2 : ℚ) ∉ twoAdicIntegers := by
  rw [mem_twoAdicIntegers_iff, not_not]
  norm_num

/-- The diagonal matrix `diag(2, 3)` in `GL_2(ℚ)`.
See more: fgkv-geometric-whittaker, §2.4, prose.

Catalogue: rt-con-integral-positive-twisted-subgroups-t-j-b-j-p-j-their-adelic. -/
def diagTwoThree : GL (Fin 2) ℚ := mkOfDetNeZero !![2, 0; 0, 3] (by norm_num [det_fin_two])

/-- The matrix `[[1/2, 7], [0, 3]]` in `GL_2(ℚ)`.
See more: fgkv-geometric-whittaker, §2.4, prose.

Catalogue: rt-con-integral-positive-twisted-subgroups-t-j-b-j-p-j-their-adelic. -/
def halfSevenThree : GL (Fin 2) ℚ := mkOfDetNeZero !![1 / 2, 7; 0, 3] (by norm_num [det_fin_two])

/-- Fact (1), torus: `diag(2, 3) ∈ T⁺(ℚ)` for `O = ℤ_(2)`.
See more: fgkv-geometric-whittaker, §2.4, prose.
Catalogue: rt-con-integral-positive-twisted-subgroups-t-j-b-j-p-j-their-adelic. -/
theorem diagTwoThree_mem_positiveTorus : diagTwoThree ∈ positiveTorus twoAdicIntegers 2 := by
  refine Submonoid.mem_inf.2 ⟨⟨fun i j hij => ?_, fun i => ?_⟩, fun i j hij => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all [diagTwoThree]
  · rw [mem_twoAdicIntegers_iff]
    fin_cases i <;> simp [diagTwoThree]
  · fin_cases i <;> fin_cases j <;> simp_all [diagTwoThree]

/-- Fact (1), mirabolic: `[[1/2, 7], [0, 3]] ∈ P⁺(ℚ)` for `O = ℤ_(2)` (the block `a` is free).
See more: fgkv-geometric-whittaker, §2.4, prose.
Catalogue: rt-con-integral-positive-twisted-subgroups-t-j-b-j-p-j-their-adelic. -/
theorem halfSevenThree_mem_positiveMirabolic :
    halfSevenThree ∈ positiveMirabolic twoAdicIntegers 1 := by
  refine ⟨fun j hj => ?_, ?_⟩
  · fin_cases j <;> simp_all [halfSevenThree]
  · rw [mem_twoAdicIntegers_iff]
    simp [halfSevenThree]

/-- Fact (1), Borel: `[[1/2, 7], [0, 3]] ∉ B⁺(ℚ)` for `O = ℤ_(2)`: its diagonal entry `1/2`
is not in `O`.
See more: fgkv-geometric-whittaker, §2.4, prose.
Catalogue: rt-con-integral-positive-twisted-subgroups-t-j-b-j-p-j-their-adelic. -/
theorem halfSevenThree_not_mem_positiveBorel :
    halfSevenThree ∉ positiveBorel twoAdicIntegers 2 := fun h =>
  half_not_mem_twoAdicIntegers (by simpa [halfSevenThree] using h.2 0)

/-- Fact (2): `ℚ` receives no ring map from a finite field, so it is not an algebra over
`k = F_q` and is no completion of the function field of a curve over `k`.
See more: fgkv-geometric-whittaker, §2.1, prose.
Catalogue: rt-con-integral-positive-twisted-subgroups-t-j-b-j-p-j-their-adelic. -/
theorem isEmpty_ringHom_finite_rat (k : Type*) [Field k] [Finite k] : IsEmpty (k →+* ℚ) :=
  ⟨fun f => CharP.char_ne_zero_of_finite k (ringChar k) (Nat.cast_eq_zero (R := ℚ).1 (by
    rw [← map_natCast f, CharP.cast_eq_zero, map_zero]))⟩

/-- Fact (2), in characteristic terms: `ℚ` has no prime characteristic, while every `K_x` of the
source contains `k = F_q`.
See more: fgkv-geometric-whittaker, §2.1, prose.
Catalogue: rt-con-integral-positive-twisted-subgroups-t-j-b-j-p-j-their-adelic. -/
theorem not_exists_prime_charP_rat : ¬ ∃ p : ℕ, p.Prime ∧ CharP ℚ p := by
  rintro ⟨p, hp, hc⟩
  exact hp.ne_zero (CharP.eq ℚ hc (CharP.ofCharZero ℚ))

/-- The places `Nat.Primes` with `K_p = ℚ` and `O_p = ℤ_(p)` (not completions).
See more: fgkv-geometric-whittaker, §2.4, prose.

Catalogue: rt-con-integral-positive-twisted-subgroups-t-j-b-j-p-j-their-adelic. -/
def primeIntegers (p : Nat.Primes) : ValuationSubring ℚ :=
  (@Rat.padicValuation p ⟨p.2⟩).valuationSubring

/-- The unipotent matrix `[[1, 5], [0, 1]]` in `GL_2(ℚ)`.
See more: fgkv-geometric-whittaker, §2.4, prose.

Catalogue: rt-con-integral-positive-twisted-subgroups-t-j-b-j-p-j-their-adelic. -/
def unipotentFive : GL (Fin 2) ℚ := mkOfDetNeZero !![1, 5; 0, 1] (by norm_num [det_fin_two])

/-- `[[1, 5], [0, 1]] ∈ GL_2(O)` for every valuation subring `O` of `ℚ`.
See more: fgkv-geometric-whittaker, §2.4, prose.

Catalogue: rt-con-integral-positive-twisted-subgroups-t-j-b-j-p-j-their-adelic. -/
theorem unipotentFive_mem_integral (O : ValuationSubring ℚ) : unipotentFive ∈ integral O 2 := by
  refine ⟨⟨!![1, 5; 0, 1], !![1, -5; 0, 1], ?_, ?_⟩, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · refine Units.ext ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [unipotentFive, GeneralLinearGroup.map]
    norm_cast

/-- The constant family `[[1, 5], [0, 1]]` at every place, an element of the adelic group of the
places `Nat.Primes` with `K_p = ℚ`, `O_p = ℤ_(p)`.
See more: fgkv-geometric-whittaker, §2.4, prose.

Catalogue: rt-con-integral-positive-twisted-subgroups-t-j-b-j-p-j-their-adelic. -/
def adelicUnipotentFive : adelic 2 primeIntegers :=
  ⟨fun _ => unipotentFive,
    Filter.Eventually.of_forall fun p => unipotentFive_mem_integral (primeIntegers p)⟩

/-- Fact (1), adelic: the constant family `[[1, 5], [0, 1]]` lies in `B⁺(𝔸)` for the places
`Nat.Primes`, `K_p = ℚ`, `O_p = ℤ_(p)`.
See more: fgkv-geometric-whittaker, §2.4, prose.
Catalogue: rt-con-integral-positive-twisted-subgroups-t-j-b-j-p-j-their-adelic. -/
theorem adelicUnipotentFive_mem_adelicPositiveBorel :
    adelicUnipotentFive ∈ adelicPositiveBorel 2 primeIntegers := by
  rw [adelicPositiveBorel, Submonoid.mem_comap, Submonoid.mem_pi]
  intro p _
  show unipotentFive ∈ positiveBorel (primeIntegers p) 2
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all [unipotentFive]
  · fin_cases i <;> simp [unipotentFive]

end PositiveTwistedWidening
