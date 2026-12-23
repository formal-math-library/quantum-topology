import Canon.Lemmas.ClassicalLanglands.Mukai.TopCohomology
import Canon.Lemmas.RingTheory.CohenMacaulay.Regular

/-!
# Complexes with cohomology at the closed point of a regular local ring

The statements of `Canon.Lemmas.ClassicalLanglands.Mukai.TopCohomology` for a regular local ring,
whose maximal ideal contains a regular sequence of length the dimension. Applied to the derived
push-forward of the Poincaré bundle at the origin of the dual abelian variety, they say that the
dual has dimension at most `g` and that, in dimension `g`, the push-forward is the skyscraper at
the origin in degree `g`.

## Main results

* `CochainFamily.ringKrullDim_le_amplitude`: the dimension is at most the amplitude.
* `CochainFamily.exact_and_top_of_ringKrullDim_eq`: the cohomology when they are equal.
-/

universe u v

namespace CochainFamily

open IsLocalRing RingTheory.Sequence

variable {R : Type u} [CommRing R] [IsRegularLocalRing R] {C : ℤ → Type v}
  [∀ i, AddCommGroup (C i)] [∀ i, Module R (C i)] [∀ i, Module.Projective R (C i)]
  (d : ∀ i j, C i →ₗ[R] C j) (hd : ∀ i j k, i + 1 = j → j + 1 = k → ∀ x, d j k (d i j x) = 0)
  {g : ℕ} (hneg : ∀ i, i < 0 → Subsingleton (C i)) (hpos : ∀ i, (g : ℤ) < i → Subsingleton (C i))
  (htors : ∀ r ∈ maximalIdeal R, ∀ i j k, i + 1 = j → j + 1 = k → ∀ z, d j k z = 0 →
    ∃ n : ℕ, r ^ n • z ∈ LinearMap.range (d i j))
  {x₀ : C 0} (hx₀ : x₀ ∉ maximalIdeal R • (⊤ : Submodule R (C 0)))
  (hdx₀ : d 0 1 x₀ ∈ maximalIdeal R • (⊤ : Submodule R (C 1)))

include hd hneg hpos htors hx₀ hdx₀ in
/-- A complex of amplitude `g` with cohomology at the closed point, and some at the special fibre
in degree zero, lives over a ring of dimension at most `g`. -/
theorem ringKrullDim_le_amplitude : ringKrullDim R ≤ g := by
  obtain ⟨-, -, rs, hrs, hmem, hlen⟩ := IsRegularLocalRing.isCohenMacaulayLocalRing R
  rw [← hlen]
  exact_mod_cast length_le_of_exists_cocycle d hd hneg hpos htors hrs.toIsWeaklyRegular
    (fun r hr => (mem_maximalIdeal r).2 (hmem r hr)) hx₀ hdx₀

variable (hline : ∀ x : C 0, d 0 1 x ∈ maximalIdeal R • (⊤ : Submodule R (C 1)) →
    ∃ a : R, x - a • x₀ ∈ maximalIdeal R • (⊤ : Submodule R (C 0)))
  (huniv : ∀ (J : Ideal R) (x : C 0), x ∉ maximalIdeal R • (⊤ : Submodule R (C 0)) →
    d 0 1 x ∈ J • (⊤ : Submodule R (C 1)) → maximalIdeal R ≤ J)

include hd hneg hpos htors hx₀ hdx₀ hline huniv in
/-- In dimension `g` the complex is exact below degree `g`, and its cohomology in degree `g` is
the residue field. -/
theorem exact_and_top_of_ringKrullDim_eq [∀ i, Module.Finite R (C i)]
    (hdim : ringKrullDim R = g) :
    (∀ i j k, i + 1 = j → j + 1 = k → j < (g : ℤ) → ∀ z, d j k z = 0 →
      z ∈ LinearMap.range (d i j)) ∧
    ∀ i j, i + 1 = j → j = (g : ℤ) →
      Nonempty ((C j ⧸ LinearMap.range (d i j)) ≃ₗ[R] ResidueField R) := by
  obtain ⟨-, -, rs, hrs, hmem, hlen⟩ := IsRegularLocalRing.isCohenMacaulayLocalRing R
  have hlen' : rs.length = g := by exact_mod_cast hlen.trans hdim
  have hmem' : ∀ r ∈ rs, r ∈ maximalIdeal R := fun r hr => (mem_maximalIdeal r).2 (hmem r hr)
  refine ⟨fun i j k hij hjk hj => exact_of_lt_length d hd hneg htors hrs.toIsWeaklyRegular hmem'
    i j k hij hjk (by omega), fun i j hij hj => ?_⟩
  exact quotient_top_equiv_residueField d hd hneg hpos htors hrs.toIsWeaklyRegular hmem' hx₀ hdx₀
    hline huniv hlen' hij hj

end CochainFamily
