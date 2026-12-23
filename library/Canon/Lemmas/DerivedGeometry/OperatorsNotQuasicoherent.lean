import Canon.Lemmas.DerivedGeometry.AffineDerivationOperator
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.AlgebraicGeometry.Properties

/-!
# A scheme whose differential operators are not quasi-coherent

The affine line is given nilpotent functions at the origin. Each is killed by a power of the
coordinate, but no power kills them all. The vector field that scales them vanishes off the origin,
and no power of the coordinate kills it, so differential operators do not localise as a
quasi-coherent sheaf does. The scheme is not noetherian.

## Main results

* `Internal.restrictOperators_thickScaling`: the vector field vanishes off the origin.
* `Internal.mulOn_pow_mul_thickScaling_ne_zero`: no power of the coordinate kills it.

The names with `Internal` keep statements with large types out of the library suggestions that Lean
computes for each file.
-/

namespace DerivedGeometry.DifferentialOperatorSheafTests

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Polynomial

attribute [local instance] sectionsAlgebra

variable (k : Type u) [Field k]

/-- The finite sequences of polynomials whose `n`-th member is divisible by `X ^ n`. -/
def divisibleSequences : Submodule k[X] (ℕ →₀ k[X]) where
  carrier := {f | ∀ n, X ^ n ∣ f n}
  add_mem' hf hg n := dvd_add (hf n) (hg n)
  zero_mem' _ := dvd_zero _
  smul_mem' c _ hf n := (hf n).mul_left c

/-- The functions on the affine line with nilpotent functions `e n` at the origin, where `X ^ n` is
the least power of the coordinate that kills `e n`. -/
abbrev ThickLine : Type u :=
  TrivSqZeroExt k[X] ((ℕ →₀ k[X]) ⧸ divisibleSequences k)

/-- The coordinate of the thickened line. -/
def thickCoordinate : ThickLine k := TrivSqZeroExt.inl X

/-- The vector field that kills the polynomials and fixes the nilpotent functions. -/
def thickScaling : Derivation k (ThickLine k) (ThickLine k) :=
  Derivation.mk' (((TrivSqZeroExt.inrHom k[X] ((ℕ →₀ k[X]) ⧸ divisibleSequences k)).comp
    (TrivSqZeroExt.sndHom k[X] _)).restrictScalars k) fun a b => by
      ext <;> simp [mul_comm]

theorem thickScaling_apply (a : ThickLine k) :
    thickScaling k a = TrivSqZeroExt.inr a.snd :=
  rfl

variable {k} in
/-- Every nilpotent function is killed by a power of the coordinate. -/
theorem exists_pow_smul_eq_zero (m : (ℕ →₀ k[X]) ⧸ divisibleSequences k) :
    ∃ n : ℕ, (X ^ n : k[X]) • m = 0 := by
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ m
  refine ⟨f.support.sup id, (Submodule.Quotient.mk_eq_zero _).2 fun n => ?_⟩
  by_cases h : n ∈ f.support
  · exact (pow_dvd_pow X (Finset.le_sup (f := id) h)).mul_right (f n)
  · rw [Finsupp.smul_apply, Finsupp.notMem_support_iff.1 h, smul_zero]
    exact dvd_zero _

/-- The vector field vanishes where the coordinate does not. -/
theorem Internal.restrictOperators_thickScaling {U : (specOver k (ThickLine k)).left.Opens}
    (hU : U ≤ PrimeSpectrum.basicOpen (thickCoordinate k)) :
    restrictOperators (specOver k (ThickLine k)) le_top (derivationOperator (thickScaling k)) =
      (0 : differentialOperatorsOn (specOver k (ThickLine k)) U) := by
  refine Subtype.ext (funext fun V => LinearMap.ext fun f => germ_injective fun x => ?_)
  change localDerivation (thickScaling k) (germ f x) = 0
  induction germ f x using LocalizedModule.induction_on with | _ a s => ?_
  rw [localDerivation_mk]
  obtain ⟨n, hn⟩ := exists_pow_smul_eq_zero
    ((s : ThickLine k) * thickScaling k a - a * thickScaling k s).snd
  have := x.1.isPrime
  have hx : thickCoordinate k ∈ x.1.asIdeal.primeCompl := hU (V.2 x.2)
  refine (LocalizedModule.mk_eq.2 ⟨⟨_, pow_mem hx n⟩, ?_⟩).trans (LocalizedModule.zero_mk 1)
  simp only [Submonoid.smul_def, smul_eq_mul, Submonoid.coe_one, one_mul, mul_zero]
  rw [thickCoordinate, TrivSqZeroExt.inl_pow]
  ext
  · simp [thickScaling_apply]
  · simpa [thickScaling_apply] using hn

/-- No power of the coordinate kills the values of the vector field. -/
theorem exists_pow_mul_thickScaling_ne_zero (n : ℕ) :
    ∃ a : ThickLine k, thickCoordinate k ^ n * thickScaling k a ≠ 0 := by
  refine ⟨TrivSqZeroExt.inr (Submodule.Quotient.mk (Finsupp.single (n + 1) 1)), fun h => ?_⟩
  rw [thickCoordinate, thickScaling_apply, TrivSqZeroExt.snd_inr, TrivSqZeroExt.inl_pow,
    TrivSqZeroExt.inl_mul_inr, ← TrivSqZeroExt.inr_zero, TrivSqZeroExt.inr_injective.eq_iff,
    ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at h
  have := h (n + 1)
  rw [Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one] at this
  exact absurd ((pow_dvd_pow_iff X_ne_zero not_isUnit_X).1 this) (Nat.not_succ_le_self n)

/-- No power of the coordinate kills the vector field. -/
theorem Internal.mulOn_pow_mul_thickScaling_ne_zero (n : ℕ) :
    mulOn (specOver k (ThickLine k)) ⊤ ((Scheme.ΓSpecIso (CommRingCat.of (ThickLine k))).inv.hom
      (thickCoordinate k) ^ n) * derivationOperator (thickScaling k) ≠ 0 := by
  intro h
  obtain ⟨a, ha⟩ := exists_pow_mul_thickScaling_ne_zero k n
  let e := (Scheme.ΓSpecIso (CommRingCat.of (ThickLine k))).symm.commRingCatIsoToRingEquiv
  have h₁ : e (thickCoordinate k) ^ n * e (thickScaling k a) = 0 :=
    ((congrArg₂ (· * ·) (restrictSections_self _ ⊤ _)
      (derivationOperator_apply (thickScaling k) a)).symm.trans
      (congrArg (fun P : differentialOperatorsOn (specOver k (ThickLine k)) ⊤ =>
        P.1 ⟨⊤, le_rfl⟩ (e a)) h))
  exact ha (e.injective ((map_mul e _ _).trans ((congrArg (· * _) (map_pow e _ n)).trans
    (h₁.trans (map_zero e).symm))))

end

end DerivedGeometry.DifferentialOperatorSheafTests
