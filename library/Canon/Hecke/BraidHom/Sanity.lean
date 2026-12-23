import Canon.Hecke.BraidHom
import Canon.Hecke.Tower
import Canon.Braid.Stabilisation
import Canon.Braid.ExponentSum
import Canon.Lemmas.Braid.ExponentSum
import Canon.Lemmas.Hecke.LimitLift
import Canon.Lemmas.Homfly.BraidQuot
import Canon.Lemmas.Hecke.IsOcneanuTrace
import Canon.Hecke.IsOcneanuTrace.Sanity
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Module
import Mathlib.Data.Complex.Basic

/-!
# Tests for the homomorphism from the braid group to the Hecke algebra

Values of `HeckeAlgebraB.braidHom` on generators and their inverses, the properties that single
it out (uniqueness, compatibility with the two towers, the skein relation, the image spans the
algebra), the Hecke algebra as the quotient of the group algebra of the braid group with the
homomorphism as the quotient map, its composite with the characters of the Hecke algebra,
examples of braids with trivial and with non-trivial image, and values in the normalisations
`a = Q - Q⁻¹`, `b = 1` (with the images of all powers of the generator on two strands, and an
element on three strands that absorbs every crossing) and `a = v⁻² - 1`, `b = v⁻²`.
-/

namespace HeckeAlgebraB.Sanity.BraidHom

open Braid Braid.BraidGroup

section General

variable {R : Type*} [CommRing R] (a b : R) [Invertible b] {n : ℕ}

/-- The homomorphism sends each Artin generator to the generator with the same index. -/
theorem apply_σ (i : Fin (n - 1)) : braidHom a b n (σ i) = T a b i := by
  simp only [braidHom, braidUnitHom, MonoidHom.comp_apply, Braid.BraidGroup.lift_σ]
  rfl

/-- The inverse of an Artin generator goes to `⅟b • (T i - a • 1)`. -/
theorem apply_σ_inv (i : Fin (n - 1)) :
    braidHom a b n (σ i)⁻¹ = ⅟b • (T a b i - a • (1 : HeckeAlgebraB R a b n)) := by
  simp only [braidHom, braidUnitHom, MonoidHom.comp_apply, map_inv, Braid.BraidGroup.lift_σ]
  rfl

/-- The unit-valued homomorphism has the same values. -/
theorem coe_braidUnitHom (β : BraidGroup n) :
    ((braidUnitHom a b n β : (HeckeAlgebraB R a b n)ˣ) : HeckeAlgebraB R a b n) =
      braidHom a b n β :=
  rfl

/-- The inverse of the unit `T i`. -/
theorem coe_unitT_inv (i : Fin (n - 1)) :
    (((unitT a b n i)⁻¹ : (HeckeAlgebraB R a b n)ˣ) : HeckeAlgebraB R a b n) =
      ⅟b • (T a b i - a • (1 : HeckeAlgebraB R a b n)) :=
  rfl

/-- The image of the inverse of a braid is a two-sided inverse of its image. -/
theorem apply_mul_apply_inv (β : BraidGroup n) :
    braidHom a b n β * braidHom a b n β⁻¹ = 1 ∧ braidHom a b n β⁻¹ * braidHom a b n β = 1 := by
  rw [← map_mul, ← map_mul, mul_inv_cancel, inv_mul_cancel, map_one]
  exact ⟨rfl, rfl⟩

/-- Every value is a unit of the Hecke algebra. -/
theorem isUnit_apply (β : BraidGroup n) : IsUnit (braidHom a b n β) :=
  ⟨braidUnitHom a b n β, rfl⟩

/-- The homomorphism is the only one that sends each `σ i` to `T i`. -/
theorem eq_of_map_σ (φ : BraidGroup n →* HeckeAlgebraB R a b n)
    (h : ∀ i, φ (σ i) = T a b i) : φ = braidHom a b n :=
  monoidHom_ext fun i => by rw [h i, apply_σ]

/-- The quadratic relation in skein form: replacing a crossing `σ i` of a braid by its inverse
and by no crossing gives three braids whose images are linearly related. -/
theorem apply_skein (x y : BraidGroup n) (i : Fin (n - 1)) :
    braidHom a b n (x * σ i * y) =
      a • braidHom a b n (x * y) + b • braidHom a b n (x * (σ i)⁻¹ * y) := by
  simp only [map_mul, apply_σ, apply_σ_inv, mul_smul_comm, smul_mul_assoc, smul_smul,
    mul_invOf_self, one_smul, mul_sub, sub_mul, mul_one]
  abel

/-- For `b = 1` the images of a generator and of its inverse differ by the scalar `a`. -/
theorem apply_σ_sub_apply_σ_inv (a : R) [Invertible (1 : R)] (i : Fin (n - 1)) :
    braidHom a 1 n (σ i) - braidHom a 1 n (σ i)⁻¹ = a • (1 : HeckeAlgebraB R a 1 n) := by
  rw [apply_σ, apply_σ_inv, invOf_one, one_smul, sub_sub_cancel]

/-- The homomorphisms commute with the inclusions of the two towers. -/
theorem incl_apply (β : BraidGroup n) :
    incl a b (Nat.le_succ n) (braidHom a b n β) = braidHom a b (n + 1) (inclSucc n β) := by
  have h : (incl a b (Nat.le_succ n)).toMonoidHom.comp (braidHom a b n) =
      (braidHom a b (n + 1)).comp (inclSucc n) :=
    monoidHom_ext fun i => by
      simp only [MonoidHom.comp_apply, apply_σ, inclSucc, Braid.BraidGroup.lift_σ]
      show incl a b (Nat.le_succ n) (T a b i) = _
      simp only [incl, lift_T]
      rfl
  exact congrArg (fun f : BraidGroup n →* HeckeAlgebraB R a b (n + 1) => f β) h

/-- The images of the braids span the Hecke algebra. -/
theorem span_range : Submodule.span R (Set.range (braidHom a b n)) = ⊤ := by
  have h1 : Submodule.span R (Set.range (braidHom a b n)) =
      Subalgebra.toSubmodule (Algebra.adjoin R (Set.range (braidHom a b n))) := by
    rw [Algebra.adjoin_eq_span, ← MonoidHom.coe_mrange, Submonoid.closure_eq]
  have h2 : Algebra.adjoin R (Set.range (braidHom a b n)) = ⊤ := by
    apply top_le_iff.mp
    rw [← adjoin_range_T a b]
    apply Algebra.adjoin_mono
    rintro _ ⟨i, rfl⟩
    exact ⟨σ i, apply_σ a b i⟩
  rw [h1, h2, Algebra.top_toSubmodule]

/-- The composite with the character of a root `r` of `r * r = a * r + b`, which sends every
generator to `r`, is the power of `r` whose exponent is the exponent sum of the braid. -/
theorem character_apply (r : R) (hr : r * r = a * r + b) (β : BraidGroup n) (u : Rˣ)
    (hu : (u : R) = r) :
    character a b r hr n (braidHom a b n β) =
      ((u ^ Multiplicative.toAdd (exponentSum n β) : Rˣ) : R) := by
  have h : (Units.map (character a b r hr n).toMonoidHom).comp (braidUnitHom a b n) =
      (zpowersHom Rˣ u).comp (exponentSum n) :=
    Braid.BraidGroup.hom_ext fun i => Units.ext (by
      rw [MonoidHom.comp_apply, MonoidHom.comp_apply, exponentSum_σ, zpowersHom_apply,
        Units.coe_map]
      show character a b r hr n (braidHom a b n (σ i)) = _
      rw [apply_σ, character_T, ← hu]
      simp)
  have h' := congrArg (fun f : BraidGroup n →* Rˣ => ((f β : Rˣ) : R)) h
  rw [← coe_braidUnitHom]
  simpa using h'

end General

section GroupAlgebra

variable {R : Type*} [CommRing R] (a : R) (n : ℕ)

/-- The relations `σ i = (σ i)⁻¹ + a` on the group algebra of the braid group on `n` strands, one
for each Artin generator. -/
inductive SkeinRel : MonoidAlgebra R (BraidGroup n) → MonoidAlgebra R (BraidGroup n) → Prop
  | skein (i : Fin (n - 1)) : SkeinRel (MonoidAlgebra.of R (BraidGroup n) (σ i))
      (MonoidAlgebra.of R (BraidGroup n) (σ i)⁻¹ + algebraMap R _ a)

/-- The Hecke algebra with `b = 1` is the quotient of the group algebra of the braid group by the
relations `σ i - (σ i)⁻¹ = a`, and the homomorphism from the braid group is the inclusion of the
group in its group algebra followed by the quotient map. -/
theorem exists_algEquiv_ringQuot_skeinRel [Invertible (1 : R)] :
    ∃ e : HeckeAlgebraB R a 1 n ≃ₐ[R] RingQuot (SkeinRel a n),
      ∀ β : BraidGroup n, e (braidHom a 1 n β) =
        RingQuot.mkAlgHom R (SkeinRel a n) (MonoidAlgebra.of R (BraidGroup n) β) := by
  set π := RingQuot.mkAlgHom R (SkeinRel a n) with hπ
  -- the images of the generators in the quotient
  let s : Fin (n - 1) → RingQuot (SkeinRel a n) := fun i => π (MonoidAlgebra.of R _ (σ i))
  have hs : ∀ β γ : BraidGroup n, π (MonoidAlgebra.of R _ (β * γ)) =
      π (MonoidAlgebra.of R _ β) * π (MonoidAlgebra.of R _ γ) := fun β γ => by
    rw [map_mul, map_mul]
  have hrel : ∀ i, s i = π (MonoidAlgebra.of R _ (σ i)⁻¹) + algebraMap R _ a := fun i => by
    have h := RingQuot.mkAlgHom_rel R (SkeinRel.skein (a := a) i)
    rw [map_add, AlgHom.commutes] at h
    exact h
  have hinv : ∀ i, s i * π (MonoidAlgebra.of R _ (σ i)⁻¹) = 1 := fun i => by
    rw [← hs, mul_inv_cancel]
    exact map_one _
  have hq : ∀ i, s i * s i = a • s i + algebraMap R _ 1 := fun i => by
    have h : s i * s i = s i * (π (MonoidAlgebra.of R _ (σ i)⁻¹) + algebraMap R _ a) :=
      congrArg (s i * ·) (hrel i)
    rw [h, mul_add, hinv, ← Algebra.commutes, ← Algebra.smul_def, map_one, add_comm]
  have hb : ∀ i j : Fin (n - 1), j.val = Nat.succ i.val → s i * s j * s i = s j * s i * s j :=
    fun i j h => by
      have e := congrArg (fun β => π (MonoidAlgebra.of R _ β)) (σ_braid (i := i) (j := j) h.symm)
      simpa only [hs] using e
  have hc : ∀ i j : Fin (n - 1), i.val + 2 ≤ j.val → s i * s j = s j * s i := fun i j h => by
    have e := congrArg (fun β => π (MonoidAlgebra.of R _ β)) (σ_comm (i := i) (j := j) h)
    simpa only [hs] using e
  -- the two maps
  let φ : HeckeAlgebraB R a 1 n →ₐ[R] RingQuot (SkeinRel a n) := lift a 1 s hq hb hc
  let ψ : RingQuot (SkeinRel a n) →ₐ[R] HeckeAlgebraB R a 1 n :=
    RingQuot.liftAlgHom R ⟨MonoidAlgebra.lift R _ (BraidGroup n) (braidHom a 1 n), by
      rintro _ _ ⟨i⟩
      rw [map_add, AlgHom.commutes, MonoidAlgebra.lift_of, MonoidAlgebra.lift_of,
        Algebra.algebraMap_eq_smul_one, ← apply_σ_sub_apply_σ_inv a i, add_sub_cancel]⟩
  have hφ : ∀ β : BraidGroup n, φ (braidHom a 1 n β) = π (MonoidAlgebra.of R _ β) := by
    have h : φ.toMonoidHom.comp (braidHom a 1 n) =
        π.toMonoidHom.comp (MonoidAlgebra.of R (BraidGroup n)) :=
      monoidHom_ext fun i => by
        show φ (braidHom a 1 n (σ i)) = π (MonoidAlgebra.of R _ (σ i))
        rw [apply_σ]
        exact lift_T a 1 s hq hb hc i
    exact fun β => congrArg (fun f : BraidGroup n →* RingQuot (SkeinRel a n) => f β) h
  have hψφ : ψ.comp φ = AlgHom.id R _ := by
    apply algHom_ext
    intro i
    show ψ (φ (T a 1 i)) = T a 1 i
    rw [← apply_σ a 1 i, hφ]
    show RingQuot.liftAlgHom R _ (RingQuot.mkAlgHom R (SkeinRel a n) _) = _
    rw [RingQuot.liftAlgHom_mkAlgHom_apply, MonoidAlgebra.lift_of]
  have hφψ : φ.comp ψ = AlgHom.id R _ := by
    apply RingQuot.ringQuot_ext'
    refine MonoidAlgebra.algHom_ext (fun β => ?_) (Subsingleton.elim _ _)
    show φ (ψ (RingQuot.mkAlgHom R (SkeinRel a n) (MonoidAlgebra.of R _ β))) =
      RingQuot.mkAlgHom R (SkeinRel a n) (MonoidAlgebra.of R _ β)
    show φ (RingQuot.liftAlgHom R _ (RingQuot.mkAlgHom R (SkeinRel a n) _)) = _
    rw [RingQuot.liftAlgHom_mkAlgHom_apply, MonoidAlgebra.lift_of, hφ]
  exact ⟨AlgEquiv.ofAlgHom φ ψ hφψ hψφ, hφ⟩

end GroupAlgebra

section Values

variable {n : ℕ}

/-- In the normalisation `a = t - 1`, `b = t`, the inverse of a generator goes to
`⅟t • T i + (⅟t - 1) • 1`. -/
theorem apply_σ_inv_of_sub_one {R : Type*} [CommRing R] (t : R) [Invertible t]
    (i : Fin (n - 1)) :
    braidHom (t - 1) t n (σ i)⁻¹ =
      ⅟t • T (t - 1) t i + (⅟t - 1) • (1 : HeckeAlgebraB R (t - 1) t n) := by
  have h : ⅟t - 1 + ⅟t * (t - 1) = 0 := by
    rw [mul_sub, invOf_mul_self, mul_one]
    ring
  rw [apply_σ_inv, smul_sub, smul_smul, sub_eq_iff_eq_add, add_assoc, ← add_smul, h, zero_smul,
    add_zero]

/-- The same value over a field, where the inverse of `t` is `t⁻¹`. -/
theorem apply_σ_inv_of_field {k : Type*} [Field k] (t : k) [Invertible t] (i : Fin (n - 1)) :
    braidHom (t - 1) t n (σ i)⁻¹ =
      t⁻¹ • T (t - 1) t i + (t⁻¹ - 1) • (1 : HeckeAlgebraB k (t - 1) t n) := by
  rw [← invOf_eq_inv]
  exact apply_σ_inv_of_sub_one t i

/-- Over the complex numbers, in the normalisation `a = t - 1`, `b = t` with `t ≠ 0`: the values
on a generator and on its inverse. -/
theorem apply_σ_complex (t : ℂ) [Invertible t] (i : Fin (n - 1)) :
    braidHom (t - 1) t n (σ i) = T (t - 1) t i ∧
      braidHom (t - 1) t n (σ i)⁻¹ =
        t⁻¹ • T (t - 1) t i + (t⁻¹ - 1) • (1 : HeckeAlgebraB ℂ (t - 1) t n) :=
  ⟨apply_σ _ _ i, apply_σ_inv_of_field t i⟩

/-- The image of the three-strand braid `σ₀ σ₁⁻¹ σ₀ σ₁⁻¹`, whose closure is the figure-eight
knot, in the normalisation `a = t - 1`, `b = t`. -/
theorem apply_figure_eight {k : Type*} [Field k] (t : k) [Invertible t] :
    braidHom (t - 1) t 3 (σ 0 * (σ 1)⁻¹ * σ 0 * (σ 1)⁻¹) =
      T (t - 1) t 0 * (t⁻¹ • T (t - 1) t 1 + (t⁻¹ - 1) • (1 : HeckeAlgebraB k (t - 1) t 3)) *
        T (t - 1) t 0 * (t⁻¹ • T (t - 1) t 1 + (t⁻¹ - 1) • (1 : HeckeAlgebraB k (t - 1) t 3)) := by
  rw [map_mul, map_mul, map_mul, apply_σ, apply_σ_inv_of_field]

/-- The image of the two-strand braid `σ₀ ^ 3`, whose closure is a trefoil. -/
theorem apply_σ_pow_three {R : Type*} [CommRing R] (a b : R) [Invertible b] :
    braidHom a b 2 (σ 0 ^ 3) = (a * a + b) • T a b 0 + (a * b) • (1 : HeckeAlgebraB R a b 2) := by
  have h := T_mul_self a b (n := 2) 0
  rw [map_pow, apply_σ, pow_succ, pow_two, h, add_mul, smul_mul_assoc, h,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_add, smul_smul, smul_smul]
  module

/-- For `a = 0` and `b = 1` the square of every generator has trivial image: the homomorphism
factors through the symmetric group. -/
theorem apply_σ_mul_self_of_zero_one {R : Type*} [CommRing R] [Invertible (1 : R)]
    (i : Fin (n - 1)) : braidHom (0 : R) 1 n (σ i * σ i) = 1 := by
  rw [map_mul, apply_σ, T_mul_self, zero_smul, zero_add, map_one]

/-- For `a = 0` and `b = 4` over the rationals the square of the generator of the braid group on
two strands does not have trivial image. -/
theorem apply_σ_mul_self_ne_one [Invertible (4 : ℚ)] :
    braidHom (0 : ℚ) 4 2 (σ 0 * σ 0) ≠ 1 := by
  intro h
  have h2 := congrArg (character (0 : ℚ) 4 2 (by norm_num) 2) h
  rw [map_mul, apply_σ, map_mul, character_T, map_one] at h2
  norm_num at h2

/-- A generator and its inverse have different images in an example: the homomorphism is not the
one that sends each `σ i` to the inverse of `T i`. -/
theorem apply_σ_ne_apply_σ_inv [Invertible (4 : ℚ)] :
    braidHom (0 : ℚ) 4 2 (σ 0) ≠ braidHom (0 : ℚ) 4 2 (σ 0)⁻¹ := by
  intro h
  have h2 := congrArg (character (0 : ℚ) 4 2 (by norm_num) 2) h
  rw [apply_σ, apply_σ_inv, character_T, map_smul, map_sub, character_T, map_smul, map_one] at h2
  rw [invOf_eq_inv] at h2
  norm_num at h2

end Values

section UnitParameter

variable {R : Type*} [CommRing R] [Invertible (1 : R)] (Q : Rˣ)

/-- In the normalisation `a = Q - Q⁻¹`, `b = 1` on two strands, write `x` and `x⁻¹` for the
images of the generator and of its inverse.  The element `k = Q x⁻¹ - Q⁻¹ x` is the one with
`x = -Q k + Q² x⁻¹`. -/
theorem apply_σ_eq_of_unit :
    braidHom ((Q : R) - (↑Q⁻¹ : R)) 1 2 (σ 0) =
      -(Q : R) • ((Q : R) • braidHom ((Q : R) - (↑Q⁻¹ : R)) 1 2 (σ 0)⁻¹ -
          (↑Q⁻¹ : R) • braidHom ((Q : R) - (↑Q⁻¹ : R)) 1 2 (σ 0)) +
        (Q : R) ^ 2 • braidHom ((Q : R) - (↑Q⁻¹ : R)) 1 2 (σ 0)⁻¹ := by
  have hQ : (Q : R) * (↑Q⁻¹ : R) = 1 := Units.mul_inv Q
  rw [smul_sub, smul_smul, smul_smul, neg_mul, neg_mul, hQ]
  module

/-- With the same notation, `x² = k + Q²`: the image of the square of the generator. -/
theorem apply_σ_pow_two_of_unit :
    braidHom ((Q : R) - (↑Q⁻¹ : R)) 1 2 (σ 0 ^ 2) =
      ((Q : R) • braidHom ((Q : R) - (↑Q⁻¹ : R)) 1 2 (σ 0)⁻¹ -
          (↑Q⁻¹ : R) • braidHom ((Q : R) - (↑Q⁻¹ : R)) 1 2 (σ 0)) + (Q : R) ^ 2 • 1 := by
  have h : (Q : R) * ((Q : R) - (↑Q⁻¹ : R)) = (Q : R) ^ 2 - 1 := by
    rw [mul_sub, Units.mul_inv, pow_two]
  rw [pow_two, map_mul, apply_σ_inv, invOf_one, one_smul, apply_σ, T_mul_self, map_one, smul_sub,
    smul_smul, h]
  module

/-- With the same notation, `x³ = -Q⁻¹ k + Q² x`: the image of the braid `σ₀ ^ 3`, whose closure
is a trefoil. -/
theorem apply_σ_pow_three_of_unit :
    braidHom ((Q : R) - (↑Q⁻¹ : R)) 1 2 (σ 0 ^ 3) =
      -(↑Q⁻¹ : R) • ((Q : R) • braidHom ((Q : R) - (↑Q⁻¹ : R)) 1 2 (σ 0)⁻¹ -
          (↑Q⁻¹ : R) • braidHom ((Q : R) - (↑Q⁻¹ : R)) 1 2 (σ 0)) +
        (Q : R) ^ 2 • braidHom ((Q : R) - (↑Q⁻¹ : R)) 1 2 (σ 0) := by
  have hQ : (↑Q⁻¹ : R) * (Q : R) = 1 := Units.inv_mul Q
  have h2 : ((Q : R) - (↑Q⁻¹ : R)) * ((Q : R) - (↑Q⁻¹ : R)) =
      (Q : R) ^ 2 + (↑Q⁻¹ : R) ^ 2 - 2 := by
    linear_combination (-2 : R) * hQ
  have hT : ((↑Q⁻¹ : R) * (Q : R)) • T ((Q : R) - (↑Q⁻¹ : R)) 1 (0 : Fin (2 - 1)) =
      T ((Q : R) - (↑Q⁻¹ : R)) 1 0 := by rw [hQ, one_smul]
  have h1 : ((↑Q⁻¹ : R) * (Q : R)) • (1 : HeckeAlgebraB R ((Q : R) - (↑Q⁻¹ : R)) 1 2) = 1 := by
    rw [hQ, one_smul]
  rw [apply_σ_pow_three, apply_σ_inv, invOf_one, one_smul, apply_σ, h2]
  linear_combination (norm := module) hT - ((Q : R) - (↑Q⁻¹ : R)) • h1

/-- With the same notation, `k x = -Q⁻¹ k` and `k x⁻¹ = -Q k`: the element `k` absorbs the images
of the generator and of its inverse. -/
theorem sub_mul_apply_σ_of_unit :
    ((Q : R) • braidHom ((Q : R) - (↑Q⁻¹ : R)) 1 2 (σ 0)⁻¹ -
          (↑Q⁻¹ : R) • braidHom ((Q : R) - (↑Q⁻¹ : R)) 1 2 (σ 0)) *
        braidHom ((Q : R) - (↑Q⁻¹ : R)) 1 2 (σ 0) =
      -(↑Q⁻¹ : R) • ((Q : R) • braidHom ((Q : R) - (↑Q⁻¹ : R)) 1 2 (σ 0)⁻¹ -
          (↑Q⁻¹ : R) • braidHom ((Q : R) - (↑Q⁻¹ : R)) 1 2 (σ 0)) ∧
    ((Q : R) • braidHom ((Q : R) - (↑Q⁻¹ : R)) 1 2 (σ 0)⁻¹ -
          (↑Q⁻¹ : R) • braidHom ((Q : R) - (↑Q⁻¹ : R)) 1 2 (σ 0)) *
        braidHom ((Q : R) - (↑Q⁻¹ : R)) 1 2 (σ 0)⁻¹ =
      -(Q : R) • ((Q : R) • braidHom ((Q : R) - (↑Q⁻¹ : R)) 1 2 (σ 0)⁻¹ -
          (↑Q⁻¹ : R) • braidHom ((Q : R) - (↑Q⁻¹ : R)) 1 2 (σ 0)) := by
  have hQ : (↑Q⁻¹ : R) * (Q : R) = 1 := Units.inv_mul Q
  have h1 : ((↑Q⁻¹ : R) * (Q : R)) • (1 : HeckeAlgebraB R ((Q : R) - (↑Q⁻¹ : R)) 1 2) = 1 := by
    rw [hQ, one_smul]
  have hTT := T_mul_self ((Q : R) - (↑Q⁻¹ : R)) 1 (n := 2) 0
  rw [map_one] at hTT
  rw [apply_σ_inv, invOf_one, one_smul, apply_σ]
  constructor
  · simp only [sub_mul, smul_mul_assoc, one_mul, hTT]
    linear_combination (norm := module) -((Q : R) - (↑Q⁻¹ : R)) • h1
  · simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_one, one_mul, hTT]
    linear_combination (norm := module) -((Q : R) - (↑Q⁻¹ : R)) • h1

/-- In the same normalisation on three strands, let `k₂` be the image of `σ₀ ^ 2` minus `Q²`, and
let `k₃ = k₂ y - Q² k₂`, where `y` is the image of the braid `σ₁ σ₀ σ₀ σ₁`, in which the last
strand goes once around the other two.  Then `k₃` absorbs the image `s` of each of the two
generators, and the image of its inverse, on both sides: `k₃ s = -Q⁻¹ k₃ = s k₃` and
`k₃ s⁻¹ = -Q k₃ = s⁻¹ k₃`. -/
theorem mul_apply_σ_three_of_unit (k₂ k₃ : HeckeAlgebraB R ((Q : R) - (↑Q⁻¹ : R)) 1 3)
    (h₂ : k₂ = braidHom ((Q : R) - (↑Q⁻¹ : R)) 1 3 (σ 0 ^ 2) - (Q : R) ^ 2 • 1)
    (h₃ : k₃ = k₂ * braidHom ((Q : R) - (↑Q⁻¹ : R)) 1 3 (σ 1 * σ 0 * σ 0 * σ 1) -
      (Q : R) ^ 2 • k₂)
    (i : Fin (3 - 1)) :
    (k₃ * braidHom ((Q : R) - (↑Q⁻¹ : R)) 1 3 (σ i) = -(↑Q⁻¹ : R) • k₃ ∧
      braidHom ((Q : R) - (↑Q⁻¹ : R)) 1 3 (σ i) * k₃ = -(↑Q⁻¹ : R) • k₃) ∧
    (k₃ * braidHom ((Q : R) - (↑Q⁻¹ : R)) 1 3 (σ i)⁻¹ = -(Q : R) • k₃ ∧
      braidHom ((Q : R) - (↑Q⁻¹ : R)) 1 3 (σ i)⁻¹ * k₃ = -(Q : R) • k₃) := by
  have hQ : (Q : R) * (↑Q⁻¹ : R) = 1 := Units.mul_inv Q
  have hxx := T_mul_self ((Q : R) - (↑Q⁻¹ : R)) 1 (n := 3) 0
  have hyy := T_mul_self ((Q : R) - (↑Q⁻¹ : R)) 1 (n := 3) 1
  have hb := T_braid ((Q : R) - (↑Q⁻¹ : R)) 1 (n := 3) 0 1 rfl
  rw [map_one] at hxx hyy
  rw [map_pow, apply_σ, pow_two] at h₂
  rw [map_mul, map_mul, map_mul, apply_σ, apply_σ] at h₃
  have hi : braidHom ((Q : R) - (↑Q⁻¹ : R)) 1 3 (σ i) = T ((Q : R) - (↑Q⁻¹ : R)) 1 0 ∨
      braidHom ((Q : R) - (↑Q⁻¹ : R)) 1 3 (σ i) = T ((Q : R) - (↑Q⁻¹ : R)) 1 1 := by
    rw [apply_σ]
    match i with
    | ⟨0, _⟩ => exact Or.inl rfl
    | ⟨1, _⟩ => exact Or.inr rfl
  rw [apply_σ_inv, invOf_one, one_smul, ← apply_σ]
  generalize braidHom ((Q : R) - (↑Q⁻¹ : R)) 1 3 (σ i) = z at hi ⊢
  generalize T ((Q : R) - (↑Q⁻¹ : R)) 1 (n := 3) 0 = x at *
  generalize T ((Q : R) - (↑Q⁻¹ : R)) 1 (n := 3) 1 = y at *
  generalize (Q : R) = q at *
  generalize (↑Q⁻¹ : R) = p at *
  have h1 : (q * p) • (1 : HeckeAlgebraB R (q - p) 1 3) = 1 := by rw [hQ, one_smul]
  have hyy' : ∀ t, y * (y * t) = (q - p) • (y * t) + t := fun t => by
    rw [← mul_assoc, hyy, add_mul, smul_mul_assoc, one_mul]
  have hb1 : x * (y * x) = y * (x * y) := by rw [← mul_assoc, hb, mul_assoc]
  have hb' : ∀ t, x * (y * (x * t)) = y * (x * (y * t)) := fun t => by
    rw [← mul_assoc, ← mul_assoc, hb, mul_assoc, mul_assoc]
  -- `k₂ = (q - p) u` and `k₃ = (q - p)² u w` for `u = x - q` and `w = y x y + y - q`
  obtain ⟨u, hu⟩ : ∃ u, u = x - q • (1 : HeckeAlgebraB R (q - p) 1 3) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = y * x * y + y - q • (1 : HeckeAlgebraB R (q - p) 1 3) := ⟨_, rfl⟩
  have hk₃ : k₃ = ((q - p) * (q - p)) • (u * w) := by
    have hk₂ : k₂ = (q - p) • u := by
      rw [h₂, hxx, hu]
      linear_combination (norm := module) -h1
    have hJ : y * x * x * y - q ^ 2 • 1 = (q - p) • w := by
      have e : y * x * x * y = y * (x * x) * y := by simp only [mul_assoc]
      rw [e, hxx, hw, mul_add, add_mul, mul_one, hyy, mul_smul_comm, smul_mul_assoc]
      linear_combination (norm := module) -h1
    rw [h₃, ← smul_mul_smul_comm, ← hk₂, ← hJ, mul_sub, mul_smul_comm, mul_one]
  -- `u` is an eigenvector of `x` on both sides, and `q x + 1` kills it
  have hux : u * x = -p • u := by
    rw [hu, sub_mul, hxx, smul_mul_assoc, one_mul]
    linear_combination (norm := module) -h1
  have hxu : x * u = -p • u := by
    rw [hu, mul_sub, hxx, mul_smul_comm, mul_one]
    linear_combination (norm := module) -h1
  have hu0 : u * (q • x + 1) = 0 := by
    rw [mul_add, mul_smul_comm, hux, mul_one, smul_smul, mul_neg, hQ, neg_smul, one_smul,
      neg_add_cancel]
  have h0u : (q • x + 1) * u = 0 := by
    rw [add_mul, smul_mul_assoc, hxu, one_mul, smul_smul, mul_neg, hQ, neg_smul, one_smul,
      neg_add_cancel]
  -- `w` commutes with `x`, and `w y`, `y w` are `-p w` up to a multiple of `q x + 1`
  have hxw : x * w = w * x := by
    rw [hw]
    simp only [mul_assoc, mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc,
      mul_one, one_mul, hb', hb1, hyy, hyy']
    module
  have huw : u * w = w * u := by
    rw [hu, sub_mul, mul_sub, hxw, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  have hwy : w * y = (q • x + 1) * (y * x) - p • w := by
    rw [hw]
    simp only [mul_assoc, mul_add, add_mul, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one,
      one_mul, hb1, hyy]
    linear_combination (norm := module) -h1
  have hyw : y * w = x * y * (q • x + 1) - p • w := by
    rw [hw]
    simp only [mul_assoc, mul_add, mul_sub, mul_smul_comm, mul_one, hb1, hyy, hyy']
    linear_combination (norm := module) -h1
  have huwz : u * w * z = -p • (u * w) ∧ z * (u * w) = -p • (u * w) := by
    rcases hi with rfl | rfl
    · constructor
      · rw [mul_assoc, ← hxw, ← mul_assoc, hux, smul_mul_assoc]
      · rw [← mul_assoc, hxu, smul_mul_assoc]
    · constructor
      · rw [mul_assoc, hwy, mul_sub, ← mul_assoc, hu0, zero_mul, zero_sub, mul_smul_comm,
          neg_smul]
      · rw [huw, ← mul_assoc, hyw, sub_mul, mul_assoc, h0u, mul_zero, zero_sub, smul_mul_assoc,
          neg_smul]
  have key : k₃ * z = -p • k₃ ∧ z * k₃ = -p • k₃ := by
    rw [hk₃, smul_mul_assoc, mul_smul_comm, huwz.1, huwz.2, smul_comm]
    exact ⟨rfl, rfl⟩
  refine ⟨key, ?_, ?_⟩
  · rw [mul_sub, key.1, mul_smul_comm, mul_one]
    module
  · rw [sub_mul, key.2, smul_mul_assoc, one_mul]
    module

omit [Invertible (1 : R)] in
/-- The sum `Q^{2(1-m)} + Q^{2(3-m)} + ⋯ + Q^{2(m-1)}` of `m` powers of `Q`, the exponents going
up in steps of four: the sum with `m + 1` terms is `Q⁻²` times the sum with `m` terms, plus
`Q^{2m}`. -/
theorem sum_range_zpow_succ (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), ((Q ^ (2 * (2 * (j : ℤ) + 1 - ((m + 1 : ℕ) : ℤ))) : Rˣ) : R) =
      (↑Q⁻¹ : R) ^ 2 * ∑ j ∈ Finset.range m, ((Q ^ (2 * (2 * (j : ℤ) + 1 - (m : ℤ))) : Rˣ) : R) +
        (Q : R) ^ (2 * m) := by
  rw [Finset.sum_range_succ, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, inv_zpow', ← zpow_add]
    congr 2
    push_cast
    ring
  · rw [← Units.val_pow_eq_pow_val, ← zpow_natCast]
    congr 2
    push_cast
    ring

/-- With the same notation, for every `m`:
`x^{2m} = (Q^{2(1-m)} + Q^{2(3-m)} + ⋯ + Q^{2(m-1)}) k + Q^{2m}` and
`x^{2m+1} = -Q⁻¹ (Q^{2(1-m)} + Q^{2(3-m)} + ⋯ + Q^{2(m-1)}) k + Q^{2m} x`, the sums having `m`
terms whose exponents go up in steps of four.  These are the images of the braids `σ₀ ^ (2m)` and
`σ₀ ^ (2m + 1)`, whose closures are the torus links of type `(2, 2m)` and the torus knots of type
`(2, 2m + 1)`. -/
theorem apply_σ_pow_of_unit (m : ℕ) :
    braidHom ((Q : R) - (↑Q⁻¹ : R)) 1 2 (σ 0 ^ (2 * m)) =
        (∑ j ∈ Finset.range m, ((Q ^ (2 * (2 * (j : ℤ) + 1 - (m : ℤ))) : Rˣ) : R)) •
            ((Q : R) • braidHom ((Q : R) - (↑Q⁻¹ : R)) 1 2 (σ 0)⁻¹ -
              (↑Q⁻¹ : R) • braidHom ((Q : R) - (↑Q⁻¹ : R)) 1 2 (σ 0)) +
          (Q : R) ^ (2 * m) • 1 ∧
      braidHom ((Q : R) - (↑Q⁻¹ : R)) 1 2 (σ 0 ^ (2 * m + 1)) =
        (-(↑Q⁻¹ : R) *
              ∑ j ∈ Finset.range m, ((Q ^ (2 * (2 * (j : ℤ) + 1 - (m : ℤ))) : Rˣ) : R)) •
            ((Q : R) • braidHom ((Q : R) - (↑Q⁻¹ : R)) 1 2 (σ 0)⁻¹ -
              (↑Q⁻¹ : R) • braidHom ((Q : R) - (↑Q⁻¹ : R)) 1 2 (σ 0)) +
          (Q : R) ^ (2 * m) • braidHom ((Q : R) - (↑Q⁻¹ : R)) 1 2 (σ 0) := by
  obtain ⟨hkx, hky⟩ := sub_mul_apply_σ_of_unit Q
  have hx2 := apply_σ_pow_two_of_unit Q
  set x := braidHom ((Q : R) - (↑Q⁻¹ : R)) 1 2 (σ 0) with hx
  set y := braidHom ((Q : R) - (↑Q⁻¹ : R)) 1 2 (σ 0)⁻¹ with hy
  set k := (Q : R) • y - (↑Q⁻¹ : R) • x with hk
  have hkk : k * k = (-(Q : R) ^ 2 + (↑Q⁻¹ : R) ^ 2) • k := by
    conv_lhs => rw [hk, mul_sub, mul_smul_comm, mul_smul_comm, ← hk, hky, hkx]
    module
  have hQ : (↑Q⁻¹ : R) * (Q : R) = 1 := Units.inv_mul Q
  have even : ∀ m : ℕ, braidHom ((Q : R) - (↑Q⁻¹ : R)) 1 2 (σ 0 ^ (2 * m)) =
      (∑ j ∈ Finset.range m, ((Q ^ (2 * (2 * (j : ℤ) + 1 - (m : ℤ))) : Rˣ) : R)) • k +
        (Q : R) ^ (2 * m) • 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [mul_add, mul_one, pow_add, map_mul, ih, hx2, sum_range_zpow_succ]
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hkk]
      have h1 : ((↑Q⁻¹ : R) * (Q : R)) • k = k := by rw [hQ, one_smul]
      linear_combination (norm := module) (0 : R) • h1
  refine ⟨even m, ?_⟩
  rw [pow_succ, map_mul, even m, ← hx, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul, hkx]
  module

/-- In the normalisation `a = Q - Q⁻¹`, `b = 1` there is a one-dimensional representation of the
Hecke algebra in which the image of every generator acts by `-Q⁻¹`, so that the image of a braid
acts by the power of `-Q⁻¹` whose exponent is the exponent sum. -/
theorem exists_algHom_apply_eq_neg_inv_zpow (n : ℕ) :
    ∃ χ : HeckeAlgebraB R ((Q : R) - (↑Q⁻¹ : R)) 1 n →ₐ[R] R,
      ∀ β : BraidGroup n, χ (braidHom ((Q : R) - (↑Q⁻¹ : R)) 1 n β) =
        (((-Q⁻¹) ^ Multiplicative.toAdd (exponentSum n β) : Rˣ) : R) := by
  have hr : (-(↑Q⁻¹ : R)) * (-(↑Q⁻¹ : R)) = ((Q : R) - (↑Q⁻¹ : R)) * (-(↑Q⁻¹ : R)) + 1 := by
    linear_combination (Units.mul_inv Q : (Q : R) * (↑Q⁻¹ : R) = 1)
  exact ⟨character _ 1 _ hr n, fun β => character_apply _ 1 _ hr β (-Q⁻¹) (Units.val_neg _)⟩

end UnitParameter

section KazhdanLusztig

variable {R : Type*} [CommRing R] (v : Rˣ) [Invertible ((↑v⁻¹ : R) ^ 2)] {n : ℕ}

/-- In the normalisation `a = v⁻² - 1`, `b = v⁻²`, the element `B = v (T i + 1)` has
`B² = (v + v⁻¹) B`, and the images of a generator and of its inverse are `v⁻¹ B - 1` and
`v B - 1`. -/
theorem apply_σ_of_inv_sq (i : Fin (n - 1)) :
    ((v : R) • (T ((↑v⁻¹ : R) ^ 2 - 1) ((↑v⁻¹ : R) ^ 2) i + 1)) *
        ((v : R) • (T ((↑v⁻¹ : R) ^ 2 - 1) ((↑v⁻¹ : R) ^ 2) i + 1)) =
      ((v : R) + (↑v⁻¹ : R)) • ((v : R) • (T ((↑v⁻¹ : R) ^ 2 - 1) ((↑v⁻¹ : R) ^ 2) i + 1)) ∧
    braidHom ((↑v⁻¹ : R) ^ 2 - 1) ((↑v⁻¹ : R) ^ 2) n (σ i) =
      (↑v⁻¹ : R) • ((v : R) • (T ((↑v⁻¹ : R) ^ 2 - 1) ((↑v⁻¹ : R) ^ 2) i + 1)) - 1 ∧
    braidHom ((↑v⁻¹ : R) ^ 2 - 1) ((↑v⁻¹ : R) ^ 2) n (σ i)⁻¹ =
      (v : R) • ((v : R) • (T ((↑v⁻¹ : R) ^ 2 - 1) ((↑v⁻¹ : R) ^ 2) i + 1)) - 1 := by
  have hv : (↑v⁻¹ : R) * (v : R) = 1 := Units.inv_mul v
  have hinv : ⅟((↑v⁻¹ : R) ^ 2) = (v : R) ^ 2 := by
    apply invOf_eq_right_inv
    rw [← mul_pow, hv, one_pow]
  have hTT := T_mul_self ((↑v⁻¹ : R) ^ 2 - 1) ((↑v⁻¹ : R) ^ 2) (n := n) i
  rw [Algebra.algebraMap_eq_smul_one] at hTT
  have h1 : ((↑v⁻¹ : R) * (v : R)) • (1 : HeckeAlgebraB R ((↑v⁻¹ : R) ^ 2 - 1) ((↑v⁻¹ : R) ^ 2) n)
      = 1 := by rw [hv, one_smul]
  have hT : ((↑v⁻¹ : R) * (v : R)) • T ((↑v⁻¹ : R) ^ 2 - 1) ((↑v⁻¹ : R) ^ 2) i =
      T ((↑v⁻¹ : R) ^ 2 - 1) ((↑v⁻¹ : R) ^ 2) i := by rw [hv, one_smul]
  refine ⟨?_, ?_, ?_⟩
  · simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, mul_one, one_mul, hTT]
    linear_combination (norm := module) ((v : R) * (↑v⁻¹ : R)) • hT + ((v : R) * (↑v⁻¹ : R)) • h1
  · rw [apply_σ]
    linear_combination (norm := module) -hT - h1
  · rw [apply_σ_inv, hinv]
    have h2 : ((v : R) ^ 2 * (↑v⁻¹ : R) ^ 2) •
        (1 : HeckeAlgebraB R ((↑v⁻¹ : R) ^ 2 - 1) ((↑v⁻¹ : R) ^ 2) n) = 1 := by
      rw [← mul_pow, Units.mul_inv, one_pow, one_smul]
    linear_combination (norm := module) -h2

end KazhdanLusztig

section Twin

variable {K : Type*} [Field K] {k : ℕ}

/-- The rescaled homomorphism `σ i ↦ c⁻¹ • T i` used for the skein algebra is the canonical
homomorphism multiplied by the power of `c⁻¹` whose exponent is the exponent sum. -/
theorem heckeBraidHom_eq (a b : K) [Invertible b] (c : K) (hc : c ≠ 0) (β : BraidGroup k) :
    ((Homfly.heckeBraidHom a b (Invertible.ne_zero b) c hc β : (HeckeAlgebraB K a b k)ˣ) :
      HeckeAlgebraB K a b k) =
      (c⁻¹) ^ Multiplicative.toAdd (exponentSum k β) • braidHom a b k β := by
  let ψ : BraidGroup k →* HeckeAlgebraB K a b k :=
    { toFun := fun β => (c⁻¹) ^ Multiplicative.toAdd (exponentSum k β) • braidHom a b k β
      map_one' := by simp
      map_mul' := fun x y => by
        simp only [map_mul, toAdd_mul, zpow_add₀ (inv_ne_zero hc), smul_mul_smul_comm] }
  have h : (Units.coeHom (HeckeAlgebraB K a b k)).comp
      (Homfly.heckeBraidHom a b (Invertible.ne_zero b) c hc) = ψ :=
    monoidHom_ext fun i => by
      show ((Homfly.heckeBraidHom a b (Invertible.ne_zero b) c hc (σ i) :
        (HeckeAlgebraB K a b k)ˣ) : HeckeAlgebraB K a b k) =
        (c⁻¹) ^ Multiplicative.toAdd (exponentSum k (σ i)) • braidHom a b k (σ i)
      rw [Homfly.heckeBraidHom_σ, toAdd_exponentSum_σ, zpow_one, apply_σ]
  exact congrArg (fun f : BraidGroup k →* HeckeAlgebraB K a b k => f β) h

end Twin

section Traces

variable {R : Type*} [CommRing R] {a b z : R} [Invertible b]
  {tr : ∀ n : ℕ, HeckeAlgebraB R a b n →ₗ[R] R}

/-- An Ocneanu trace composed with the homomorphism takes the same value on conjugate braids. -/
theorem isOcneanuTrace_apply_conj (h : IsOcneanuTrace a b z tr) {n : ℕ} (α β : BraidGroup n) :
    tr n (braidHom a b n (α * β * α⁻¹)) = tr n (braidHom a b n β) := by
  rw [map_mul, h.map_mul_comm, ← map_mul, inv_mul_cancel_left]

/-- Adding a strand and a positive crossing of the last two strands multiplies the value of an
Ocneanu trace by its parameter `z`. -/
theorem isOcneanuTrace_apply_mul_σ (h : IsOcneanuTrace a b z tr) (n : ℕ)
    (β : BraidGroup (n + 1)) :
    tr (n + 2) (braidHom a b (n + 2) (inclSucc (n + 1) β * σ (n := n + 2) (Fin.last n))) =
      z * tr (n + 1) (braidHom a b (n + 1) β) := by
  rw [map_mul, ← incl_apply, apply_σ]
  exact h.markov_right n _

/-- Adding a strand and a negative crossing of the last two strands multiplies the value of an
Ocneanu trace by `⅟b * (z - a)`. -/
theorem isOcneanuTrace_apply_mul_σ_inv (h : IsOcneanuTrace a b z tr) (n : ℕ)
    (β : BraidGroup (n + 1)) :
    tr (n + 2) (braidHom a b (n + 2) (inclSucc (n + 1) β * (σ (n := n + 2) (Fin.last n))⁻¹)) =
      ⅟b * (z - a) * tr (n + 1) (braidHom a b (n + 1) β) := by
  rw [map_mul, ← incl_apply, apply_σ_inv, mul_smul_comm, mul_sub, mul_smul_comm, mul_one,
    map_smul, map_sub, map_smul, h.markov_right, h.map_incl, smul_eq_mul, smul_eq_mul]
  ring

/-- The value at the braid `σ₀ ^ 3` on two strands, whose closure is a trefoil, in the
normalisation `a = t - 1`, `b = t`: `(t ^ 2 - t + 1) z + t (t - 1)`. -/
theorem isOcneanuTrace_apply_σ_pow_three (t z : R) [Invertible t]
    {tr : ∀ n : ℕ, HeckeAlgebraB R (t - 1) t n →ₗ[R] R} (h : IsOcneanuTrace (t - 1) t z tr) :
    tr 2 (braidHom (t - 1) t 2 (σ 0 ^ 3)) = (t ^ 2 - t + 1) * z + t * (t - 1) := by
  rw [map_pow, apply_σ]
  exact IsOcneanuTraceSanity.apply_T_pow_three t z h

/-- The value at the braid `σ₀ σ₁⁻¹ σ₀ σ₁⁻¹` on three strands, whose closure is the figure-eight
knot, in the normalisation `a = t - 1`, `b = t` over a field. -/
theorem isOcneanuTrace_apply_figure_eight {k : Type*} [Field k] (t z : k) [Invertible t]
    {tr : ∀ n : ℕ, HeckeAlgebraB k (t - 1) t n →ₗ[k] k} (h : IsOcneanuTrace (t - 1) t z tr) :
    tr 3 (braidHom (t - 1) t 3 (σ 0 * (σ 1)⁻¹ * σ 0 * (σ 1)⁻¹)) =
      (3 - t⁻¹ - t) * t⁻¹ * z ^ 2 + (3 - t⁻¹ - t) * (t⁻¹ - 1) * z - (2 - t⁻¹ - t) := by
  rw [apply_figure_eight]
  exact IsOcneanuTraceSanity.apply_figure_eight t z (Invertible.ne_zero t) h

end Traces

end HeckeAlgebraB.Sanity.BraidHom
