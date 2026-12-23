/-
Homomorphisms between groups of ideles that behave like the norm.
-/
import Canon.Lemmas.ComplementaryLemmas.ClassField.AdeleTensor
import Mathlib.NumberTheory.NumberField.ClassNumber

/-!
# Homomorphisms from the ideles of a number field that behave like the norm

The norm of a number field `E` extends to the ideles. This file looks at all homomorphisms `n` from
the ideles of `E` to the finite ideles of `ℚ` that extend it and whose component at a prime number
depends on the places over this number only. No continuity is assumed. Such a homomorphism maps
units to units, and the idele of a uniformiser at `v` to an idele with the valuations of the number
of elements of the residue field.

* `ComplementaryLemmas.IdeleNorm.IsLocalNorm`: the homomorphisms `n`.
* `ComplementaryLemmas.IdeleNorm.IsLocalNorm.valued_eq_one`: their values on units.
* `ComplementaryLemmas.IdeleNorm.IsLocalNorm.valued_uniformizer`: their values on uniformisers.
-/

open IsDedekindDomain HeightOneSpectrum NumberField ComplementaryLemmas.AdeleTensor
open scoped WithZero nonZeroDivisors

namespace ComplementaryLemmas.IdeleNorm

/-- The quotient of two units with the same image under a homomorphism maps to `1`. -/
theorem map_mul_inv_eq_one {A B : Type*} [Ring A] [Ring B] (f : A →+* B) {a b : Aˣ}
    (h : f a = f b) : f (a * b⁻¹ : Aˣ) = 1 := by
  rw [Units.val_mul, map_mul, h, ← map_mul, Units.mul_inv, map_one]

section Local

variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] (v : HeightOneSpectrum R)

/-- The idele with a given component at a finite place and the component `1` at all others. -/
noncomputable def localIdele : (v.adicCompletion K)ˣ →* (AdeleRing R K)ˣ :=
  Units.map
    { toFun x := single v x + (1 - single v 1)
      map_one' := by simp
      map_mul' x y := by
        have h (z : v.adicCompletion K) : single v z * (1 - single v 1) = 0 := by
          rw [mul_sub, mul_one, ← map_mul, mul_one, sub_self]
        have h1 : (1 - single v 1 : AdeleRing R K) * (1 - single v 1) = 1 - single v 1 := by
          rw [sub_mul, one_mul, h, sub_zero]
        rw [add_mul, mul_add, mul_add, h, h1, mul_comm (1 - single v 1), h, ← map_mul]
        simp }

/-- The component of a local idele at its place. -/
@[simp]
theorem finitePart_localIdele_same (x : (v.adicCompletion K)ˣ) :
    finitePart v (localIdele v x : AdeleRing R K) = x := by
  simp [localIdele]

/-- The other finite components of a local idele. -/
theorem finitePart_localIdele_of_ne {w : HeightOneSpectrum R} (h : w ≠ v)
    (x : (v.adicCompletion K)ˣ) : finitePart w (localIdele v x : AdeleRing R K) = 1 := by
  simp [localIdele, finitePart_single_of_ne v h]

/-- The infinite components of a local idele. -/
@[simp]
theorem infinitePart_localIdele (w : InfinitePlace K) (x : (v.adicCompletion K)ˣ) :
    infinitePart w (localIdele v x : AdeleRing R K) = 1 := by
  simp [localIdele]

end Local

variable {E : Type*} [Field E] [NumberField E]

/-- A homomorphism from the ideles of `E` to the finite ideles of `ℚ` that is the norm on `E` and
whose component at a prime number depends on the places over this number only. -/
structure IsLocalNorm (n : (AdeleRing (𝓞 E) E)ˣ →* (FiniteAdeleRing ℤ ℚ)ˣ) : Prop where
  /-- The value on a principal idele is the norm. -/
  principal (x : Eˣ) : n (Units.map (algebraMap E (AdeleRing (𝓞 E) E)).toMonoidHom x) =
    FiniteAdeleRing.unitEmbedding ℤ ℚ (Units.map (Algebra.norm ℚ) x)
  /-- The component at a prime number depends on the places over it only. -/
  component (q : HeightOneSpectrum ℤ) (α : (AdeleRing (𝓞 E) E)ˣ) :
    (∀ v : HeightOneSpectrum (𝓞 E), ((Ideal.absNorm q.asIdeal : ℕ) : 𝓞 E) ∈ v.asIdeal →
      finitePart v (α : AdeleRing (𝓞 E) E) = 1) → (n α : FiniteAdeleRing ℤ ℚ) q = 1

namespace IsLocalNorm

variable {n : (AdeleRing (𝓞 E) E)ˣ →* (FiniteAdeleRing ℤ ℚ)ˣ} (hn : IsLocalNorm n)
  (q : HeightOneSpectrum ℤ)

/-- The valuation at a prime number, on the finite ideles. -/
noncomputable def valuedAt : (FiniteAdeleRing ℤ ℚ)ˣ →* ℤᵐ⁰ where
  toFun a := Valued.v ((a : FiniteAdeleRing ℤ ℚ) q)
  map_one' := map_one _
  map_mul' _ _ := map_mul _ _ _

/-- The value at a local unit has valuation `1`: a power of the unit has roots of large degree. -/
theorem valuedAt_localIdele (n : (AdeleRing (𝓞 E) E)ˣ →* (FiniteAdeleRing ℤ ℚ)ˣ)
    (v : HeightOneSpectrum (𝓞 E)) {u : (v.adicCompletion E)ˣ}
    (hu : Valued.v (u : v.adicCompletion E) = 1) : valuedAt q (n (localIdele v u)) = 1 := by
  obtain ⟨j, hj, h⟩ := LocalPowers.exists_pow_eq_pow v hu
  set f := (valuedAt q).comp (n.comp (localIdele v)) with hf
  have h0 (y : (v.adicCompletion E)ˣ) : f y ≠ 0 := (Group.isUnit y |>.map f).ne_zero
  obtain ⟨m, hm, y, hy⟩ := h (j * WithZero.log (f u)).natAbs
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [zero_pow (Nat.ne_of_gt (Nat.zero_lt_of_lt hm))] at hy
    exact pow_ne_zero j u.ne_zero hy.symm
  have h1 : f (Units.mk0 y hy0) ^ m = f u ^ j := by
    rw [← map_pow, ← map_pow]
    exact congrArg f (Units.ext (by simpa using hy))
  have h2 := congrArg WithZero.log h1
  rw [WithZero.log_pow, WithZero.log_pow, nsmul_eq_mul, nsmul_eq_mul] at h2
  have h3 : (j * WithZero.log (f u) : ℤ) = 0 := by
    by_contra h3
    exact hm.not_ge (Nat.le_of_dvd (Int.natAbs_pos.2 h3) (Int.natCast_dvd.1 ⟨_, h2.symm⟩))
  have h4 : WithZero.log (f u) = 0 := (mul_eq_zero.1 h3).resolve_left (by exact_mod_cast hj.ne')
  exact (WithZero.exp_log (h0 u)).symm.trans (by rw [h4, WithZero.exp_zero])

/-- There are finitely many places over a prime number. -/
theorem finite_over : {v : HeightOneSpectrum (𝓞 E) |
    ((Ideal.absNorm q.asIdeal : ℕ) : 𝓞 E) ∈ v.asIdeal}.Finite := by
  have h0 : ((Ideal.absNorm q.asIdeal : ℕ) : 𝓞 E) ≠ 0 :=
    Nat.cast_ne_zero.2 (Ideal.absNorm_eq_zero_iff.not.2 q.ne_bot)
  refine (Ideal.finite_factors (I := Ideal.span {((Ideal.absNorm q.asIdeal : ℕ) : 𝓞 E)})
    (by simpa using h0)).subset fun v hv => ?_
  exact Ideal.dvd_span_singleton.2 hv

include hn

/-- The component at a prime number of the value on an idele with units over this number is a
unit. -/
theorem valued_eq_one {α : (AdeleRing (𝓞 E) E)ˣ}
    (hα : ∀ v : HeightOneSpectrum (𝓞 E), ((Ideal.absNorm q.asIdeal : ℕ) : 𝓞 E) ∈ v.asIdeal →
      Valued.v (finitePart v (α : AdeleRing (𝓞 E) E)) = 1) :
    Valued.v ((n α : FiniteAdeleRing ℤ ℚ) q) = 1 := by
  have hS := finite_over (E := E) q
  set γ : (AdeleRing (𝓞 E) E)ˣ := ∏ v ∈ hS.toFinset,
    localIdele v (Units.map (finitePart v : AdeleRing (𝓞 E) E →+* _).toMonoidHom α) with hγ
  have h1 : valuedAt q (n (α * γ⁻¹)) = 1 := by
    refine (congrArg Valued.v (hn.component q _ fun v hv => ?_)).trans (map_one _)
    have h2 : finitePart v (γ : AdeleRing (𝓞 E) E) = finitePart v (α : AdeleRing (𝓞 E) E) := by
      rw [hγ, Units.coe_prod, map_prod, Finset.prod_eq_single_of_mem v (hS.mem_toFinset.2 hv)
        fun w _ hw => finitePart_localIdele_of_ne w hw.symm _]
      exact finitePart_localIdele_same v _
    exact map_mul_inv_eq_one (finitePart v) h2.symm
  have h3 : valuedAt q (n γ) = 1 := by
    rw [hγ, map_prod, map_prod]
    exact Finset.prod_eq_one fun v hv => valuedAt_localIdele q n v (hα v (hS.mem_toFinset.1 hv))
  calc valuedAt q (n α) = valuedAt q (n (α * γ⁻¹)) * valuedAt q (n γ) := by
        rw [← map_mul, ← map_mul, inv_mul_cancel_right]
    _ = 1 := by rw [h1, h3, one_mul]

/-- The value on a uniformiser at a finite place has at every prime number the valuation of the
number of elements of the residue field. -/
theorem valued_uniformizer {v : HeightOneSpectrum (𝓞 E)} {α : (AdeleRing (𝓞 E) E)ˣ}
    (hv : Valued.v (finitePart v (α : AdeleRing (𝓞 E) E)) = WithZero.exp (-1 : ℤ))
    (hw : ∀ w ≠ v, finitePart w (α : AdeleRing (𝓞 E) E) = 1) :
    Valued.v ((n α : FiniteAdeleRing ℤ ℚ) q) =
      Valued.v ((Ideal.absNorm v.asIdeal : ℕ) : q.adicCompletion ℚ) := by
  obtain ⟨h, hh, t, ht⟩ : ∃ h : ℕ, 0 < h ∧ ∃ t : 𝓞 E, v.asIdeal ^ h = Ideal.span {t} := by
    have hv0 : v.asIdeal ∈ (Ideal (𝓞 E))⁰ := mem_nonZeroDivisors_of_ne_zero v.ne_bot
    refine ⟨Fintype.card (ClassGroup (𝓞 E)), Fintype.card_pos, ?_⟩
    have h1 := pow_card_eq_one (x := ClassGroup.mk0 ⟨v.asIdeal, hv0⟩)
    rw [← map_pow, SubmonoidClass.mk_pow, ClassGroup.mk0_eq_one_iff] at h1
    exact h1.principal
  have ht0 : (t : E) ≠ 0 := fun h0 => by
    have h1 : t = 0 := RingOfIntegers.coe_eq_zero_iff.1 h0
    exact pow_ne_zero h v.ne_bot (by simpa [h1] using ht)
  set T : (AdeleRing (𝓞 E) E)ˣ :=
    Units.map (algebraMap E (AdeleRing (𝓞 E) E)).toMonoidHom (Units.mk0 (t : E) ht0) with hT
  have hT1 (w : HeightOneSpectrum (𝓞 E)) :
      Valued.v (finitePart w (T : AdeleRing (𝓞 E) E)) = w.intValuation t :=
    (LocalPowers.valued_algebraMap w (t : E)).trans (w.valuation_of_algebraMap t)
  have hT2 : v.intValuation t = WithZero.exp (-1 : ℤ) ^ h := by
    have h1 : multiplicity v.asIdeal (Ideal.span {t}) = h := by
      rw [← ht]
      exact multiplicity_pow_self_of_prime v.prime h
    have h2 : t ≠ 0 := fun h2 => ht0 (RingOfIntegers.coe_eq_zero_iff.2 h2)
    rw [v.intValuation_eq_exp_neg_multiplicity h2, h1, ← WithZero.exp_nsmul]
    simp
  have hT3 (w : HeightOneSpectrum (𝓞 E)) (hwv : w ≠ v) : w.intValuation t = 1 := by
    refine w.intValuation_eq_one_iff.2 fun h1 => hwv (HeightOneSpectrum.ext ?_)
    rw [← Ideal.span_singleton_le_iff_mem, ← ht] at h1
    exact (v.isMaximal.eq_of_le w.isPrime.ne_top (w.isPrime.le_of_pow_le h1)).symm
  have h1 : valuedAt q (n T) = valuedAt q (n (α ^ h)) := by
    have h3 : valuedAt q (n (T * (α ^ h)⁻¹)) = 1 := by
      refine hn.valued_eq_one q fun w _ => ?_
      have h4 : Valued.v (finitePart w (T : AdeleRing (𝓞 E) E)) =
          Valued.v (finitePart w ((α ^ h : (AdeleRing (𝓞 E) E)ˣ) : AdeleRing (𝓞 E) E)) := by
        rw [hT1, Units.val_pow_eq_pow_val, map_pow, map_pow]
        rcases eq_or_ne w v with rfl | hwv
        · rw [hv, hT2]
        · rw [hw w hwv, hT3 w hwv, map_one, one_pow]
      rw [Units.val_mul, map_mul, map_mul, h4, ← map_mul, ← map_mul, Units.mul_inv, map_one,
        map_one]
    rw [← one_mul (valuedAt q (n (α ^ h))), ← h3, ← map_mul, ← map_mul, inv_mul_cancel_right]
  have h2 : valuedAt q (n T) =
      Valued.v ((Ideal.absNorm v.asIdeal : ℕ) : q.adicCompletion ℚ) ^ h := by
    have h3 : valuedAt q (n T) = q.valuation ℚ (Algebra.norm ℚ (t : E)) := by
      rw [hT, hn.principal]
      exact LocalPowers.valued_algebraMap q _
    have h4 : ((Ideal.absNorm v.asIdeal : ℕ) : ℤ) ^ h = |Algebra.norm ℤ t| := by
      rw [← Nat.cast_pow, ← map_pow, ht, Ideal.absNorm_span_singleton, Int.natCast_natAbs]
    rw [h3, LocalPowers.valued_natCast, ← map_pow, ← map_pow, ← Algebra.coe_norm_int, h4]
    rcases abs_choice (Algebra.norm ℤ t) with h5 | h5
    · rw [h5]
      rfl
    · rw [h5, map_neg, Valuation.map_neg]
      rfl
  rw [h1, map_pow, map_pow] at h2
  exact (pow_left_inj₀ zero_le zero_le hh.ne').1 h2

end IsLocalNorm

end ComplementaryLemmas.IdeleNorm
