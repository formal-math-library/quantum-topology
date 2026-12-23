/-
Ring isomorphisms between the two constructions of the adeles of a number field.
-/
import Canon.Lemmas.ComplementaryLemmas.ClassField.LocalPowers
import Mathlib.NumberTheory.NumberField.AdeleRing
import Mathlib.RingTheory.Norm.Basic

/-!
# The adeles of a number field as a tensor product

Every isomorphism of rings `β` between `E ⊗ 𝔸` and the adeles of a number field `E` respects the
prime numbers: it maps the indicator of a prime number to an adele that vanishes outside the places
over this number. No continuity is used. The reason is that a power of the prime number has roots of
large degree in the completions at the other places.

* `ComplementaryLemmas.AdeleTensor.single`: the adeles concentrated at a finite place.
* `ComplementaryLemmas.AdeleTensor.map_finitePart_symm_eq_one`: an adele that is `1` at the places over a
  prime number is `1` in the completion of `E ⊗ 𝔸` at this number.
-/

open IsDedekindDomain HeightOneSpectrum NumberField TensorProduct
open scoped WithZero RestrictedProduct

namespace ComplementaryLemmas.AdeleTensor

section Component

variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] (v : HeightOneSpectrum R)

/-- The component of an adele at a finite place. -/
noncomputable def finitePart : AdeleRing R K →+* v.adicCompletion K where
  toFun a := a.2 v
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The component of an adele at an infinite place. -/
noncomputable def infinitePart (w : InfinitePlace K) : AdeleRing R K →+* w.Completion where
  toFun a := a.1 w
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Two adeles with the same components are equal. -/
theorem adele_ext {x y : AdeleRing R K} (h₁ : ∀ w, infinitePart w x = infinitePart w y)
    (h₂ : ∀ v, finitePart v x = finitePart v y) : x = y :=
  Prod.ext (funext h₁) (FiniteAdeleRing.ext K h₂)

/-- Every element of the completion at an infinite place is a component. -/
theorem surjective_infinitePart (w : InfinitePlace K) :
    Function.Surjective (infinitePart w : AdeleRing R K → _) := fun x => by
  classical exact ⟨(Pi.single w x, 0), Pi.single_eq_same w x⟩

open scoped Classical in
/-- The adele with the component `x` at the finite place `v` and `0` at all other places. -/
noncomputable def single : v.adicCompletion K →ₙ+* AdeleRing R K where
  toFun x := (0, RestrictedProduct.single
    (fun w : HeightOneSpectrum R => w.adicCompletionIntegers K) v x)
  map_zero' := Prod.ext rfl (RestrictedProduct.single_zero _ v)
  map_add' x y := Prod.ext (add_zero 0).symm (RestrictedProduct.single_add _ v x y)
  map_mul' x y := by
    refine Prod.ext (mul_zero 0).symm (FiniteAdeleRing.ext K fun w => ?_)
    rcases eq_or_ne v w with rfl | h
    · exact (RestrictedProduct.single_eq_same _ v _).trans (congrArg₂ (· * ·)
        (RestrictedProduct.single_eq_same _ v x) (RestrictedProduct.single_eq_same _ v y)).symm
    · have h0 (z : v.adicCompletion K) : RestrictedProduct.single
          (fun w : HeightOneSpectrum R => w.adicCompletionIntegers K) v z w = 0 :=
        RestrictedProduct.single_eq_of_ne' _ _ h
      exact (h0 _).trans ((congrArg₂ (· * ·) (h0 x) (h0 y)).trans (mul_zero 0)).symm

/-- The infinite components of an adele concentrated at a finite place. -/
@[simp]
theorem infinitePart_single (w : InfinitePlace K) (x : v.adicCompletion K) :
    infinitePart w (single v x) = 0 := rfl

/-- The component at `v` of an adele concentrated at `v`. -/
@[simp]
theorem finitePart_single_same (x : v.adicCompletion K) : finitePart v (single v x) = x := by
  classical
  exact RestrictedProduct.single_eq_same
    (fun w : HeightOneSpectrum R => w.adicCompletionIntegers K) v x

/-- The other components of an adele concentrated at `v`. -/
theorem finitePart_single_of_ne {w : HeightOneSpectrum R} (h : w ≠ v) (x : v.adicCompletion K) :
    finitePart w (single v x) = 0 := by
  classical
  exact RestrictedProduct.single_eq_of_ne
    (fun w : HeightOneSpectrum R => w.adicCompletionIntegers K) x h

/-- Every element of the completion at a finite place is a component. -/
theorem surjective_finitePart : Function.Surjective (finitePart v : AdeleRing R K → _) := fun x =>
  ⟨single v x, finitePart_single_same v x⟩

/-- The product of an adele with the indicator of `v`. -/
theorem mul_single_one (a : AdeleRing R K) : a * single v 1 = single v (finitePart v a) := by
  refine adele_ext (fun w => by simp) fun w => ?_
  rcases eq_or_ne w v with rfl | h
  · simp
  · simp [finitePart_single_of_ne v h]

end Component

section Root

variable {E : Type*} [Field E] [NumberField E] {k : Type*} [Field k]
  (f : E ⊗[ℚ] AdeleRing ℤ ℚ →+* k) (q : HeightOneSpectrum ℤ)

/-- A field that is a quotient of the part over `q` of the adeles has no roots of large degree of a
power of an integer divisible by `q`. -/
theorem exists_forall_pow_ne (hf : Function.Surjective f) (hq : f (1 ⊗ₜ single q 1) = 1) {c : ℕ}
    (hc : c ≠ 0) (hc' : Valued.v (c : q.adicCompletion ℚ) < 1) {j : ℕ} (hj : 0 < j) :
    ∃ M : ℕ, ∀ m > M, ∀ y : k, y ^ m ≠ (c : k) ^ j := by
  let ι : q.adicCompletion ℚ →+* k :=
    { toFun x := f (1 ⊗ₜ single q x)
      map_one' := hq
      map_mul' x y := by
        rw [← map_mul f, Algebra.TensorProduct.tmul_mul_tmul, mul_one, map_mul (single q)]
      map_zero' := by rw [map_zero, tmul_zero, map_zero]
      map_add' x y := by rw [map_add, tmul_add, map_add] }
  let _ : Algebra (q.adicCompletion ℚ) k := ι.toAlgebra
  let _ : Algebra ℚ k := (ι.comp (algebraMap ℚ _)).toAlgebra
  have : IsScalarTower ℚ (q.adicCompletion ℚ) k := .of_algebraMap_eq fun _ => rfl
  let φ : E →ₐ[ℚ] k := (f.comp Algebra.TensorProduct.includeLeftRingHom).toRatAlgHom
  let g : q.adicCompletion ℚ ⊗[ℚ] E →ₐ[q.adicCompletion ℚ] k :=
    Algebra.TensorProduct.lift (Algebra.ofId _ _) φ fun _ _ => mul_comm _ _
  have hg : Function.Surjective g := by
    intro y
    obtain ⟨t, rfl⟩ := hf y
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | add x y hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨a + b, by rw [map_add, ha, hb, map_add]⟩
    | tmul e a =>
      refine ⟨finitePart q a ⊗ₜ e, ?_⟩
      have h1 : g (finitePart q a ⊗ₜ e) = f (1 ⊗ₜ single q (finitePart q a)) * f (e ⊗ₜ 1) :=
        Algebra.TensorProduct.lift_tmul ..
      rw [h1, ← mul_single_one, ← map_mul f, ← mul_one (f (e ⊗ₜ a)), ← hq, ← map_mul f]
      simp [Algebra.TensorProduct.tmul_mul_tmul]
  have : Module.Finite (q.adicCompletion ℚ) k := .of_surjective g.toLinearMap hg
  have hc0 : (c : q.adicCompletion ℚ) ≠ 0 := fun h =>
    hc (Nat.cast_eq_zero.1 ((algebraMap ℚ (q.adicCompletion ℚ)).injective (by simpa using h)))
  set a := WithZero.log (Valued.v (c : q.adicCompletion ℚ)) with ha
  have ha0 : a < 0 := by
    rw [ha, ← WithZero.log_one]
    exact (WithZero.log_lt_log (by simpa using hc0) one_ne_zero).2 hc'
  set d := Module.finrank (q.adicCompletion ℚ) k with hd
  have hd0 : 0 < d := Module.finrank_pos
  refine ⟨(j * (d * a)).natAbs, fun m hm y hy => ?_⟩
  have h := congrArg (fun z => WithZero.log (Valued.v (Algebra.norm (q.adicCompletion ℚ) z))) hy
  simp only [map_pow, WithZero.log_pow] at h
  rw [← map_natCast (algebraMap (q.adicCompletion ℚ) k), Algebra.norm_algebraMap, ← hd, map_pow,
    WithZero.log_pow, ← ha] at h
  simp only [nsmul_eq_mul] at h
  have h0 : (j * (d * a) : ℤ) ≠ 0 := by
    simp only [ne_eq, mul_eq_zero, Nat.cast_eq_zero, not_or]
    exact ⟨hj.ne', hd0.ne', ha0.ne⟩
  exact hm.not_ge (Int.natCast_dvd.1 ⟨_, h.symm⟩ |> Nat.le_of_dvd (Int.natAbs_pos.2 h0))

end Root

section Support

variable {E : Type*} [Field E] [NumberField E]
  (β : E ⊗[ℚ] AdeleRing ℤ ℚ ≃+* AdeleRing (𝓞 E) E) (q : HeightOneSpectrum ℤ)

/-- A homomorphism from the adeles to a field maps the indicator of a place to `0` if its composite
with `β` is onto and a power of an integer divisible by the place has roots of large degree. -/
theorem map_single_eq_zero {k : Type*} [Field k] {f : AdeleRing (𝓞 E) E →+* k}
    (hf : Function.Surjective f) {c : ℕ} (hc : c ≠ 0)
    (hc' : Valued.v (c : q.adicCompletion ℚ) < 1) {j : ℕ} (hj : 0 < j)
    (h : ∀ M : ℕ, ∃ m, M < m ∧ ∃ y : k, y ^ m = (c : k) ^ j) : f (β (1 ⊗ₜ single q 1)) = 0 := by
  have h1 : IsIdempotentElem (f (β (1 ⊗ₜ single q 1))) := by
    rw [IsIdempotentElem, ← map_mul, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      ← map_mul, mul_one]
  refine (IsIdempotentElem.iff_eq_zero_or_one.1 h1).resolve_right fun h2 => ?_
  obtain ⟨M, hM⟩ := exists_forall_pow_ne (f.comp (β : E ⊗[ℚ] AdeleRing ℤ ℚ →+* _)) q
    (hf.comp β.surjective) h2 hc hc' hj
  obtain ⟨m, hm, y, hy⟩ := h M
  exact hM m hm y hy

/-- The generator of a prime of `ℤ` has valuation less than `1` there. -/
theorem valued_absNorm_lt_one :
    Valued.v ((Ideal.absNorm q.asIdeal : ℕ) : q.adicCompletion ℚ) < 1 :=
  (LocalPowers.valued_natCast_lt_one_iff ℚ q).2 (Ideal.absNorm_mem _)

/-- The image in the adeles of `E` of the indicator of a prime number vanishes at the infinite
places. -/
theorem infinitePart_map_single (w : InfinitePlace E) :
    infinitePart w (β (1 ⊗ₜ single q 1)) = 0 := by
  have h0 : Ideal.absNorm q.asIdeal ≠ 0 := Ideal.absNorm_eq_zero_iff.not.2 q.ne_bot
  refine map_single_eq_zero β q (surjective_infinitePart w) h0 (valued_absNorm_lt_one q) one_pos
    fun M => ⟨M + 1, M.lt_succ_self, ?_⟩
  obtain ⟨y, hy⟩ := LocalPowers.exists_pow_eq_natCast w (Ideal.absNorm q.asIdeal) M.succ_ne_zero
  exact ⟨y, by rw [hy, pow_one]⟩

/-- The image in the adeles of `E` of the indicator of a prime number vanishes at the finite places
that do not lie over it. -/
theorem finitePart_map_single {v : HeightOneSpectrum (𝓞 E)}
    (hv : ((Ideal.absNorm q.asIdeal : ℕ) : 𝓞 E) ∉ v.asIdeal) :
    finitePart v (β (1 ⊗ₜ single q 1)) = 0 := by
  have h0 : Ideal.absNorm q.asIdeal ≠ 0 := Ideal.absNorm_eq_zero_iff.not.2 q.ne_bot
  obtain ⟨j, hj, h⟩ := LocalPowers.exists_pow_eq_pow v
    ((LocalPowers.valued_natCast_eq_one_iff E v).2 hv)
  exact map_single_eq_zero β q (surjective_finitePart v) h0 (valued_absNorm_lt_one q) hj h

/-- An adele of `E` that is `1` at the places over a prime number is `1` in the completion of
`E ⊗ 𝔸` at the prime number. -/
theorem map_finitePart_symm_eq_one {a : AdeleRing (𝓞 E) E}
    (ha : ∀ v : HeightOneSpectrum (𝓞 E), ((Ideal.absNorm q.asIdeal : ℕ) : 𝓞 E) ∈ v.asIdeal →
      finitePart v a = 1) :
    Algebra.TensorProduct.map (AlgHom.id ℚ E) (finitePart q).toRatAlgHom (β.symm a) = 1 := by
  have h : (a - 1) * β (1 ⊗ₜ single q 1) = 0 := by
    refine adele_ext (fun w => ?_) fun v => ?_
    · rw [map_mul, infinitePart_map_single, mul_zero, map_zero]
    · by_cases hv : ((Ideal.absNorm q.asIdeal : ℕ) : 𝓞 E) ∈ v.asIdeal
      · rw [map_mul, map_sub, ha v hv, map_one, sub_self, zero_mul, map_zero]
      · rw [map_mul, finitePart_map_single β q hv, mul_zero, map_zero]
  have h2 := congrArg (fun z => Algebra.TensorProduct.map (AlgHom.id ℚ E)
    (finitePart q).toRatAlgHom (β.symm z)) h
  simp only [map_mul, map_sub, map_one, RingEquiv.symm_apply_apply,
    Algebra.TensorProduct.map_tmul, map_zero] at h2
  simpa [sub_eq_zero, ← Algebra.TensorProduct.one_def] using h2

end Support

end ComplementaryLemmas.AdeleTensor
