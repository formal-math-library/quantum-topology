import Canon.AlgebraicGeometry.Shimura.Perfectoid.AnticanonicalTower
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.Rat.Defs
import Mathlib.RingTheory.TensorProduct.Maps

noncomputable section
open TensorProduct

namespace SiegelModularVariety

/-- The `⊤`-adic completion is zero. -/
theorem subsingleton_adicCompletion_of_eq_top {T : Type*} [CommRing T] {I : Ideal T}
    (h : I = ⊤) : Subsingleton (AdicCompletion I T) := by
  subst h
  refine ⟨fun x y => AdicCompletion.ext fun n => ?_⟩
  have hq : ((⊤ : Ideal T) ^ n • ⊤ : Submodule T T) = ⊤ := by simp
  have : Subsingleton (T ⧸ ((⊤ : Ideal T) ^ n • ⊤ : Submodule T T)) :=
    Submodule.Quotient.subsingleton_iff.mpr hq
  exact Subsingleton.elim _ _

/-- The `I`-adic completion of `T` is nonzero when `I ≠ ⊤` (it surjects onto `T/I`). -/
theorem nontrivial_adicCompletion_of_ne_top {T : Type*} [CommRing T] {I : Ideal T}
    (h : I ≠ ⊤) : Nontrivial (AdicCompletion I T) := by
  have : Nontrivial (T ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr h
  exact (AdicCompletion.evalOneₐ_surjective (I := I)).nontrivial

/-- A nonzero natural number generates the unit ideal in an algebra over a field of
characteristic zero. -/
theorem span_natCast_eq_top (K : Type*) {T : Type*} [Field K] [CharZero K] [CommRing T]
    [Algebra K T] {n : ℕ} (hn : n ≠ 0) : Ideal.span {(n : T)} = ⊤ := by
  rw [Ideal.span_singleton_eq_top, ← map_natCast (algebraMap K T)]
  exact (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hn)).map _

/-- `2` is not a unit of `ℤ ⊗_ℤ ℤ ≅ ℤ`. -/
theorem span_two_ne_top_int : Ideal.span {((2 : ℕ) : ℤ ⊗[ℤ] ℤ)} ≠ ⊤ := by
  rw [Ne, Ideal.span_singleton_eq_top]
  intro h
  have h' := h.map (Algebra.TensorProduct.lid ℤ ℤ)
  rw [map_natCast, Int.isUnit_iff] at h'
  omega

/-- `1 ⊗ 2` is not a unit of `ℤ ⊗_ℤ ℤ ≅ ℤ`. -/
theorem span_one_tmul_two_ne_top : Ideal.span {(1 : ℤ) ⊗ₜ[ℤ] (2 : ℤ)} ≠ ⊤ := by
  rw [Ne, Ideal.span_singleton_eq_top]
  intro h
  have h' := h.map (Algebra.TensorProduct.lid ℤ ℤ)
  rw [Algebra.TensorProduct.lid_tmul, one_smul, Int.isUnit_iff] at h'
  omega

/-- `2 • x = 0` on `ℤ/2`. -/
theorem zmod_two_zsmul (x : ZMod 2) : ((2 : ℕ) : ℤ) ^ 1 • x = 0 := by
  fin_cases x <;> rfl

/-- `2 • y = 0` on `(ℤ/2)²`. -/
theorem zmod_two_sq_nsmul (y : ZMod 2 × ZMod 2) : (2 : ℕ) • y = 0 := by
  decide +revert

/-- The `⊥`-adic completion of a ring is the ring itself. -/
theorem bijective_algebraMap_adicCompletion_of_eq_bot {T : Type*} [CommRing T] {I : Ideal T}
    (h : I = ⊥) : Function.Bijective (algebraMap T (AdicCompletion I T)) := by
  subst h
  exact AdicCompletion.of_bijective ⊥ T

/-- Every element of `ℤ/4` is killed by `2^2`. -/
theorem torsionBy_zmod_four_eq_top :
    AddSubgroup.torsionBy (ZMod 4) (((2 : ℕ) : ℤ) ^ 2) = ⊤ := by
  refine eq_top_iff.mpr fun x _ => ?_
  rw [AddSubgroup.torsionBy, Submodule.mem_toAddSubgroup, Submodule.mem_torsionBy_iff]
  fin_cases x <;> rfl

/-- Every element of `(ℤ/2)²` is killed by `2^1`. -/
theorem zmod_two_sq_zsmul (y : ZMod 2 × ZMod 2) : ((2 : ℕ) : ℤ) ^ 1 • y = 0 := by
  obtain ⟨a, b⟩ := y
  fin_cases a <;> fin_cases b <;> rfl

/-- The `p`-adic completion of `ℤ ⊗ ℤ` (the chart `Spec ℤ`, `p = 2`) is nonzero. -/
theorem formalChart_int_nontrivial : Nontrivial (FormalChart ℤ ℤ ℤ 2) :=
  nontrivial_adicCompletion_of_ne_top span_two_ne_top_int

/-- A chart on which `p` is invertible has empty formal incarnation. -/
theorem formalChart_rat_subsingleton : Subsingleton (FormalChart ℤ ℚ ℚ 2) :=
  subsingleton_adicCompletion_of_eq_top (span_natCast_eq_top ℚ two_ne_zero)

/-- The formal fibre product of `Spf ℤ` with itself over `Spf ℤ` (`p = 2`) is nonzero. -/
theorem pullbackChart_int_nontrivial : Nontrivial (PullbackChart ℤ 2 ℤ ℤ) :=
  nontrivial_adicCompletion_of_ne_top span_two_ne_top_int

/-- The formal fibre product is empty when `p` is invertible on a factor. -/
theorem pullbackChart_rat_subsingleton : Subsingleton (PullbackChart ℤ 2 ℚ ℚ) :=
  subsingleton_adicCompletion_of_eq_top (span_natCast_eq_top ℚ two_ne_zero)

/-- The level-`K_p` strict neighbourhood chart over `Spf ℤ` (`p = 2`) is nonzero. -/
theorem levelStrictNbhdChart_int_nontrivial : Nontrivial (LevelStrictNbhdChart ℤ 2 ℤ ℤ) :=
  nontrivial_adicCompletion_of_ne_top span_two_ne_top_int

/-- The level-`K_p` strict neighbourhood chart is empty when `p` is invertible. -/
theorem levelStrictNbhdChart_rat_subsingleton :
    Subsingleton (LevelStrictNbhdChart ℤ 2 ℚ ℚ) :=
  subsingleton_adicCompletion_of_eq_top (span_natCast_eq_top ℚ two_ne_zero)

/-- The `t`-adic completion at the non-unit `t = 2` of `ℤ ⊗ ℤ` is nonzero. -/
theorem tiltedChart_int_nontrivial : Nontrivial (TiltedChart ℤ ℤ ℤ (2 : ℤ)) :=
  nontrivial_adicCompletion_of_ne_top span_one_tmul_two_ne_top

/-- The `t`-adic completion at a unit `t` is zero. -/
theorem tiltedChart_one_subsingleton : Subsingleton (TiltedChart (ZMod 2) (ZMod 2) (ZMod 2) 1) :=
  subsingleton_adicCompletion_of_eq_top (by
    rw [← Algebra.TensorProduct.one_def, Ideal.span_singleton_one])

/-- The perfection of `𝔽₂` completed at `t = 0` is nonzero (it is `𝔽₂^perf = 𝔽₂`). -/
theorem perfectionChart_zero_nontrivial : Nontrivial (PerfectionChart (ZMod 2) 2 0) :=
  nontrivial_adicCompletion_of_ne_top (by
    rw [map_zero, Ne, Ideal.span_singleton_eq_top]; exact not_isUnit_zero)

/-- The perfection completed at a unit `t` is zero. -/
theorem perfectionChart_one_subsingleton : Subsingleton (PerfectionChart (ZMod 2) 2 1) :=
  subsingleton_adicCompletion_of_eq_top (by rw [map_one, Ideal.span_singleton_one])

/-- The perfection is perfect: at `t = 0` (no completion), every element of `R^perf` has a
`p`-th root, for every `R` of characteristic `p`, perfect or not. -/
theorem perfectionChart_zero_exists_pow_eq (R : Type*) [CommRing R] (p : ℕ) [Fact p.Prime]
    [CharP R p] (x : PerfectionChart R p 0) : ∃ y : PerfectionChart R p 0, y ^ p = x := by
  have hI : Ideal.span {PerfectClosure.of R p 0} = ⊥ := by simp
  obtain ⟨z, rfl⟩ := (bijective_algebraMap_adicCompletion_of_eq_bot hI).2 x
  obtain ⟨w, rfl⟩ := surjective_frobenius (PerfectClosure R p) p z
  exact ⟨algebraMap _ _ w, by rw [← map_pow, frobenius_def]⟩

/-- On the non-perfect `𝔽₂[X]` (at `t = 0`), `X` acquires a square root in `R^perf`; `X` is
not a square in `𝔽₂[X]`, so this fails without the perfection. -/
theorem perfectionChart_polynomial_exists_sq_eq_X :
    ∃ y : PerfectionChart (Polynomial (ZMod 2)) 2 0,
      y ^ 2 = algebraMap (PerfectClosure (Polynomial (ZMod 2)) 2) _
        (PerfectClosure.of (Polynomial (ZMod 2)) 2 Polynomial.X) :=
  perfectionChart_zero_exists_pow_eq _ 2 _

/-- **Model** `ε = 0` over `ℤ`, `p = 2`: `(p^ε, p^{1-ε}) = (1, 2)`, `2` is not a unit, `2` lies in
`√(2)`, and `2` is a non-zero-divisor of `ℤ`. -/
def paramZero : StrictNbhdParam 2 ℤ :=
  ⟨1, 2, by norm_num, fun h => by rw [Int.isUnit_iff] at h; omega,
    Ideal.le_radical (Ideal.mem_span_singleton.mpr (by norm_num)),
    mem_nonZeroDivisors_of_ne_zero (by norm_num)⟩

/-- **Model** (`ε = 0`, `p = 2`, `S = ℤ`): `Ha = 3` is a unit mod `2`; the section `u = 1`. -/
def sectionOrdinary : StrictNbhdSection 2 (3 : ℤ) paramZero :=
  ⟨1, Ideal.mem_span_singleton.mpr ⟨1, by norm_num [paramZero]⟩⟩

/-- `ε = 0`, `S = ℤ`, `p = 2`, `Ha = 1`: the section `u = 1`. -/
def sectionOne : StrictNbhdSection 2 (1 : ℤ) paramZero :=
  ⟨1, Ideal.mem_span_singleton.mpr ⟨0, by norm_num [paramZero]⟩⟩

/-- `ε = 0`, `S = ℤ`, `p = 2`, `Ha = 1`: the section `u = 3`. -/
def sectionThree : StrictNbhdSection 2 (1 : ℤ) paramZero :=
  ⟨3, Ideal.mem_span_singleton.mpr ⟨1, by norm_num [paramZero]⟩⟩

/-- `X*(0)` is the ordinary locus: for `p^ε = 1` (so `p^{1-ε} = p`), over `f` a section with
`u · Ha = 1` in `S/p` exists iff `Ha` is a unit modulo `p`. -/
theorem nonempty_strictNbhdSection_one_iff {S : Type*} [CommRing S] (p : ℕ) (ha : S)
    (ε : StrictNbhdParam p S) (hε : ε.ϖ = 1) :
    Nonempty (StrictNbhdSection p ha ε) ↔
      IsUnit (Ideal.Quotient.mk (Ideal.span {(p : S)}) ha) := by
  constructor
  · rintro ⟨u, hu⟩
    rw [hε] at hu
    refine isUnit_iff_exists_inv.mpr ⟨Ideal.Quotient.mk _ u, ?_⟩
    rw [mul_comm, ← map_mul, ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq]
    exact hu
  · rintro ⟨v, hv⟩
    obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective (↑v⁻¹ : S ⧸ Ideal.span {(p : S)})
    refine ⟨⟨u, ?_⟩⟩
    rw [hε, ← Ideal.Quotient.eq, map_mul, hu, ← hv, map_one]
    exact v.inv_mul

/-- At a supersingular point of `Spf ℤ` (`Ha = 2 = p`) no `X*(ε)` with `ε < 1` has a section:
`p^ε ∈ (2)` would make `p^{1-ε} = 2 / p^ε` a unit. (At `ε = 1` the section `u = 0` exists.) -/
theorem isEmpty_strictNbhdSection_two (ε : StrictNbhdParam 2 ℤ) :
    IsEmpty (StrictNbhdSection 2 (2 : ℤ) ε) :=
  ⟨fun s => by
    obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp s.mul_sub_mem
    have h := ε.mul_eq
    push_cast at hk h
    apply ε.nonunit
    refine IsUnit.of_mul_eq_one (s.u - k) (mul_left_cancel₀ (two_ne_zero (α := ℤ)) ?_)
    linear_combination ε.ϖ' * hk + h⟩

/-- No `X*(ε)` with `ε < 1` has a section at a point with `Ha = p`, over any `S` (`p` a
non-zero-divisor): `u · p − p^ε ∈ (p)` would make `p^{1-ε}` a unit. Without the non-zero-divisor
clause this fails over `𝔽₂` at `ϖ = ϖ' = 0`, where `u = 0` is a section at `Ha = 0`. -/
theorem isEmpty_strictNbhdSection_natCast {S : Type*} [CommRing S] (p : ℕ)
    (ε : StrictNbhdParam p S) : IsEmpty (StrictNbhdSection p (p : S) ε) := by
  refine ⟨fun s => ε.nonunit ?_⟩
  obtain ⟨k, hk⟩ := Ideal.mem_span_singleton'.mp s.mul_sub_mem
  have h1 : (p : S) * (1 - (s.u - k) * ε.ϖ') = 0 := by
    linear_combination ε.ϖ' * hk - ε.mul_eq
  have h2 := (mem_nonZeroDivisors_iff.mp ε.p_mem_nonZeroDivisors).2 _ (by rw [mul_comm]; exact h1)
  exact IsUnit.of_mul_eq_one_right (s.u - k) (by linear_combination -h2)

/-- On a ring with two components no `X*(ε)` with `ε < 1` has a section at a point that is
supersingular on one of them: over `ℤ × ℤ` (`p = 2`) at `Ha = (2, 3)`, `ϖ'₁` is even (`ϖ' ∈ √(2)`),
so `ϖ₁ = 2 / ϖ'₁` is odd, while `2 u₁ − ϖ₁ ∈ (2)` makes it even. Without the radical clause the
parameter `((2, 1), (1, 2))` (`ε = 1` on the first factor) has the section `u = (0, 1)`. -/
theorem isEmpty_strictNbhdSection_prod_two_three (ε : StrictNbhdParam 2 (ℤ × ℤ)) :
    IsEmpty (StrictNbhdSection 2 ((2, 3) : ℤ × ℤ) ε) :=
  ⟨fun s => by
    obtain ⟨n, hn⟩ := ε.mem_radical
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hn
    obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp s.mul_sub_mem
    have h1 := congrArg Prod.fst hc
    have h2 := congrArg Prod.fst hk
    have h3 := congrArg Prod.fst ε.mul_eq
    simp only [Prod.pow_fst, Prod.fst_mul, Prod.fst_sub, Prod.fst_natCast] at h1 h2 h3
    push_cast at h1 h2 h3
    obtain ⟨b, hb⟩ := Prime.dvd_of_dvd_pow Int.prime_two ⟨c.1, h1⟩
    have h4 : 2 * (2 * ((s.u.1 - k.1) * b)) = 2 := by
      linear_combination h3 - ε.ϖ.1 * hb + 2 * b * h2
    generalize (s.u.1 - k.1) * b = m at h4
    omega⟩

/-- The sections `u = 1` and `u = 3 = 1 · (1 + 2 · 1)` define the same point of `X*(0)`. -/
theorem strictNbhdPoints_one_eq_three :
    (Quot.mk _ sectionOne : StrictNbhdPoints 2 (1 : ℤ) paramZero) = Quot.mk _ sectionThree :=
  Quot.sound ⟨1, by norm_num [sectionOne, sectionThree, paramZero]⟩

/-- The fibre of `X*(ε)`, `ε < 1`, over a supersingular point of `Spf ℤ` is empty. -/
theorem isEmpty_strictNbhdPoints_two (ε : StrictNbhdParam 2 ℤ) :
    IsEmpty (StrictNbhdPoints 2 (2 : ℤ) ε) :=
  ⟨fun q => Quot.ind (β := fun _ => False)
    (fun s => (isEmpty_strictNbhdSection_two ε).false s) q⟩

/-- **Model** `ε = 0` over `𝔽₅[t]`: `(t^ε, t^{1-ε}) = (1, t)`, `t` is not a unit, `t` lies in
`√(t)`, and `t` is a non-zero-divisor. -/
def tiltedParamZero : TiltedStrictNbhdParam (Polynomial.X : Polynomial (ZMod 5)) :=
  haveI : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  ⟨1, Polynomial.X, one_mul _, Polynomial.not_isUnit_X,
    Ideal.le_radical (Ideal.mem_span_singleton_self _),
    mem_nonZeroDivisors_of_ne_zero Polynomial.X_ne_zero⟩

/-- Over `𝔽₅[t]` with `Ha = 2`, `t^ε = 1`: the section `u = 3` (`3 · 2 = 1`). -/
theorem three_mem_tiltedStrictNbhdPoints :
    (3 : Polynomial (ZMod 5)) ∈ tiltedStrictNbhdPoints 2 tiltedParamZero := by
  show (3 : Polynomial (ZMod 5)) * 2 = 1
  linear_combination (CharP.cast_eq_zero (Polynomial (ZMod 5)) 5)

/-- Where `Ha = 0` and `t^ε = 1` there is no section. -/
theorem tiltedStrictNbhdPoints_zero {S : Type*} [CommRing S] [Nontrivial S] {t : S}
    (ε : TiltedStrictNbhdParam t) (hε : ε.τ = 1) : tiltedStrictNbhdPoints (0 : S) ε = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun u hu => by
    simp [tiltedStrictNbhdPoints, hε] at hu

/-- A point with `Ha = 0` (supersingular) lies in no `𝔛'*(ε)`, for every parameter over a
nonzero `S`: `t^ε = 0` would give `t = t^ε t^{1-ε} = 0`, but `t` is a non-zero-divisor. Without
that clause `τ = τ' = 0` (at `t = 0`) puts `u = 0` in the fibre over every point. -/
theorem tiltedStrictNbhdPoints_zero_eq_empty {S : Type*} [CommRing S] [Nontrivial S] {t : S}
    (ε : TiltedStrictNbhdParam t) : tiltedStrictNbhdPoints (0 : S) ε = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun u hu => by
    have h : ε.τ = 0 := by rw [← hu.out, mul_zero]
    apply nonZeroDivisors.ne_zero ε.t_mem_nonZeroDivisors
    rw [← ε.mul_eq, h, zero_mul]

/-- On a ring with two components a point with `|Ha| = |t|` on one of them lies in no `𝔛'*(ε)`
with `ε < 1`: over `𝔽₅[t] × 𝔽₅[t]` with `t = (t, t)` and `Ha = (t, 1)`, `τ'₁` is divisible by `t`
(`τ' ∈ √(t)`) and `τ₁ = u₁ t` is too, so `t² ∣ t`. Without the radical clause the parameter
`((t, 1), (1, t))` (`ε = 1` on the first factor) puts `u = 1` in the fibre. -/
theorem tiltedStrictNbhdPoints_prod_X_one_eq_empty
    (ε : TiltedStrictNbhdParam
      ((Polynomial.X, Polynomial.X) : Polynomial (ZMod 5) × Polynomial (ZMod 5))) :
    tiltedStrictNbhdPoints ((Polynomial.X, 1) : Polynomial (ZMod 5) × Polynomial (ZMod 5)) ε =
      ∅ := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  refine Set.eq_empty_iff_forall_notMem.mpr fun u hu => ?_
  obtain ⟨n, hn⟩ := ε.mem_radical
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hn
  have h1 := congrArg Prod.fst hc
  have h2 := congrArg Prod.fst hu.out
  have h3 := congrArg Prod.fst ε.mul_eq
  simp only [Prod.pow_fst, Prod.fst_mul] at h1 h2 h3
  obtain ⟨d, hd⟩ := Prime.dvd_of_dvd_pow Polynomial.prime_X ⟨c.1, h1⟩
  rw [← h2, hd] at h3
  apply Polynomial.not_isUnit_X (R := ZMod 5)
  refine IsUnit.of_mul_eq_one (u.1 * d) (mul_left_cancel₀ Polynomial.X_ne_zero ?_)
  linear_combination h3

/-- The ordinary locus is Mathlib's basic open set of `Ha`. -/
theorem ordinaryLocus_eq_basicOpen {S : Type*} [CommRing S] (p : ℕ) [CharP S p] (ha : S) :
    ordinaryLocus p ha = PrimeSpectrum.basicOpen ha :=
  rfl

/-- Where `Ha = 0` (supersingular everywhere) the ordinary locus is empty. -/
theorem ordinaryLocus_zero : ordinaryLocus 2 (0 : ZMod 2) = ⊥ :=
  PrimeSpectrum.basicOpen_zero

/-- The ordinary locus is empty iff the Hasse invariant is nilpotent. -/
theorem ordinaryLocus_eq_bot_iff {S : Type*} [CommRing S] (p : ℕ) [CharP S p] (ha : S) :
    ordinaryLocus p ha = ⊥ ↔ IsNilpotent ha :=
  PrimeSpectrum.basicOpen_eq_bot_iff ha

/-- `(ℤ/2)^1` carries a `Γ₁(2)`-structure. -/
theorem gammaOneLevel_nonempty : Nonempty (GammaOneLevel 2 1 1 (Fin 1 → ZMod (2 ^ 1))) :=
  ⟨AddEquiv.refl _⟩

/-- `ℤ/4` carries no `Γ₁(2)`-structure for `g = 1` (it is not `ℤ/2`). -/
theorem gammaOneLevel_isEmpty : IsEmpty (GammaOneLevel 2 1 1 (ZMod 4)) :=
  ⟨fun e => by
    have := Nat.card_congr (AddEquiv.toEquiv e)
    simp [Nat.card_eq_fintype_card, ZMod.card] at this⟩

/-- `ℤ/4` has the order of `(ℤ/2)²` but is not isomorphic to it as a group, so it carries no
`Γ₁(2)`-structure for `g = 2`. -/
theorem gammaOneLevel_zmod4_isEmpty : IsEmpty (GammaOneLevel 2 2 1 (ZMod 4)) := by
  refine ⟨fun e => ?_⟩
  have e' : ZMod 4 ≃+ (Fin 2 → ZMod (2 ^ 1)) := e
  have h2 : ∀ v : Fin 2 → ZMod (2 ^ 1), v + v = 0 := by decide
  have h : e' (1 + 1) = e' 0 := by rw [map_add, h2, map_zero]
  exact absurd (e'.injective h) (by decide)

/-- The isogeny with trivial kernel is injective. -/
theorem injective_anticanonicalIsogeny_bot {G : Type*} [AddCommGroup G] :
    Function.Injective (anticanonicalIsogeny (⊥ : AddSubgroup G)) :=
  (injective_iff_map_eq_zero _).2 fun x hx =>
    AddSubgroup.mem_bot.1 ((QuotientAddGroup.eq_zero_iff x).1 hx)

/-- Test of the ordinary locus (`nt-def-ordinary-locus-2`), fibrewise: at a geometric point of
an ordinary `A` the canonical subgroup is `C_m(k̄) = 0` and `A[p^m](k̄) ≅ (ℤ/p^m)^g`, so
`D_m^ord = A[p^m]/C_m ≅ (ℤ/p^m)^g`: the fibre of `X^ord_{Γ₁(p^m)} → X^ord` is non-empty. -/
theorem nonempty_gammaOneLevel_levelSubgroup_bot {G : Type*} [AddCommGroup G] (p g m : ℕ)
    (h : AddSubgroup.torsionBy G ((p : ℤ) ^ m) ≃+ (Fin g → ZMod (p ^ m))) :
    Nonempty (GammaOneLevel p g m (levelSubgroup p m (⊥ : AddSubgroup G))) :=
  ⟨((AddSubgroup.torsionBy G ((p : ℤ) ^ m)).equivMapOfInjective (anticanonicalIsogeny ⊥)
    injective_anticanonicalIsogeny_bot).symm.trans h⟩

/-- The ordinary locus at `g = 1`, `p = 2`, `m = 2`, `A[4](k̄) = ℤ/4`, `C_2 = 0`:
`D_2^ord = ℤ/4` carries a `Γ₁(4)`-structure. -/
theorem nonempty_gammaOneLevel_levelSubgroup_zmod4 :
    Nonempty (GammaOneLevel 2 1 2 (levelSubgroup 2 2 (⊥ : AddSubgroup (ZMod 4)))) :=
  nonempty_gammaOneLevel_levelSubgroup_bot 2 1 2
    (((AddEquiv.addSubgroupCongr torsionBy_zmod_four_eq_top).trans AddSubgroup.topEquiv).trans
      (AddEquiv.funUnique (Fin 1) (ZMod 4)).symm)

/-- Pulling back the tower `n ↦ n / 2` along `{0}`: `3 / 2 / 2 = 0`, so `3` lies at level `2`. -/
theorem three_mem_towerRestrict :
    (3 : ℕ) ∈ towerRestrict (T := fun _ => ℕ) (fun _ n => n / 2) {0} 2 := by
  simp [towerRestrict]

/-- `4 / 2 / 2 = 1 ≠ 0`, so `4` does not lie at level `2`. -/
theorem four_not_mem_towerRestrict :
    (4 : ℕ) ∉ towerRestrict (T := fun _ => ℕ) (fun _ n => n / 2) {0} 2 := by
  simp [towerRestrict]

/-- With trivial canonical subgroup, `D = ℤ/2 = E[2]` is of anticanonical type (`g = m = 1`). -/
theorem top_mem_anticanonicalLocus :
    (⊤ : AddSubgroup (ZMod 2)) ∈ anticanonicalLocus 2 1 1 0 ⊥ := by
  refine ⟨fun x _ => ?_,
    ⟨AddSubgroup.topEquiv.trans (AddEquiv.funUnique (Fin 1) (ZMod 2)).symm⟩,
    fun _ _ _ _ => by simp, fun x _ hx _ => ?_⟩
  · rw [AddSubgroup.torsionBy, Submodule.mem_toAddSubgroup, Submodule.mem_torsionBy_iff]
    exact zmod_two_zsmul x
  · exact (AddSubgroup.mem_bot).mp hx

/-- `E[4] ⊇ (ℤ/2)²` (`g = 1`, `m = 2`): `D = (ℤ/2)²` has the order `4 = p^{mg}` of a
`Γ₀(4)`-structure but is not `≅ ℤ/4`, so it is not one. -/
theorem top_not_mem_anticanonicalLocus_klein :
    (⊤ : AddSubgroup (ZMod 2 × ZMod 2)) ∉ anticanonicalLocus 2 1 2 0 ⊥ := fun h => by
  obtain ⟨f⟩ := h.2.1
  have h2 : (2 : ℕ) • f.symm (fun _ => 1) = 0 :=
    Subtype.ext (by rw [AddSubgroup.coe_nsmul, AddSubgroup.coe_zero]; exact zmod_two_sq_nsmul _)
  have h3 := congrArg f h2
  rw [map_nsmul, f.apply_symm_apply, map_zero] at h3
  exact absurd (congrFun h3 0) (by decide)

/-- `D = C` is not of anticanonical type. -/
theorem top_not_mem_anticanonicalLocus_top :
    (⊤ : AddSubgroup (ZMod 2)) ∉ anticanonicalLocus 2 1 1 0 ⊤ := fun h =>
  absurd (h.2.2.2 1 (AddSubgroup.mem_top 1) (AddSubgroup.mem_top 1)
    (by simpa using zmod_two_zsmul 1)) (by decide)

/-- A `D ≅ ℤ/2` that is not totally isotropic is excluded (`ℤ/2` with the pairing
`(x, y) ↦ xy`, `e(1, 1) = 1 ≠ 0`), though it is free and meets `C = 0` trivially. -/
theorem top_not_mem_anticanonicalLocus_not_isotropic :
    (⊤ : AddSubgroup (ZMod 2)) ∉
      anticanonicalLocus 2 1 1 (AddMonoidHom.mul : ZMod 2 →+ ZMod 2 →+ ZMod 2) ⊥ := by
  rintro ⟨-, -, hiso, -⟩
  have h := hiso 1 (AddSubgroup.mem_top 1) 1 (AddSubgroup.mem_top 1)
  revert h
  simp only [AddMonoidHom.mul_apply]
  decide

/-- The standard symplectic pairing `e(x, y) = x₁y₂ − x₂y₁` on `E[2] = (ℤ/2)²`. -/
def symplecticPairing : (ZMod 2 × ZMod 2) →+ (ZMod 2 × ZMod 2) →+ ZMod (2 ^ 1) :=
  AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (fun y => x.1 * y.2 - x.2 * y.1)
    (fun a b => by simp only [Prod.fst_add, Prod.snd_add]; ring))
    (fun a b => by ext y; simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply,
      Prod.fst_add, Prod.snd_add]; ring)

/-- **Model** (`g = m = 1`, `p = 2`): in `E[2] = (ℤ/2)²` with the symplectic pairing and the
canonical subgroup `C = ℤ/2 × 0`, the complement `D = 0 × ℤ/2` is of anticanonical type. -/
theorem prod_bot_top_mem_anticanonicalLocus :
    (⊥ : AddSubgroup (ZMod 2)).prod (⊤ : AddSubgroup (ZMod 2)) ∈
      anticanonicalLocus 2 1 1 symplecticPairing ((⊤ : AddSubgroup (ZMod 2)).prod ⊥) := by
  refine ⟨fun x _ => ?_, ⟨?_⟩, fun x hx y hy => ?_, fun x hx hc _ => ?_⟩
  · rw [AddSubgroup.torsionBy, Submodule.mem_toAddSubgroup, Submodule.mem_torsionBy_iff]
    exact zmod_two_sq_zsmul x
  · exact
      { toFun := fun x _ => x.1.2
        invFun := fun y => ⟨(0, y 0), AddSubgroup.mem_prod.2
          ⟨AddSubgroup.zero_mem _, AddSubgroup.mem_top _⟩⟩
        left_inv := fun x => Subtype.ext (Prod.ext
          (AddSubgroup.mem_bot.1 (AddSubgroup.mem_prod.1 x.2).1).symm rfl)
        right_inv := fun y => funext fun i => by rw [Subsingleton.elim i 0]
        map_add' := fun _ _ => rfl }
  · rw [AddSubgroup.mem_prod, AddSubgroup.mem_bot] at hx hy
    simp [symplecticPairing, hx.1, hy.1]
  · rw [AddSubgroup.mem_prod, AddSubgroup.mem_bot] at hx hc
    exact Prod.ext hx.1 hc.2

/-- The isogeny has kernel exactly the canonical subgroup. -/
theorem ker_anticanonicalIsogeny {G : Type*} [AddCommGroup G] (C : AddSubgroup G) :
    (anticanonicalIsogeny C).ker = (QuotientAddGroup.mk' C).ker ∧
      (anticanonicalIsogeny C).ker = C :=
  ⟨rfl, QuotientAddGroup.ker_mk' C⟩

/-- A point of `G` dies under the isogeny iff it lies in `C`. -/
theorem anticanonicalIsogeny_eq_zero_iff {G : Type*} [AddCommGroup G] (C : AddSubgroup G)
    (x : G) : anticanonicalIsogeny C x = 0 ↔ x ∈ C :=
  QuotientAddGroup.eq_zero_iff x

/-- For `C = 0` on `ℤ/4` the isogeny does not kill `1`. -/
theorem anticanonicalIsogeny_bot_one_ne_zero :
    anticanonicalIsogeny (⊥ : AddSubgroup (ZMod 4)) 1 ≠ 0 :=
  fun h => by
    rw [anticanonicalIsogeny_eq_zero_iff, AddSubgroup.mem_bot] at h
    exact absurd h (by decide)

/-- `D_m` is the image of `A[p^m]` under Mathlib's quotient map `G → G / C`
(`AddSubgroup.map`). -/
theorem levelSubgroup_eq_map {G : Type*} [AddCommGroup G] (p m : ℕ) (C : AddSubgroup G) :
    levelSubgroup p m C =
      AddSubgroup.map (QuotientAddGroup.mk' C) (AddSubgroup.torsionBy G ((p : ℤ) ^ m)) :=
  rfl

/-- For `A[4] = ℤ/4` with `C = 0`, the point `1` of exact order `4` lies in `D_2`. -/
theorem mk_one_mem_levelSubgroup :
    (QuotientAddGroup.mk (1 : ZMod 4) : ZMod 4 ⧸ (⊥ : AddSubgroup (ZMod 4))) ∈
      levelSubgroup 2 2 ⊥ :=
  ⟨1, by
    rw [SetLike.mem_coe, AddSubgroup.torsionBy, Submodule.mem_toAddSubgroup,
      Submodule.mem_torsionBy_iff]
    rfl, rfl⟩

/-- `D_m = A[p^m]/C_m` is `0` when `C_m` is all of `A[p^m]`; this is the image of `A[p^m]` under
Mathlib's `AddSubgroup.map`. -/
theorem levelSubgroup_torsionBy_self {G : Type*} [AddCommGroup G] (p m : ℕ) :
    levelSubgroup p m (AddSubgroup.torsionBy G ((p : ℤ) ^ m)) = ⊥ :=
  QuotientAddGroup.map_mk'_self _

end SiegelModularVariety
