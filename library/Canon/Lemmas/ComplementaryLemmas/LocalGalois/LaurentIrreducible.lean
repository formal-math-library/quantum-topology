import Canon.Lemmas.ComplementaryLemmas.LocalGalois.LaurentModule
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# `L_r(a(π))` is irreducible when `r` and `s` are prime to each other

Let `k` contain the `r`-th roots of unity. An element of the Galois group of `k((π))` sends `π₁` to
`ζ π₁` with `ζ^r = 1`, so it carries `a(π₁)` to `a(ζ π₁)`. If `r` and the pole order `s` of `a` are
prime to each other and `ζ ≠ 1`, the difference `a(ζ π₁) - a(π₁)` still has a pole of order `s`,
prime to `p`; so the conjugates of the character `L_1(a(π₁))` are pairwise different, and the module
`L_r(a(π))` that it induces is irreducible (`isIrreducible_module`).
-/

open HahnSeries Module

noncomputable section

namespace ComplementaryLemmas.LocalGalois

section Twist

variable {k : Type*} [Field k]

/-- The substitution `π ↦ ζ π` in Laurent series. -/
def laurentTwist (ζ : kˣ) : LaurentSeries k →+* LaurentSeries k where
  toFun f := ⟨fun n => ((ζ ^ n : kˣ) : k) * f.coeff n, f.isPWO_support.mono fun n hn =>
    right_ne_zero_of_mul hn⟩
  map_one' := by
    ext n
    rw [HahnSeries.coeff_one]
    show _ * (1 : LaurentSeries k).coeff n = _
    rw [HahnSeries.coeff_one]
    split_ifs with h
    · rw [h, zpow_zero, Units.val_one, one_mul]
    · rw [mul_zero]
  map_zero' := by ext n; exact mul_zero _
  map_add' f g := by ext n; exact mul_add _ _ _
  map_mul' f g := by
    ext n
    show _ * (f * g).coeff n = _
    rw [HahnSeries.coeff_mul, HahnSeries.coeff_mul, Finset.mul_sum]
    refine Finset.sum_congr ?_ fun ij hij => ?_
    · ext ij
      simp [zpow_ne_zero]
    · rw [← (Finset.mem_antidiagonal.1 hij).2.2, zpow_add, Units.val_mul]
      exact mul_mul_mul_comm _ _ _ _

/-- The coefficients of `f(ζ π)`. -/
theorem coeff_laurentTwist (ζ : kˣ) (f : LaurentSeries k) (n : ℤ) :
    (laurentTwist ζ f).coeff n = ((ζ ^ n : kˣ) : k) * f.coeff n := rfl

/-- The substitution `π₁ ↦ ζ π₁`, `ζ^r = 1`, fixes the series in `π₁^r`. -/
theorem laurentTwist_laurentPower {r : ℕ+} {ζ : kˣ} (hζ : ζ ^ (r : ℕ) = 1) (f : LaurentSeries k) :
    laurentTwist ζ (laurentPower k r f) = laurentPower k r f := by
  ext m
  rw [coeff_laurentTwist]
  by_cases h : ((r : ℕ) : ℤ) ∣ m
  · obtain ⟨n, rfl⟩ := h
    rw [zpow_mul, zpow_natCast, hζ, one_zpow, Units.val_one, one_mul]
  · rw [coeff_laurentPower_of_not_dvd r f h, mul_zero]

/-- If `f` has a pole of order `s` and `ζ^s ≠ 1`, then `f(ζ π) - f(π)` has a pole of order `s`. -/
theorem order_laurentTwist_sub {ζ : kˣ} {f : LaurentSeries k} {s : ℕ} (hf : f.order = -(s : ℤ))
    (hs : 0 < s) (hζ : ζ ^ s ≠ 1) : (laurentTwist ζ f - f).order = -(s : ℤ) := by
  have hf0 : f ≠ 0 := by rintro rfl; rw [order_zero] at hf; omega
  have h1 : (laurentTwist ζ f - f).coeff (-(s : ℤ)) ≠ 0 := by
    rw [HahnSeries.coeff_sub, coeff_laurentTwist, ← sub_one_mul]
    refine mul_ne_zero (sub_ne_zero.2 fun h => hζ ?_) ?_
    · rw [Units.val_eq_one, zpow_neg, inv_eq_one, zpow_natCast] at h
      exact h
    · rw [← hf]
      exact coeff_order_eq_zero.not.2 hf0
  refine le_antisymm (order_le_of_coeff_ne_zero h1) ?_
  by_contra hlt
  push Not at hlt
  have h2 : (laurentTwist ζ f - f).coeff (laurentTwist ζ f - f).order ≠ 0 :=
    coeff_order_eq_zero.not.2 fun h => h1 (by rw [h]; rfl)
  refine h2 ?_
  rw [HahnSeries.coeff_sub, coeff_laurentTwist, coeff_eq_zero_of_lt_order (hf ▸ hlt), mul_zero,
    sub_zero]

end Twist

open LocalGaloisGroup

variable {E k Ks : Type*} [Field E] [Field k] [Field Ks] [Algebra (LaurentSeries k) Ks]
  [IsSepClosure (LaurentSeries k) Ks] {p : ℕ} [Fact p.Prime] [CharP k p]
  (D : LaurentDatum E k Ks p)

/-- If `k` contains the `r`-th roots of unity, every `τ` in the Galois group sends `f(π₁)` to
`f(ζ π₁)` for some `ζ` with `ζ^r = 1`. -/
theorem exists_apply_embedding {ζ₀ : k} (hζ₀ : IsPrimitiveRoot ζ₀ D.r)
    (τ : Gal(Ks/LaurentSeries k)) :
    ∃ ζ : kˣ, ζ ^ (D.r : ℕ) = 1 ∧
      ∀ f, τ (D.embedding f) = D.embedding (laurentTwist ζ f) := by
  obtain ⟨ϖ, hϖ⟩ : ∃ ϖ : Ks, D.embedding (single (1 : ℤ) (1 : k)) = ϖ := ⟨_, rfl⟩
  have hϖr : ϖ ^ (D.r : ℕ) = algebraMap (LaurentSeries k) Ks (single 1 1) := by
    rw [← hϖ]
    have h := congrArg (tameEmbedding D) (tameRoot_pow_self k D.r)
    rw [map_pow, AlgHom.commutes] at h
    exact h
  have hϖ0 : ϖ ≠ 0 := by
    rw [← hϖ]
    exact (_root_.map_ne_zero _).2 (HahnSeries.single_ne_zero one_ne_zero)
  have hu : (τ ϖ / ϖ) ^ (D.r : ℕ) = 1 := by
    rw [div_pow, ← map_pow, hϖr, AlgEquiv.commutes, ← hϖr, div_self (pow_ne_zero _ hϖ0)]
  have h1 : IsPrimitiveRoot (D.embedding (HahnSeries.C ζ₀)) D.r :=
    hζ₀.map_of_injective (f := D.embedding.comp HahnSeries.C) (RingHom.injective _)
  obtain ⟨i, -, hi⟩ := h1.eq_pow_of_pow_eq_one hu
  have hζ0 : ζ₀ ≠ 0 := hζ₀.ne_zero D.r.ne_zero
  have hζ : (Units.mk0 ζ₀ hζ0 ^ i) ^ (D.r : ℕ) = 1 := by
    ext
    rw [← pow_mul, mul_comm, pow_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
      Units.val_mk0, hζ₀.pow_eq_one, one_pow, Units.val_one]
  refine ⟨Units.mk0 ζ₀ hζ0 ^ i, hζ, fun f => ?_⟩
  -- both sides are maps of extensions of `k((π))`, so it is enough to compare them at `π₁`
  let φ₁ : TameField k D.r →ₐ[LaurentSeries k] Ks := τ.toAlgHom.comp (tameEmbedding D)
  let φ₂ : TameField k D.r →ₐ[LaurentSeries k] Ks :=
    { (D.embedding.comp (laurentTwist (Units.mk0 ζ₀ hζ0 ^ i)) : TameField k D.r →+* Ks) with
      commutes' := fun f => by
        show D.embedding (laurentTwist _ (laurentPower k D.r f)) = _
        rw [laurentTwist_laurentPower hζ, D.embedding_laurentPower] }
  have h2 : φ₁ (tameRoot k D.r) = φ₂ (tameRoot k D.r) := by
    show τ (D.embedding (single (1 : ℤ) (1 : k))) =
      D.embedding (laurentTwist (Units.mk0 ζ₀ hζ0 ^ i) (single (1 : ℤ) (1 : k)))
    have e : laurentTwist (Units.mk0 ζ₀ hζ0 ^ i) (single (1 : ℤ) (1 : k)) =
        HahnSeries.C ζ₀ ^ i * single (1 : ℤ) (1 : k) := by
      ext n
      rw [coeff_laurentTwist, ← map_pow, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul,
        smul_eq_mul]
      by_cases hn : n = 1
      · rw [hn, zpow_one, Units.val_pow_eq_pow_val, Units.val_mk0]
      · rw [HahnSeries.coeff_single_of_ne hn, mul_zero, mul_zero]
    rw [e, map_mul, map_pow, hi, hϖ, div_mul_cancel₀ _ hϖ0]
  exact DFunLike.congr_fun (algHom_ext_tameField h2) f

/-- If `k` contains the `r`-th roots of unity then `G₁` is normal. -/
theorem normal_G₁ {ζ₀ : k} (hζ₀ : IsPrimitiveRoot ζ₀ D.r) : D.G₁.Normal where
  conj_mem σ hσ τ := by
    rintro ⟨_, f, rfl⟩
    obtain ⟨ζ, -, hζ⟩ := exists_apply_embedding D hζ₀ τ⁻¹
    show τ (σ (τ⁻¹ (D.embedding f))) = D.embedding f
    rw [hζ, show σ (D.embedding (laurentTwist ζ f)) = D.embedding (laurentTwist ζ f) from
      hσ ⟨_, _, rfl⟩, ← hζ]
    exact AlgEquiv.apply_symm_apply τ _

/-- If `k` contains the `r`-th roots of unity and `r` is prime to the pole order `s`, the module
`L_r(a(π))` is irreducible. -/
theorem isIrreducible_module {ζ₀ : k} (hζ₀ : IsPrimitiveRoot ζ₀ D.r)
    (hrs : (D.r : ℕ).Coprime D.s) :
    Representation.IsIrreducible (V := Representation.coindV D.G₁.subtype D.rankOne) D.module := by
  have : IsSepClosed Ks := IsSepClosure.sep_closed (LaurentSeries k)
  have : CharP Ks p := charP_extension k Ks p
  have := normal_G₁ D hζ₀
  obtain ⟨⟨y, hy⟩⟩ := ArtinSchreier.nonempty_root (p := p) (D.embedding D.a)
  have hroot : ∀ n : D.G₁, n.1 y ^ p - n.1 y = D.embedding D.a := fun n => by
    rw [← map_pow, ← map_sub, hy]
    exact n.2 ⟨_, D.a, rfl⟩
  choose i hi using fun n : D.G₁ => ArtinSchreier.exists_eq_add_natCast ⟨_, hroot n⟩ ⟨y, hy⟩
  have hi' : ∀ n : D.G₁, n.1 y = y - i n := fun n => eq_sub_of_add_eq (hi n).symm
  refine isIrreducible_coind (χ := fun n => D.ψ (i n)) (fun n φ =>
    ArtinSchreier.representation_apply D.ψ (fun σ : D.G₁ => σ.2 ⟨_, D.a, rfl⟩) (σ := n) ⟨y, hy⟩
      (hi' n) φ) (ArtinSchreier.finrank_stalk D.ψ (D.embedding D.a)) fun x hx => ?_
  obtain ⟨ζ, hζr, hζ⟩ := exists_apply_embedding D hζ₀ x⁻¹
  have hζ1 : ζ ≠ 1 := fun h1 => hx (by
    rw [← inv_mem_iff]
    rintro ⟨_, f, rfl⟩
    have e : laurentTwist (1 : kˣ) f = f := by
      ext n
      rw [coeff_laurentTwist, one_zpow, Units.val_one, one_mul]
    exact (hζ f).trans (by rw [h1, e]))
  have hζs : ζ ^ (D.s : ℕ) ≠ 1 := fun h1 => hζ1 (by
    rw [← orderOf_eq_one_iff]
    exact Nat.eq_one_of_dvd_coprimes hrs (orderOf_dvd_of_pow_eq_one hζr)
      (orderOf_dvd_of_pow_eq_one h1))
  have hz : (x⁻¹ y - y) ^ p - (x⁻¹ y - y) = D.embedding (laurentTwist ζ D.a - D.a) := by
    have h1 : x⁻¹ y ^ p - x⁻¹ y = D.embedding (laurentTwist ζ D.a) := by
      rw [← map_pow, ← map_sub, ← hζ, hy]
    rw [map_sub D.embedding, ← h1, ← hy, sub_pow_char]
    ring
  obtain ⟨n, hn⟩ := exists_apply_ne D D.s.pos D.coprime.2
    (order_laurentTwist_sub D.order_a D.s.pos hζs) hz
  refine ⟨n, fun h => hn ?_⟩
  -- the conjugate of `n` moves `y` by as much as `n` moves `x⁻¹ y`
  obtain ⟨m, hm⟩ : ∃ m : D.G₁, m = ⟨x * n * x⁻¹, ‹D.G₁.Normal›.conj_mem n n.2 x⟩ := ⟨_, rfl⟩
  have h1 : n.1 (x⁻¹ y) = x⁻¹ y - i m := by
    have h2 : x⁻¹ (m.1 y) = x⁻¹ (y - i m) := by rw [hi' m]
    rw [map_sub, map_natCast] at h2
    rw [← h2, hm]
    exact (AlgEquiv.symm_apply_apply x _).symm
  have h3 : (i m : ZMod p) = i n := by
    by_contra hne
    refine addChar_ne_one D.ψ_ne_one (sub_ne_zero.2 hne) ?_
    rw [AddChar.map_sub_eq_div, hm, h]
    exact div_self (D.ψ.val_isUnit _).ne_zero
  have h4 : (i m : Ks) = i n := by
    rw [CharP.natCast_eq_natCast Ks p, ← ZMod.natCast_eq_natCast_iff]
    exact h3
  rw [map_sub, h1, hi' n, h4]
  ring

/-- Over an algebraically closed field `k` the module `L_r(a(π))` is irreducible as soon as `r` is
prime to the pole order `s`. -/
theorem isIrreducible_module_of_isAlgClosed [IsAlgClosed k] (hrs : (D.r : ℕ).Coprime D.s) :
    Representation.IsIrreducible (V := Representation.coindV D.G₁.subtype D.rankOne) D.module := by
  have : NeZero ((D.r : ℕ) : k) := ⟨fun h => (Fact.out : p.Prime).one_lt.ne'
    (Nat.eq_one_of_dvd_coprimes D.coprime.1 ((CharP.cast_eq_zero_iff k p _).1 h) dvd_rfl)⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k (D.r : ℕ)
  exact isIrreducible_module D hζ hrs

end ComplementaryLemmas.LocalGalois
