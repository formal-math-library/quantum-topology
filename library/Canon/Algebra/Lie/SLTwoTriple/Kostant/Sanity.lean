import Canon.Algebra.Lie.SLTwoTriple.Kostant
import Canon.AlgebraicGeometry.Group.Reductive.RootDatum.Basic
import Canon.Lemmas.ComplementaryLemmas.BinaryCubic
import Canon.Lemmas.ComplementaryLemmas.PolynomialFamily

noncomputable section

open LieAlgebra LieAlgebra.SpecialLinear

attribute [local instance 100] LieRing.ofAssociativeRing

namespace ComplementaryLemmas.Sl2Homomorphism

open PolynomialFamily Matrix.SpecialLinearGroup

section General

variable {k G L : Type*} [Field k] [Infinite k] [Group G] [LieRing L] [LieAlgebra k L]
  {Ad : Representation k G L}

/-- If `t ↦ φ(1 + t Eᵢⱼ)` is a polynomial family, then `n!` times its coefficient `n` is the `n`-th
power of its coefficient one. -/
lemma factorial_smul_coeff_of_transvection {A : Type*} [Ring A] [Algebra k A]
    (φ : Matrix.SpecialLinearGroup (Fin 2) k →* A) {i j : Fin 2} (hij : i ≠ j) {P : Polynomial A}
    (h : ∀ t : k, φ (transvection hij t) = P.sum fun n a => t ^ n • a) (n : ℕ) :
    n.factorial • P.coeff n = P.coeff 1 ^ n := by
  refine PolynomialFamily.factorial_smul_coeff (k := k) (fun s t => ?_) ?_ n
  · rw [← sum_eq_eval, ← sum_eq_eval, ← sum_eq_eval, ← h, ← h, ← h, BinaryCubic.transvection_add, map_mul]
  · rw [← sum_eq_eval, ← h, transvection_coeff_zero, map_one]

/-- Characterisation: in characteristic zero `Ad(ϕ(1 + t E₁₂)) = exp (t ad e)`, a finite sum. Catches a
derivative taken at another parameter than zero, or of another one-parameter subgroup.
Catalogue: rt-con-standing-data-appendix-b-sl2-homomorphism-associated-element. -/
theorem exists_transvection_eq_sum [CharZero k] (ϕ : LieAlgebra.Sl2Homomorphism k G L Ad) :
    ∃ N, ∀ t : k, Ad (ϕ.toMonoidHom (transvection zero_ne_one t)) =
      ∑ n ∈ Finset.range N, (t ^ n / n.factorial) • ad k L ϕ.nilpotent ^ n := by
  obtain ⟨P, hP, h⟩ := ϕ.map_transvection_upper
  refine ⟨P.natDegree + 1, fun t => ?_⟩
  rw [h, P.sum_over_range fun n => smul_zero _]
  refine Finset.sum_congr rfl fun n _ => ?_
  have h1 := factorial_smul_coeff_of_transvection (Ad.comp ϕ.toMonoidHom) zero_ne_one h n
  rw [hP] at h1
  rw [LieAlgebra.Sl2Homomorphism.nilpotent, ← h1, ← Nat.cast_smul_eq_nsmul k, smul_smul,
    div_mul_cancel₀ _ (Nat.cast_ne_zero.2 n.factorial_ne_zero)]

variable (k) in
/-- `E₁₂`. -/
abbrev upper : sl (Fin 2) k := single 0 1 zero_ne_one 1

variable (k) in
/-- `E₂₁`. -/
abbrev lower : sl (Fin 2) k := single 1 0 one_ne_zero 1

omit [Infinite k] in
lemma lie_lie_upper : ⁅⁅upper k, lower k⁆, upper k⁆ = (2 : k) • upper k := by
  refine Subtype.ext (Matrix.ext fun i j => ?_)
  fin_cases i <;> fin_cases j <;>
    simp [LieRing.of_associative_ring_bracket, Matrix.mul_apply, Matrix.single, one_add_one_eq_two]

omit [Infinite k] in
lemma lie_lie_lower : ⁅⁅lower k, upper k⁆, lower k⁆ = (2 : k) • lower k := by
  refine Subtype.ext (Matrix.ext fun i j => ?_)
  fin_cases i <;> fin_cases j <;>
    simp [LieRing.of_associative_ring_bracket, Matrix.mul_apply, Matrix.single, one_add_one_eq_two]

omit [Infinite k] in
lemma eq_smul_add (x : sl (Fin 2) k) :
    x = x.val 0 1 • upper k + x.val 1 0 • lower k + x.val 0 0 • ⁅upper k, lower k⁆ := by
  have htr : x.val 1 1 = -x.val 0 0 :=
    eq_neg_of_add_eq_zero_right ((Matrix.trace_fin_two x.val).symm.trans x.2)
  refine Subtype.ext (Matrix.ext fun i j => ?_)
  fin_cases i <;> fin_cases j <;>
    simp [LieRing.of_associative_ring_bracket, Matrix.mul_apply, Matrix.single, htr]

/-- Characterisation: away from characteristic two, `ϕ` determines its differential. Catches a
differential that is not tied to `ϕ`.
Catalogue: rt-con-standing-data-appendix-b-sl2-homomorphism-associated-element. -/
theorem diff_eq_of_toMonoidHom_eq (h2 : (2 : k) ≠ 0) (ϕ ψ : LieAlgebra.Sl2Homomorphism k G L Ad)
    (h : ϕ.toMonoidHom = ψ.toMonoidHom) : ϕ.diff = ψ.diff := by
  have key : ∀ {i j : Fin 2} (hij : i ≠ j) {a b : L},
      (∃ P : Polynomial (Module.End k L), P.coeff 1 = ad k L a ∧
        ∀ t : k, Ad (ϕ.toMonoidHom (transvection hij t)) = P.sum fun n A => t ^ n • A) →
      (∃ P : Polynomial (Module.End k L), P.coeff 1 = ad k L b ∧
        ∀ t : k, Ad (ψ.toMonoidHom (transvection hij t)) = P.sum fun n A => t ^ n • A) →
      ∀ x : L, ⁅a, x⁆ = ⁅b, x⁆ := by
    rintro i j hij a b ⟨P, hP, hP'⟩ ⟨Q, hQ, hQ'⟩ x
    obtain rfl : P = Q := eq_of_forall_sum_eq (k := k) fun t => by rw [← hP', ← hQ', h]
    rw [← ad_apply k L, ← ad_apply k L, ← hP, ← hQ]
  have he := key zero_ne_one ϕ.map_transvection_upper ψ.map_transvection_upper
  have hf := key one_ne_zero ϕ.map_transvection_lower ψ.map_transvection_lower
  have aux : ∀ {a a' b b' : L}, (∀ x : L, ⁅a, x⁆ = ⁅a', x⁆) → (∀ x : L, ⁅b, x⁆ = ⁅b', x⁆) →
      ⁅⁅a, b⁆, a⁆ = (2 : k) • a → ⁅⁅a', b'⁆, a'⁆ = (2 : k) • a' → a = a' := by
    intro a a' b b' ha hb h1 h2'
    refine smul_right_injective L h2 (?_ : (2 : k) • a = (2 : k) • a')
    rw [← h1, ← h2', ← ha b', ← lie_skew a b', ← hb, lie_skew, ← lie_skew, ha, lie_skew]
  have h01 := aux he hf (by rw [← LieHom.map_lie, ← LieHom.map_lie, lie_lie_upper, map_smul])
    (by rw [← LieHom.map_lie, ← LieHom.map_lie, lie_lie_upper, map_smul])
  have h10 := aux hf he (by rw [← LieHom.map_lie, ← LieHom.map_lie, lie_lie_lower, map_smul])
    (by rw [← LieHom.map_lie, ← LieHom.map_lie, lie_lie_lower, map_smul])
  refine LieHom.ext fun x => ?_
  rw [eq_smul_add x]
  simp only [map_add, map_smul, LieHom.map_lie, h01, h10]

end General

section Cubic

variable {k : Type*} [Field k] [Infinite k]

/-- Model: `SL₂` acting on the binary cubic forms, over any infinite field. -/
def cubic :
    LieAlgebra.Sl2Homomorphism k (GL (Fin 4) k) (Matrix (Fin 4) (Fin 4) k) (BinaryCubic.conj k) where
  toMonoidHom := BinaryCubic.hom
  diff := BinaryCubic.deriv
  map_conj g x := by
    have h := BinaryCubic.det_smul_form_mul_derivMatrix g.val x.val
    rw [g.det_coe, one_smul] at h
    rw [BinaryCubic.conj_apply, BinaryCubic.deriv_apply, BinaryCubic.deriv_apply,
      BinaryCubic.coe_hom, h, mul_assoc, ← BinaryCubic.coe_hom, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, mul_one]
    rfl
  map_transvection_upper := BinaryCubic.exists_conj_hom_upper_eq
  map_transvection_lower := BinaryCubic.exists_conj_hom_lower_eq

/-- Over every infinite field the action of `SL₂` on the binary cubic forms is such a
homomorphism. In characteristic five `Ad(ϕ(1 + t E₁₂))` is not the sum `∑ tⁿ / n! (ad dϕ(E₁₂))ⁿ`, with
however many terms (`BinaryCubic.not_exists_conj_hom_eq_sum`). Catches a definition that asks for this
formula in every characteristic.
Catalogue: rt-con-standing-data-appendix-b-sl2-homomorphism-associated-element. -/
theorem exists_toMonoidHom_eq_hom (k : Type) [Field k] [Infinite k] :
    ∃ ϕ : LieAlgebra.Sl2Homomorphism k (GL (Fin 4) k) (Matrix (Fin 4) (Fin 4) k)
      (BinaryCubic.conj k), ϕ.toMonoidHom = BinaryCubic.hom :=
  ⟨cubic, rfl⟩

end Cubic

end ComplementaryLemmas.Sl2Homomorphism

namespace KostantSanity

/-- `𝔰𝔩₂(ℚ)`. -/
abbrev Sl2 : Type := sl (Fin 2) ℚ

instance : Module.Finite ℚ Sl2 :=
  Module.Finite.of_injective (sl (Fin 2) ℚ).incl.toLinearMap Subtype.val_injective

/-- `e = E₁₂`. -/ def sE : Sl2 := single 0 1 zero_ne_one 1
/-- `f = E₂₁`. -/ def sF : Sl2 := single 1 0 one_ne_zero 1
/-- `h = diag(1, -1)`. -/ def sH : Sl2 := singleSubSingle 0 1 1

lemma bracket_val (x y : Sl2) : (⁅x, y⁆ : Sl2).val = x.val * y.val - y.val * x.val := rfl

lemma lie_sH_sE : ⁅sH, sE⁆ = 2 • sE := by
  ext a b; rw [bracket_val]
  fin_cases a <;> fin_cases b <;> norm_num [sH, sE, Matrix.mul_apply, Matrix.single]

lemma lie_sH_sF : ⁅sH, sF⁆ = -(2 • sF) := by
  ext a b; rw [bracket_val]
  fin_cases a <;> fin_cases b <;> norm_num [sH, sF, Matrix.mul_apply, Matrix.single]

lemma lie_sE_sF : ⁅sE, sF⁆ = sH := by
  ext a b; rw [bracket_val]
  fin_cases a <;> fin_cases b <;> simp [sH, sE, sF, Matrix.mul_apply, Matrix.single]

lemma sH_ne_zero : sH ≠ 0 := fun h => by
  have := congrArg (fun x : Sl2 => x.val 0 0) h
  simp [sH, Matrix.single] at this

lemma sE_ne_zero : sE ≠ 0 := fun h => by
  have := congrArg (fun x : Sl2 => x.val 0 1) h
  simp [sE, Matrix.single] at this

lemma two_nsmul_ne_zero {x : Sl2} (hx : x ≠ 0) : 2 • x ≠ 0 := by
  intro h
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_eq_zero] at h
  exact hx (h.resolve_left (by norm_num))

/-- Every `x ∈ 𝔰𝔩₂` is `x₁₂ e + x₂₁ f + x₁₁ h`. -/
lemma eq_sum (x : Sl2) : x = x.val 0 1 • sE + x.val 1 0 • sF + x.val 0 0 • sH := by
  have htr : x.val 0 0 + x.val 1 1 = 0 := by rw [← Matrix.trace_fin_two]; exact x.2
  have htr' : x.val 1 1 = -x.val 0 0 := by linarith
  ext a b
  fin_cases a <;> fin_cases b <;> simp [sH, sE, sF, Matrix.single, htr']

/-- The centraliser of `e` is `ℚ e`. -/
lemma ker_ad_sE_le : LinearMap.ker (ad ℚ Sl2 sE) ≤ Submodule.span ℚ {sE} := by
  intro x hx
  rw [LinearMap.mem_ker, ad_apply] at hx
  have h10 : x.val 1 0 = 0 := by
    have := congrArg (fun y : Sl2 => y.val 0 0) hx
    simpa [LieRing.of_associative_ring_bracket, sE, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.single] using this
  have h11 : x.val 1 1 = x.val 0 0 := by
    have := congrArg (fun y : Sl2 => y.val 0 1) hx
    simp [LieRing.of_associative_ring_bracket, sE, Matrix.mul_apply, Matrix.single] at this
    linarith
  have htr : x.val 0 0 + x.val 1 1 = 0 := by rw [← Matrix.trace_fin_two]; exact x.2
  rw [Submodule.mem_span_singleton]
  refine ⟨x.val 0 1, ?_⟩
  ext a b
  fin_cases a <;> fin_cases b <;> simp [sE, Matrix.single] <;> linarith

lemma finrank_ker_ad_sE : Module.finrank ℚ (LinearMap.ker (ad ℚ Sl2 sE)) ≤ 1 :=
  (Submodule.finrank_mono ker_ad_sE_le).trans (finrank_span_singleton sE_ne_zero).le

lemma one_le_finrank_ker_ad (y : Sl2) : 1 ≤ Module.finrank ℚ (LinearMap.ker (ad ℚ Sl2 y)) := by
  have hne : LinearMap.ker (ad ℚ Sl2 y) ≠ ⊥ := by
    by_cases hy : y = 0
    · subst hy; exact (Submodule.ne_bot_iff _).2 ⟨sE, by simp, sE_ne_zero⟩
    · exact (Submodule.ne_bot_iff _).2 ⟨y, by simp, hy⟩
  exact Nat.one_le_iff_ne_zero.2 fun h => hne (Submodule.finrank_eq_zero.1 h)

lemma isNilpotent_ad_sE : IsNilpotent (ad ℚ Sl2 sE) := by
  refine ⟨3, LinearMap.ext fun x => ?_⟩
  rw [show (3 : ℕ) = 1 + 1 + 1 from rfl, pow_succ, pow_succ, pow_one, Module.End.mul_apply,
    Module.End.mul_apply, ad_apply, ad_apply, ad_apply, LinearMap.zero_apply]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [LieRing.of_associative_ring_bracket, sE, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.single]

lemma sE_mem_derived : sE ∈ ⁅(⊤ : LieIdeal ℚ Sl2), (⊤ : LieIdeal ℚ Sl2)⁆ := by
  have h : ⁅sH, sE⁆ ∈ ⁅(⊤ : LieIdeal ℚ Sl2), (⊤ : LieIdeal ℚ Sl2)⁆ :=
    LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)
  have he : sE = (1 / 2 : ℚ) • ⁅sH, sE⁆ := by
    rw [lie_sH_sE, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]; norm_num
  rw [he]; exact SMulMemClass.smul_mem _ h

lemma ad_sH_pow_sE (n : ℕ) : (ad ℚ Sl2 sH ^ n) sE = (2 ^ n : ℚ) • sE := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih, map_smul, ad_apply, lie_sH_sE,
      ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
    congr 1; push_cast; ring

/-- `e = E₁₂` is a principal nilpotent of `𝔰𝔩₂`: `(ad e)³ = 0`, `e = ½⁅h, e⁆ ∈ [𝔤, 𝔤]`, and
its centraliser `ℚ e` has the least dimension `1`. Catches a regularity condition no nilpotent
meets (Mathlib's Engel `IsRegular`).
Catalogue: rt-con-principal-sl2-triple. -/
theorem isPrincipalNilpotent_sE : IsPrincipalNilpotent ℚ sE :=
  ⟨isNilpotent_ad_sE, sE_mem_derived, fun y => finrank_ker_ad_sE.trans (one_le_finrank_ker_ad y)⟩

/-- Non-instance: `0` is nilpotent and lies in `[𝔤, 𝔤]`, but it is not regular (its centraliser
is all of `𝔰𝔩₂`), so it is not a principal nilpotent. Catches a dropped regularity condition.
Catalogue: rt-con-principal-sl2-triple. -/
theorem not_isPrincipalNilpotent_zero : ¬ IsPrincipalNilpotent ℚ (0 : Sl2) := by
  rintro ⟨-, -, h⟩
  have h1 := (h sE).trans finrank_ker_ad_sE
  have hker : LinearMap.ker (ad ℚ Sl2 0) = ⊤ := by ext; simp
  rw [hker, finrank_top] at h1
  have hli : LinearIndependent ℚ ![sE, sF] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have h01 := congrArg (fun y : Sl2 => y.val 0 1) hst
    have h10 := congrArg (fun y : Sl2 => y.val 1 0) hst
    simp [sE, sF, Matrix.single] at h01 h10
    exact ⟨h01, h10⟩
  have := hli.fintype_card_le_finrank
  simp only [Fintype.card_fin] at this
  omega

/-- Non-instance: `h = diag(1, -1)` is not a principal nilpotent, since `(ad h)ⁿ e = 2ⁿ e ≠ 0`.
Catches a dropped nilpotence condition (`h` is regular and lies in `[𝔤, 𝔤]`).
Catalogue: rt-con-principal-sl2-triple. -/
theorem not_isPrincipalNilpotent_sH : ¬ IsPrincipalNilpotent ℚ sH := by
  rintro ⟨⟨n, hn⟩, -, -⟩
  have := ad_sH_pow_sE n
  rw [hn, LinearMap.zero_apply] at this
  exact sE_ne_zero ((smul_eq_zero.1 this.symm).resolve_left (pow_ne_zero _ two_ne_zero))

/-- Characterisation: the nilpotent `n` of a principal triple is principal nilpotent. Catches a
principality condition on another element than `PrincipalSl2Triple.nilpotent` (e.g. `j(E₂₁)`),
and `n := j(E₂₁)`.
Catalogue: rt-con-principal-sl2-triple. -/
theorem PrincipalSl2Triple.isPrincipalNilpotent_nilpotent {K L : Type*} [Field K] [LieRing L]
    [LieAlgebra K L] (j : PrincipalSl2Triple K L) : IsPrincipalNilpotent K j.nilpotent :=
  j.isPrincipalNilpotent

/-- The identity of `𝔰𝔩₂(ℚ)` as a principal `sl₂`-triple, the principal `sl₂` of `PGL₂`. -/
def idTriple : PrincipalSl2Triple ℚ Sl2 := ⟨LieHom.id, isPrincipalNilpotent_sE⟩

/-- The nilpotent of the identity triple is `E₁₂` (not `E₂₁`).
Catalogue: rt-con-principal-sl2-triple. -/
theorem idTriple_nilpotent : idTriple.nilpotent = sE := rfl

/-- The neutral element of the identity triple is `diag(1, -1)` (not `diag(-1, 1)`).
Catalogue: rt-con-principal-sl2-triple. -/
theorem idTriple_neutral : idTriple.neutral = sH := rfl

/-- Characterisation: `𝔞_t` is the centraliser of `a_t` itself, `z ∈ 𝔞_t ↔ ⁅a_t, z⁆ = 0`. Catches
`𝔞_t` taken as the centraliser of `h` (or of `n`) rather than of `a_t = n + h`.
Catalogue: rt-con-choice-t-h-making-cartan-subalgebra-g. -/
theorem mem_cartan_iff (z : Sl2) : z ∈ idTriple.cartan ↔ ⁅idTriple.regularElement, z⁆ = 0 :=
  ⟨fun h => h _ rfl, fun h x hx => by rw [Set.mem_singleton_iff.1 hx]; exact h⟩

/-- Characterisation: `a_t = n + h = e + h` lies in `𝔞_t` (fails for `a_t = n - h` or `a_t = n`).
Catalogue: rt-con-choice-t-h-making-cartan-subalgebra-g. -/
theorem add_mem_cartan : sE + sH ∈ idTriple.cartan := by
  rw [mem_cartan_iff, PrincipalSl2Triple.regularElement, idTriple_nilpotent, idTriple_neutral]
  exact lie_self _

/-- Non-instance: `h ∉ 𝔞_t`, since `⁅e + h, h⁆ = -2e`; `𝔞_t` is not the centraliser of `h`.
Catalogue: rt-con-choice-t-h-making-cartan-subalgebra-g. -/
theorem sH_not_mem_cartan : sH ∉ idTriple.cartan := by
  rw [mem_cartan_iff, PrincipalSl2Triple.regularElement, idTriple_nilpotent, idTriple_neutral,
    add_lie, lie_self, add_zero, ← lie_skew, lie_sH_sE, neg_eq_zero]
  exact two_nsmul_ne_zero sE_ne_zero

/-- Non-instance: `e ∉ 𝔞_t`, since `⁅e + h, e⁆ = 2e`; `𝔞_t` is not `𝔞 = 𝔤(n)` (the case `t = 0`).
Catalogue: rt-con-choice-t-h-making-cartan-subalgebra-g. -/
theorem sE_not_mem_cartan : sE ∉ idTriple.cartan := by
  rw [mem_cartan_iff, PrincipalSl2Triple.regularElement, idTriple_nilpotent, idTriple_neutral,
    add_lie, lie_self, zero_add, lie_sH_sE]
  exact two_nsmul_ne_zero sE_ne_zero

section Decomposition

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] {j : PrincipalSl2Triple K L}
  {ι : Type*} [DecidableEq ι] (d : j.Decomposition ι)

/-- Characterisation: the summands of a decomposition are nonzero (irreducible modules are
nontrivial). Catches a decomposition that allows zero summands.
Catalogue: rt-con-decomposition-g-irreducible-sl2-submodules. -/
theorem Decomposition.summand_ne_bot (i : ι) : d.summand i ≠ ⊥ := by
  intro h
  have := d.isIrreducible i
  apply bot_ne_top (α := LieSubmodule K j.toLieHom.range (d.summand i))
  ext m
  have hm : (m : L) = 0 := (LieSubmodule.mem_bot _).1 ((SetLike.ext_iff.1 h (m : L)).1 m.2)
  simp only [LieSubmodule.mem_bot, LieSubmodule.mem_top, iff_true]
  exact Subtype.ext hm

/-- Characterisation: the summands span `𝔤`. Catches a family that is only independent.
Catalogue: rt-con-decomposition-g-irreducible-sl2-submodules. -/
theorem Decomposition.iSup_summand_eq_top : ⨆ i, (d.summand i).toSubmodule = ⊤ :=
  d.isInternal.submodule_iSup_eq_top

/-- Characterisation: the highest weight vectors lie in `𝔞 = 𝔤(n)`, the centraliser of `n`.
Catches lowest weight vectors (killed by `ad j(f)`) in place of highest ones.
Catalogue: rt-con-decomposition-g-irreducible-sl2-submodules. -/
theorem Decomposition.highestWeightVector_mem_centralizer (i : ι) :
    d.highestWeightVector i ∈ centralizer K {j.nilpotent} := by
  intro x hx
  rw [Set.mem_singleton_iff.1 hx]
  exact d.lie_nilpotent_highestWeightVector i

end Decomposition

lemma lie_sE_sH : ⁅sE, sH⁆ = -(2 • sE) := by rw [← lie_skew, lie_sH_sE]
lemma lie_sF_sH : ⁅sF, sH⁆ = 2 • sF := by rw [← lie_skew, lie_sH_sF, neg_neg]
lemma lie_sF_sE : ⁅sF, sE⁆ = -sH := by rw [← lie_skew, lie_sE_sF]

/-- A subspace of `𝔰𝔩₂` stable under `ad e` and `ad f` containing a nonzero vector is everything:
the adjoint representation of `𝔰𝔩₂` is irreducible. -/
lemma eq_top_of_ad_stable (p : Submodule ℚ Sl2) (hE : ∀ x ∈ p, ⁅sE, x⁆ ∈ p)
    (hF : ∀ x ∈ p, ⁅sF, x⁆ ∈ p) {x : Sl2} (hx : x ∈ p) (hx0 : x ≠ 0) : p = ⊤ := by
  have of_sH : sH ∈ p → p = ⊤ := by
    intro hH
    have hE' : sE ∈ p := by
      have h := p.smul_mem (-(1 / 2) : ℚ) (hE _ hH)
      rw [lie_sE_sH] at h
      convert h using 1
      rw [smul_neg, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]; norm_num
    have hF' : sF ∈ p := by
      have h := p.smul_mem (1 / 2 : ℚ) (hF _ hH)
      rw [lie_sF_sH] at h
      convert h using 1
      rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul]; norm_num
    refine eq_top_iff.2 fun y _ => ?_
    rw [eq_sum y]
    exact p.add_mem (p.add_mem (p.smul_mem _ hE') (p.smul_mem _ hF')) (p.smul_mem _ hH)
  have hee : ⁅sE, ⁅sE, x⁆⁆ = (-2 * x.val 1 0) • sE := by
    conv_lhs => rw [eq_sum x]
    simp only [lie_add, lie_smul, lie_self, lie_sE_sF, lie_sE_sH, lie_neg, lie_nsmul, smul_zero,
      zero_add, neg_zero, add_zero]
    module
  have hff : ⁅sF, ⁅sF, x⁆⁆ = (-2 * x.val 0 1) • sF := by
    conv_lhs => rw [eq_sum x]
    simp only [lie_add, lie_smul, lie_self, lie_sF_sE, lie_sF_sH, lie_neg, lie_nsmul, smul_zero,
      add_zero, smul_neg]
    module
  by_cases hb : x.val 1 0 = 0
  · by_cases ha : x.val 0 1 = 0
    · have hc : x.val 0 0 ≠ 0 := by
        intro hc; apply hx0; rw [eq_sum x, ha, hb, hc]; simp
      have hxs : x = x.val 0 0 • sH := by conv_lhs => rw [eq_sum x]
                                          rw [ha, hb]; simp
      have key : (x.val 0 0)⁻¹ • x = sH := by
        nth_rewrite 2 [hxs]; rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
      exact of_sH (key ▸ p.smul_mem _ hx)
    · have h := p.smul_mem (-2 * x.val 0 1)⁻¹ (hF _ (hF _ hx))
      rw [hff, smul_smul, inv_mul_cancel₀ (by simpa using ha), one_smul] at h
      apply of_sH
      rw [← lie_sE_sF]; exact hE _ h
  · have h := p.smul_mem (-2 * x.val 1 0)⁻¹ (hE _ (hE _ hx))
    rw [hee, smul_smul, inv_mul_cancel₀ (by simpa using hb), one_smul] at h
    apply of_sH
    have h' := p.neg_mem (hF _ h)
    rwa [lie_sF_sE, neg_neg] at h'

/-- The adjoint `𝔰𝔩₂`-module, as the top Lie submodule over the image of `idTriple`, is
irreducible. -/
theorem isIrreducible_top_idTriple : LieModule.IsIrreducible ℚ idTriple.toLieHom.range
    (⊤ : LieSubmodule ℚ idTriple.toLieHom.range Sl2) := by
  have : Nontrivial (⊤ : LieSubmodule ℚ idTriple.toLieHom.range Sl2) :=
    ⟨⟨⟨sE, trivial⟩, 0, fun h => sE_ne_zero (congrArg Subtype.val h)⟩⟩
  refine LieModule.IsIrreducible.mk fun N hN => ?_
  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (p := N.toSubmodule) (by rwa [Ne, LieSubmodule.toSubmodule_eq_bot])
  let p : Submodule ℚ Sl2 :=
    N.toSubmodule.map (⊤ : LieSubmodule ℚ idTriple.toLieHom.range Sl2).toSubmodule.subtype
  have memp : ∀ z : (⊤ : LieSubmodule ℚ idTriple.toLieHom.range Sl2), (z : Sl2) ∈ p ↔ z ∈ N :=
    fun z => ⟨fun ⟨w, hw, hwz⟩ => (Subtype.ext hwz : w = z) ▸ hw, fun hz => ⟨z, hz, rfl⟩⟩
  have stable : ∀ u : Sl2, ∀ x ∈ p, ⁅u, x⁆ ∈ p := by
    rintro u _ ⟨w, hw, rfl⟩
    exact ⟨_, N.lie_mem (x := ⟨u, idTriple.toLieHom.mem_range_self u⟩) hw, rfl⟩
  have hp := eq_top_of_ad_stable p (stable sE) (stable sF) ((memp y).2 hy)
    fun h => hy0 (Subtype.ext h)
  exact eq_top_iff.2 fun z _ => (memp z).1 (hp ▸ Submodule.mem_top)

/-- Model: `𝔰𝔩₂(ℚ)` under its identity principal `sl₂`-triple is a single irreducible summand
(the adjoint representation, highest weight `2`, exponent `1`), with highest weight vector `e`.
See more: ginzburg-perverse-loop-group, §1.8, prose (the decomposition for `𝔤∨ = 𝔰𝔩₂`, rank `1`).
Catalogue: rt-con-decomposition-g-irreducible-sl2-submodules. -/
def sl2Decomposition : idTriple.Decomposition Unit where
  summand _ := ⊤
  isInternal := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (iSupIndep_subsingleton _) (by simp)
  isIrreducible _ := isIrreducible_top_idTriple
  highestWeightVector _ := sE
  highestWeightVector_mem _ := LieSubmodule.mem_top _
  highestWeightVector_ne_zero _ := sE_ne_zero
  lie_nilpotent_highestWeightVector _ := lie_self sE

/-- Model: `𝔰𝔩₂(ℚ)` has a decomposition under its principal `sl₂` with one summand (rank `1`).
Catches a structure no positive instance satisfies (e.g. highest weight vectors killed by `ad h`).
Catalogue: rt-con-decomposition-g-irreducible-sl2-submodules. -/
theorem nonempty_decomposition_unit : Nonempty (idTriple.Decomposition Unit) :=
  ⟨sl2Decomposition⟩

/-- Characterisation: every highest weight vector of a decomposition of `𝔰𝔩₂` is a multiple of `e`
(`ker (ad e) = ℚ e`). Catches lowest weight vectors (multiples of `f`) in place of highest ones.
Catalogue: rt-con-decomposition-g-irreducible-sl2-submodules. -/
theorem Decomposition.highestWeightVector_mem_span_sE {ι : Type*} [DecidableEq ι]
    (d : idTriple.Decomposition ι) (i : ι) : d.highestWeightVector i ∈ Submodule.span ℚ {sE} :=
  ker_ad_sE_le (LinearMap.mem_ker.2 (d.lie_nilpotent_highestWeightVector i))

/-- Non-instance: `𝔰𝔩₂` has no decomposition with two summands (both would contain `e`). Catches a
structure without the direct-sum condition, or with more summands than the rank.
Catalogue: rt-con-decomposition-g-irreducible-sl2-submodules. -/
theorem isEmpty_decomposition_fin_two : IsEmpty (idTriple.Decomposition (Fin 2)) := by
  refine ⟨fun d => ?_⟩
  have hmem : ∀ i, sE ∈ (d.summand i).toSubmodule := by
    intro i
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1
      (Decomposition.highestWeightVector_mem_span_sE d i)
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact d.highestWeightVector_ne_zero i (by rw [← hc, zero_smul])
    have hcm : c • sE ∈ (d.summand i).toSubmodule := by
      rw [hc]; exact d.highestWeightVector_mem i
    have := (d.summand i).toSubmodule.smul_mem c⁻¹ hcm
    rwa [smul_smul, inv_mul_cancel₀ hc0, one_smul] at this
  have hdisj := d.isInternal.submodule_iSupIndep.pairwiseDisjoint (show (0 : Fin 2) ≠ 1 by decide)
  exact sE_ne_zero (Submodule.disjoint_def.1 hdisj sE (hmem 0) (hmem 1))

/-- The Cartan subalgebra `ℚ h` of `𝔰𝔩₂(ℚ)`. -/
abbrev cartanSl2 : LieSubalgebra ℚ Sl2 := LieSubalgebra.lieSpan ℚ Sl2 (Set.range fun _ : Unit => sH)

/-- The Chevalley generators `(h, e, f)` of `𝔰𝔩₂(ℚ)`, Cartan matrix `(2)`. -/
def sl2Basis : LieAlgebra.Basis Unit cartanSl2 where
  A := Matrix.of fun _ _ => 2
  h _ := sH
  e _ := sE
  f _ := sF
  cartan_eq_lieSpan := rfl
  span_ef := by
    refine eq_top_iff.mpr fun x _ => ?_
    have hE : sE ∈ LieSubalgebra.lieSpan ℚ Sl2
        (Set.range (fun _ : Unit => sE) ∪ Set.range fun _ : Unit => sF) :=
      LieSubalgebra.subset_lieSpan (Or.inl ⟨(), rfl⟩)
    have hF : sF ∈ LieSubalgebra.lieSpan ℚ Sl2
        (Set.range (fun _ : Unit => sE) ∪ Set.range fun _ : Unit => sF) :=
      LieSubalgebra.subset_lieSpan (Or.inr ⟨(), rfl⟩)
    rw [eq_sum x, ← lie_sE_sF]
    exact add_mem (add_mem (LieSubalgebra.smul_mem _ _ hE) (LieSubalgebra.smul_mem _ _ hF))
      (LieSubalgebra.smul_mem _ _ (LieSubalgebra.lie_mem _ hE hF))
  linInd := linearIndependent_unique_iff.mpr sH_ne_zero
  nondegen := Matrix.nondegenerate_iff_det_ne_zero.mpr (by rw [Matrix.det_unique]; simp)
  sl2 _ := ⟨sH_ne_zero, lie_sE_sF, lie_sH_sE, lie_sH_sF⟩
  lie_h_h _ _ := lie_self _
  lie_h_e _ _ := by rw [Matrix.of_apply, two_zsmul, ← two_nsmul]; exact lie_sH_sE
  lie_h_f _ _ := by rw [Matrix.of_apply, neg_smul, two_zsmul, ← two_nsmul]; exact lie_sH_sF
  lie_e_f_ne i j h := absurd (Subsingleton.elim i j) h

instance : Unique {x : Unit // x ∈ (Finset.univ : Finset Unit)} :=
  ⟨⟨⟨(), Finset.mem_univ _⟩⟩, fun _ => Subtype.ext rfl⟩

lemma twoRhoCheck_sl2 : sl2Basis.twoRhoCheck = sH := by
  have hM : (((sl2Basis.A.submatrix (↑) (↑) :
      Matrix {x : Unit // x ∈ (Finset.univ : Finset Unit)}
        {x : Unit // x ∈ (Finset.univ : Finset Unit)} ℤ).map (Int.cast : ℤ → ℚ)))⁻¹ =
      Matrix.of fun _ _ => (1 / 2 : ℚ) := by
    apply Matrix.inv_eq_left_inv
    ext a b
    obtain rfl := Subsingleton.elim a b
    simp [Matrix.mul_apply, sl2Basis]
  simp only [LieAlgebra.Basis.twoRhoCheck, LieAlgebra.Basis.twoRhoCheckOn, hM]
  simp [Matrix.mulVec, dotProduct, sl2Basis]

lemma principalNilpotent_sl2 : sl2Basis.principalNilpotent = sF := by
  simp [LieAlgebra.Basis.principalNilpotent, sl2Basis]

lemma mem_eigenspace_sH {x : Sl2} {c : ℚ} (h : ⁅sH, x⁆ = c • x) :
    x ∈ (ad ℚ Sl2 sH).eigenspace c := by
  rw [Module.End.mem_eigenspace_iff, ad_apply, h]

lemma sE_mem_eig : sE ∈ (ad ℚ Sl2 sH).eigenspace (2 * ((1 : ℤ) : ℚ)) :=
  mem_eigenspace_sH (by rw [lie_sH_sE, ← Nat.cast_smul_eq_nsmul ℚ]; norm_num)

lemma sF_mem_eig : sF ∈ (ad ℚ Sl2 sH).eigenspace (2 * ((-1 : ℤ) : ℚ)) :=
  mem_eigenspace_sH (by rw [lie_sH_sF, ← Nat.cast_smul_eq_nsmul ℚ, ← neg_smul]; norm_num)

lemma sH_mem_eig : sH ∈ (ad ℚ Sl2 sH).eigenspace (2 * ((0 : ℤ) : ℚ)) :=
  mem_eigenspace_sH (by rw [lie_self]; simp)

/-- The simple root vector `e` of `𝔰𝔩₂` has principal degree `1` (it would have degree `2`
if the grading were by `ad 2ρ̌`).
Catalogue: rt-con-principal-grading-b-negative-principal-nilpotent-p-1. -/
theorem sE_mem_principalGrading_one : sE ∈ sl2Basis.principalGrading 1 := by
  rw [LieAlgebra.Basis.principalGrading, twoRhoCheck_sl2]; exact sE_mem_eig

/-- The negative principal nilpotent `p₋₁ = f` has principal degree `-1`.
Catalogue: rt-con-principal-grading-b-negative-principal-nilpotent-p-1. -/
theorem principalNilpotent_mem_principalGrading : sl2Basis.principalNilpotent ∈
    sl2Basis.principalGrading (-1) := by
  rw [LieAlgebra.Basis.principalGrading, twoRhoCheck_sl2, principalNilpotent_sl2]; exact sF_mem_eig

/-- The Cartan subalgebra is in principal degree `0`: `h ∈ 𝔟_0`.
Catalogue: rt-con-principal-grading-b-negative-principal-nilpotent-p-1. -/
theorem sH_mem_principalGrading_zero : sH ∈ sl2Basis.principalGrading 0 := by
  rw [LieAlgebra.Basis.principalGrading, twoRhoCheck_sl2]; exact sH_mem_eig

/-- In `𝔰𝔩₂` every piece of positive principal degree lies in `𝔫 = ℚ e`. Catches a grading
by `ad 2ρ̌` with unhalved eigenvalues only through `d = 1`; here it bounds all `d > 0` at once.
Catalogue: rt-con-principal-grading-b-negative-principal-nilpotent-p-1. -/
theorem principalGrading_le_span_sE {i : ℤ} (hi : 0 < i) :
    sl2Basis.principalGrading i ≤ Submodule.span ℚ {sE} := by
  intro x hx
  rw [LieAlgebra.Basis.principalGrading, twoRhoCheck_sl2, Module.End.mem_eigenspace_iff,
    ad_apply] at hx
  have hi' : (0 : ℚ) < i := by exact_mod_cast hi
  have key : x.val 0 1 • (2 • sE) + x.val 1 0 • -(2 • sF) = (2 * (i : ℚ)) • x := by
    rw [← hx]; conv_rhs => rw [eq_sum x]
    simp only [lie_add, lie_smul, lie_sH_sE, lie_sH_sF, lie_self, smul_zero, add_zero]
  have h00 := congrArg (fun y : Sl2 => y.val 0 0) key
  have h10 := congrArg (fun y : Sl2 => y.val 1 0) key
  simp [sE, sF, Matrix.single, hi'.ne'] at h00 h10
  have e00 : x.val 0 0 = 0 := by simpa using h00
  have e10 : x.val 1 0 = 0 := by
    have : ((i : ℚ) + 1) * x.val 1 0 = 0 := by rw [add_mul, one_mul]; linarith
    exact (mul_eq_zero.1 this).resolve_left (by linarith)
  rw [Submodule.mem_span_singleton]
  refine ⟨x.val 0 1, ?_⟩
  conv_rhs => rw [eq_sum x]
  rw [e00, e10]; simp

/-- Test (Frenkel): `p₁ = e` lies in `V_1^can`. Catches invariants of `ad p₋₁` instead of `ad p₁`.
Catalogue: rt-con-canonical-transversal-subspace-v-can-ad-p-1-invariants. -/
theorem sE_mem_canonicalTransversalComponent :
    sE ∈ sl2Basis.canonicalTransversalComponent sE 1 := by
  rw [LieAlgebra.Basis.canonicalTransversalComponent]
  exact Submodule.mem_inf.2 ⟨by simp, sE_mem_principalGrading_one⟩

/-- Test (for `𝔰𝔩_n`, `dim V^can = n - 1`): for `𝔰𝔩₂`, `V^can = ℚ e` has dimension `1`.
Catalogue: rt-con-canonical-transversal-subspace-v-can-ad-p-1-invariants. -/
theorem finrank_canonicalTransversal_sl2 :
    Module.finrank ℚ (sl2Basis.canonicalTransversal sE) = 1 := by
  have h : sl2Basis.canonicalTransversal sE = Submodule.span ℚ {sE} := by
    apply le_antisymm
    · rw [LieAlgebra.Basis.canonicalTransversal]
      exact (iSup_le fun i => inf_le_left).trans ker_ad_sE_le
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      exact Submodule.mem_iSup_of_mem (⟨1, one_pos⟩ : {i : ℤ // 0 < i})
        sE_mem_canonicalTransversalComponent
  rw [h, finrank_span_singleton sE_ne_zero]

/-- Degenerate: for `p = 0` all of `𝔫` is invariant, so `V^can = 𝔫 = ℚ e`. Catches a sum over
`i ≥ 0` (which adds `h`) or over all degrees, and `V^can = ker (ad p)` (all of `𝔰𝔩₂`).
Catalogue: rt-con-canonical-transversal-subspace-v-can-ad-p-1-invariants. -/
theorem canonicalTransversal_zero : sl2Basis.canonicalTransversal 0 = Submodule.span ℚ {sE} := by
  apply le_antisymm
  · rw [LieAlgebra.Basis.canonicalTransversal]
    refine iSup_le fun i => ?_
    rw [LieAlgebra.Basis.canonicalTransversalComponent]
    exact inf_le_right.trans (principalGrading_le_span_sE i.2)
  · rw [Submodule.span_le, Set.singleton_subset_iff, LieAlgebra.Basis.canonicalTransversal]
    refine Submodule.mem_iSup_of_mem (⟨1, one_pos⟩ : {i : ℤ // 0 < i}) ?_
    rw [LieAlgebra.Basis.canonicalTransversalComponent]
    exact Submodule.mem_inf.2 ⟨by simp, sE_mem_principalGrading_one⟩

/-- Degenerate: for `h₁ = 0` there are no negative eigenvalues, so `𝔫 = 0`. Catches `j ≤ 0`.
Catalogue: rt-con-nilpotent-subalgebra-n-attached-h1. -/
theorem negEigenSubalgebra_zero : negEigenSubalgebra ℚ (0 : Sl2) = ⊥ := by
  refine eq_bot_iff.2 (LieSubalgebra.lieSpan_le.2 ?_)
  simp only [Set.iUnion_subset_iff]
  intro j hj x hx
  rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff, map_zero, LinearMap.zero_apply] at hx
  rw [SetLike.mem_coe, LieSubalgebra.mem_bot]
  have hj' : (j : ℚ) ≠ 0 := by exact_mod_cast hj.ne
  exact (smul_eq_zero.1 hx.symm).resolve_left hj'

/-- For `h₁ = h` in `𝔰𝔩₂`, `f` (eigenvalue `-2`) lies in `𝔫`. Catches positive eigenvalues.
Catalogue: rt-con-nilpotent-subalgebra-n-attached-h1. -/
theorem sF_mem_negEigenSubalgebra : sF ∈ negEigenSubalgebra ℚ sH := by
  refine LieSubalgebra.subset_lieSpan (Set.mem_iUnion₂.2 ⟨-2, by norm_num, ?_⟩)
  exact mem_eigenspace_sH (by rw [lie_sH_sF, ← Nat.cast_smul_eq_nsmul ℚ, ← neg_smul]; norm_num)

/-- The coordinate basis of the one-dimensional abelian Lie algebra `ℚ`. -/
abbrev basisQ : Module.Basis Unit ℚ ℚ := Module.Basis.singleton Unit ℚ

/-- Degenerate (abelian `𝔤`): every polynomial on `ℚ = 𝔤𝔩₁` is ad-invariant, as `ad = 0`. Catches
`D_x` taken as the directional derivative `∂_x` (translation invariance), which kills no `X`.
Catalogue: rt-def-exponents-reductive-group. -/
theorem isAdInvariantPolynomial_rat (P : MvPolynomial Unit ℚ) :
    IsAdInvariantPolynomial basisQ P := by
  intro x
  have key : ∀ D : Derivation ℚ (MvPolynomial Unit ℚ) (MvPolynomial Unit ℚ),
      (∀ i, D (MvPolynomial.X i) = 0) → D P = 0 := fun D hD => by
    have hD0 : D = 0 := MvPolynomial.derivation_ext fun i => by rw [hD i, Derivation.zero_apply]
    rw [hD0, Derivation.zero_apply]
  exact key _ fun i => by
    simp [MvPolynomial.mkDerivation_X, LieRing.of_associative_ring_bracket, mul_comm]

/-- Test (degenerate, `𝔤𝔩₁`): the abelian Lie algebra `ℚ` has the single exponent `1`: every
polynomial is invariant and the ring is freely generated by the coordinate `X` of degree `1`.
Catches the classical exponents `dᵢ - 1` (which would give `{0}`).
Catalogue: rt-def-exponents-reductive-group. -/
theorem isFundamentalDegrees_rat : IsFundamentalDegrees basisQ {1} := by
  refine ⟨1, fun _ => 1, fun _ => MvPolynomial.X (), by simp,
    fun _ => MvPolynomial.isHomogeneous_X ℚ (), fun _ => isAdInvariantPolynomial_rat _, ?_,
    fun Q _ => ?_⟩
  · exact (MvPolynomial.algebraicIndependent_X Unit ℚ).comp (fun _ => ())
      (Function.injective_of_subsingleton _)
  · have : Set.range (fun _ : Fin 1 => (MvPolynomial.X () : MvPolynomial Unit ℚ)) =
        Set.range MvPolynomial.X := by
      rw [Set.range_const, Set.range_unique]
    rw [this, MvPolynomial.adjoin_range_X]; exact Algebra.mem_top

/-- Non-instance: the empty multiset is not the exponents of `ℚ`, as `X` is invariant but not
constant. Catches a definition without the generation clause.
Catalogue: rt-def-exponents-reductive-group. -/
theorem not_isFundamentalDegrees_rat_zero : ¬ IsFundamentalDegrees basisQ 0 := by
  rintro ⟨r, deg, P, hd, -, -, -, hgen⟩
  have hr : r = 0 := by simpa using congrArg Multiset.card hd
  subst hr
  have hX := hgen _ (isAdInvariantPolynomial_rat (MvPolynomial.X ()))
  rw [Set.range_eq_empty, Algebra.adjoin_empty, Algebra.mem_bot] at hX
  obtain ⟨c, hc⟩ := hX
  have := congrArg MvPolynomial.totalDegree hc
  rw [MvPolynomial.algebraMap_eq, MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X] at this
  exact zero_ne_one this

/-- The coordinates `(x₁₂, x₂₁, x₁₁)` of `x = x₁₂ e + x₂₁ f + x₁₁ h ∈ 𝔰𝔩₂(ℚ)`. -/
def sl2Coords : Sl2 ≃ₗ[ℚ] (Fin 3 → ℚ) where
  toFun x := ![x.val 0 1, x.val 1 0, x.val 0 0]
  map_add' x y := by ext k; fin_cases k <;> rfl
  map_smul' c x := by ext k; fin_cases k <;> rfl
  invFun v := v 0 • sE + v 1 • sF + v 2 • sH
  left_inv x := (eq_sum x).symm
  right_inv v := by ext k; fin_cases k <;> simp [sE, sF, sH, Matrix.single]

/-- The basis `(e, f, h)` of `𝔰𝔩₂(ℚ)`. -/
def sl2CoordBasis : Module.Basis (Fin 3) ℚ Sl2 := .ofEquivFun sl2Coords

lemma sl2CoordBasis_repr (x : Sl2) (k : Fin 3) :
    sl2CoordBasis.repr x k = ![x.val 0 1, x.val 1 0, x.val 0 0] k := rfl

lemma sl2CoordBasis_apply (l : Fin 3) : sl2CoordBasis l = ![sE, sF, sH] l := by
  rw [sl2CoordBasis, Module.Basis.coe_ofEquivFun]
  change (Pi.single l 1 : Fin 3 → ℚ) 0 • sE + (Pi.single l 1 : Fin 3 → ℚ) 1 • sF +
    (Pi.single l 1 : Fin 3 → ℚ) 2 • sH = _
  fin_cases l <;> simp

/-- Test (nonabelian): on `𝔰𝔩₂(ℚ)` the quadratic `x₁₂ x₂₁ + x₁₁² = -det x` (the Casimir) is
ad-invariant. Catches a transposed derivation (`D_x X_k = ∑_l (⁅x, B k⁆)_l X_l`), under which
`-det` is not invariant.
Catalogue: rt-def-exponents-reductive-group. -/
theorem isAdInvariantPolynomial_sl2_neg_det :
    IsAdInvariantPolynomial sl2CoordBasis
      (MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 2 ^ 2 : MvPolynomial (Fin 3) ℚ) := by
  intro x
  have htr : x.val 1 1 = -x.val 0 0 := by
    have : x.val 0 0 + x.val 1 1 = 0 := by rw [← Matrix.trace_fin_two]; exact x.2
    linarith
  simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow, MvPolynomial.mkDerivation_X,
    Fin.sum_univ_three, sl2CoordBasis_repr, sl2CoordBasis_apply]
  simp [LieRing.of_associative_ring_bracket, sE, sF, sH, Matrix.mul_apply, Matrix.single, htr,
    MvPolynomial.smul_eq_C_mul]
  ring

/-- Non-instance (nonabelian): the coordinate `x₁₁` of `h` is not ad-invariant on `𝔰𝔩₂(ℚ)`, since
`D_e X₁₁ = X₂₁`. Catches `D_x ≡ 0` (every polynomial invariant; it would give degrees `{1, 1, 1}`).
Catalogue: rt-def-exponents-reductive-group. -/
theorem not_isAdInvariantPolynomial_sl2_X :
    ¬ IsAdInvariantPolynomial sl2CoordBasis (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℚ) := by
  intro h
  have := h sE
  rw [MvPolynomial.mkDerivation_X, Fin.sum_univ_three] at this
  simp [sl2CoordBasis_repr, sl2CoordBasis_apply, LieRing.of_associative_ring_bracket, sE, sF,
    sH, Matrix.mul_apply, Matrix.single] at this

/-- The identity `sl₂ → 𝔰𝔩₂` (the principal `SL₂` of `PGL₂`) is even: weights `2, 0, -2`.
Catches weights `4n` or a condition on `φ(E₁₂)`.
Catalogue: rt-def-even-sl2. -/
theorem isEvenSl2_id : IsEvenSl2 (LieHom.id : Sl2 →ₗ⁅ℚ⁆ Sl2) := by
  unfold IsEvenSl2
  refine eq_top_iff.2 fun x _ => ?_
  rw [eq_sum x]
  refine add_mem (add_mem ?_ ?_) ?_
  · exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem (1 : ℤ) sE_mem_eig)
  · exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem (-1 : ℤ) sF_mem_eig)
  · exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem (0 : ℤ) sH_mem_eig)

/-- Degenerate case: the trivial `φ = 0` is even (`ad 0 = 0`, so `𝔤` is the weight-`0` space).
Catalogue: rt-def-even-sl2. -/
theorem isEvenSl2_zero : IsEvenSl2 (0 : Sl2 →ₗ⁅ℚ⁆ Sl2) := by
  refine eq_top_iff.2 fun x _ => Submodule.mem_iSup_of_mem (0 : ℤ) ?_
  rw [Module.End.mem_eigenspace_iff]
  simp only [LieHom.zero_apply, map_zero, LinearMap.zero_apply, Int.cast_zero, mul_zero,
    zero_smul]

/-- `𝔤𝔩(2 ⊕ 1)(ℚ)`. -/
abbrev Gl21 : Type := Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℚ

/-- The block embedding `𝔰𝔩₂ → 𝔤𝔩(2 ⊕ 1)`, `x ↦ diag(x, 0)`. -/
def blockSl2 : Sl2 →ₗ⁅ℚ⁆ Gl21 where
  toFun x := Matrix.fromBlocks x.val 0 0 0
  map_add' x y := by simp [Matrix.fromBlocks_add]
  map_smul' c x := by simp [Matrix.fromBlocks_smul]
  map_lie' {x y} := by
    show Matrix.fromBlocks (⁅x, y⁆ : Sl2).val 0 0 0 =
      ⁅Matrix.fromBlocks x.val 0 0 0, Matrix.fromBlocks y.val 0 0 0⁆
    rw [LieRing.of_associative_ring_bracket, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply, bracket_val]
    ext (i | i) (j | j) <;> simp

/-- `E_{1,3}`, of weight `1` for `diag(1, -1, 0)`. -/
def vOdd : Gl21 := Matrix.single (Sum.inl 0) (Sum.inr 0) 1

lemma ad_block_vOdd : ad ℚ Gl21 (blockSl2 (singleSubSingle 0 1 1)) vOdd = (1 : ℚ) • vOdd := by
  rw [ad_apply, LieRing.of_associative_ring_bracket, one_smul]
  ext a b
  rcases a with a | a <;> rcases b with b | b <;> fin_cases a <;> fin_cases b <;>
    simp [blockSl2, vOdd, Matrix.mul_apply, Matrix.single]

/-- Non-instance: the Levi `sl₂ ⊂ 𝔤𝔩₃` is not even: `E₁₃` has weight `1`. Catches integral
(rather than even) weights.
Catalogue: rt-def-even-sl2. -/
theorem not_isEvenSl2_block : ¬ IsEvenSl2 blockSl2 := by
  intro h
  set f := ad ℚ Gl21 (blockSl2 (singleSubSingle 0 1 1)) with hf
  have hv : vOdd ∈ f.eigenspace 1 := Module.End.mem_eigenspace_iff.2 ad_block_vOdd
  have hle : (⨆ n : ℤ, f.eigenspace (2 * n : ℚ)) ≤ ⨆ μ, ⨆ (_ : μ ≠ 1), f.eigenspace μ :=
    iSup_le fun n => le_iSup₂_of_le (2 * n : ℚ) (fun h2 => by
      have : (2 * n : ℤ) = 1 := by exact_mod_cast h2
      omega) le_rfl
  have htop : (⨆ n : ℤ, f.eigenspace (2 * n : ℚ)) = ⊤ := h
  have hv' : vOdd ∈ ⨆ μ, ⨆ (_ : μ ≠ 1), f.eigenspace μ := hle (htop ▸ Submodule.mem_top)
  have h0 : vOdd = 0 := Submodule.disjoint_def.1 (f.eigenspaces_iSupIndep 1) vOdd hv hv'
  have := congrFun (congrFun h0 (Sum.inl 0)) (Sum.inr 0)
  simp [vOdd] at this

/-- `SL₂(ℚ)` acting on `𝔰𝔩₂(ℚ)` by conjugation. -/
def conjRep : Representation ℚ (Matrix.SpecialLinearGroup (Fin 2) ℚ) Sl2 where
  toFun g :=
    { toFun := Matrix.SpecialLinearGroup.conjSl g
      map_add' := fun x y => Subtype.ext <| by
        simp [Matrix.SpecialLinearGroup.conjSl, mul_add, add_mul]
      map_smul' := fun c x => Subtype.ext <| by simp [Matrix.SpecialLinearGroup.conjSl] }
  map_one' := LinearMap.ext fun x => Subtype.ext <| by simp [Matrix.SpecialLinearGroup.conjSl]
  map_mul' g h := LinearMap.ext fun x => Subtype.ext <| by
    simp [Matrix.SpecialLinearGroup.conjSl, mul_assoc, -Matrix.SpecialLinearGroup.coe_inv]

lemma conjRep_val (g : Matrix.SpecialLinearGroup (Fin 2) ℚ) (x : Sl2) :
    (conjRep g x).val = (g : Matrix (Fin 2) (Fin 2) ℚ) * x.val *
      ((g⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) := rfl

/-- `Ad(1 + t E₁₂) = 1 + t ad E₁₂ + t²/2 (ad E₁₂)²` on `𝔰𝔩₂(ℚ)`. -/
lemma conjRep_transvection_upper (t : ℚ) :
    conjRep (Matrix.SpecialLinearGroup.transvection zero_ne_one t) =
      ∑ n ∈ Finset.range 3, (t ^ n / n.factorial) • ad ℚ Sl2 sE ^ n := by
  refine LinearMap.ext fun x => Subtype.ext ?_
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, LinearMap.add_apply,
    LinearMap.smul_apply, pow_zero, pow_one, sq, Module.End.mul_apply, Module.End.one_apply,
    ad_apply, conjRep_val,
    Matrix.SpecialLinearGroup.coe_inv, Matrix.SpecialLinearGroup.transvection_coe,
    Matrix.adjugate_fin_two]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [LieRing.of_associative_ring_bracket, sE, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.single] <;> ring

/-- `Ad(1 + t E₂₁) = 1 + t ad E₂₁ + t²/2 (ad E₂₁)²` on `𝔰𝔩₂(ℚ)`. -/
lemma conjRep_transvection_lower (t : ℚ) :
    conjRep (Matrix.SpecialLinearGroup.transvection one_ne_zero t) =
      ∑ n ∈ Finset.range 3, (t ^ n / n.factorial) • ad ℚ Sl2 sF ^ n := by
  refine LinearMap.ext fun x => Subtype.ext ?_
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, LinearMap.add_apply,
    LinearMap.smul_apply, pow_zero, pow_one, sq, Module.End.mul_apply, Module.End.one_apply,
    ad_apply, conjRep_val,
    Matrix.SpecialLinearGroup.coe_inv, Matrix.SpecialLinearGroup.transvection_coe,
    Matrix.adjugate_fin_two]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [LieRing.of_associative_ring_bracket, sF, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.single] <;> ring

/-- The identity `SL₂(ℚ) → SL₂(ℚ)`, with differential the identity of `𝔰𝔩₂(ℚ)`. -/
def idSl2Hom : Sl2Homomorphism ℚ (Matrix.SpecialLinearGroup (Fin 2) ℚ) Sl2 conjRep :=
  ⟨MonoidHom.id _, LieHom.id, fun _ _ => rfl,
    ComplementaryLemmas.PolynomialFamily.exists_sum_eq_of_forall_eq_exp (by omega)
      conjRep_transvection_upper,
    ComplementaryLemmas.PolynomialFamily.exists_sum_eq_of_forall_eq_exp (by omega)
      conjRep_transvection_lower⟩

/-- Non-instance: the identity of `SL₂(ℚ)` with `dϕ = 0` is not an `SL₂`-homomorphism for the
conjugation action. Catches a structure whose differential is not tied to `ϕ` (the `Ad`-law alone
admits `dϕ = 0`).
Catalogue: rt-con-standing-data-appendix-b-sl2-homomorphism-associated-element. -/
theorem not_exists_sl2Homomorphism_id_zero :
    ¬ ∃ ϕ : Sl2Homomorphism ℚ (Matrix.SpecialLinearGroup (Fin 2) ℚ) Sl2 conjRep,
      ϕ.toMonoidHom = MonoidHom.id _ ∧ ϕ.diff = 0 := by
  rintro ⟨ϕ, h1, h2⟩
  have h := ComplementaryLemmas.Sl2Homomorphism.diff_eq_of_toMonoidHom_eq two_ne_zero ϕ idSl2Hom h1
  exact sE_ne_zero (LieHom.congr_fun (h.symm.trans h2) sE)

section Sl2Hom

variable {k G L : Type*} [Field k] [Infinite k] [Group G] [LieRing L] [LieAlgebra k L]
  {Ad : Representation k G L} (ϕ : Sl2Homomorphism k G L Ad)

/-- `s² = ϕ(diag(-1, -1)²) = ϕ(1) = 1`.
Catalogue: rt-con-standing-data-appendix-b-sl2-homomorphism-associated-element. -/
theorem centralElement_sq : ϕ.centralElement ^ 2 = 1 := by
  rw [Sl2Homomorphism.centralElement, ← map_pow, neg_one_sq, map_one]

/-- Characterisation (App. B): `s ∈ G^e` and `e ∈ 𝔤^s`, i.e. `Ad(s) e = e`. Catches a structure
without the law linking `ϕ` and `dϕ`.
Catalogue: rt-con-standing-data-appendix-b-sl2-homomorphism-associated-element. -/
theorem ad_centralElement_nilpotent : Ad ϕ.centralElement ϕ.nilpotent = ϕ.nilpotent := by
  rw [Sl2Homomorphism.centralElement, Sl2Homomorphism.nilpotent, ϕ.map_conj]
  congr 1
  ext i j
  simp [Matrix.SpecialLinearGroup.conjSl]

omit [Infinite k] in
lemma coe_diagCocharacter (t : kˣ) :
    ((Matrix.SpecialLinearGroup.diagCocharacter t : Matrix.SpecialLinearGroup (Fin 2) k) :
      Matrix (Fin 2) (Fin 2) k) = Matrix.diagonal ![(t : k), (t : k)⁻¹] := by
  show ((Matrix.SpecialLinearGroup.diag2 (t : k) t.ne_zero : Matrix.SpecialLinearGroup (Fin 2) k) :
    Matrix (Fin 2) (Fin 2) k) = _
  rw [Matrix.SpecialLinearGroup.diag2_coe]
  congr 1; ext i; fin_cases i <;> rfl

/-- Characterisation: `Ad(φ(t)) e = t² e`, `e` has weight `2` for the cocharacter. Catches the
inverse cocharacter, `e = dϕ(E₂₁)`, conjugation `g⁻¹ x g` and a missing `Ad`-law (all give `t⁻²`
or nothing).
Catalogue: rt-con-standing-data-appendix-b-sl2-homomorphism-associated-element. -/
theorem ad_cocharacter_nilpotent (t : kˣ) :
    Ad (ϕ.cocharacter t) ϕ.nilpotent = ((t : k) ^ 2) • ϕ.nilpotent := by
  rw [Sl2Homomorphism.cocharacter, MonoidHom.comp_apply, Sl2Homomorphism.nilpotent, ϕ.map_conj,
    ← map_smul ϕ.diff]
  have h1 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.SpecialLinearGroup.conjSl, coe_diagCocharacter, h1, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.single, sq]

end Sl2Hom

/-- For `ϕ = id`, `s = ϕ(-1)` is the matrix `-1` (not `1`).
Catalogue: rt-con-standing-data-appendix-b-sl2-homomorphism-associated-element. -/
theorem idSl2Hom_centralElement :
    (idSl2Hom.centralElement : Matrix (Fin 2) (Fin 2) ℚ) = -1 := by
  simp [Sl2Homomorphism.centralElement, idSl2Hom]

/-- For `ϕ = id`, `e = dϕ(E₁₂)` is `E₁₂`, the upper-triangular nilpotent (not `E₂₁`).
Catalogue: rt-con-standing-data-appendix-b-sl2-homomorphism-associated-element. -/
theorem idSl2Hom_nilpotent : idSl2Hom.nilpotent.val 0 1 = 1 ∧ idSl2Hom.nilpotent.val 1 0 = 0 := by
  simp [Sl2Homomorphism.nilpotent, idSl2Hom]

/-- For `ϕ = id`, `φ(t) = diag(t, t⁻¹)` has upper-left entry `t` (not `t⁻¹`).
Catalogue: rt-con-standing-data-appendix-b-sl2-homomorphism-associated-element. -/
theorem idSl2Hom_cocharacter (t : ℚˣ) :
    (idSl2Hom.cocharacter t : Matrix (Fin 2) (Fin 2) ℚ) 0 0 = t := by
  show ((Matrix.SpecialLinearGroup.diag2 (t : ℚ) t.ne_zero : Matrix.SpecialLinearGroup (Fin 2) ℚ) :
    Matrix (Fin 2) (Fin 2) ℚ) 0 0 = t
  rw [Matrix.SpecialLinearGroup.diag2_coe']; rfl

section TwoRho

variable {ι R M N : Type*} [Fintype ι] [CommRing R] [CharZero R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} (b : P.Base)

/-- Test (Ginzburg, `G = SL₂`): in a rank-one root pairing with roots `±α`, the sum of the
positive roots is `α` itself (not `ρ = α/2`, and not the sum of all roots, `0`).
Catalogue: rt-con-element-h-sum-positive-roots. -/
theorem sumPositiveRoots_rankOne {i : ι} (hb : b.support = {i})
    (hP : ∀ j, j = i ∨ P.root j = -P.root i) : b.sumPositiveRoots = P.root i := by
  classical
  have hs : i ∈ b.support := by rw [hb]; exact Finset.mem_singleton_self i
  have hi : b.IsPos i := by
    rw [RootPairing.Base.IsPos, RootPairing.Base.height_one_of_mem_support hs]; exact one_pos
  rw [RootPairing.Base.sumPositiveRoots]
  refine Finset.sum_eq_single_of_mem i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩) ?_
  intro j hj hji
  exfalso
  have hsum : P.root j = ∑ l ∈ b.support, (fun _ : ι => (-1 : ℤ)) l • P.root l := by
    simp [hb, (hP j).resolve_left hji]
  have hneg : b.height j = -1 := by rw [RootPairing.Base.height_eq_sum hsum]; simp [hb]
  have := (Finset.mem_filter.1 hj).2
  rw [RootPairing.Base.IsPos, hneg] at this
  omega

/-- Degenerate: the empty root pairing has `2ρ = 0`.
Catalogue: rt-con-element-h-sum-positive-roots. -/
theorem sumPositiveRoots_of_isEmpty [IsEmpty ι] : b.sumPositiveRoots = 0 := by
  simp [RootPairing.Base.sumPositiveRoots]

end TwoRho

end KostantSanity
