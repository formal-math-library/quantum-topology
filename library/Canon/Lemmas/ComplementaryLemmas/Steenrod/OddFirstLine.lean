import Canon.AlgebraicTopology.SteenrodAlgebra.Ext.Sphere
import Canon.Lemmas.ComplementaryLemmas.MasseyProduct
import Canon.Lemmas.ComplementaryLemmas.SteenrodAlgebra.Grading
import Mathlib.Algebra.DualNumber
import Mathlib.Data.Nat.Choose.Lucas

/-!
# The first line of `Ext` at odd primes

For odd `p` the functionals `τ₀` (the coefficient of `β`) and `ξ₁^{pⁱ}` (the coefficient of `P^{pⁱ}`)
are primitive on the Steenrod algebra. A primitive functional `ψ` gives a class of `Ext¹` on every
minimal resolution: it takes `c` to `Σ ψ(r_g) ε(s*_g)`, where `∂c = Σ r_g s*_g`. On a normalised
resolution this is the class that is named by a generator.

## Main results

* `ComplementaryLemmas.SteenrodOdd.degreeClass_eq`: the class of a generator of a normalised resolution.
* `ComplementaryLemmas.SteenrodOdd.evalBottom_map`: the class of `ψ` does not depend on the resolution.
-/

open Finsupp SteenrodAlgebra ComplementaryLemmas.MasseyProduct

namespace ComplementaryLemmas.SteenrodOdd

variable {p : ℕ} [Fact p.Prime]

/-- The coefficient of `P^{a+b}` in the Adem relation for `P^a P^b` is zero if `a + b` is a power of
`p`. -/
theorem dvd_choose (i : ℕ) : ∀ {a b : ℕ}, 0 < a → 0 < b → a + b = p ^ i →
    p ∣ ((p - 1) * b - 1).choose a := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  induction i with
  | zero => intro a b ha hb h; rw [pow_zero] at h; omega
  | succ i ih =>
    intro a b ha hb h
    have hL := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p)
      (n := (p - 1) * b - 1) (k := a)
    rw [← Nat.modEq_zero_iff_dvd]
    refine hL.trans ?_
    obtain ⟨c, hc⟩ : ∃ c, (p - 1) * b = c + 1 :=
      ⟨(p - 1) * b - 1, by have := Nat.mul_pos (show 0 < p - 1 by omega) hb; omega⟩
    have hca : c + 1 + b = p * b := by
      rw [← hc, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
    rw [hc, Nat.add_sub_cancel]
    obtain ⟨a', rfl⟩ | hpa := em (p ∣ a)
    · obtain ⟨b', rfl⟩ : p ∣ b :=
        (Nat.dvd_add_right ⟨a', rfl⟩).1 (h ▸ dvd_pow_self _ i.succ_ne_zero)
      have hsum : a' + b' = p ^ i := by
        rw [← mul_add, pow_succ'] at h
        exact Nat.eq_of_mul_eq_mul_left (by omega) h
      have := ih (Nat.pos_of_mul_pos_left ha) (Nat.pos_of_mul_pos_left hb) hsum
      have hdiv : c / p = (p - 1) * b' - 1 := by
        rw [mul_left_comm] at hc
        obtain ⟨d, hd⟩ : ∃ d, (p - 1) * b' = d + 1 := ⟨(p - 1) * b' - 1, by
          have := Nat.mul_pos (show 0 < p - 1 by omega) (Nat.pos_of_mul_pos_left hb); omega⟩
        rw [hd, mul_add, mul_one] at hc
        rw [hd, Nat.add_sub_cancel, show c = p - 1 + p * d by omega,
          Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
      rw [hdiv, Nat.mul_div_cancel_left _ (by omega)]
      exact Nat.modEq_zero_iff_dvd.2 (dvd_mul_of_dvd_right this _)
    · have h1 : (c + 1) % p = a % p := by
        have h2 : (c + 1 + b) % p = (a + b) % p := by
          rw [hca, h, pow_succ', Nat.mul_mod_right, Nat.mul_mod_right]
        exact Nat.ModEq.add_right_cancel' b h2
      have h3 : a % p ≠ 0 := fun h => hpa (Nat.dvd_of_mod_eq_zero h)
      have h4 : c % p < a % p := by
        rw [← h1, Nat.add_mod_eq_ite] at *
        have := Nat.mod_lt c (show 0 < p by omega)
        rw [Nat.mod_eq_of_lt (show 1 < p by omega)] at *
        split_ifs at * <;> omega
      rw [Nat.choose_eq_zero_of_lt h4, zero_mul]

/-- The images of the generators in the dual numbers `𝔽_p[ε]`: `P^{pⁱ}` goes to `ε`. -/
noncomputable def powerGen (p i : ℕ) : Generator → DualNumber (ZMod p)
  | .bockstein => 0
  | .power n => if n = 0 then 1 else if n = p ^ i then DualNumber.eps else 0

omit [Fact p.Prime] in
/-- Products of operations of positive degree go to `0`. -/
theorem powerGen_mul {i m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    powerGen p i (.power m) * powerGen p i (.power n) = 0 := by
  simp only [powerGen, if_neg hm.ne', if_neg hn.ne']
  split_ifs <;> simp [DualNumber.eps_mul_eps]

/-- The algebra map `A → 𝔽_p[ε]` with `P^{pⁱ} ↦ ε`, for odd `p`. -/
noncomputable def powerHom (hp : p ≠ 2) (i : ℕ) : SteenrodAlgebra p →ₐ[ZMod p] DualNumber (ZMod p) :=
  RingQuot.liftAlgHom (ZMod p) ⟨FreeAlgebra.lift (ZMod p) (powerGen p i), fun x y h => by
    cases h with
    | power_zero => simp [powerGen]
    | bockstein_two h => exact absurd h hp
    | adem_two _ _ h => exact absurd h hp
    | bockstein_sq _ => simp [powerGen]
    | adem_odd a b _ ha hab =>
      have hb : 0 < b := Nat.pos_of_mul_pos_left (ha.trans hab)
      simp only [map_mul, map_sum, map_smul, FreeAlgebra.lift_ι_apply]
      rw [powerGen_mul ha hb, eq_comm]
      refine Finset.sum_eq_zero fun j hj => ?_
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · by_cases h : a + b = p ^ i
        · rw [(ZMod.natCast_eq_zero_iff _ _).2 (by simpa using dvd_choose i ha hb h), mul_zero,
            zero_smul]
        · simp [powerGen, h, ha.ne']
      · have := (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)).trans (Nat.div_le_self a p)
        rw [powerGen_mul (by omega) hj0, smul_zero]
    | adem_odd_bockstein a b _ _ _ => simp [powerGen]⟩

/-- The value of `powerHom` on `Pⁿ`. -/
theorem powerHom_power (hp : p ≠ 2) (i n : ℕ) :
    powerHom hp i (power p n) = powerGen p i (.power n) := by
  simp [powerHom, power]

/-- An algebra map `φ = ε + ψ·ε'` from `A` to the dual numbers, for a primitive functional `ψ` of
degree `t`. -/
structure IsPrimitive (φ : SteenrodAlgebra p →ₐ[ZMod p] DualNumber (ZMod p)) (t : ℕ) : Prop where
  fst : ∀ a, (φ a).fst = augmentation p a
  snd : ∀ n ≠ t, ∀ a ∈ homogeneous p n, (φ a).snd = 0

/-- It is enough to look at the generators `β` and `Pⁿ`. -/
theorem IsPrimitive.of_generators {φ : SteenrodAlgebra p →ₐ[ZMod p] DualNumber (ZMod p)} {t : ℕ}
    (hβ : (φ (bockstein p)).fst = 0) (hβ' : t ≠ 1 → (φ (bockstein p)).snd = 0)
    (hP : ∀ n, (φ (power p n)).fst = if n = 0 then 1 else 0)
    (hP' : ∀ n, Generator.degree p (.power n) ≠ t → (φ (power p n)).snd = 0) :
    IsPrimitive φ t := by
  have hfst (a : SteenrodAlgebra p) : (φ a).fst = augmentation p a := by
    have : (TrivSqZeroExt.fstHom (ZMod p) (ZMod p) (ZMod p)).comp φ = augmentation p := by
      apply RingQuot.ringQuot_ext'
      refine FreeAlgebra.hom_ext (funext fun g => ?_)
      cases g with
      | bockstein => exact hβ.trans (by simp [augmentation])
      | power i => exact (hP i).trans (by simp [augmentation])
    exact DFunLike.congr_fun this a
  refine ⟨hfst, fun n hn a ha => ?_⟩
  induction ha using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨l, hl, rfl⟩ := hy
    induction l generalizing n with
    | nil => simp
    | cons g l ih =>
      rw [List.map_cons, List.prod_cons, map_mul, map_mul, TrivSqZeroExt.snd_mul]
      rw [List.map_cons, List.sum_cons] at hl
      have h1 (h : Generator.degree p g ≠ t) :
          (φ (RingQuot.mkAlgHom (ZMod p) (AdemRel p) (FreeAlgebra.ι (ZMod p) g))).snd = 0 := by
        cases g with
        | bockstein => exact hβ' (Ne.symm h)
        | power i => exact hP' i h
      have h2 (h : Generator.degree p g ≠ 0) :
          (φ (RingQuot.mkAlgHom (ZMod p) (AdemRel p) (FreeAlgebra.ι (ZMod p) g))).fst = 0 := by
        cases g with
        | bockstein => exact hβ
        | power i => exact (hP i).trans (if_neg (by rintro rfl; simp [Generator.degree] at h))
      have h3 (h : (l.map (Generator.degree p)).sum ≠ 0) :
          (φ (RingQuot.mkAlgHom (ZMod p) (AdemRel p) (l.map (FreeAlgebra.ι (ZMod p))).prod)).fst =
            0 := by
        rw [hfst]
        exact ComplementaryLemmas.SteenrodGrading.augmentation_eq_zero p (Nat.pos_of_ne_zero h)
          (Submodule.subset_span ⟨l, rfl, rfl⟩)
      have h4 : (φ (RingQuot.mkAlgHom (ZMod p) (AdemRel p) (FreeAlgebra.ι (ZMod p) g))).fst = 0 ∨
          (φ (RingQuot.mkAlgHom (ZMod p) (AdemRel p) (l.map (FreeAlgebra.ι (ZMod p))).prod)).snd =
            0 := by
        by_cases h : Generator.degree p g = 0
        · exact .inr (ih _ (by omega) rfl)
        · exact .inl (h2 h)
      have h5 : (φ (RingQuot.mkAlgHom (ZMod p) (AdemRel p) (FreeAlgebra.ι (ZMod p) g))).snd = 0 ∨
          (φ (RingQuot.mkAlgHom (ZMod p) (AdemRel p) (l.map (FreeAlgebra.ι (ZMod p))).prod)).fst =
            0 := by
        by_cases h : Generator.degree p g = t
        · exact .inr (h3 (by omega))
        · exact .inl (h1 h)
      rcases h4 with h4 | h4 <;> rcases h5 with h5 | h5 <;> simp [h4, h5]
  | zero => simp
  | add y z _ _ hy hz => rw [map_add, TrivSqZeroExt.snd_add, hy, hz, add_zero]
  | smul c y _ hy => rw [map_smul, TrivSqZeroExt.snd_smul, hy, smul_zero]

/-- The functional `ξ₁^{pⁱ}`: the coefficient of `P^{pⁱ}`. -/
theorem isPrimitive_powerHom (hp : p ≠ 2) (i : ℕ) :
    IsPrimitive (powerHom hp i) (p ^ i * (2 * p - 2)) :=
  .of_generators (by simp [powerHom, bockstein, powerGen]) (fun _ => by
      simp [powerHom, bockstein, powerGen])
    (fun n => by rw [powerHom_power]; simp only [powerGen]; split_ifs <;> simp)
    fun n h => by
      rw [powerHom_power]
      simp only [powerGen]
      split_ifs with h0 h1
      · simp
      · refine absurd ?_ h
        rw [h1, Generator.degree, if_neg hp, mul_comm, Nat.mul_sub]
      · simp

/-- The trivial module `𝔽_p` over `A`. -/
abbrev Trivial (p : ℕ) [Fact p.Prime] : Type :=
  (⊤ : Subalgebra (ZMod p) (SteenrodAlgebra p)).HopfQuotient (augmentation p)

/-- `A` acts on `𝔽_p` through the augmentation. -/
theorem smul_trivial (a : SteenrodAlgebra p) (x : Trivial p) :
    a • x = algebraMap (ZMod p) (SteenrodAlgebra p) (augmentation p a) • x := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
  refine Submodule.subset_span ⟨trivial, ?_⟩
  simp

variable {φ : SteenrodAlgebra p →ₐ[ZMod p] DualNumber (ZMod p)} {t : ℕ}
  (P Q : MinimalFreeResolution (ZMod p) (SteenrodAlgebra p) (augmentation p) (homogeneous p))

/-- The scalar `ψ(r)` in `A`, for `φ = ε + ψ·ε'`. -/
noncomputable def coefficient (φ : SteenrodAlgebra p →ₐ[ZMod p] DualNumber (ZMod p)) :
    SteenrodAlgebra p →+ SteenrodAlgebra p where
  toFun r := algebraMap (ZMod p) (SteenrodAlgebra p) (φ r).snd
  map_zero' := by simp
  map_add' := by simp

/-- `ψ(ab) = ψ(a) ε(b) + ε(a) ψ(b)`. -/
theorem coefficient_mul (hφ : IsPrimitive φ t) (a b : SteenrodAlgebra p) :
    coefficient φ (a * b) = coefficient φ a * algebraMap _ _ (augmentation p b) +
      algebraMap _ _ (augmentation p a) * coefficient φ b := by
  simp only [coefficient, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [map_mul, TrivSqZeroExt.snd_mul, hφ.fst, hφ.fst]
  simp only [smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, map_add, map_mul]
  rw [add_comm]

/-- The map `C_0 → 𝔽_p` with `r s*_g ↦ ψ(r) ε(s*_g)`, for `φ = ε + ψ·ε'`. -/
noncomputable def evalBottom (φ : SteenrodAlgebra p →ₐ[ZMod p] DualNumber (ZMod p)) (y : Chain P 0) :
    Trivial p :=
  y.sum fun g r => coefficient φ r • P.aug (single g 1)

theorem evalBottom_add (y z : Chain P 0) :
    evalBottom P φ (y + z) = evalBottom P φ y + evalBottom P φ z :=
  Finsupp.sum_add_index' (fun _ => by simp) fun _ _ _ => by simp [add_smul]

theorem evalBottom_single (g : {g : ℕ // (g : ℕ∞) < P.rank 0}) (r : SteenrodAlgebra p) :
    evalBottom P φ (single g r) = coefficient φ r • P.aug (single g 1) :=
  Finsupp.sum_single_index (by simp)

/-- The value on `r z`. -/
theorem evalBottom_smul (hφ : IsPrimitive φ t) (r : SteenrodAlgebra p) (z : Chain P 0) :
    evalBottom P φ (r • z) = coefficient φ r • P.aug z + r • evalBottom P φ z := by
  induction z using Finsupp.induction_linear with
  | zero => simp [evalBottom]
  | add y z hy hz =>
    rw [smul_add, evalBottom_add, hy, hz, evalBottom_add, map_add, smul_add, smul_add]
    abel
  | single g a =>
    rw [Finsupp.smul_single, evalBottom_single, evalBottom_single, smul_eq_mul, coefficient_mul hφ,
      show single g a = a • single g (1 : SteenrodAlgebra p) by simp, map_smul, smul_trivial a,
      smul_trivial r, add_smul, smul_smul, smul_smul]

/-- The value does not change under a map over the identity of `𝔽_p`. -/
theorem evalBottom_map (hφ : IsPrimitive φ t) (f : Chain Q 0 →ₗ[SteenrodAlgebra p] Chain P 0)
    (hf : P.aug ∘ₗ f = Q.aug) (y : Chain Q 0) (hy : ∀ g, augmentation p (y g) = 0) :
    evalBottom P φ (f y) = evalBottom Q φ y := by
  have h (g) : evalBottom P φ (f (single g (y g))) = coefficient φ (y g) • Q.aug (single g 1) := by
    rw [show single g (y g) = y g • single g (1 : SteenrodAlgebra p) by simp, map_smul,
      evalBottom_smul P hφ, smul_trivial (y g), hy, map_zero, zero_smul, add_zero, ← hf]
    rfl
  let F : Chain P 0 →+ Trivial p := AddMonoidHom.mk' (evalBottom P φ) (evalBottom_add P)
  have h' := map_finsuppSum (F.comp f.toAddMonoidHom) y fun g r => single g r
  rw [Finsupp.sum_single] at h'
  exact h'.trans (Finsupp.sum_congr fun g _ => h g)

/-- The augmentation vanishes on the ideal that it generates. -/
theorem augmentation_eq_zero_of_mem {a : SteenrodAlgebra p}
    (h : a ∈ (⊤ : Subalgebra (ZMod p) (SteenrodAlgebra p)).hopfQuotientIdeal (augmentation p)) :
    augmentation p a = 0 := by
  induction h using Submodule.span_induction with
  | mem x hx => exact hx.2
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul a x _ hx => rw [smul_eq_mul, map_mul, hx, mul_zero]

/-- The coefficients of a boundary of a minimal resolution lie in the augmentation ideal. -/
theorem augmentation_d (s : ℕ) (c : Chain P (s + 1)) (g) : augmentation p (P.d s c g) = 0 :=
  augmentation_eq_zero_of_mem ((Submodule.Quotient.mk_eq_zero _).1
    (comp_d P s (Submodule.mkQ _ ∘ₗ Finsupp.lapply g) c))

/-- A primitive functional vanishes on the decomposables. -/
theorem coefficient_eq_zero_of_mem (hφ : IsPrimitive φ t) {a : SteenrodAlgebra p}
    (ha : a ∈ LinearMap.ker (augmentation p).toLinearMap ^ 2) : coefficient φ a = 0 := by
  rw [pow_two] at ha
  induction ha using Submodule.mul_induction_on' with
  | mem_mul_mem m hm n hn =>
    have hm' : augmentation p m = 0 := hm
    have hn' : augmentation p n = 0 := hn
    rw [coefficient_mul hφ, hm', hn', map_zero, mul_zero, zero_mul, add_zero]
  | add x _ y _ hx hy => rw [map_add, hx, hy, add_zero]

/-- `C_0` has the generator `s*_0`. -/
theorem exists_bottom : ∃ g₀ : {g : ℕ // (g : ℕ∞) < P.rank 0}, (g₀ : ℕ) = 0 := by
  by_contra h
  have h0 : P.rank 0 = 0 := by
    by_contra h0
    exact h ⟨⟨0, by simpa [pos_iff_ne_zero] using h0⟩, rfl⟩
  obtain ⟨x, hx⟩ := P.aug_surjective (Submodule.Quotient.mk 1)
  have : x = 0 := by
    ext g
    exact absurd g.2 (by simp [h0])
  rw [this, map_zero, eq_comm, Submodule.Quotient.mk_eq_zero] at hx
  simpa using augmentation_eq_zero_of_mem hx

/-- The class of a primitive functional, on a resolution that is normalised for it. -/
theorem degreeClass_eq (hφ : IsPrimitive φ t) {θ : SteenrodAlgebra p} (hθ : (φ θ).snd = 1)
    (h₀ : ∀ g₀ : {g : ℕ // (g : ℕ∞) < P.rank 0}, (g₀ : ℕ) = 0 →
      P.aug (single g₀ 1) = Submodule.Quotient.mk 1)
    (h₁ : ∀ g : {g : ℕ // (g : ℕ∞) < P.rank 1}, P.deg 1 g = t → ∀ g₀,
      P.d 0 (single g 1) g₀ - (if (g₀ : ℕ) = 0 then θ else 0) ∈
        LinearMap.ker (augmentation p).toLinearMap ^ 2) (c : Chain P 1) :
    P.degreeClass 1 t c = evalBottom P φ (P.d 0 c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp [evalBottom]
  | add y z hy hz => rw [map_add, hy, hz, map_add, evalBottom_add]
  | single g a =>
    rw [show single g a = a • single g (1 : SteenrodAlgebra p) by simp, map_smul, map_smul,
      evalBottom_smul P hφ, aug_d, smul_zero, zero_add]
    congr 1
    rw [MinimalFreeResolution.degreeClass, Finsupp.linearCombination_single, one_smul]
    split_ifs with hg
    · obtain ⟨g₀, hg₀⟩ := exists_bottom P
      have h2 (x) : coefficient φ (P.d 0 (single g 1) x) = if (x : ℕ) = 0 then 1 else 0 := by
        have := coefficient_eq_zero_of_mem hφ (h₁ g hg x)
        rw [map_sub, sub_eq_zero] at this
        rw [this]
        split_ifs
        · exact (congrArg (algebraMap _ _) hθ).trans (map_one _)
        · exact map_zero _
      rw [evalBottom, Finsupp.sum_eq_single g₀ (fun x _ hx => ?_) (by simp), h2, if_pos hg₀,
        one_smul, h₀ g₀ hg₀]
      rw [h2, if_neg fun h => hx (Subtype.ext (h.trans hg₀.symm)), zero_smul]
    · rw [evalBottom, Finsupp.sum, eq_comm]
      refine Finset.sum_eq_zero fun x _ => ?_
      obtain h | h := P.aug_homogeneous x
      · rw [h, smul_zero]
      · obtain h' | ⟨-, h'⟩ := P.homogeneous 0 g x
        · rw [h', map_zero, zero_smul]
        · rw [h, Nat.sub_zero] at h'
          have : coefficient φ (P.d 0 (single g 1) x) = 0 :=
            (congrArg (algebraMap _ _) (hφ.snd _ hg _ h')).trans (map_zero _)
          rw [this, zero_smul]

end ComplementaryLemmas.SteenrodOdd
