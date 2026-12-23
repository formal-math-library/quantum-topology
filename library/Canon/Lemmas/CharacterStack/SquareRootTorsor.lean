/-
The square root of the coordinate as a torsor over the punctured disc.
-/
import Canon.CharacterStack.Torsor
import Mathlib.RingTheory.Bialgebra.GroupLike
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.LaurentSeries
import Mathlib.Tactic.Module

/-!
# The square root of `t`

Over a field of characteristic zero the double cover `t = s ^ 2` of the punctured disc is a torsor
under `μ₂`, which acts by `s ↦ -s`.

* `SquareRootTorsor.sqrtTorsor`: this torsor.
-/

noncomputable section

namespace SquareRootTorsor

open AffineGroup MonoidAlgebra

open scoped LaurentSeries TensorProduct

universe u

variable (k : Type u) [Field k] [CharZero k]

/-- The module structure of Laurent series that underlies their algebra structure. -/
local instance (priority := high) laurentModule : Module k k⸨X⸩ := Algebra.toModule

/-- The coordinate ring of `μ₂`. -/
abbrev MuTwo : Type u :=
  MonoidAlgebra k (Multiplicative (ZMod 2))

/-- The coordinate of `μ₂`, the group-like element of order two. -/
def sign : MuTwo k :=
  single (Multiplicative.ofAdd (1 : ZMod 2)) 1

omit [CharZero k] in
theorem sign_mul_sign : sign k * sign k = 1 := by
  rw [sign, single_mul_single, one_mul, ← ofAdd_add]
  rfl

/-- The idempotent `(1 + χ) / 2`, the indicator of the unit of `μ₂`. -/
def ePlus : MuTwo k :=
  (2 : k)⁻¹ • (1 + sign k)

/-- The idempotent `(1 - χ) / 2`, the indicator of `-1`. -/
def eMinus : MuTwo k :=
  (2 : k)⁻¹ • (1 - sign k)

theorem ePlus_add_eMinus : ePlus k + eMinus k = 1 := by
  simp only [ePlus, eMinus]
  match_scalars <;> field_simp <;> norm_num

theorem ePlus_sub_eMinus : ePlus k - eMinus k = sign k := by
  simp only [ePlus, eMinus]
  match_scalars <;> field_simp <;> norm_num

theorem ePlus_mul_ePlus : ePlus k * ePlus k = ePlus k := by
  simp only [ePlus, smul_mul_smul_comm, add_mul, mul_add, one_mul, mul_one, sign_mul_sign]
  match_scalars <;> field_simp <;> norm_num

theorem eMinus_mul_eMinus : eMinus k * eMinus k = eMinus k := by
  simp only [eMinus, smul_mul_smul_comm, sub_mul, mul_sub, one_mul, mul_one, sign_mul_sign]
  match_scalars <;> field_simp <;> norm_num

theorem ePlus_mul_eMinus : ePlus k * eMinus k = 0 := by
  simp only [ePlus, eMinus, smul_mul_smul_comm, add_mul, mul_sub, one_mul, mul_one,
    sign_mul_sign]
  match_scalars <;> norm_num

/-- The involution `f(t) ↦ f(-t)` of Laurent series. -/
def negVar : k⸨X⸩ →ₐ[k] k⸨X⸩ where
  toFun f :=
    { coeff := fun n => (-1) ^ n * f.coeff n
      isPWO_support' := f.isPWO_support.mono fun n hn => right_ne_zero_of_mul hn }
  map_one' := by
    ext n
    simp only [HahnSeries.coeff_one]
    split_ifs with h <;> simp [h]
  map_mul' a b := by
    have hs : ∀ f : k⸨X⸩,
        ({ coeff := fun n => (-1) ^ n * f.coeff n
           isPWO_support' := f.isPWO_support.mono fun n hn => right_ne_zero_of_mul hn } :
          k⸨X⸩).support = f.support := by
      intro f
      ext n
      simp [HahnSeries.mem_support, zpow_ne_zero]
    ext n
    simp only [HahnSeries.coeff_mul, Finset.mul_sum]
    refine Finset.sum_congr (by ext ij; simp [Finset.mem_antidiagonal, hs]) fun ij hij => ?_
    rw [← (Finset.mem_antidiagonal.mp hij).2.2, zpow_add₀ (neg_ne_zero.2 one_ne_zero)]
    ring
  map_zero' := by ext n; simp
  map_add' a b := by ext n; simp [mul_add]
  commutes' c := by
    ext n
    simp only [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply,
      HahnSeries.ofPowerSeries_C, HahnSeries.C_apply, HahnSeries.coeff_single]
    split_ifs with h <;> simp [h]

theorem negVar_negVar (f : k⸨X⸩) : negVar k (negVar k f) = f := by
  ext n
  change (-1) ^ n * ((-1) ^ n * f.coeff n) = f.coeff n
  rw [← mul_assoc, ← mul_zpow]
  simp

/-- The double cover `t ↦ s ^ 2` of the punctured disc, on functions. -/
def square : k⸨X⸩ →ₐ[k] k⸨X⸩ :=
  { HahnSeries.embDomainRingHom (AddMonoidHom.mulLeft (2 : ℤ))
      (mul_right_injective₀ (two_ne_zero : (2 : ℤ) ≠ 0))
      (fun a b => by simp) with
    commutes' := fun c => by
      change HahnSeries.embDomainRingHom _ _ _ (algebraMap k k⸨X⸩ c) = _
      rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C]
      exact HahnSeries.embDomainRingHom_C }

omit [CharZero k] in
theorem coeff_square_two_mul (f : k⸨X⸩) (n : ℤ) : (square k f).coeff (2 * n) = f.coeff n :=
  HahnSeries.embDomain_coeff (f := ⟨⟨(2 * ·), mul_right_injective₀ two_ne_zero⟩, by simp⟩)

omit [CharZero k] in
theorem coeff_square_of_odd (f : k⸨X⸩) {n : ℤ} (hn : Odd n) : (square k f).coeff n = 0 := by
  refine HahnSeries.embDomain_of_notMem_range ?_
  rintro ⟨m, rfl⟩
  exact Int.not_odd_iff_even.2 ⟨m, two_mul m⟩ hn

theorem negVar_square (f : k⸨X⸩) : negVar k (square k f) = square k f := by
  ext n
  change (-1) ^ n * (square k f).coeff n = _
  rcases Int.even_or_odd n with h | h
  · rw [h.neg_one_zpow, one_mul]
  · rw [coeff_square_of_odd k f h, mul_zero]

theorem negVar_single_one : negVar k (HahnSeries.single 1 1) = -HahnSeries.single 1 1 := by
  ext n
  change (-1) ^ n * _ = _
  rw [HahnSeries.coeff_neg, HahnSeries.coeff_single]
  split_ifs with h <;> simp [h]

omit [CharZero k] in
theorem exists_square_decomposition (f : k⸨X⸩) :
    ∃ u v : k⸨X⸩, f = square k u + square k v * HahnSeries.single 1 1 := by
  obtain ⟨N, hN⟩ : ∃ N : ℤ, ∀ n < N, f.coeff n = 0 :=
    ⟨f.order, fun n hn => HahnSeries.coeff_eq_zero_of_lt_order hn⟩
  have hbd : ∀ r : ℤ, BddBelow (Function.support fun m => f.coeff (2 * m + r)) := fun r =>
    ⟨min (N - r) 0, fun m hm => by
      by_contra! h
      exact hm (hN _ (by omega))⟩
  refine ⟨HahnSeries.ofSuppBddBelow _ (hbd 0), HahnSeries.ofSuppBddBelow _ (hbd 1), ?_⟩
  ext n
  rw [HahnSeries.coeff_add]
  obtain ⟨m, rfl | rfl⟩ : ∃ m, n = 2 * m ∨ n = 2 * m + 1 := by
    exact ⟨n / 2, by omega⟩
  · have : (2 * m : ℤ) = (2 * m - 1) + 1 := by ring
    conv_rhs => enter [2]; rw [this]
    rw [HahnSeries.coeff_mul_single_add, coeff_square_two_mul,
      coeff_square_of_odd k _ ⟨m - 1, by ring⟩, zero_mul, add_zero]
    simp [HahnSeries.ofSuppBddBelow]
  · rw [HahnSeries.coeff_mul_single_add, coeff_square_two_mul,
      coeff_square_of_odd k _ ⟨m, rfl⟩, mul_one, zero_add]
    simp [HahnSeries.ofSuppBddBelow]

/-- The coaction of `μ₂` on the functions of the double cover: `-1` acts by `s ↦ -s`. -/
def sqrtCoact : k⸨X⸩ →ₐ[k] k⸨X⸩ ⊗[k] MuTwo k where
  toFun f := f ⊗ₜ ePlus k + negVar k f ⊗ₜ eMinus k
  map_one' := by
    rw [map_one, ← TensorProduct.tmul_add, ePlus_add_eMinus, Algebra.TensorProduct.one_def]
  map_mul' a b := by
    rw [map_mul]
    simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, ePlus_mul_ePlus,
      eMinus_mul_eMinus, ePlus_mul_eMinus, mul_comm (eMinus k) (ePlus k), TensorProduct.tmul_zero,
      add_zero, zero_add]
  map_zero' := by simp
  map_add' a b := by
    simp only [map_add, TensorProduct.add_tmul]
    abel
  commutes' c := by
    rw [AlgHom.commutes, ← TensorProduct.tmul_add, ePlus_add_eMinus,
      Algebra.TensorProduct.algebraMap_apply]

theorem sqrtCoact_apply (f : k⸨X⸩) :
    sqrtCoact k f = f ⊗ₜ ePlus k + negVar k f ⊗ₜ eMinus k :=
  rfl

omit [CharZero k] in
theorem sign_isGroupLike : IsGroupLikeElem k (sign k) :=
  isGroupLikeElem_single_one _

theorem comul_ePlus : Coalgebra.comul (R := k) (ePlus k) =
    ePlus k ⊗ₜ[k] ePlus k + eMinus k ⊗ₜ[k] eMinus k := by
  have e : ∀ u v : MuTwo k, u ⊗ₜ[k] v =
      (Algebra.TensorProduct.includeLeft : MuTwo k →ₐ[k] MuTwo k ⊗[k] MuTwo k) u *
        Algebra.TensorProduct.includeRight v := fun u v => by simp
  rw [ePlus, eMinus, Algebra.smul_def, Algebra.smul_def, e, e]
  change Bialgebra.comulAlgHom k (MuTwo k) _ = _
  simp only [map_mul, map_add, map_sub, map_one, AlgHom.commutes,
    Bialgebra.comulAlgHom_apply, (sign_isGroupLike k).comul_eq_tmul_self, e]
  have h2 : algebraMap k (MuTwo k ⊗[k] MuTwo k) (2 : k)⁻¹ * 2 = 1 := by
    rw [← map_ofNat (algebraMap k (MuTwo k ⊗[k] MuTwo k)) 2, ← map_mul, inv_mul_cancel₀ two_ne_zero,
      map_one]
  set w := algebraMap k (MuTwo k ⊗[k] MuTwo k) (2 : k)⁻¹
  set p := (Algebra.TensorProduct.includeLeft : MuTwo k →ₐ[k] MuTwo k ⊗[k] MuTwo k) (sign k)
  set q := (Algebra.TensorProduct.includeRight : MuTwo k →ₐ[k] MuTwo k ⊗[k] MuTwo k) (sign k)
  linear_combination -(w * (1 + p * q)) * h2

theorem comul_eMinus : Coalgebra.comul (R := k) (eMinus k) =
    ePlus k ⊗ₜ[k] eMinus k + eMinus k ⊗ₜ[k] ePlus k := by
  have e : ∀ u v : MuTwo k, u ⊗ₜ[k] v =
      (Algebra.TensorProduct.includeLeft : MuTwo k →ₐ[k] MuTwo k ⊗[k] MuTwo k) u *
        Algebra.TensorProduct.includeRight v := fun u v => by simp
  rw [ePlus, eMinus, Algebra.smul_def, Algebra.smul_def, e, e]
  change Bialgebra.comulAlgHom k (MuTwo k) _ = _
  simp only [map_mul, map_add, map_sub, map_one, AlgHom.commutes,
    Bialgebra.comulAlgHom_apply, (sign_isGroupLike k).comul_eq_tmul_self, e]
  have h2 : algebraMap k (MuTwo k ⊗[k] MuTwo k) (2 : k)⁻¹ * 2 = 1 := by
    rw [← map_ofNat (algebraMap k (MuTwo k ⊗[k] MuTwo k)) 2, ← map_mul, inv_mul_cancel₀ two_ne_zero,
      map_one]
  set w := algebraMap k (MuTwo k ⊗[k] MuTwo k) (2 : k)⁻¹
  set p := (Algebra.TensorProduct.includeLeft : MuTwo k →ₐ[k] MuTwo k ⊗[k] MuTwo k) (sign k)
  set q := (Algebra.TensorProduct.includeRight : MuTwo k →ₐ[k] MuTwo k ⊗[k] MuTwo k) (sign k)
  linear_combination -(w * (1 - p * q)) * h2

theorem sqrtCoact_coassoc (f : k⸨X⸩) :
    TensorProduct.assoc k k⸨X⸩ (MuTwo k) (MuTwo k)
        ((sqrtCoact k).toLinearMap.rTensor (MuTwo k) (sqrtCoact k f)) =
      (Coalgebra.comul (R := k) (A := MuTwo k)).lTensor k⸨X⸩ (sqrtCoact k f) := by
  simp only [sqrtCoact_apply, map_add, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
    AlgHom.toLinearMap_apply, TensorProduct.add_tmul, TensorProduct.assoc_tmul, negVar_negVar,
    comul_ePlus, comul_eMinus, TensorProduct.tmul_add]
  abel

theorem sqrtCoact_counit (f : k⸨X⸩) :
    (Coalgebra.counit (R := k) (A := MuTwo k)).lTensor k⸨X⸩ (sqrtCoact k f) = f ⊗ₜ[k] (1 : k) := by
  have h := (sign_isGroupLike k).counit_eq_one
  simp only [sqrtCoact_apply, map_add, LinearMap.lTensor_tmul, ePlus, eMinus, map_smul, map_sub,
    Bialgebra.counit_one, h, sub_self, smul_zero, TensorProduct.tmul_zero, add_zero]
  norm_num

theorem sqrtCoact_square (f : k⸨X⸩) : sqrtCoact k (square k f) = square k f ⊗ₜ[k] 1 := by
  rw [sqrtCoact_apply, negVar_square, ← TensorProduct.tmul_add, ePlus_add_eMinus]

omit [CharZero k] in
theorem single_one_mul_single_neg_one :
    HahnSeries.single (1 : ℤ) (1 : k) * HahnSeries.single (-1) 1 = 1 := by
  rw [HahnSeries.single_mul_single, add_neg_cancel, mul_one]
  rfl

theorem negVar_single_neg_one : negVar k (HahnSeries.single (-1) 1) = -HahnSeries.single (-1) 1 := by
  ext n
  change (-1) ^ n * _ = _
  rw [HahnSeries.coeff_neg, HahnSeries.coeff_single]
  split_ifs with h <;> simp [h]

theorem canonicalMap_sqrtCoact_surjective : Function.Surjective (canonicalMap (sqrtCoact k)) := by
  have hcan : ∀ a b : k⸨X⸩, canonicalMap (sqrtCoact k) (a ⊗ₜ b) =
      (a * b) ⊗ₜ ePlus k + (a * negVar k b) ⊗ₜ eMinus k := fun a b => by
    simp [canonicalMap, sqrtCoact_apply, mul_add]
  have h1 : canonicalMap (sqrtCoact k) (1 ⊗ₜ 1) = (1 : k⸨X⸩) ⊗ₜ ePlus k + 1 ⊗ₜ eMinus k := by
    rw [hcan]
    simp
  have h2 : canonicalMap (sqrtCoact k)
      (HahnSeries.single 1 1 ⊗ₜ HahnSeries.single (-1) 1) =
        (1 : k⸨X⸩) ⊗ₜ ePlus k - 1 ⊗ₜ eMinus k := by
    rw [hcan, negVar_single_neg_one, mul_neg, single_one_mul_single_neg_one,
      TensorProduct.neg_tmul, sub_eq_add_neg]
  have hsign : ∀ g : Multiplicative (ZMod 2),
      (1 : k⸨X⸩) ⊗ₜ[k] of k _ g ∈ (canonicalMap (sqrtCoact k)).range := by
    intro g
    have hg : g = 1 ∨ g = Multiplicative.ofAdd (1 : ZMod 2) := by
      revert g
      decide
    rcases hg with rfl | rfl
    · exact ⟨1, by rw [map_one, map_one, Algebra.TensorProduct.one_def]⟩
    · refine ⟨HahnSeries.single 1 1 ⊗ₜ HahnSeries.single (-1) 1, ?_⟩
      change canonicalMap (sqrtCoact k) _ = _
      rw [h2, ← TensorProduct.tmul_sub, ePlus_sub_eMinus]
      rfl
  have hall : ∀ h : MuTwo k, (1 : k⸨X⸩) ⊗ₜ[k] h ∈ (canonicalMap (sqrtCoact k)).range := by
    intro h
    induction h using MonoidAlgebra.induction_on with
    | of g => exact hsign g
    | add x y hx hy => rw [TensorProduct.tmul_add]; exact add_mem hx hy
    | smul r x hx =>
      have e : (1 : k⸨X⸩) ⊗ₜ[k] (r • x) =
          algebraMap k (k⸨X⸩ ⊗[k] MuTwo k) r * ((1 : k⸨X⸩) ⊗ₜ[k] x) := by
        rw [Algebra.TensorProduct.algebraMap_apply', Algebra.TensorProduct.tmul_mul_tmul,
          one_mul, Algebra.smul_def]
      rw [e]
      exact mul_mem (Subalgebra.algebraMap_mem _ r) hx
  intro z
  change z ∈ (canonicalMap (sqrtCoact k)).range
  induction z using TensorProduct.induction_on with
  | zero => exact zero_mem _
  | tmul a h =>
    have e : a ⊗ₜ[k] h = canonicalMap (sqrtCoact k) (a ⊗ₜ[k] 1) * ((1 : k⸨X⸩) ⊗ₜ[k] h) := by
      rw [hcan, map_one, mul_one, ← TensorProduct.tmul_add, ePlus_add_eMinus,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [e]
    exact mul_mem ⟨_, rfl⟩ (hall h)
  | add x y hx hy => exact add_mem hx hy

/-- The ideal of the fibre square of the double cover. -/
def sqrtIdeal : Ideal (k⸨X⸩ ⊗[k] k⸨X⸩) :=
  Ideal.span (Set.range fun r : k⸨X⸩ =>
    square k r ⊗ₜ[k] (1 : k⸨X⸩) - (1 : k⸨X⸩) ⊗ₜ[k] square k r)

theorem ker_canonicalMap_sqrtCoact :
    RingHom.ker (canonicalMap (sqrtCoact k)) = sqrtIdeal k := by
  have hcan : ∀ a b : k⸨X⸩, canonicalMap (sqrtCoact k) (a ⊗ₜ b) =
      (a * b) ⊗ₜ ePlus k + (a * negVar k b) ⊗ₜ eMinus k := fun a b => by
    simp [canonicalMap, sqrtCoact_apply, mul_add]
  have hI : sqrtIdeal k ≤ RingHom.ker (canonicalMap (sqrtCoact k)) := by
    rw [sqrtIdeal, Ideal.span_le]
    rintro _ ⟨r, rfl⟩
    change canonicalMap (sqrtCoact k) _ = 0
    rw [map_sub, hcan, hcan, negVar_square, map_one, one_mul, mul_one, sub_self]
  refine le_antisymm (fun x hx => ?_) hI
  have hred : ∀ x : k⸨X⸩ ⊗[k] k⸨X⸩, ∃ a b : k⸨X⸩,
      x - (a ⊗ₜ[k] 1 + b ⊗ₜ[k] HahnSeries.single 1 1) ∈ sqrtIdeal k := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => exact ⟨0, 0, by simp⟩
    | tmul c d =>
      obtain ⟨u, v, rfl⟩ := exists_square_decomposition k d
      refine ⟨c * square k u, c * square k v, ?_⟩
      have hmem : ∀ r, square k r ⊗ₜ[k] (1 : k⸨X⸩) - (1 : k⸨X⸩) ⊗ₜ[k] square k r ∈ sqrtIdeal k :=
        fun r => Ideal.subset_span ⟨r, rfl⟩
      have e : c ⊗ₜ[k] (square k u + square k v * HahnSeries.single 1 1) -
          ((c * square k u) ⊗ₜ[k] 1 + (c * square k v) ⊗ₜ[k] HahnSeries.single 1 1) =
          -((c ⊗ₜ[k] 1) * (square k u ⊗ₜ[k] (1 : k⸨X⸩) - (1 : k⸨X⸩) ⊗ₜ[k] square k u)) -
            (c ⊗ₜ[k] HahnSeries.single 1 1) *
              (square k v ⊗ₜ[k] (1 : k⸨X⸩) - (1 : k⸨X⸩) ⊗ₜ[k] square k v) := by
        simp only [mul_sub, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
          TensorProduct.tmul_add, mul_comm (HahnSeries.single (1 : ℤ) (1 : k)) (square k v)]
        abel
      rw [e]
      exact Ideal.sub_mem _ (neg_mem (Ideal.mul_mem_left _ _ (hmem u)))
        (Ideal.mul_mem_left _ _ (hmem v))
    | add y z hy hz =>
      obtain ⟨a, b, h⟩ := hy
      obtain ⟨a', b', h'⟩ := hz
      refine ⟨a + a', b + b', ?_⟩
      have e : y + z - ((a + a') ⊗ₜ[k] 1 + (b + b') ⊗ₜ[k] HahnSeries.single 1 1) =
          (y - (a ⊗ₜ[k] 1 + b ⊗ₜ[k] HahnSeries.single 1 1)) +
            (z - (a' ⊗ₜ[k] 1 + b' ⊗ₜ[k] HahnSeries.single 1 1)) := by
        simp only [TensorProduct.add_tmul]
        abel
      rw [e]
      exact add_mem h h'
  obtain ⟨a, b, hab⟩ := hred x
  suffices a = 0 ∧ b = 0 by simpa [this.1, this.2] using hab
  have h0 : canonicalMap (sqrtCoact k) (a ⊗ₜ[k] 1 + b ⊗ₜ[k] HahnSeries.single 1 1) = 0 := by
    have := hI hab
    rw [RingHom.mem_ker, map_sub, (hx : canonicalMap (sqrtCoact k) x = 0), zero_sub,
      neg_eq_zero] at this
    exact this
  let χ : k → (MonoidAlgebra k (Multiplicative (ZMod 2)) →ₗ[k] k) := fun c =>
    Finsupp.linearCombination k (fun g : Multiplicative (ZMod 2) => if g = 1 then 1 else c) ∘ₗ
      (MonoidAlgebra.coeffLinearEquiv k).toLinearMap
  have hone : ∀ c, χ c 1 = 1 := fun c => by simp [χ, MonoidAlgebra.one_def]
  have hsgn : ∀ c, χ c (sign k) = c := fun c => by simp [χ, sign]
  have hlsmul : ∀ (r : k) (y : k⸨X⸩), r • y = algebraMap k k⸨X⸩ r * y := fun r y => by
    rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C,
      HahnSeries.C_mul_eq_smul]
    rfl
  have hlsmul' : ∀ (r : k) (y : k⸨X⸩),
      @HSMul.hSMul k k⸨X⸩ k⸨X⸩ (@instHSMul k k⸨X⸩ Algebra.toSMul) r y =
        algebraMap k k⸨X⸩ r * y := fun r y => Algebra.smul_def r y
  have hev : ∀ c, ((TensorProduct.rid k k⸨X⸩).toLinearMap ∘ₗ (χ c).lTensor k⸨X⸩)
      (canonicalMap (sqrtCoact k) (a ⊗ₜ[k] 1 + b ⊗ₜ[k] HahnSeries.single 1 1)) =
        ((2 : k)⁻¹ * (1 + c)) • (a + b * HahnSeries.single 1 1) +
          ((2 : k)⁻¹ * (1 - c)) • (a - b * HahnSeries.single 1 1) := fun c => by
    rw [map_add, hcan, hcan, map_one, mul_one, negVar_single_one, mul_neg]
    simp only [map_add, LinearMap.coe_comp, Function.comp_apply, LinearMap.lTensor_tmul,
      LinearEquiv.coe_coe, TensorProduct.rid_tmul, ePlus, eMinus, map_smul, map_sub, hone, hsgn,
      smul_eq_mul]
    simp only [hlsmul, hlsmul', map_mul, map_add, map_sub, map_one]
    ring
  have h1 := hev 1
  have h2 := hev (-1)
  rw [h0, map_zero] at h1 h2
  rw [show (2 : k)⁻¹ * (1 + 1) = 1 by norm_num, show (2 : k)⁻¹ * (1 - 1) = 0 by norm_num] at h1
  rw [show (2 : k)⁻¹ * (1 + -1) = 0 by norm_num, show (2 : k)⁻¹ * (1 - -1) = 1 by norm_num] at h2
  simp only [hlsmul, map_one, map_zero, one_mul, zero_mul, add_zero, zero_add] at h1 h2
  have hb : b * HahnSeries.single 1 1 = 0 := by
    have h2' : a - b * HahnSeries.single 1 1 = 0 := h2.symm
    have h1' : a + b * HahnSeries.single 1 1 = 0 := h1.symm
    have h3 : (2 : k⸨X⸩) * (b * HahnSeries.single 1 1) = 0 := by linear_combination h1' - h2'
    have : Nontrivial k⸨X⸩ := inferInstance
    refine (mul_eq_zero.1 h3).resolve_left ?_
    rw [show (2 : k⸨X⸩) = algebraMap k k⸨X⸩ 2 from (map_ofNat (algebraMap k k⸨X⸩) 2).symm]
    exact (map_ne_zero_iff _ (algebraMap k k⸨X⸩).injective).2 two_ne_zero
  have hs : HahnSeries.single (1 : ℤ) (1 : k) ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
  obtain rfl : b = 0 := (mul_eq_zero.1 hb).resolve_right hs
  exact ⟨by simpa using h1.symm, rfl⟩

omit [CharZero k] in
theorem faithfullyFlat_square : (square k).toRingHom.FaithfullyFlat := by
  let A := (square k).toRingHom.toAlgebra
  exact @Module.FaithfullyFlat.instOfNontrivialOfFree _ _ _ _ A.toModule _
    (@Module.Free.of_divisionRing k⸨X⸩ k⸨X⸩ _ _ A.toModule)

/-- The square root of `t`, as a `μ₂`-torsor over the punctured disc. -/
def sqrtTorsor : Torsor k (MuTwo k) k⸨X⸩ where
  carrier := k⸨X⸩
  str := square k
  coact := sqrtCoact k
  coact_str := sqrtCoact_square k
  coassoc := sqrtCoact_coassoc k
  counit := sqrtCoact_counit k
  faithfullyFlat := faithfullyFlat_square k
  canonicalMap_surjective := canonicalMap_sqrtCoact_surjective k
  ker_canonicalMap := ker_canonicalMap_sqrtCoact k

end SquareRootTorsor

end
