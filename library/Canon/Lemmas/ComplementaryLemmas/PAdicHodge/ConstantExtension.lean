/-
An infinite extension with infinitely many constants.
-/
import Canon.NumberTheory.LocalField.RamificationFiltration
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Analysis.Complex.Basic
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.KummerExtension
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.RingTheory.HahnSeries.Summable

/-!
# An infinite extension with infinitely many constants

Let `K = ℚ(t)` and let `M` be the normal closure over `K` of the field `E` that the powers `t ^ q`,
`q ∈ ℚ`, generate.  With `ℚ` in the place of the integers of `K`, the group `G ^ v`, `v > 0`, of
`G = Gal(M/K)` consists of the automorphisms that fix the roots of unity.  So `G ^ v` is not open
(`not_isOpen`), while `G ^ v` and `Gal(M/E)` generate `G` (`isOpen_sup`).
-/

noncomputable section

namespace ComplementaryLemmas.ConstantExtension

open IntermediateField

/-- The field generated over `ℚ` by all roots of unity. -/
abbrev Constants : Type := adjoin ℚ {z : ℂ | ∃ n : ℕ, 0 < n ∧ z ^ n = 1}

/-- Series in `t` with rational exponents. -/
abbrev Series : Type := HahnSeries ℚ Constants

/-- The field `ℚ(t)`. -/
abbrev Base : IntermediateField ℚ Series := adjoin ℚ {HahnSeries.single 1 1}

/-- The field generated over `ℚ(t)` by the powers `t ^ q`, `q ∈ ℚ`. -/
def rootField : IntermediateField Base Series :=
  adjoin Base (Set.range fun q : ℚ => HahnSeries.single q 1)

/-! ### Constants -/

theorem isAlgebraic_constants (c : Constants) : IsAlgebraic ℚ c :=
  have : Algebra.IsAlgebraic ℚ Constants :=
    isAlgebraic_adjoin fun _ ⟨_, hn, hz⟩ => .of_pow hn (hz ▸ isIntegral_one)
  Algebra.IsAlgebraic.isAlgebraic c

theorem normal_constants : Normal ℚ Constants := by
  have h := isCyclotomicExtension_adjoin_of_exists_isPrimitiveRoot Set.univ ℚ ℂ fun n _ hn =>
    ⟨_, Complex.isPrimitiveRoot_exp n hn⟩
  have hS : {b : ℂ | ∃ n ∈ Set.univ, n ≠ 0 ∧ b ^ n = 1} =
      {z : ℂ | ∃ n : ℕ, 0 < n ∧ z ^ n = 1} := by
    simp [Nat.pos_iff_ne_zero]
  rw [hS] at h
  exact (@IsCyclotomicExtension.isGalois Set.univ ℚ _ _ _ _ h).to_normal

/-- The nontrivial powers of a root of unity of prime order are its conjugates. -/
theorem exists_apply_eq_pow {p : ℕ} (hp : p.Prime) {z : Constants} (hz : IsPrimitiveRoot z p)
    (k : Fin (p - 1)) : ∃ g : Constants →+* Constants, g z = z ^ (k + 1 : ℕ) := by
  have hk := hz.pow_of_coprime (k + 1)
    (Nat.coprime_of_lt_prime k.1.succ_ne_zero (Nat.add_lt_of_lt_sub k.2) hp).symm
  have hmin : Polynomial.aeval (z ^ (k + 1 : ℕ)) (minpoly ℚ z) = 0 := by
    rw [← Polynomial.cyclotomic_eq_minpoly_rat hz hp.pos,
      Polynomial.cyclotomic_eq_minpoly_rat hk hp.pos, minpoly.aeval]
  obtain ⟨g, hg⟩ := exists_algHom_of_splits_of_aeval
    (fun x => ⟨(isAlgebraic_constants x).isIntegral, normal_constants.splits x⟩) hmin
  exact ⟨g, hg⟩

theorem order_nonpos_of_isAlgebraic {x : Series} (hx : IsAlgebraic ℚ x) (h0 : x ≠ 0) :
    x.order ≤ 0 := by
  by_contra! h
  refine minpoly.coeff_zero_ne_zero hx.isIntegral h0 ?_
  have hmin := congrArg (fun z : Series => z.coeff 0) (minpoly.aeval ℚ x)
  simp only [Polynomial.aeval_eq_sum_range, HahnSeries.coeff_sum, HahnSeries.coeff_smul] at hmin
  rw [Finset.sum_eq_single 0 (fun i _ hi => ?_) (by simp)] at hmin
  · simpa using hmin
  · rw [HahnSeries.coeff_eq_zero_of_lt_order, smul_zero]
    rw [HahnSeries.order_pow]
    exact nsmul_pos h hi

/-- A series that is algebraic over `ℚ` is constant. -/
theorem C_coeff_of_isAlgebraic {x : Series} (hx : IsAlgebraic ℚ x) :
    HahnSeries.C (x.coeff 0) = x := by
  by_contra h
  have hy : IsAlgebraic ℚ (x - HahnSeries.C (x.coeff 0)) :=
    hx.sub ((isAlgebraic_constants _).algHom (HahnSeries.C : Constants →+* Series).toRatAlgHom)
  have h0 : x - HahnSeries.C (x.coeff 0) ≠ 0 := fun h' => h (sub_eq_zero.mp h').symm
  have h1 := order_nonpos_of_isAlgebraic hy h0
  have h2 := order_nonpos_of_isAlgebraic hy.inv (inv_ne_zero h0)
  have h3 := HahnSeries.order_mul h0 (inv_ne_zero h0)
  rw [mul_inv_cancel₀ h0, HahnSeries.order_one] at h3
  have h4 : (x - HahnSeries.C (x.coeff 0)).order = 0 := by linarith
  exact h0 (HahnSeries.coeff_order_eq_zero.mp (by rw [h4]; simp))

/-! ### Endomorphisms of the series -/

/-- The ring endomorphism `∑ a_q t ^ q ↦ ∑ g (a_q) χ(q) t ^ q` of the series. -/
def twist (g : Constants →+* Constants) (χ : Multiplicative ℚ →* Constants) :
    Series →+* Series where
  toFun x :=
    { coeff := fun q => g (x.coeff q) * χ (Multiplicative.ofAdd q)
      isPWO_support' := x.isPWO_support.mono fun q hq h => hq (by simp [h]) }
  map_one' := by
    ext1
    funext q
    obtain rfl | hq := eq_or_ne q 0
    · simp
    · simp [HahnSeries.coeff_one, hq]
  map_zero' := by
    ext1
    funext q
    simp
  map_add' x y := by
    ext1
    funext q
    simp [add_mul]
  map_mul' x y := by
    have hχ (a : Multiplicative ℚ) : χ a ≠ 0 := ((Group.isUnit a).map χ).ne_zero
    ext1
    funext q
    simp only [HahnSeries.coeff_mul, map_sum, map_mul, Finset.sum_mul]
    refine Finset.sum_congr (Finset.ext fun ij => ?_) fun ij h => ?_
    · simp [hχ]
    · rw [← (Finset.mem_antidiagonal.mp h).2.2, ofAdd_add, map_mul]
      ring

theorem twist_single (g : Constants →+* Constants) (χ : Multiplicative ℚ →* Constants) (q : ℚ)
    (c : Constants) :
    twist g χ (HahnSeries.single q c) =
      HahnSeries.single q (g c * χ (Multiplicative.ofAdd q)) := by
  ext1
  funext r
  change g ((HahnSeries.single q c).coeff r) * χ (Multiplicative.ofAdd r) = _
  obtain rfl | hr := eq_or_ne r q
  · simp
  · simp [HahnSeries.coeff_single_of_ne hr]

/-- The endomorphism `twist g χ` fixes `ℚ(t)` if `χ(1) = 1`. -/
def twistHom (g : Constants →+* Constants) (χ : Multiplicative ℚ →* Constants)
    (h : χ (Multiplicative.ofAdd 1) = 1) : Series →ₐ[Base] Series where
  toRingHom := twist g χ
  commutes' x := by
    obtain ⟨x, hx⟩ := x
    change twist g χ x = x
    induction hx using adjoin_induction with
    | mem x hx =>
      obtain rfl := hx
      rw [twist_single, h, map_one, one_mul]
    | algebraMap q => rw [eq_ratCast, map_ratCast]
    | add x y _ _ hx hy => rw [map_add, hx, hy]
    | inv x _ hx => rw [map_inv₀, hx]
    | mul x y _ _ hx hy => rw [map_mul, hx, hy]

theorem twistHom_C (g : Constants →+* Constants) (c : Constants) :
    twistHom g 1 rfl (HahnSeries.C c) = HahnSeries.C (g c) :=
  (twist_single g 1 0 c).trans (by simp)

theorem twistHom_apply_of_mem (g : Constants →+* Constants) {x : Series} (hx : x ∈ rootField) :
    twistHom g 1 rfl x = x := by
  induction hx using adjoin_induction with
  | mem x hx =>
    obtain ⟨q, rfl⟩ := hx
    exact (twist_single g 1 q 1).trans (by simp)
  | algebraMap x => exact AlgHom.commutes _ x
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | inv x _ hx => rw [map_inv₀, hx]
  | mul x y _ _ hx hy => rw [map_mul, hx, hy]

/-! ### The normal closure -/

theorem single_mem (q : ℚ) : HahnSeries.single q 1 ∈ rootField :=
  subset_adjoin _ _ ⟨q, rfl⟩

/-- The power `t ^ q` is a root of `X ^ n - t ^ m` for `q = m / n`. -/
theorem single_pow_den (q : ℚ) : (HahnSeries.single q 1 : Series) ^ q.den =
    algebraMap Base Series (⟨HahnSeries.single 1 1, mem_adjoin_simple_self _ _⟩ ^ q.num) := by
  change _ = (HahnSeries.single 1 1 : Series) ^ q.num
  rw [HahnSeries.single_pow, one_pow, nsmul_eq_mul, Rat.den_mul_eq_num]
  obtain ⟨n, hn | hn⟩ := q.num.eq_nat_or_neg
  · rw [hn, zpow_natCast, HahnSeries.single_pow]
    simp
  · rw [hn, zpow_neg, zpow_natCast, HahnSeries.single_pow, HahnSeries.inv_single]
    simp

theorem isIntegral_single (q : ℚ) : IsIntegral Base (HahnSeries.single q 1 : Series) :=
  .of_pow q.den_pos (single_pow_den q ▸ isIntegral_algebraMap)

instance : Algebra.IsAlgebraic Base rootField :=
  isAlgebraic_adjoin fun _ ⟨q, hq⟩ => hq ▸ isIntegral_single q

/-- The series contain the conjugates of the powers `t ^ q`: they contain the roots of unity. -/
instance : IsNormalClosure Base rootField (normalClosure Base rootField Series) := by
  refine Algebra.IsAlgebraic.isNormalClosure_normalClosure fun x => ?_
  rw [minpoly_eq]
  refine splits_of_mem_adjoin Base Series ?_ x.2
  rintro _ ⟨q, rfl⟩
  refine ⟨isIntegral_single q, ?_⟩
  have hexp := Complex.isPrimitiveRoot_exp q.den q.den_pos.ne'
  have hz : IsPrimitiveRoot (⟨_, subset_adjoin _ _ ⟨q.den, q.den_pos, hexp.pow_eq_one⟩⟩ : Constants)
      q.den := .of_map_of_injective (f := algebraMap Constants ℂ) hexp
        (algebraMap Constants ℂ).injective
  have h := X_pow_sub_C_splits_of_isPrimitiveRoot (hz.map_of_injective
    (f := (HahnSeries.C : Constants →+* Series)) HahnSeries.C_injective) (single_pow_den q)
  refine h.of_dvd (Polynomial.X_pow_sub_C_ne_zero q.den_pos _) ?_
  rw [← Polynomial.map_X (algebraMap Base Series), ← Polynomial.map_C, ← Polynomial.map_pow,
    ← Polynomial.map_sub]
  refine Polynomial.map_dvd _ (minpoly.dvd _ _ ?_)
  rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, single_pow_den, sub_self]

instance : Algebra.IsAlgebraic Base (normalClosure Base rootField Series) := by
  rw [normalClosure_def]
  exact isAlgebraic_iSup fun f => (AlgEquiv.ofInjectiveField f).isAlgebraic

theorem apply_mem_normalClosure (f : Series →ₐ[Base] Series) {x : Series}
    (hx : x ∈ normalClosure Base rootField Series) :
    f x ∈ normalClosure Base rootField Series := by
  have h : (normalClosure Base rootField Series).map f ≤ normalClosure Base rootField Series := by
    rw [normalClosure_def, IntermediateField.map_iSup]
    exact iSup_le fun g =>
      (AlgHom.map_fieldRange g f).trans_le (le_iSup AlgHom.fieldRange (f.comp g))
  exact h ⟨x, hx, rfl⟩

/-- The automorphism of the normal closure that an endomorphism of the series gives. -/
def aut (f : Series →ₐ[Base] Series) : Gal(normalClosure Base rootField Series/Base) :=
  .ofBijective ((f.comp (normalClosure Base rootField Series).val).codRestrict
    (normalClosure Base rootField Series).toSubalgebra fun x => apply_mem_normalClosure f x.2)
    (Algebra.IsAlgebraic.algHom_bijective _)

theorem coe_aut (f : Series →ₐ[Base] Series) (x : normalClosure Base rootField Series) :
    (aut f x : Series) = f x :=
  rfl

/-- The character `q ↦ exp (2 π i q)`. -/
def expChar : Multiplicative ℚ →* Constants where
  toFun q := ⟨Complex.exp (2 * Real.pi * Complex.I * q.toAdd), subset_adjoin _ _
    ⟨_, q.toAdd.den_pos, (Complex.isPrimitiveRoot_exp_rat q.toAdd).pow_eq_one⟩⟩
  map_one' := by
    ext1
    simp
  map_mul' a b := by
    ext1
    simp [mul_add, Complex.exp_add]

theorem C_expChar_mem (q : ℚ) :
    HahnSeries.C (expChar (Multiplicative.ofAdd q)) ∈ normalClosure Base rootField Series := by
  have h : expChar (Multiplicative.ofAdd 1) = 1 := by
    ext1
    simp [expChar]
  have h1 := mul_mem (apply_mem_normalClosure (twistHom (.id _) expChar h)
    (rootField.le_normalClosure (single_mem q))) (rootField.le_normalClosure (single_mem (-q)))
  change twist _ _ _ * _ ∈ _ at h1
  rw [twist_single, HahnSeries.single_mul_single] at h1
  simpa using h1

/-- The normal closure contains all constants. -/
theorem C_mem (c : Constants) : HahnSeries.C c ∈ normalClosure Base rootField Series := by
  obtain ⟨x, hx⟩ := c
  induction hx using adjoin_induction with
  | mem x hx =>
    obtain ⟨n, hn, hz⟩ := hx
    have : NeZero n := ⟨hn.ne'⟩
    obtain ⟨i, -, rfl⟩ := (Complex.isPrimitiveRoot_exp n hn.ne').eq_pow_of_pow_eq_one hz
    convert C_expChar_mem (i / n)
    simp [expChar, ← Complex.exp_nat_mul]
    ring_nf
  | algebraMap q =>
    have h := eq_ratCast ((HahnSeries.C : Constants →+* Series).comp (algebraMap ℚ Constants)) q
    exact h ▸ SubfieldClass.ratCast_mem (normalClosure Base rootField Series) q
  | add x y hx hy ihx ihy =>
    exact map_add (HahnSeries.C : Constants →+* Series) ⟨x, hx⟩ ⟨y, hy⟩ ▸ add_mem ihx ihy
  | inv x hx ihx =>
    exact map_inv₀ (HahnSeries.C : Constants →+* Series) ⟨x, hx⟩ ▸ inv_mem ihx
  | mul x y hx hy ihx ihy =>
    exact map_mul (HahnSeries.C : Constants →+* Series) ⟨x, hx⟩ ⟨y, hy⟩ ▸ mul_mem ihx ihy

/-- An automorphism of the normal closure maps constants to constants. -/
theorem exists_C_eq (s : Gal(normalClosure Base rootField Series/Base)) :
    ∃ g : Constants →+* Constants, ∀ c, HahnSeries.C (g c) = (s ⟨_, C_mem c⟩ : Series) := by
  let j : Constants →+* Series := (normalClosure Base rootField Series).val.toRingHom.comp
    ((s : normalClosure Base rootField Series →+* _).comp
      ((HahnSeries.C : Constants →+* Series).codRestrict
        (normalClosure Base rootField Series) C_mem))
  have h (c : Constants) : HahnSeries.C ((j c).coeff 0) = j c :=
    C_coeff_of_isAlgebraic ((isAlgebraic_constants c).algHom j.toRatAlgHom)
  exact ⟨{
    toFun c := (j c).coeff 0
    map_one' := by simp
    map_mul' a b := HahnSeries.C_injective (by rw [h, map_mul, map_mul, h, h])
    map_zero' := by simp
    map_add' a b := by simp }, h⟩

/-! ### The groups `G ^ v` over a field -/

theorem herbrandInv_nonneg {B G : Type*} [CommRing B] [Group G] [MulSemiringAction G B]
    (P : Ideal B) {v : ℝ} (hv : 0 < v) : 0 ≤ Ideal.herbrandInv G P v := by
  refine Real.sInf_nonneg fun u hu => ?_
  by_contra! h
  refine hv.not_ge (hu.2.trans ?_)
  rw [Ideal.herbrandFun, intervalIntegral.integral_symm, neg_nonpos]
  exact intervalIntegral.integral_nonneg h.le fun t _ => by positivity

section

variable {A K L : Type*} [Field A] [Field K] [Field L] [Algebra A K] [Algebra K L] [Algebra A L]
  [IsScalarTower A K L]

theorem mem_upperRamificationGroup (v : ℝ) {s : Gal(L/K)}
    (h : ∀ x : L, IsIntegral A x → s x = x) :
    s ∈ InfiniteGalois.upperRamificationGroup A K L v := by
  simp only [InfiniteGalois.upperRamificationGroup, Subgroup.mem_iInf, Subgroup.mem_comap]
  intro M hM _ x
  have : Normal K M := hM.to_normal
  have hx : AlgEquiv.restrictNormalHom M s • x = x := by
    ext
    exact (AlgEquiv.restrictNormal_commutes s M (x : M)).trans
      (h _ (x.2.map (M.val.restrictScalars A)))
  rw [hx, sub_self]
  exact zero_mem _

/-- Over a field, the elements of `G ^ v`, `v > 0`, fix the roots of unity. -/
theorem apply_eq_of_isPrimitiveRoot [Algebra.IsIntegral K L] {v : ℝ} (hv : 0 < v) {s : Gal(L/K)}
    (hs : s ∈ InfiniteGalois.upperRamificationGroup A K L v) {n : ℕ} [NeZero n] {z : L}
    (hz : IsPrimitiveRoot z n) : s z = z := by
  have hM := hz.intermediateField_adjoin_isCyclotomicExtension K
  have h1 := IsCyclotomicExtension.isGalois {n} K (adjoin K {z})
  have h2 := IsCyclotomicExtension.finiteDimensional {n} K (adjoin K {z})
  simp only [InfiniteGalois.upperRamificationGroup, Subgroup.mem_iInf, Subgroup.mem_comap] at hs
  have hzA : IsIntegral A (⟨z, mem_adjoin_simple_self K z⟩ : adjoin K {z}) :=
    .of_pow (NeZero.pos n) (by
      rw [show (⟨z, mem_adjoin_simple_self K z⟩ : adjoin K {z}) ^ n = 1 from
        Subtype.ext hz.pow_eq_one]
      exact isIntegral_one)
  have h3 := hs (adjoin K {z}) h1 h2 ⟨_, hzA⟩
  have h4 : ((IsLocalRing.maximalIdeal A).map
      (algebraMap A (integralClosure A (adjoin K {z})))).radical = ⊥ := by
    rw [IsLocalRing.maximalIdeal_eq_bot, Ideal.map_bot, Ideal.isRadical_bot.radical]
  have h5 := Int.ceil_nonneg (herbrandInv_nonneg (G := Gal(adjoin K {z}/K))
    ((IsLocalRing.maximalIdeal A).map
      (algebraMap A (integralClosure A (adjoin K {z})))).radical hv)
  have h6 := Ideal.pow_le_self (by omega) h3
  rw [h4, Ideal.mem_bot, sub_eq_zero] at h6
  exact (AlgEquiv.restrictNormal_commutes s (adjoin K {z}) _).symm.trans
    (congrArg (fun y : integralClosure A (adjoin K {z}) => ((y : adjoin K {z}) : L)) h6)

end

/-- The cosets of an open subgroup of a Galois group are bounded in number. -/
theorem exists_forall_le {K L : Type*} [Field K] [Field L] [Algebra K L] {U : Subgroup Gal(L/K)}
    (hU : IsOpen (U : Set Gal(L/K))) :
    ∃ d : ℕ, ∀ (n : ℕ) (s : Fin n → Gal(L/K)), (∀ i j, (s j)⁻¹ * s i ∈ U → i = j) → n ≤ d := by
  obtain ⟨F, hF, hF'⟩ := (krullTopology_mem_nhds_one_iff _ _ _).mp (hU.mem_nhds (one_mem _))
  refine ⟨Nat.card (F →ₐ[K] L), fun n s hs => ?_⟩
  have h : Function.Injective fun i => (s i : L →ₐ[K] L).comp F.val := fun i j hij => by
    refine hs i j (hF' ?_)
    rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    rw [AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq]
    exact DFunLike.congr_fun hij (⟨x, hx⟩ : F)
  simpa using Nat.card_le_card_of_injective _ h

/-! ### The example -/

/-- The subgroups `G ^ v` and `Gal(M/E)` together generate an open subgroup. -/
theorem isOpen_sup (v : ℝ) :
    IsOpen ((InfiniteGalois.upperRamificationGroup ℚ Base (normalClosure Base rootField Series) v ⊔
      (restrict rootField.le_normalClosure).fixingSubgroup :
        Subgroup Gal(normalClosure Base rootField Series/Base)) :
          Set Gal(normalClosure Base rootField Series/Base)) := by
  convert isOpen_univ
  refine Subgroup.coe_eq_univ.mpr (top_unique fun s _ => ?_)
  obtain ⟨g, hg⟩ := exists_C_eq s
  rw [← mul_inv_cancel_left (aut (twistHom g 1 rfl)) s]
  refine mul_mem (Subgroup.mem_sup_right ?_) (Subgroup.mem_sup_left ?_)
  · rw [IntermediateField.mem_fixingSubgroup_iff]
    exact fun x hx => Subtype.ext (twistHom_apply_of_mem g ((mem_restrict _ x).mp hx))
  · refine mem_upperRamificationGroup v fun x hx => ?_
    obtain ⟨x, hx'⟩ := x
    obtain ⟨c, rfl⟩ : ∃ c, HahnSeries.C c = x :=
      ⟨_, C_coeff_of_isAlgebraic (hx.isAlgebraic.algHom
        ((normalClosure Base rootField Series).val.restrictScalars ℚ))⟩
    rw [AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq]
    exact Subtype.ext ((hg c).symm.trans (twistHom_C g c).symm)

/-- The subgroup `G ^ 1` is not open. -/
theorem not_isOpen :
    ¬ IsOpen (InfiniteGalois.upperRamificationGroup ℚ Base (normalClosure Base rootField Series) 1 :
      Set Gal(normalClosure Base rootField Series/Base)) := by
  intro h
  obtain ⟨d, hd⟩ := exists_forall_le h
  obtain ⟨p, hp1, hp⟩ := Nat.exists_infinite_primes (d + 2)
  have : NeZero p := ⟨hp.ne_zero⟩
  have hexp := Complex.isPrimitiveRoot_exp p hp.ne_zero
  obtain ⟨z, hz⟩ : ∃ z : Constants, IsPrimitiveRoot z p :=
    ⟨⟨_, subset_adjoin _ _ ⟨p, hp.pos, hexp.pow_eq_one⟩⟩,
      .of_map_of_injective (f := algebraMap Constants ℂ) hexp (algebraMap Constants ℂ).injective⟩
  choose g hg using exists_apply_eq_pow hp hz
  have := hd (p - 1) (fun k => aut (twistHom (g k) 1 rfl)) fun i j hij => by
    have hz' : IsPrimitiveRoot (⟨_, C_mem z⟩ : normalClosure Base rootField Series) p :=
      .of_map_of_injective (f := (normalClosure Base rootField Series).val)
        (hz.map_of_injective (f := (HahnSeries.C : Constants →+* Series)) HahnSeries.C_injective)
        Subtype.val_injective
    have h1 := apply_eq_of_isPrimitiveRoot one_pos hij hz'
    rw [AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq] at h1
    have h2 := congrArg Subtype.val h1
    rw [coe_aut, coe_aut, twistHom_C, twistHom_C, hg, hg] at h2
    have h3 := hz.pow_inj (by omega) (by omega) (HahnSeries.C_injective h2)
    omega
  omega

end ComplementaryLemmas.ConstantExtension
