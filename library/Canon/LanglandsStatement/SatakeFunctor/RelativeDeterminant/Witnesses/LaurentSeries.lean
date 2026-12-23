import Canon.LanglandsStatement.SatakeFunctor.RelativeDeterminant.Witnesses.TwoLattices
import Canon.Lemmas.LanglandsStatement.RelativeDeterminant.ExtendedQuotients
import Mathlib.RingTheory.LaurentSeries

/-!
# Lattices of Laurent series

The Laurent series without terms of low degree, over any ring of coefficients and for a change of
coefficients.

## Main definitions

* `LanglandsStatement.RelativeDet.laurentLattice`: the Laurent series from some degree on.
* `LanglandsStatement.RelativeDet.coefficientMap`: a change of coefficients.
-/

noncomputable section

universe u

open LaurentSeries PowerSeries HahnSeries

open scoped Pointwise

namespace LanglandsStatement.RelativeDet

variable (R : Type u) [CommRing R]

theorem isScalarTower_laurentSeries : IsScalarTower R R⟦X⟧ R⸨X⸩ :=
  ⟨fun r f g => by
    rw [Algebra.smul_def (r • f), Algebra.smul_def f, coe_algebraMap, PowerSeries.coe_smul,
      ← C_mul_eq_smul, ← C_mul_eq_smul, mul_assoc]⟩

attribute [local instance] isScalarTower_laurentSeries

/-- The lattice of the Laurent series without terms of degree below `a`. -/
def laurentLattice (a : ℤ) : Submodule R⟦X⟧ R⸨X⸩ where
  carrier := {f | ∀ i < a, f.coeff i = 0}
  zero_mem' _ _ := rfl
  add_mem' hf hg i hi := by rw [coeff_add, hf i hi, hg i hi, add_zero]
  smul_mem' f g hg i hi := by
    rw [Algebra.smul_def, coe_algebraMap, HahnSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    obtain ⟨-, -, hp⟩ := Finset.mem_antidiagonal.1 hp
    obtain h | h := lt_or_ge p.2 a
    · rw [hg _ h, mul_zero]
    · rw [PowerSeries.coeff_coe, if_pos (by omega), zero_mul]

variable {R}

theorem coeff_X_pow_smul (n : ℕ) (f : R⸨X⸩) (i : ℤ) :
    ((X : R⟦X⟧) ^ n • f).coeff i = f.coeff (i - n) := by
  rw [Algebra.smul_def, map_pow, coe_algebraMap, PowerSeries.coe_X, single_pow, one_pow,
    coeff_single_mul, one_mul, nsmul_one]

theorem coeff_X_smul (f : R⸨X⸩) (i : ℤ) : ((X : R⟦X⟧) • f).coeff i = f.coeff (i - 1) := by
  have := coeff_X_pow_smul 1 f i
  rwa [pow_one, Nat.cast_one] at this

theorem bijective_X_smul : Function.Bijective fun f : R⸨X⸩ => (X : R⟦X⟧) • f := by
  refine ⟨fun f g h => ?_, fun f => ⟨single (-1) 1 * f, ?_⟩⟩
  · ext i
    have := congrArg (fun f : R⸨X⸩ => f.coeff (i + 1)) h
    simpa only [coeff_X_smul, add_sub_cancel_right] using this
  · ext i
    simp only [coeff_X_smul, coeff_single_mul, one_mul, sub_neg_eq_add, sub_add_cancel]

theorem X_pow_smul_le {a b : ℤ} {n : ℕ} (h : b ≤ a + n) :
    (X : R⟦X⟧) ^ n • laurentLattice R a ≤ laurentLattice R b := by
  rintro _ ⟨f, hf, rfl⟩ i hi
  exact (coeff_X_pow_smul n f i).trans (hf _ (by omega))

/-- The Laurent series modulo a lattice are free. -/
theorem free_quotient_laurentLattice (a : ℤ) : Module.Free R (R⸨X⸩ ⧸ laurentLattice R a) := by
  have hfin (f : R⸨X⸩) : (Function.support fun n : ℕ => f.coeff (a - 1 - n)).Finite := by
    by_cases hf : f = 0
    · simp [hf]
    refine (Set.finite_Iic (a - 1 - f.order).toNat).subset fun n hn => ?_
    have := order_le_of_coeff_ne_zero hn
    rw [Set.mem_Iic]
    omega
  let p : R⸨X⸩ →ₗ[R] ℕ →₀ R :=
    { toFun := fun f => Finsupp.ofSupportFinite _ (hfin f)
      map_add' := fun f g => Finsupp.ext fun n => rfl
      map_smul' := fun r f => Finsupp.ext fun n => rfl }
  have hp (f n) : p f n = f.coeff (a - 1 - n) := rfl
  have hs : Function.Surjective p := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← Finsupp.iSup_lsingle_range]
    refine iSup_le fun n => ?_
    rintro _ ⟨r, rfl⟩
    refine ⟨single (a - 1 - n) r, Finsupp.ext fun m => ?_⟩
    rw [hp, coeff_single, Finsupp.lsingle_apply, Finsupp.single_apply]
    congr 1
    exact propext (by omega)
  have hk : (laurentLattice R a).restrictScalars R = LinearMap.ker p := by
    ext f
    refine ⟨fun hf => Finsupp.ext fun n => hf _ (by omega), fun hf i hi => ?_⟩
    have := DFunLike.congr_fun hf (a - 1 - i).toNat
    rwa [hp, show a - 1 - ((a - 1 - i).toNat : ℤ) = i by omega] at this
  exact .of_equiv (Submodule.quotEquivOfEq _ _ hk ≪≫ₗ p.quotKerEquivOfSurjective hs).symm

/-- A lattice of Laurent series modulo `X` has one generator. -/
theorem finite_quotient_laurentLattice (a : ℤ) :
    Module.Finite R
      (laurentLattice R a ⧸ ((X : R⟦X⟧) • ⊤ : Submodule R⟦X⟧ (laurentLattice R a))) := by
  let q : R →ₗ[R] laurentLattice R a ⧸ ((X : R⟦X⟧) • ⊤ : Submodule R⟦X⟧ (laurentLattice R a)) :=
    LinearMap.toSpanSingleton R _ (Submodule.Quotient.mk
      ⟨single a 1, fun i hi => coeff_single_of_ne hi.ne⟩)
  refine .of_surjective q fun v => ?_
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  refine ⟨f.1.coeff a, (Submodule.Quotient.eq _).2 ?_⟩
  obtain ⟨g, hg⟩ := bijective_X_smul.2 (f.1.coeff a • single a 1 - f.1)
  refine ⟨⟨g, fun i hi => ?_⟩, trivial, Subtype.ext hg⟩
  have h := congrArg (fun f : R⸨X⸩ => f.coeff (i + 1)) hg
  simp only [coeff_X_smul, add_sub_cancel_right] at h
  rw [h, coeff_sub, HahnSeries.coeff_smul]
  obtain h | h := (show i + 1 ≤ a from hi).eq_or_lt
  · simp [h]
  · rw [coeff_single_of_ne h.ne, f.2 _ h, smul_zero, sub_zero]

section Coefficients

variable {R R' : Type u} [CommRing R] [CommRing R'] (σ : R →+* R')

/-- The change of coefficients on the Laurent series without terms of degree below `a`. -/
def coefficientMap (a : ℤ) : laurentLattice R a →ₛₗ[σ] laurentLattice R' a where
  toFun f := ⟨f.1.map σ, fun i hi => (congrArg σ (f.2 i hi)).trans (map_zero σ)⟩
  map_add' f g :=
    Subtype.ext (HahnSeries.ext (funext fun i => map_add σ (f.1.coeff i) (g.1.coeff i)))
  map_smul' r f := Subtype.ext (HahnSeries.ext (funext fun i => map_mul σ r (f.1.coeff i)))

/-- The monomials of a lattice. -/
def laurentMonomial (R : Type u) [CommRing R] (a : ℤ) (i : ℕ) : laurentLattice R a :=
  ⟨single (a + i : ℤ) 1, fun _ h => coeff_single_of_ne (by omega)⟩

/-- A Laurent series is the sum of its first terms and the rest. -/
theorem sub_sum_mem {a : ℤ} (f : laurentLattice R a) (n : ℕ) :
    f - ∑ i ∈ Finset.range n, f.1.coeff (a + i) • laurentMonomial R a i ∈
      (laurentLattice R (a + n)).submoduleOf (laurentLattice R a) := by
  intro i hi
  have e (j : ℕ) : (f.1.coeff (a + j) • laurentMonomial R a j).1 =
    f.1.coeff (a + j) • single (a + j : ℤ) 1 := rfl
  rw [Submodule.subtype_apply, Submodule.coe_sub, AddSubmonoidClass.coe_finsetSum, coeff_sub,
    sub_eq_zero, HahnSeries.coeff_sum]
  simp only [e, HahnSeries.coeff_smul, coeff_single, smul_eq_mul, mul_ite, mul_one, mul_zero]
  obtain h | h := lt_or_ge i a
  · rw [f.2 i h, Finset.sum_eq_zero fun j _ => if_neg (by omega)]
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 h)
    obtain rfl : i = a + k := by omega
    rw [Finset.sum_eq_single k (fun j _ hj => if_neg (by omega))
      fun hk => absurd (Finset.mem_range.2 (by omega)) hk, if_pos rfl]

/-- The Laurent series of degree at least `N` and the series that come from a submodule. -/
def extendedLattice (K : Submodule R⟦X⟧ R⸨X⸩) (N : ℤ) : Submodule R' R'⸨X⸩ :=
  Submodule.span R' ((fun f : R⸨X⸩ => f.map σ) '' K) ⊔ (laurentLattice R' N).restrictScalars R'

variable {σ} in
theorem smul_mem_extendedLattice {K : Submodule R⟦X⟧ R⸨X⸩} {a N : ℤ} (hK : K ≤ laurentLattice R a)
    (g : R'⟦X⟧) {f : R'⸨X⸩} (hf : f ∈ extendedLattice σ K N) : g • f ∈ extendedLattice σ K N := by
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 hf
  rw [smul_add]
  refine add_mem ?_ (Submodule.mem_sup_right ((laurentLattice R' N).smul_mem g hy))
  clear hf
  induction hx using Submodule.span_induction with
  | zero => rw [smul_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
  | smul r x _ hx => rw [smul_comm]; exact Submodule.smul_mem _ r hx
  | mem x hx =>
    obtain ⟨k, hk, rfl⟩ := hx
    rw [eq_shift_mul_X_pow_add_trunc (N - a).toNat g, add_smul, mul_smul]
    refine add_mem (Submodule.mem_sup_right ((laurentLattice R' N).smul_mem _ fun i hi => ?_))
      (Submodule.mem_sup_left ?_)
    · exact (coeff_X_pow_smul _ _ _).trans ((congrArg σ (hK hk _ (by omega))).trans (map_zero σ))
    · induction trunc (N - a).toNat g using Polynomial.induction_on' with
      | add p q hp hq => rw [Polynomial.coe_add, add_smul]; exact add_mem hp hq
      | monomial j r =>
        have : ((Polynomial.monomial j r : Polynomial R') : R'⟦X⟧) • k.map σ =
            r • ((X : R⟦X⟧) ^ j • k).map σ := by
          rw [Polynomial.coe_monomial, monomial_eq_C_mul_X_pow, mul_smul]
          refine (algebraMap_smul R'⟦X⟧ r _).trans (congrArg (r • ·) ?_)
          ext i
          rw [coeff_X_pow_smul, map_coeff, map_coeff, coeff_X_pow_smul]
        rw [this]
        exact Submodule.smul_mem _ r (Submodule.subset_span ⟨_, K.smul_mem _ hk, rfl⟩)

variable {σ}

theorem coefficientMap_laurentMonomial (a : ℤ) (i : ℕ) :
    coefficientMap σ a (laurentMonomial R a i) = laurentMonomial R' a i := by
  refine Subtype.ext (HahnSeries.ext (funext fun j => ?_))
  change σ ((single (a + i : ℤ) (1 : R)).coeff j) = (single (a + i : ℤ) (1 : R')).coeff j
  obtain rfl | h := eq_or_ne j (a + i)
  · rw [coeff_single_same, coeff_single_same, map_one]
  · rw [coeff_single_of_ne h, coeff_single_of_ne h, map_zero]

/-- The quotient by the extended lattice is the quotient with scalars extended. -/
theorem isExtendedQuotient_coefficientMap {K : Submodule R⟦X⟧ R⸨X⸩} {a N : ℤ}
    (hK : K ≤ laurentLattice R a) (haN : a ≤ N) (hN : laurentLattice R N ≤ K)
    {K' : Submodule R'⟦X⟧ R'⸨X⸩} (hK' : K'.restrictScalars R' = extendedLattice σ K N) :
    IsExtendedQuotient (coefficientMap σ a) (K.submoduleOf (laurentLattice R a))
      (K'.submoduleOf (laurentLattice R' a)) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, N = a + n := ⟨(N - a).toNat, by omega⟩
  have hmem {f : R'⸨X⸩} (hf : f ∈ extendedLattice σ K (a + n)) : f ∈ K' := hK'.ge hf
  refine isExtendedQuotient_of_extends (fun v hv => hmem (Submodule.mem_sup_left
    (Submodule.subset_span ⟨_, hv, rfl⟩))) (eq_top_iff.2 fun v _ => ?_) fun Q _ _ h h0 => ?_
  · rw [← add_sub_cancel (∑ i ∈ Finset.range n, v.1.coeff (a + i) • laurentMonomial R' a i) v]
    refine add_mem (Submodule.mem_sup_left (sum_mem fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨_, coefficientMap_laurentMonomial a i⟩)))
      (Submodule.mem_sup_right (hmem (Submodule.mem_sup_right (sub_sum_mem v n))))
  · let H : R'⸨X⸩ →ₗ[R'] Q :=
      { toFun := fun v => ∑ i ∈ Finset.range n, v.coeff (a + i) • h (laurentMonomial R a i)
        map_add' := fun v w => by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun r v => by simp [mul_smul, Finset.smul_sum] }
    have hf (f : R'⸨X⸩) : H f = ∑ i ∈ Finset.range n, f.coeff (a + i) • h (laurentMonomial R a i) :=
      rfl
    have hH (v : laurentLattice R a) : H (coefficientMap σ a v) = h v := by
      have e : h v = h (∑ i ∈ Finset.range n, v.1.coeff (a + i) • laurentMonomial R a i) := by
        rw [← zero_add (h (∑ i ∈ _, _)), ← h0 _ (hN (sub_sum_mem v n)), ← map_add, sub_add_cancel]
      rw [hf, e, map_sum]
      exact Finset.sum_congr rfl fun i _ => (map_smulₛₗ h _ _).symm
    refine ⟨H ∘ₗ (laurentLattice R' a).subtype.restrictScalars R', fun v hv => ?_, hH⟩
    have : extendedLattice σ K (a + n) ≤ LinearMap.ker H := by
      refine sup_le (Submodule.span_le.2 ?_) fun f hfN =>
        (hf f).trans (Finset.sum_eq_zero fun i hi => ?_)
      · rintro _ ⟨f, hfK, rfl⟩
        exact (hH ⟨f, hK hfK⟩).trans (h0 _ hfK)
      · rw [hfN _ (by have := Finset.mem_range.1 hi; omega), zero_smul]
    exact this (hK'.le hv)

theorem submoduleOf_laurentLattice (a : ℤ) (n : ℕ) :
    (laurentLattice R (a + n)).submoduleOf (laurentLattice R a) =
      Ideal.span {(X : R⟦X⟧)} ^ n • ⊤ := by
  rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul, ← submoduleOf_smul]
  refine le_antisymm (fun v hv => ?_) fun v hv => X_pow_smul_le le_rfl hv
  obtain ⟨w, hw⟩ := (bijective_pow_smul bijective_X_smul n).2 v.1
  refine ⟨w, fun i hi => ?_, hw⟩
  have h := (congrArg (fun f : R⸨X⸩ => f.coeff (i + n)) hw).trans (hv (i + n) (by omega))
  rwa [coeff_X_pow_smul, add_sub_cancel_right] at h

/-- Every common lattice has an image for a change of coefficients. -/
theorem exists_isImage_coefficientMap {a b : ℤ}
    (L : CommonLattice R (Ideal.span {X}) (equalPairs (laurentLattice R a) (laurentLattice R b))) :
    ∃ L' : CommonLattice R' (Ideal.span {X})
        (equalPairs (laurentLattice R' a) (laurentLattice R' b)),
      L.IsImage (coefficientMap σ a) (coefficientMap σ b) L' := by
  obtain ⟨K, h₀, h₁, l₀, l₁, rfl⟩ := exists_eq_common L
  obtain ⟨n, hn⟩ := l₀.2.2
  let N := max (a + n) b
  have hN : laurentLattice R N ≤ K := fun f hf => hn ((submoduleOf_laurentLattice a n).le
    (show (⟨f, fun i hi => hf i (by omega)⟩ : laurentLattice R a) ∈ _ from
      fun i hi => hf i (by omega)))
  let K' : Submodule R'⟦X⟧ R'⸨X⸩ :=
    { extendedLattice σ K N with smul_mem' := fun g f => smul_mem_extendedLattice h₀ g }
  have h (c : ℤ) (hc : K ≤ laurentLattice R c) (hcN : c ≤ N)
      (l : IsLattice R (Ideal.span {(X : R⟦X⟧)}) (K.submoduleOf (laurentLattice R c))) :
      K' ≤ laurentLattice R' c ∧
        IsExtendedQuotient (coefficientMap σ c) (K.submoduleOf (laurentLattice R c))
          (K'.submoduleOf (laurentLattice R' c)) ∧
        IsLattice R' (Ideal.span {(X : R'⟦X⟧)}) (K'.submoduleOf (laurentLattice R' c)) := by
    have q := isExtendedQuotient_coefficientMap hc hcN hN (K' := K') rfl
    obtain ⟨m, hm⟩ : ∃ m : ℕ, N = c + m := ⟨(N - c).toNat, by omega⟩
    refine ⟨?_, q, (q.finite_projective l.1 l.2.1).1, (q.finite_projective l.1 l.2.1).2, m, ?_⟩
    · have : extendedLattice σ K N ≤ (laurentLattice R' c).restrictScalars R' := by
        refine sup_le (Submodule.span_le.2 ?_) fun f hf i hi => hf i (by omega)
        rintro _ ⟨f, hf, rfl⟩
        exact (coefficientMap σ c ⟨f, hc hf⟩).2
      exact this
    · rw [← submoduleOf_laurentLattice, ← hm]
      exact fun f hf => Submodule.mem_sup_right (S := Submodule.span R' _) hf
  obtain ⟨h₀', q₀, l₀'⟩ := h a h₀ (by omega) l₀
  obtain ⟨h₁', q₁, l₁'⟩ := h b h₁ (by omega) l₁
  refine ⟨common h₀' h₁' l₀' l₁', fun p hp => ⟨congrArg (HahnSeries.map · σ) hp.1,
    Submodule.mem_sup_left (S := Submodule.span R' _) (Submodule.subset_span ⟨_, hp.2, rfl⟩)⟩,
    ?_, ?_⟩
  · rwa [← map_fst_diagonalPairs h₁, ← map_fst_diagonalPairs h₁'] at q₀
  · rwa [← map_snd_diagonalPairs h₀, ← map_snd_diagonalPairs h₀'] at q₁

/-- A change of coefficients has a dense image. -/
theorem span_coefficientMap (σ : R →+* R') (a : ℤ) (n : ℕ) :
    Submodule.span R' (Set.range (coefficientMap σ a)) ⊔
      (Ideal.span {(X : R'⟦X⟧)} ^ n • ⊤ :
        Submodule R'⟦X⟧ (laurentLattice R' a)).restrictScalars R' = ⊤ := by
  refine eq_top_iff.2 fun v _ => ?_
  rw [← add_sub_cancel (∑ i ∈ Finset.range n, v.1.coeff (a + i) • laurentMonomial R' a i) v,
    ← submoduleOf_laurentLattice]
  exact add_mem (Submodule.mem_sup_left (sum_mem fun i _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨_, coefficientMap_laurentMonomial a i⟩)))
    (Submodule.mem_sup_right (sub_sum_mem v n))

end Coefficients

end LanglandsStatement.RelativeDet
