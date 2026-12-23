import Canon.Lemmas.ColoredJones.StateSumMultisum
import Canon.Lemmas.QHolonomic.Glue

/-!
# The quantum trace of a coloured braid word is `q`-holonomic

The quantum trace of a braid word whose strands carry colours is a Laurent polynomial in
`T = q^(1/4)`. As a function of the colours it agrees with a multisum of a `q`-proper function
over the field of fractions, so its spaces of shifts have the growth of a `q`-holonomic
function. This file combines that with the passage from growth to `q`-holonomicity over the
`q`-Weyl algebra with coefficients in `ℤ[q, q⁻¹]`: for every commutative `ℤ[q, q⁻¹]`-algebra `S`
with a unit `s` such that `s ^ 4 = q`, the quantum trace with `s⁻¹` substituted for `T` is a
`q`-holonomic function of the colours, and in one variable it satisfies a nontrivial recursion
relation. The inverse appears because the variable `q` of the recursions is the inverse of the
fourth power of the variable `T` of the quantum trace.

The first part of the file specialises the passage from growth to `q`-holonomicity to functions
with values in `ℤ[q^(1/4), q^(-1/4)]`: the `q`-Weyl algebra has coefficients in the Laurent
polynomials in `q = T ^ 4`, the subring `ℤ[T ^ 4, T ^ (-4)]` is the image of the injective
endomorphism `QHolonomic.quarticHom`, and the whole ring is spanned over it by `1`, `T`, `T ^ 2`,
`T ^ 3`.

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

noncomputable section

namespace QHolonomic

open LaurentPolynomial

/-- The ring endomorphism of `ℤ[T;T⁻¹]` that sends `T` to `T ^ 4`: the inclusion of
`ℤ[q, q⁻¹]` into `ℤ[q^(1/4), q^(-1/4)]`, when the Laurent variable of the target stands for
`q^(1/4)`. -/
def quarticHom : ℤ[T;T⁻¹] →+* ℤ[T;T⁻¹] :=
  AddMonoidAlgebra.mapDomainRingHom ℤ (AddMonoidHom.mulLeft (4 : ℤ))

theorem quarticHom_C_mul_T (a : ℤ) (n : ℤ) : quarticHom (C a * T n) = C a * T (4 * n) := by
  rw [← single_eq_C_mul_T, ← single_eq_C_mul_T]
  exact AddMonoidAlgebra.mapDomain_single

theorem quarticHom_T (n : ℤ) : quarticHom (T n) = T (4 * n) := by
  have h := quarticHom_C_mul_T 1 n
  simpa using h

theorem quarticHom_injective : Function.Injective quarticHom :=
  AddMonoidAlgebra.mapDomain_injective fun a b h => by
    simpa using h

/-- Every Laurent polynomial is a combination of `1`, `T`, `T ^ 2`, `T ^ 3` with coefficients
that are Laurent polynomials in `T ^ 4`. -/
theorem exists_quartic_decomposition (x : ℤ[T;T⁻¹]) :
    ∃ c : Fin 4 → ℤ[T;T⁻¹], x = ∑ j : Fin 4, quarticHom (c j) * T ((j : ℕ) : ℤ) := by
  induction x using LaurentPolynomial.induction_on' with
  | add p p' hp hp' =>
    obtain ⟨c, rfl⟩ := hp
    obtain ⟨c', rfl⟩ := hp'
    refine ⟨c + c', ?_⟩
    simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  | C_mul_T n a =>
    have h0 : 0 ≤ n % 4 := Int.emod_nonneg n (by norm_num)
    have h4 : n % 4 < 4 := Int.emod_lt_of_pos n (by norm_num)
    refine ⟨Pi.single ⟨(n % 4).toNat, by omega⟩ (C a * T (n / 4)), ?_⟩
    rw [Finset.sum_eq_single (⟨(n % 4).toNat, by omega⟩ : Fin 4)]
    · rw [Pi.single_eq_same, quarticHom_C_mul_T, mul_assoc, ← T_add]
      congr 2
      simp only [Int.toNat_of_nonneg h0]
      omega
    · intro j _ hj
      rw [Pi.single_eq_of_ne hj, map_zero, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h

/-- Two ring homomorphisms on `ℤ[T;T⁻¹]` that agree on `T` are equal. -/
theorem laurent_ringHom_ext {S : Type*} [CommRing S] {f g : ℤ[T;T⁻¹] →+* S}
    (h : f (T 1) = g (T 1)) : f = g := by
  refine IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : Polynomial ℤ)) ?_
  refine Polynomial.ringHom_ext (fun a => ?_) ?_
  · simp [eq_intCast]
  · simpa [algebraMap_eq_toLaurent, Polynomial.toLaurent_X] using h

/-- Evaluation of a Laurent polynomial at the inverse of a unit is evaluation at the unit of
the polynomial with `T` and `T⁻¹` exchanged. -/
theorem eval₂_inv_eq_eval₂_invert {S : Type*} [CommRing S] (s : Sˣ) (x : ℤ[T;T⁻¹]) :
    LaurentPolynomial.eval₂ (Int.castRingHom S) s⁻¹ x =
      LaurentPolynomial.eval₂ (Int.castRingHom S) s (invert x) := by
  have h : LaurentPolynomial.eval₂ (Int.castRingHom S) s⁻¹ =
      (LaurentPolynomial.eval₂ (Int.castRingHom S) s).comp
        (invert (R := ℤ)).toAlgHom.toRingHom := by
    refine laurent_ringHom_ext ?_
    simp [eval₂_T]
  exact congrArg (fun f : ℤ[T;T⁻¹] →+* S => f x) h

/-- The spaces of shifts measured with a unit `v` and with its inverse are the same. -/
theorem shiftSpan_inv {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] (v : Kˣ)
    (m : ℕ) (F : (ι → ℤ) → K) : shiftSpan v⁻¹ m F = shiftSpan v m F := by
  have key : ∀ u : Kˣ, shiftSpan u⁻¹ m F ≤ shiftSpan u m F := by
    intro u
    refine Submodule.span_mono ?_
    rintro _ ⟨a, b, ha, hb, rfl⟩
    refine ⟨-a, b, ?_, hb, ?_⟩
    · rw [mem_box] at ha ⊢
      intro i
      rw [Pi.neg_apply, abs_neg]
      exact ha i
    · funext x
      simp [qchar, Finset.sum_neg_distrib]
  refine le_antisymm (key v) ?_
  have h := key v⁻¹
  rwa [inv_inv] at h

/-- The growth condition does not change when the unit `v` is replaced by its inverse. -/
theorem HasGrowth.inv {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] {v : Kˣ}
    {d : ℕ} {F : (ι → ℤ) → K} (hF : HasGrowth v⁻¹ d F) : HasGrowth v d F := by
  obtain ⟨C, hC⟩ := hF
  exact ⟨C, fun m => by rw [← shiftSpan_inv]; exact hC m⟩

section

variable {S : Type*} [CommRing S] [Algebra ℤ[T;T⁻¹] S] (s : Sˣ)
  (hs : (s : S) ^ 4 = algebraMap ℤ[T;T⁻¹] S (T 1))
  {K : Type*} [Field K] [Algebra ℤ[T;T⁻¹] K] [IsFractionRing ℤ[T;T⁻¹] K] {v : Kˣ}
  (hv : (v : K) = algebraMap ℤ[T;T⁻¹] K (T 1))
  {ι : Type*} [Fintype ι] [DecidableEq ι]

include hs in
theorem eval₂_quarticHom (x : ℤ[T;T⁻¹]) :
    LaurentPolynomial.eval₂ (Int.castRingHom S) s (quarticHom x) = algebraMap ℤ[T;T⁻¹] S x := by
  have h : (LaurentPolynomial.eval₂ (Int.castRingHom S) s).comp quarticHom =
      algebraMap ℤ[T;T⁻¹] S := by
    refine laurent_ringHom_ext ?_
    rw [RingHom.comp_apply, quarticHom_T, eval₂_T, ← hs]
    simp
  exact congrArg (fun f : ℤ[T;T⁻¹] →+* S => f x) h

omit [IsFractionRing ℤ[T;T⁻¹] K] in
include hv in
theorem algebraMap_quarticHom_T_one :
    algebraMap ℤ[T;T⁻¹] K (quarticHom (T 1)) = ((v ^ 4 : Kˣ) : K) := by
  rw [quarticHom_T, Units.val_pow_eq_pow_val, hv, ← map_pow, T_pow]
  simp

include hs hv in
/-- The `q`-holonomicity of a function with values in `ℤ[q^(1/4), q^(-1/4)]`, over the
`q`-Weyl algebra with coefficients in `ℤ[q, q⁻¹]`: let `g` be a discrete function with values in
the Laurent polynomials in `T = q^(1/4)` that is the restriction of a function `F` with values
in the field of fractions whose spaces of shifts grow at most like `(m + 1) ^ r`. Then for every
`ℤ[q, q⁻¹]`-algebra `S` with a unit `s` such that `s ^ 4 = q`, the function obtained from `g` by
substituting `s` for `T` is `q`-holonomic. -/
theorem isQHolonomic_eval₂_of_hasGrowth {F : (ι → ℤ) → K} (hF : HasGrowth v (Fintype.card ι) F)
    {g : (ι → ℕ) → ℤ[T;T⁻¹]}
    (hg : ∀ n : ι → ℕ, algebraMap ℤ[T;T⁻¹] K (g n) = F fun i => (n i : ℤ)) :
    IsQHolonomic (T 1 : ℤ[T;T⁻¹]) fun n => LaurentPolynomial.eval₂ (Int.castRingHom S) s (g n) :=
  isQHolonomic_map_of_hasGrowth quarticHom quarticHom_injective (fun j : Fin 4 => T ((j : ℕ) : ℤ))
    exists_quartic_decomposition (LaurentPolynomial.eval₂ (Int.castRingHom S) s)
    (eval₂_quarticHom s hs) pow_T_one_injective (algebraMap_quarticHom_T_one hv) hF hg

end

end QHolonomic

end

open LaurentPolynomial QHolonomic

noncomputable section

namespace ColoredJones

/-- The powers of a unit of `ℤ[T;T⁻¹]` with value `T` are the monomials `T ^ n`. -/
theorem val_zpow_of_val_eq_T {t : ℤ[T;T⁻¹]ˣ} (ht : (t : ℤ[T;T⁻¹]) = T 1) (n : ℤ) :
    ((t ^ n : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T n := by
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · rw [zpow_natCast, Units.val_pow_eq_pow_val, ht, T_pow, mul_one]
  · rw [zpow_neg, zpow_natCast]
    refine Units.inv_eq_of_mul_eq_one_right ?_
    rw [Units.val_pow_eq_pow_val, ht, T_pow, mul_one, ← T_add, add_neg_cancel, T_zero]

/-- The monomial `T ^ n` is not `1` for `n ≠ 0`. -/
theorem T_ne_one {n : ℤ} (hn : n ≠ 0) : (T n : ℤ[T;T⁻¹]) ≠ 1 := by
  intro h
  rw [← T_zero] at h
  have h1 := congrArg (fun p : ℤ[T;T⁻¹] => p.coeff n) h
  simp only [T_apply, if_true] at h1
  rw [if_neg (Ne.symm hn)] at h1
  exact one_ne_zero h1

variable {S : Type*} [CommRing S] [Algebra ℤ[T;T⁻¹] S] (s : Sˣ)
  (hs : (s : S) ^ 4 = algebraMap ℤ[T;T⁻¹] S (T 1)) {m : ℕ}

include hs in
/-- The quantum trace of a braid word is a `q`-holonomic function of the colours: for a
colouring of the `m` strands by the variables `n i`, `i : ι`, in which every variable comes back
to its place at the end of the word, and a `ℤ[q, q⁻¹]`-algebra `S` with
a unit `s` such that `s ^ 4 = q`, the function that sends `n` to the quantum trace with `s⁻¹`
substituted for `T` is `q`-holonomic over the `q`-Weyl algebra with coefficients in
`ℤ[q, q⁻¹]`. -/
theorem isQHolonomic_quantumTrace {ι : Type*} [Fintype ι] [DecidableEq ι] (col : Fin m → ι)
    (w : List (Fin (m - 1) × Bool)) (hcol : colourAfter w col = col) :
    IsQHolonomic (T 1 : ℤ[T;T⁻¹]) fun n : ι → ℕ =>
      LaurentPolynomial.eval₂ (Int.castRingHom S) s⁻¹ (quantumTraceB w fun j => n (col j)) := by
  have hinj : Function.Injective (algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹])) :=
    IsFractionRing.injective _ _
  obtain ⟨t, ht⟩ := isUnit_T (R := ℤ) 1
  set v : (FractionRing ℤ[T;T⁻¹])ˣ :=
    Units.map (algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹])).toMonoidHom t with hvdef
  have hv : (v : FractionRing ℤ[T;T⁻¹]) = algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (T 1) := by
    rw [hvdef, Units.coe_map, ht]
    rfl
  have hzpow : ∀ n : ℤ, ((v ^ n : (FractionRing ℤ[T;T⁻¹])ˣ) : FractionRing ℤ[T;T⁻¹]) =
      algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (T n) := by
    intro n
    rw [hvdef, ← map_zpow, Units.coe_map, val_zpow_of_val_eq_T ht]
    rfl
  have hroot : ∀ n : ℤ, n ≠ 0 → v⁻¹ ^ n ≠ 1 := by
    intro n hn h
    have h1 : ((v ^ (-n) : (FractionRing ℤ[T;T⁻¹])ˣ) : FractionRing ℤ[T;T⁻¹]) = 1 := by
      rw [zpow_neg, ← inv_zpow, h, Units.val_one]
    rw [hzpow] at h1
    have h2 : (T (-n) : ℤ[T;T⁻¹]) = 1 := hinj (by rw [map_one]; exact h1)
    exact T_ne_one (neg_ne_zero.2 hn) h2
  -- the quantum trace with `T` and `T⁻¹` exchanged, read in the field of fractions
  have hφ : ((algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹])).comp
      (invert (R := ℤ)).toAlgHom.toRingHom) (T 1) = ((v⁻¹ : (FractionRing ℤ[T;T⁻¹])ˣ) :
        FractionRing ℤ[T;T⁻¹]) := by
    have h1 := hzpow (-1)
    rw [zpow_neg, zpow_one] at h1
    rw [h1]
    simp
  obtain ⟨F, hF, hFval⟩ := exists_hasGrowth_quantumTrace _ hφ hroot col w hcol
  have h := isQHolonomic_eval₂_of_hasGrowth s hs hv hF.inv
    (g := fun n : ι → ℕ => invert (quantumTraceB w fun j => n (col j))) hFval
  simpa only [eval₂_inv_eq_eval₂_invert] using h

include hs in
/-- The coloured Jones function of a braid word all of whose strands carry the colour of one
variable satisfies a nontrivial recursion relation: for a `ℤ[q, q⁻¹]`-algebra `S` with a unit
`s` such that `s ^ 4 = q`, the recursion ideal in the `q`-Weyl algebra over `ℤ[q, q⁻¹]` of the
function that sends `n` to the quantum trace with `s⁻¹` substituted for `T` is not zero. -/
theorem recursionIdeal_quantumTrace_ne_bot {ι : Type*} [Fintype ι] [DecidableEq ι] [Unique ι]
    (col : Fin m → ι) (w : List (Fin (m - 1) × Bool)) :
    recursionIdeal (T 1 : ℤ[T;T⁻¹]) (fun n : ι → ℕ =>
      LaurentPolynomial.eval₂ (Int.castRingHom S) s⁻¹ (quantumTraceB w fun j => n (col j))) ≠ ⊥ :=
  (isQHolonomic_quantumTrace s hs col w (funext fun _ => Subsingleton.elim _ _)).recursionIdeal_ne_bot

end ColoredJones

end
