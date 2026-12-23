/-
The coloured Jones polynomial of a framed link with twist colours from a cyclotomic expansion.
-/
import Canon.Bridge.Proofs.HabiroRing.Basic
import Canon.Lemmas.QuantumSl2.HabiroPChebyshev
import Canon.Lemmas.WRT.CompletedColour
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Cyclotomic.HabiroExpansion
import Canon.WRT.UnifiedSurgery
import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# Twisted cyclotomic sums as completed coloured Jones polynomials

Let the coloured Jones function of a framed link with `m` components, read at `T = A⁻¹`, have the
expansion `∑ c_p ∏ s_{p i}(n i)` in Habiro's basis of functions of the colours, at `v = A²`.  Then
the coloured Jones polynomial takes the value `c_k` on the elements `P'_{k i}`, because `s_p` is
the coordinate at `P'_p`.  If the twisted coefficients are multiples of `(q)_k`, `k` the largest
index, then the twist colours give the twisted sum in the Habiro ring.

* `WRT.coloredJonesForm`: the coloured Jones polynomial as a multilinear form over `ℚ(A)`.
* `WRT.cyclotomicCoord_habiroPPrime`: the coordinate forms of the basis `P'_k`.
* `WRT.coloredJonesForm_habiroPPrime`: the values on the basis.
* `WRT.isCompletedJonesValue_series`: the twisted sum is the completed value.
* `WRT.isCompletedJonesValue_unique`: there is at most one completed value.
-/

noncomputable section

open Polynomial Finset
open scoped LaurentPolynomial

namespace WRT

/-- Laurent polynomials in `v` read in `ℚ(A)` at `v = A²`. -/
def quantumVariableEval : ℤ[T;T⁻¹] →+* RatFunc ℚ :=
  Canon.intLaurentToRatFunc.comp Canon.quantumSquare

/-- Laurent polynomials in `q` read in `ℚ(A)` at `q = A⁴`. -/
def quantumQEval : ℤ[T;T⁻¹] →+* RatFunc ℚ :=
  quantumVariableEval.comp Canon.quantumSquare

/-- Laurent polynomials in `q` as elements of the Habiro ring. -/
def laurentToHabiro : ℤ[T;T⁻¹] →+* HabiroRingB :=
  (HabiroRingB.toOther.symm : Canon.HabiroRing ℤ →+* HabiroRingB).comp Canon.HabiroRing.mapLaurent

/-- `T` read as `v` becomes `A²`. -/
theorem quantumVariableEval_T (n : ℤ) :
    quantumVariableEval (LaurentPolynomial.T n) =
      (((bracketVariable ^ 2) ^ n : (RatFunc ℚ)ˣ) : RatFunc ℚ) := by
  rw [quantumVariableEval, RingHom.comp_apply, Canon.quantumSquare, LaurentPolynomial.eval₂_T,
    Canon.T_unit_zpow, Canon.intLaurentToRatFunc, LaurentPolynomial.eval₂_T, mul_comm, zpow_mul,
    zpow_ofNat]
  rfl

/-- The variable `v` goes to the unit `A²`. -/
theorem map_quantumVariableEval :
    Units.map (quantumVariableEval : ℤ[T;T⁻¹] →* RatFunc ℚ) (LaurentPolynomial.isUnit_T 1).unit =
      bracketVariable ^ 2 := by
  ext1
  simp [quantumVariableEval_T]

/-- `T` read as `q` becomes `A⁴`. -/
theorem quantumQEval_T (n : ℤ) :
    quantumQEval (LaurentPolynomial.T n) =
      (((bracketVariable ^ 2) ^ (2 * n) : (RatFunc ℚ)ˣ) : RatFunc ℚ) := by
  rw [quantumQEval, RingHom.comp_apply, Canon.quantumSquare, LaurentPolynomial.eval₂_T,
    Canon.T_unit_zpow, quantumVariableEval_T, mul_comm]

/-- A polynomial in `q` keeps its value at `A⁴`. -/
theorem quantumQEval_toLaurent (g : ℤ[X]) :
    quantumQEval (toLaurent g) = aeval ((bracketVariable : RatFunc ℚ) ^ 4) g := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_mul, map_mul, toLaurent_C, toLaurent_X_pow,
      quantumQEval_T, aeval_C, map_pow, aeval_X]
    simp only [eq_intCast, map_intCast]
    rw [show (2 * (n : ℤ)) = ((2 * n : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]
    push_cast [Units.val_pow_eq_pow_val]
    rw [← pow_mul, ← pow_mul]
    ring_nf

/-- A polynomial in `q` keeps its class in the Habiro ring. -/
theorem laurentToHabiro_toLaurent (g : ℤ[X]) :
    laurentToHabiro (toLaurent g) = HabiroRingB.ofPolynomial g := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_mul, map_mul, toLaurent_C, toLaurent_X_pow]
    congr 1
    · simp only [eq_intCast, map_intCast]
    · rw [laurentToHabiro, RingHom.comp_apply, Canon.HabiroRing.mapLaurent,
        LaurentPolynomial.eval₂_T, zpow_natCast, Units.val_pow_eq_pow_val, IsUnit.unit_spec,
        map_pow, map_pow]
      rfl

/-- Every Laurent polynomial in `q` has its own class in the Habiro ring, modulo every `(q)_n`. -/
theorem isLaurentClass_quantumQEval (n : ℕ) (h : ℤ[T;T⁻¹]) {J : HabiroRingB}
    (hJ : HabiroRingB.proj n (laurentToHabiro h) = HabiroRingB.proj n J) :
    IsLaurentClass n (quantumQEval h) J := by
  obtain ⟨e, g, hg⟩ := LaurentPolynomial.exists_T_pow h
  have hTe : (LaurentPolynomial.T (e : ℤ) : ℤ[T;T⁻¹]) = toLaurent (X ^ e) :=
    (toLaurent_X_pow e).symm
  refine ⟨e, g, ?_, ?_⟩
  · rw [← quantumQEval_toLaurent, hg, map_mul, hTe, quantumQEval_toLaurent, map_pow, aeval_X,
      ← pow_mul]
  · rw [map_mul, ← hJ, ← map_mul, ← map_pow, ← laurentToHabiro_toLaurent, ← map_mul, ← hTe,
      mul_comm, ← hg, laurentToHabiro_toLaurent]
    rfl

/-- The class of a multiple of `(q)_k` vanishes modulo `(q)_n` for `n ≤ k`. -/
theorem proj_laurentToHabiro_qPochhammer {n k : ℕ} (h : n ≤ k) :
    HabiroRingB.proj n (laurentToHabiro (Canon.qPochhammer (LaurentPolynomial.T 1) k)) = 0 := by
  have : Canon.qPochhammer (LaurentPolynomial.T 1 : ℤ[T;T⁻¹]) k =
      toLaurent (HabiroRingB.qPochhammer k) := by
    rw [HabiroRingB.qPochhammer_eq_other, Canon.map_qPochhammer, toLaurent_X]
  rw [this, laurentToHabiro_toLaurent]
  exact Ideal.Quotient.eq_zero_iff_mem.2
    (Ideal.mem_span_singleton.2 (HabiroRingB.qPochhammer_dvd_qPochhammer h))

/-- An element of the ring `ℤ[q, q⁻¹]` of scalars of `P` is a Laurent polynomial in `q`. -/
theorem mem_range_quantumQEval {x : RatFunc ℚ}
    (hx : x ∈ QuantumSl2.qLaurentSubalgebra (bracketVariable ^ 2)) :
    ∃ h, quantumQEval h = x := by
  unfold QuantumSl2.qLaurentSubalgebra at hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    have h2 : ∀ z : ℤ, quantumQEval (LaurentPolynomial.T z) =
        (((bracketVariable ^ 2 : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^ 2) ^ z := fun z => by
      rw [quantumQEval_T, zpow_mul, Units.val_zpow_eq_zpow_val, zpow_ofNat,
        Units.val_pow_eq_pow_val]
    rcases hx with rfl | hx
    · exact ⟨_, (h2 1).trans (zpow_one _)⟩
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      exact ⟨_, (h2 (-1)).trans (zpow_neg_one _)⟩
  | algebraMap z => exact ⟨(z : ℤ[T;T⁻¹]), by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, map_add _ _ _⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a * b, map_mul _ _ _⟩

/-- The Chebyshev polynomials as a basis of `ℚ(A)[V₁]` over `ℚ(A)`. -/
def chebyshevClasses : Module.Basis ℕ (RatFunc ℚ) (RatFunc ℚ)[X] :=
  Module.Basis.mk (Chebyshev.linearIndependent_S (RatFunc ℚ))
    (Chebyshev.span_range_S (RatFunc ℚ)).ge

/-- The members of that basis. -/
theorem chebyshevClasses_apply (n : ℕ) :
    chebyshevClasses n = Chebyshev.S (RatFunc ℚ) n :=
  Module.Basis.mk_apply _ _ n

/-- The coefficients over all scalars and over the subring `⊤` are the same. -/
theorem coe_repr_chebyshev_top (y : (RatFunc ℚ)[X]) (n : ℕ) :
    (((Module.Basis.mk
        (QuantumSl2.IsRepresentationRing.chebyshev_top (RatFunc ℚ)).linearIndependent
        (QuantumSl2.IsRepresentationRing.chebyshev_top (RatFunc ℚ)).span_range.ge).repr y n :
        (⊤ : Subring (RatFunc ℚ))) : RatFunc ℚ) = chebyshevClasses.repr y n := by
  set b := Module.Basis.mk
    (QuantumSl2.IsRepresentationRing.chebyshev_top (RatFunc ℚ)).linearIndependent
    (QuantumSl2.IsRepresentationRing.chebyshev_top (RatFunc ℚ)).span_range.ge
  conv_rhs => rw [← b.linearCombination_repr y]
  rw [Finsupp.linearCombination_apply, map_finsuppSum, Finsupp.sum, Finsupp.finsetSum_apply]
  simp only [b, Module.Basis.mk_apply, Subring.smul_def, map_smul, ← chebyshevClasses_apply,
    Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_apply,
    Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Finsupp.notMem_support_iff.1 h]
    rfl

variable {m : ℕ} (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) m)

/-- The value of the coloured Jones function on classes, read at `T = A⁻¹`. -/
def classValue (n : Fin m → ℕ) : RatFunc ℚ :=
  LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ)) bracketVariable⁻¹
    (ColoredJones.linkFunction K fun i => n i + 1)

/-- The product of the coordinates, as a multilinear form. -/
def coordProduct (n : Fin m → ℕ) :
    MultilinearMap (RatFunc ℚ) (fun _ : Fin m => (RatFunc ℚ)[X]) (RatFunc ℚ) :=
  (MultilinearMap.mkPiAlgebra (RatFunc ℚ) (Fin m) (RatFunc ℚ)).compLinearMap
    fun i => chebyshevClasses.coord (n i)

/-- The value of `coordProduct`. -/
theorem coordProduct_apply (n : Fin m → ℕ) (y : Fin m → (RatFunc ℚ)[X]) :
    coordProduct n y = ∏ i, chebyshevClasses.repr (y i) (n i) := by
  simp [coordProduct]

/-- The coloured Jones polynomial as a finite sum over any index sets that carry the colours. -/
theorem coloredJonesAt_eq_sum (y : Fin m → (RatFunc ℚ)[X]) (t : Fin m → Finset ℕ)
    (ht : ∀ i, (chebyshevClasses.repr (y i)).support ⊆ t i) :
    coloredJonesAt K y = ∑ n ∈ Fintype.piFinset t, coordProduct n y * classValue K n := by
  let _ : Algebra ℤ[T;T⁻¹] (RatFunc ℚ) :=
    (LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ)) bracketVariable⁻¹).toAlgebra
  rw [coloredJonesAt, ColoredJones.multilinearExtension]
  simp only [coe_repr_chebyshev_top, coordProduct_apply]
  refine Finset.sum_subset (Fintype.piFinset_subset _ _ fun i x hx => ht i ?_) fun n _ hn => ?_
  · rw [Finsupp.mem_support_iff] at hx ⊢
    rw [← coe_repr_chebyshev_top]
    exact fun h => hx (Subtype.ext h)
  · rw [Fintype.mem_piFinset] at hn
    obtain ⟨i, hi⟩ := not_forall.1 hn
    rw [Finsupp.notMem_support_iff] at hi
    rw [Finset.prod_eq_zero (Finset.mem_univ i), zero_mul]
    rw [← coe_repr_chebyshev_top, hi]
    rfl

/-- The coloured Jones polynomial as a multilinear form over `ℚ(A)`. -/
def coloredJonesForm :
    MultilinearMap (RatFunc ℚ) (fun _ : Fin m => (RatFunc ℚ)[X]) (RatFunc ℚ) where
  toFun := coloredJonesAt K
  map_update_add' := fun {_} y i x x' => by
    classical
    set t : Fin m → Finset ℕ := fun j => if j = i then (chebyshevClasses.repr x).support ∪
      (chebyshevClasses.repr x').support else (chebyshevClasses.repr (y j)).support with ht
    have hsub : ∀ z, (chebyshevClasses.repr z).support ⊆ (chebyshevClasses.repr x).support ∪
        (chebyshevClasses.repr x').support → ∀ j,
          (chebyshevClasses.repr (Function.update y i z j)).support ⊆ t j := fun z hz j => by
      by_cases hj : j = i
      · subst hj
        simpa [ht] using hz
      · simp [ht, hj]
    rw [coloredJonesAt_eq_sum K _ t (hsub _ (by rw [map_add]; exact Finsupp.support_add)),
      coloredJonesAt_eq_sum K _ t (hsub _ Finset.subset_union_left),
      coloredJonesAt_eq_sum K _ t (hsub _ Finset.subset_union_right), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [MultilinearMap.map_update_add, add_mul]
  map_update_smul' := fun {_} y i a x => by
    classical
    set t : Fin m → Finset ℕ := fun j => if j = i then (chebyshevClasses.repr x).support
      else (chebyshevClasses.repr (y j)).support with ht
    have hsub : ∀ z, (chebyshevClasses.repr z).support ⊆ (chebyshevClasses.repr x).support → ∀ j,
          (chebyshevClasses.repr (Function.update y i z j)).support ⊆ t j := fun z hz j => by
      by_cases hj : j = i
      · subst hj
        simpa [ht] using hz
      · simp [ht, hj]
    rw [coloredJonesAt_eq_sum K _ t (hsub _ (by rw [map_smul]; exact Finsupp.support_smul)),
      coloredJonesAt_eq_sum K _ t (hsub _ subset_rfl), smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [MultilinearMap.map_update_smul, smul_eq_mul, mul_assoc]

/-- The multilinear form is the coloured Jones polynomial. -/
theorem coloredJonesForm_apply (y : Fin m → (RatFunc ℚ)[X]) :
    coloredJonesForm K y = coloredJonesAt K y :=
  rfl

/-- The linear form with the values `s_p(n)` on the classes `V_n`. -/
def cyclotomicCoord (p : ℕ) : (RatFunc ℚ)[X] →ₗ[RatFunc ℚ] RatFunc ℚ :=
  chebyshevClasses.constr (RatFunc ℚ) fun n => Canon.cyclotomicBasis (bracketVariable ^ 2) p n

/-- The form `cyclotomicCoord p` is the coordinate at `P'_p` in Habiro's basis. -/
theorem cyclotomicCoord_habiroPPrime (p k : ℕ) :
    cyclotomicCoord p (QuantumSl2.habiroPPrime (bracketVariable ^ 2) k) =
      if k = p then 1 else 0 := by
  have hv := not_isOfFinOrder_bracketVariable_sq
  set v : (RatFunc ℚ)ˣ := bracketVariable ^ 2 with hvdef
  have hF : ∀ a j, balancedFallingProd v a j = Canon.qBraceProd v a j := fun _ _ => rfl
  have hne : ∀ j : ℕ, Canon.qBraceProd v (j : ℤ) j ≠ 0 := fun j => by
    rw [← hF]
    exact QuantumSl2.balancedFallingProd_natCast_self_ne_zero v hv j
  have h : ∀ n : ℕ, cyclotomicCoord p (Chebyshev.S (RatFunc ℚ) (n : ℤ)) =
      ∑ j ∈ Finset.range (n + 1), balancedFallingProd v (n + j + 1 : ℕ) (2 * j + 1) •
        (if j = p then Canon.qBraceProd v (p : ℤ) p / Canon.qBraceProd v (2 * p + 1 : ℕ) (2 * p + 1)
          else 0) := by
    intro n
    rw [← chebyshevClasses_apply, cyclotomicCoord, Module.Basis.constr_basis]
    simp only [smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_range]
    split_ifs with hpn
    · rw [Canon.cyclotomicBasis, hF, Canon.qBraceProd_eq_qBinom_mul v (n + p + 1) (2 * p + 1),
        ← hvdef]
      field_simp [hne (2 * p + 1)]
      rw [mul_div_cancel_right₀ _ (hne (2 * p + 1))]
    · exact Canon.cyclotomicBasis_eq_zero_of_lt v (by omega)
  rw [QuantumSl2.map_habiroPPrime_of_map_chebyshev_S v hv _ _ h k]
  split_ifs with hk
  · subst hk
    have hadd := Canon.qBraceProd_add v ((2 * k + 1 : ℕ) : ℤ) (k + 1) k
    rw [show k + 1 + k = 2 * k + 1 by ring,
      show ((2 * k + 1 : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ) = k by push_cast; ring] at hadd
    rw [smul_eq_mul, hF, ← mul_div_assoc, ← hadd, div_self (hne _)]
  · rw [smul_zero]

variable {K}

/-- The hypothesis that the coloured Jones function has the cyclotomic coefficients `c`. -/
abbrev HasExpansion (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) m)
    (c : (Fin m → ℕ) → ℤ[T;T⁻¹]) : Prop :=
  ∀ (N : ℕ) (n : Fin m → ℕ), (∀ i, n i < N) → classValue K n = quantumVariableEval
    (∑ p ∈ Fintype.piFinset fun _ => Finset.range N,
      c p * ∏ i, Canon.cyclotomicBasis (LaurentPolynomial.isUnit_T (R := ℤ) 1).unit (p i) (n i))

/-- With the coefficients `c`, the value on the elements `P'_{k i}` is `c_k`. -/
theorem coloredJonesForm_habiroPPrime {c : (Fin m → ℕ) → ℤ[T;T⁻¹]} (hc : HasExpansion K c)
    (k : Fin m → ℕ) :
    coloredJonesForm K (fun i => QuantumSl2.habiroPPrime (bracketVariable ^ 2) (k i)) =
      quantumVariableEval (c k) := by
  classical
  set y : Fin m → (RatFunc ℚ)[X] :=
    fun i => QuantumSl2.habiroPPrime (bracketVariable ^ 2) (k i) with hy
  obtain ⟨N, hN⟩ : ∃ N, ∀ i, (chebyshevClasses.repr (y i)).support ∪ {k i} ⊆ Finset.range N := by
    refine ⟨(Finset.univ.biUnion fun i =>
      (chebyshevClasses.repr (y i)).support ∪ {k i}).sup id + 1, fun i x hx => ?_⟩
    exact Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id)
      (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, hx⟩)))
  have hcoord : ∀ i p, cyclotomicCoord p (y i) = ∑ n ∈ Finset.range N,
      chebyshevClasses.repr (y i) n * Canon.cyclotomicBasis (bracketVariable ^ 2) p n := by
    intro i p
    rw [cyclotomicCoord, Module.Basis.constr_apply, Finsupp.sum_of_support_subset _
      ((Finset.union_subset_left (hN i))) _ (fun _ _ => by rw [zero_smul])]
    simp only [smul_eq_mul]
  rw [coloredJonesForm_apply,
    coloredJonesAt_eq_sum K y (fun _ => Finset.range N) fun i => Finset.union_subset_left (hN i)]
  calc
    _ = ∑ p ∈ Fintype.piFinset fun _ => Finset.range N,
        quantumVariableEval (c p) * ∏ i, cyclotomicCoord (p i) (y i) := by
      simp only [hcoord, Finset.prod_univ_sum, Finset.mul_sum, coordProduct_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [hc N n fun i => Finset.mem_range.1 (Fintype.mem_piFinset.1 hn i), map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [map_mul, map_prod, Canon.map_cyclotomicBasis, map_quantumVariableEval,
        Finset.prod_mul_distrib]
      ring
    _ = quantumVariableEval (c k) := by
      rw [Finset.sum_eq_single k]
      · simp [hy, cyclotomicCoord_habiroPPrime]
      · intro p _ hp
        obtain ⟨i, hi⟩ := Function.ne_iff.1 hp
        rw [Finset.prod_eq_zero (Finset.mem_univ i), mul_zero]
        rw [hy, cyclotomicCoord_habiroPPrime, if_neg (Ne.symm hi)]
      · exact fun h => (h (Fintype.mem_piFinset.2 fun i =>
          hN i (Finset.mem_union_right _ (Finset.mem_singleton_self _)))).elim

variable {c g : (Fin m → ℕ) → ℤ[T;T⁻¹]} {s : Fin m → ℤˣ}

/-- The coefficient at `P'_k` of the twist element `ω_s`. -/
def twistScalar (s : ℤˣ) (k : ℕ) : RatFunc ℚ :=
  ((s : ℤ) : RatFunc ℚ) ^ k *
    ((bracketVariable ^ 2 : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^ ((s : ℤ) * ((k * (k + 3) / 2 : ℕ) : ℤ))

/-- The twist coefficient for the framing `-s` is the coefficient of `ω_s`. -/
theorem quantumVariableEval_twistCoefficient (s : ℤˣ) (k : ℕ) :
    quantumVariableEval (Canon.twistCoefficient (-s) k) = twistScalar s k := by
  rw [Canon.twistCoefficient, map_mul, quantumVariableEval_T, twistScalar, Canon.twistExponent,
    Units.val_neg, neg_neg, neg_mul, neg_neg, Units.val_zpow_eq_zpow_val]
  congr 1
  simp only [eq_intCast, map_intCast, map_pow]

/-- With twisted coefficients `g_k (q)_k`, the value on the terms of the twist elements. -/
theorem coloredJonesForm_twistTerms (hc : HasExpansion K c)
    (hg : ∀ p, Canon.quantumSquare (g p * Canon.qPochhammer (LaurentPolynomial.T 1)
        (Finset.univ.sup p)) = c p * ∏ i, Canon.twistCoefficient (-(s i)) (p i))
    (k : Fin m → ℕ) :
    coloredJonesForm K
        (fun i => twistScalar (s i) (k i) •
          QuantumSl2.habiroPPrime (bracketVariable ^ 2) (k i)) =
      quantumQEval (g k * Canon.qPochhammer (LaurentPolynomial.T 1) (Finset.univ.sup k)) := by
  rw [MultilinearMap.map_smul_univ, coloredJonesForm_habiroPPrime hc, smul_eq_mul,
    quantumQEval, RingHom.comp_apply, hg, map_mul, map_prod]
  simp only [quantumVariableEval_twistCoefficient, mul_comm]

/-- An integer times a power of `q = v²` lies in the ring `ℤ[q, q⁻¹]`. -/
theorem intCast_mul_zpow_sq_mem {𝕜 : Type*} [Field 𝕜] (v : 𝕜ˣ) (z e : ℤ) :
    (z : 𝕜) * ((v : 𝕜) ^ 2) ^ e ∈ QuantumSl2.qLaurentSubalgebra v :=
  mul_mem (intCast_mem _ z) (QuantumSl2.zpow_sq_mem_qLaurentSubalgebra (v := v) e)

/-- The value on elements `P̃'_k` is a Laurent polynomial in `q` that vanishes modulo `(q)_n` as
soon as one index is at least `n`. -/
theorem exists_coloredJonesForm_habiroPTilde (hc : HasExpansion K c)
    (hg : ∀ p, Canon.quantumSquare (g p * Canon.qPochhammer (LaurentPolynomial.T 1)
        (Finset.univ.sup p)) = c p * ∏ i, Canon.twistCoefficient (-(s i)) (p i))
    (k : Fin m → ℕ) {n : ℕ} (hn : n ≤ Finset.univ.sup k) :
    ∃ h, quantumQEval h =
        coloredJonesForm K (fun i => QuantumSl2.habiroPTilde (bracketVariable ^ 2) (k i)) ∧
      HabiroRingB.proj n (laurentToHabiro h) = 0 := by
  set v : (RatFunc ℚ)ˣ := bracketVariable ^ 2 with hvdef
  have hv0 : (v : RatFunc ℚ) ≠ 0 := v.ne_zero
  have hfac : ∀ i, ∃ a, quantumQEval a =
      ((v : RatFunc ℚ) ^ (k i * (k i - 1) / 2))⁻¹ * (twistScalar (s i) (k i))⁻¹ := by
    intro i
    apply mem_range_quantumQEval
    have he : (k i * (k i + 3) / 2 : ℕ) = k i * (k i - 1) / 2 + 2 * k i := by
      rcases k i with _ | j
      · rfl
      · rw [Nat.add_sub_cancel, show (j + 1) * (j + 1 + 3) = (j + 1) * j + 2 * (2 * (j + 1)) by
          ring, Nat.add_mul_div_left _ _ two_pos]
    set a : ℕ := k i * (k i - 1) / 2
    rw [twistScalar, ← hvdef, he]
    rcases Int.units_eq_one_or (s i) with hs | hs
    · have e : ((v : RatFunc ℚ) ^ a)⁻¹ * (((((1 : ℤˣ) : ℤ)) : RatFunc ℚ) ^ k i *
          (v : RatFunc ℚ) ^ (((1 : ℤˣ) : ℤ) * ((a + 2 * k i : ℕ) : ℤ)))⁻¹ =
          ((1 : ℤ) : RatFunc ℚ) * ((v : RatFunc ℚ) ^ 2) ^ (-((a + k i : ℕ) : ℤ)) := by
        rw [Units.val_one, Int.cast_one, one_pow, one_mul, one_mul, one_mul, zpow_natCast,
          ← mul_inv, ← pow_add, zpow_neg, zpow_natCast, ← pow_mul]
        ring_nf
      rw [hs, e]
      exact intCast_mul_zpow_sq_mem v _ _
    · have e : ((v : RatFunc ℚ) ^ a)⁻¹ * (((((-1 : ℤˣ) : ℤ)) : RatFunc ℚ) ^ k i *
          (v : RatFunc ℚ) ^ (((-1 : ℤˣ) : ℤ) * ((a + 2 * k i : ℕ) : ℤ)))⁻¹ =
          (((-1) ^ k i : ℤ) : RatFunc ℚ) * ((v : RatFunc ℚ) ^ 2) ^ ((k i : ℕ) : ℤ) := by
        rw [Units.val_neg, Units.val_one, neg_one_mul, zpow_neg, zpow_natCast, mul_inv, inv_inv,
          zpow_natCast, ← pow_mul, pow_add, Int.cast_pow, ← inv_pow, ← inv_pow, Int.cast_neg,
          Int.cast_one, inv_neg_one, inv_pow]
        field_simp
      rw [hs, e]
      exact intCast_mul_zpow_sq_mem v _ _
  choose a ha using hfac
  refine ⟨(∏ i, a i) * (g k * Canon.qPochhammer (LaurentPolynomial.T 1) (Finset.univ.sup k)),
    ?_, ?_⟩
  · have hP : (fun i => QuantumSl2.habiroPTilde v (k i)) = fun i => quantumQEval (a i) •
        (twistScalar (s i) (k i) • QuantumSl2.habiroPPrime v (k i)) := by
      funext i
      have hne : twistScalar (s i) (k i) ≠ 0 := mul_ne_zero
        (pow_ne_zero _ (Int.cast_ne_zero.2 (Units.ne_zero _))) (zpow_ne_zero _ hv0)
      rw [ha, smul_smul, mul_assoc, inv_mul_cancel₀ hne, mul_one, smul_eq_C_mul,
        QuantumSl2.habiroPTilde]
    rw [hP, MultilinearMap.map_smul_univ, hvdef, coloredJonesForm_twistTerms hc hg, smul_eq_mul,
      map_mul, map_prod]
  · rw [map_mul, map_mul, map_mul, map_mul, proj_laurentToHabiro_qPochhammer hn, mul_zero,
      mul_zero]

/-- Colours in `P`, one of them in `P_n`, have a value that vanishes modulo `(q)_n`. -/
theorem exists_coloredJonesForm_of_mem_pFiltration (hc : HasExpansion K c)
    (hg : ∀ p, Canon.quantumSquare (g p * Canon.qPochhammer (LaurentPolynomial.T 1)
        (Finset.univ.sup p)) = c p * ∏ i, Canon.twistCoefficient (-(s i)) (p i))
    {n : ℕ} (y : Fin m → (RatFunc ℚ)[X])
    (hy : ∀ i, y i ∈ QuantumSl2.pSubmodule (bracketVariable ^ 2)) {j : Fin m}
    (hj : y j ∈ QuantumSl2.pFiltration (bracketVariable ^ 2) n) :
    ∃ h, quantumQEval h = coloredJonesForm K y ∧
      HabiroRingB.proj n (laurentToHabiro h) = 0 := by
  classical
  set v : (RatFunc ℚ)ˣ := bracketVariable ^ 2 with hvdef
  have hmem : ∀ i, y i ∈ Submodule.span (QuantumSl2.qLaurentSubalgebra v)
      (QuantumSl2.habiroPTilde v '' Set.Ici (if i = j then n else 0)) := by
    intro i
    split_ifs with h
    · subst h
      exact hj
    · have := hy i
      rwa [QuantumSl2.pSubmodule, ← Set.image_univ,
        ← show Set.Ici (0 : ℕ) = Set.univ from Set.Ici_bot] at this
  choose l hl hly using fun i => (Finsupp.mem_span_image_iff_linearCombination _).1 (hmem i)
  have hsum : y = fun i => ∑ k ∈ (l i).support,
      (l i k : RatFunc ℚ) • QuantumSl2.habiroPTilde v k := by
    funext i
    rw [← hly i, Finsupp.linearCombination_apply]
    rfl
  have hterm : ∀ k ∈ Fintype.piFinset fun i => (l i).support,
      ∃ h, quantumQEval h = coloredJonesForm K
          (fun i => (l i (k i) : RatFunc ℚ) • QuantumSl2.habiroPTilde v (k i)) ∧
        HabiroRingB.proj n (laurentToHabiro h) = 0 := by
    intro k hk
    have hkj : n ≤ k j := by
      have := (Finsupp.mem_supported _ _).1 (hl j) (Fintype.mem_piFinset.1 hk j)
      simpa using this
    obtain ⟨h, hh, hh0⟩ := exists_coloredJonesForm_habiroPTilde hc hg k
      (hkj.trans (Finset.le_sup (Finset.mem_univ j)))
    choose b hb using fun i => mem_range_quantumQEval (l i (k i)).2
    refine ⟨(∏ i, b i) * h, ?_, ?_⟩
    · rw [MultilinearMap.map_smul_univ, smul_eq_mul, map_mul, map_prod, hh]
      simp only [hb]
      rfl
    · rw [map_mul, map_mul, hh0, mul_zero]
  choose h hh hh0 using hterm
  refine ⟨∑ k ∈ (Fintype.piFinset fun i => (l i).support).attach, h k.1 k.2, ?_, ?_⟩
  · rw [hsum, MultilinearMap.map_sum_finset, map_sum, ← Finset.sum_attach
      (Fintype.piFinset fun i => (l i).support)]
    exact Finset.sum_congr rfl fun k _ => hh k.1 k.2
  · simp only [map_sum, hh0, Finset.sum_const_zero]

/-- **Twist colours.**  With the twisted coefficients `g_k (q)_k`, the coloured Jones polynomial
with the colours `ω_{s i}` is the sum of the series of the `g`. -/
theorem isCompletedJonesValue_series (hc : HasExpansion K c)
    (hg : ∀ p, Canon.quantumSquare (g p * Canon.qPochhammer (LaurentPolynomial.T 1)
        (Finset.univ.sup p)) = c p * ∏ i, Canon.twistCoefficient (-(s i)) (p i)) :
    IsCompletedJonesValue K
      (fun i => QuantumSl2.twistElement (bracketVariable ^ 2) not_isOfFinOrder_bracketVariable_sq
        (s i))
      (HabiroRingB.toOther.symm (Canon.HabiroRing.series fun k =>
        ∑ p ∈ (Fintype.piFinset fun _ : Fin m => Finset.range (k + 1)).filter
          (fun p => Finset.univ.sup p = k), Canon.HabiroRing.mapLaurent (g p))) := by
  classical
  intro n₀
  set n := max n₀ 1 with hn
  set v : (RatFunc ℚ)ˣ := bracketVariable ^ 2 with hvdef
  refine ⟨n, fun p hp => ?_⟩
  set t : Fin m → (RatFunc ℚ)[X] := fun i => ∑ k ∈ Finset.range n,
    twistScalar (s i) k • QuantumSl2.habiroPPrime v k with ht
  have hfil : ∀ i, (p i : (RatFunc ℚ)[X]) - t i ∈ QuantumSl2.pFiltration v n := fun i => by
    have := Ideal.Quotient.eq.1 (hp i)
    simp only [ht, smul_eq_C_mul]
    exact this
  have hP : ∀ i, (p i : (RatFunc ℚ)[X]) ∈ QuantumSl2.pSubmodule v := fun i => (p i).2
  have htP : ∀ i, t i ∈ QuantumSl2.pSubmodule v := fun i => by
    have := Submodule.sub_mem _ (hP i) (QuantumSl2.pFiltration_le_pSubmodule v n (hfil i))
    rwa [sub_sub_cancel] at this
  set J := HabiroRingB.toOther.symm (Canon.HabiroRing.series fun k =>
    ∑ p ∈ (Fintype.piFinset fun _ : Fin m => Finset.range (k + 1)).filter
      (fun p => Finset.univ.sup p = k), Canon.HabiroRing.mapLaurent (g p))
  have key : ∀ S : Finset (Fin m), ∃ h, quantumQEval h = coloredJonesForm K
      (S.piecewise (fun i => (p i : (RatFunc ℚ)[X])) t) ∧
      HabiroRingB.proj n (laurentToHabiro h) = HabiroRingB.proj n J := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨∑ k ∈ Fintype.piFinset fun _ : Fin m => Finset.range n,
        g k * Canon.qPochhammer (LaurentPolynomial.T 1) (Finset.univ.sup k), ?_, ?_⟩
      · rw [Finset.piecewise_empty, ht, MultilinearMap.map_sum_finset, map_sum]
        exact Finset.sum_congr rfl fun k _ => (coloredJonesForm_twistTerms hc hg k).symm
      · rw [← HabiroRingB.proj_toOther n J, RingEquiv.apply_symm_apply,
          Canon.HabiroRing.proj_series, map_sum, map_sum,
          ← Finset.sum_fiberwise_of_maps_to (g := fun k => Finset.univ.sup k)
            (t := Finset.range n) (fun k hk => Finset.mem_range.2 ((Finset.sup_lt_iff
              (show (⊥ : ℕ) < n by rw [Nat.bot_eq_zero]; omega)).2 fun i _ =>
                Finset.mem_range.1 (Fintype.mem_piFinset.1 hk i)))]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hset : (Fintype.piFinset fun _ : Fin m => Finset.range n).filter
            (fun p => Finset.univ.sup p = j) =
            (Fintype.piFinset fun _ : Fin m => Finset.range (j + 1)).filter
              (fun p => Finset.univ.sup p = j) := by
          ext q
          simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
          refine and_congr_left fun hq => ⟨fun _ i => ?_, fun _ i => ?_⟩ <;>
            · have := Finset.le_sup (f := q) (Finset.mem_univ i)
              have := Finset.mem_range.1 hj
              omega
        rw [hset, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun q hq => ?_
        rw [map_mul, map_mul, (Finset.mem_filter.1 hq).2]
        have hpoch : Canon.qPochhammer (LaurentPolynomial.T 1 : ℤ[T;T⁻¹]) j =
            toLaurent (HabiroRingB.qPochhammer j) := by
          rw [HabiroRingB.qPochhammer_eq_other, Canon.map_qPochhammer, toLaurent_X]
        rw [hpoch, laurentToHabiro_toLaurent]
        rfl
    | insert a S ha ih =>
      obtain ⟨h, hh, hh0⟩ := ih
      set y := S.piecewise (fun i => (p i : (RatFunc ℚ)[X])) t with hy
      set z := Function.update y a ((p a : (RatFunc ℚ)[X]) - t a) with hz
      have hzP : ∀ i, z i ∈ QuantumSl2.pSubmodule v := fun i => by
        rcases eq_or_ne i a with rfl | hi
        · rw [hz, Function.update_self]
          exact sub_mem (hP i) (htP i)
        · rw [hz, Function.update_of_ne hi, hy, Finset.piecewise]
          split_ifs
          · exact hP i
          · exact htP i
      obtain ⟨h', hh', hh0'⟩ := exists_coloredJonesForm_of_mem_pFiltration hc hg (n := n) z hzP
        (j := a) (by rw [hz, Function.update_self]; exact hfil a)
      refine ⟨h + h', ?_, by rw [map_add, map_add, hh0', add_zero, hh0]⟩
      have hya : y a = t a := Finset.piecewise_eq_of_notMem _ _ _ ha
      rw [map_add, hh, hh', Finset.piecewise_insert, ← hy]
      conv_rhs => rw [show (p a : (RatFunc ℚ)[X]) = t a + ((p a : (RatFunc ℚ)[X]) - t a) from
        (add_sub_cancel _ _).symm, MultilinearMap.map_update_add, ← hya, Function.update_eq_self]
      rw [hz, hya]
  obtain ⟨h, hh, hh0⟩ := key Finset.univ
  rw [Finset.piecewise_univ, coloredJonesForm_apply] at hh
  rw [← hh]
  refine isLaurentClass_quantumQEval n₀ h ?_
  have hle : n₀ ≤ n := le_max_left n₀ 1
  rw [← HabiroRingB.factor_proj hle, ← HabiroRingB.factor_proj hle, hh0]

/-- A framed link has at most one coloured Jones polynomial for given colours in `P̂`. -/
theorem isCompletedJonesValue_unique
    {x : Fin m →
      QuantumSl2.pCompletion (bracketVariable ^ 2) not_isOfFinOrder_bracketVariable_sq}
    {J J' : HabiroRingB} (h : IsCompletedJonesValue K x J) (h' : IsCompletedJonesValue K x J') :
    J = J' := by
  refine HabiroRingB.ext fun n => ?_
  obtain ⟨N, hN⟩ := h n
  obtain ⟨N', hN'⟩ := h' n
  obtain ⟨p, hp, hp'⟩ := exists_forall_mk_eq _ _ x N N'
  obtain ⟨e, g, h1, h2⟩ := hN p hp
  obtain ⟨e', g', h1', h2'⟩ := hN' p hp'
  exact proj_eq_of_mul_pow_eq_aeval h1 h2 h1' h2'

end WRT
