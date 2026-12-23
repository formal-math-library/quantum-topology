import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing

/-!
# The universal factorisation ring is free

The ring in which a monic polynomial of degree `m + k` is universally a product of monic
polynomials of degrees `m` and `k` is free over the coefficients.  A basis is given by the products
of `k` coefficients of the first factor, the top coefficient one included.

They span by an interpolation argument: the Vandermonde determinant of `k + 1` variables is a
combination of the values of the second factor, so its product with the values of the first factor
has coefficients that are products of `k` coefficients.  They are independent because there are as
many of them as ways to choose `m` of the `m + k` roots.

## Main results

* `Checks.UniversalFactorization.free_universalFactorizationRing`.
* `Checks.UniversalFactorization.free_of_factorization`: the same for an algebra with the
  universal property.
-/

namespace Checks.UniversalFactorization

section Spanning

open MvPolynomial

variable {R U σ : Type*} [CommRing R] [CommRing U] [Algebra R U] {N : Submodule R U}

/-- A difference of two variables is no zero divisor modulo a module of coefficients. -/
theorem mem_coeffsIn_of_sub_mul {i j : σ} (hij : i ≠ j) {p : MvPolynomial σ U}
    (h : (X j - X i) * p ∈ coeffsIn σ N) : p ∈ coeffsIn σ N := by
  classical
  have key : ∀ (n : ℕ) (e : σ →₀ ℕ), e i = n → p.coeff e ∈ N := by
    intro n
    induction n with
    | zero =>
      intro e he
      have h1 := h (Finsupp.single j 1 + e)
      rwa [sub_mul, coeff_sub, coeff_X_mul, coeff_X_mul', if_neg, sub_zero] at h1
      simp [he, hij.symm]
    | succ n ih =>
      intro e he
      have h1 := h (Finsupp.single j 1 + e)
      rw [sub_mul, coeff_sub, coeff_X_mul, coeff_X_mul', if_pos (by simp [he])] at h1
      have h2 := ih (Finsupp.single j 1 + e - Finsupp.single i 1) (by simp [he, hij.symm])
      simpa using add_mem h1 h2
  exact fun e => key _ e rfl

/-- Multiplying by a polynomial over the small ring keeps a module of coefficients. -/
theorem map_mul_mem_coeffsIn (q : MvPolynomial σ R) {p : MvPolynomial σ U}
    (h : p ∈ coeffsIn σ N) : MvPolynomial.map (algebraMap R U) q * p ∈ coeffsIn σ N := by
  classical
  intro e
  rw [coeff_mul]
  refine sum_mem fun x _ => ?_
  rw [coeff_map, ← Algebra.smul_def]
  exact N.smul_mem _ (h _)

/-- The Vandermonde determinant is no zero divisor modulo a module of coefficients. -/
theorem mem_coeffsIn_of_vandermonde_mul {n : ℕ} {p : MvPolynomial (Fin n) U}
    (h : (Matrix.vandermonde fun i => (X i : MvPolynomial (Fin n) U)).det * p ∈
      coeffsIn (Fin n) N) : p ∈ coeffsIn (Fin n) N := by
  have hprod : ∀ (s : Finset (Fin n)) (f : Fin n → MvPolynomial (Fin n) U),
      (∀ i ∈ s, ∀ p, f i * p ∈ coeffsIn (Fin n) N → p ∈ coeffsIn (Fin n) N) →
      ∀ p, (∏ i ∈ s, f i) * p ∈ coeffsIn (Fin n) N → p ∈ coeffsIn (Fin n) N := fun s f hf =>
    Finset.prod_induction f
      (fun q => ∀ p, q * p ∈ coeffsIn (Fin n) N → p ∈ coeffsIn (Fin n) N)
      (fun a b ha hb p h => hb p (ha _ (by rwa [← mul_assoc]))) (fun p h => by rwa [one_mul] at h)
      hf
  rw [Matrix.det_vandermonde] at h
  exact hprod _ _ (fun i _ => hprod _ _ fun j hj p h =>
    mem_coeffsIn_of_sub_mul (Finset.mem_Ioi.mp hj).ne h) p h

variable (F G : Polynomial U)

/-- The module spanned by the coefficients of a polynomial. -/
abbrev coeffSpan (R : Type*) {U : Type*} [CommRing R] [CommRing U] [Algebra R U]
    (F : Polynomial U) : Submodule R U :=
  Submodule.span R (Set.range F.coeff)

/-- The value of a polynomial at a variable has its coefficients. -/
theorem aeval_X_mem_coeffsIn (i : σ) :
    Polynomial.aeval (X i : MvPolynomial σ U) F ∈ coeffsIn σ (coeffSpan R F) := by
  rw [Polynomial.aeval_eq_sum_range]
  refine sum_mem fun r _ => ?_
  rw [X_pow_eq_monomial, smul_monomial, smul_eq_mul, mul_one, monomial_mem_coeffsIn]
  exact Submodule.subset_span ⟨r, rfl⟩

/-- A product over a set of values of a polynomial at variables has its coefficients in the power
of the module spanned by those of the polynomial. -/
theorem prod_aeval_X_mem_coeffsIn (s : Finset σ) :
    ∏ i ∈ s, Polynomial.aeval (X i : MvPolynomial σ U) F ∈
      coeffsIn σ (coeffSpan R F ^ s.card) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.card_empty, pow_zero, one_coeffsIn]
    exact Submodule.one_le.mp le_rfl
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, pow_succ', coeffsIn_mul]
    exact Submodule.mul_mem_mul (aeval_X_mem_coeffsIn F i) ih

variable {F G} {k : ℕ} {H : Polynomial R}

/-- Expansion of the Vandermonde determinant along the values of a monic polynomial. -/
theorem vandermonde_eq_sum [Nontrivial U] (hG : G.Monic) (hk : G.natDegree = k) :
    (Matrix.vandermonde fun i => (X i : MvPolynomial (Fin (k + 1)) U)).det =
      ∑ i, Polynomial.aeval (X i : MvPolynomial (Fin (k + 1)) U) G *
        MvPolynomial.map (algebraMap R U) ((-1) ^ (i + k : ℕ) *
          ((Matrix.vandermonde fun i => (X i : MvPolynomial (Fin (k + 1)) R)).submatrix
            i.succAbove (Fin.last k).succAbove).det) := by
  rw [Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde _
    (fun j : Fin (k + 1) => if j = Fin.last k then G.map C else Polynomial.X ^ (j : ℕ))
    (fun j => ?_) (fun j => ?_), Matrix.det_succ_column _ (Fin.last k)]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, map_neg, map_one, RingHom.map_det, mul_comm ((-1) ^ _) (Matrix.of _ _ _),
      mul_assoc]
    congr 1
    · simp [Polynomial.aeval_def, Polynomial.eval_map]
    · congr 2
      ext x y : 2
      simp [Matrix.vandermonde_apply]
  · split_ifs with h
    · rw [hG.natDegree_map, hk, h, Fin.val_last]
    · exact Polynomial.natDegree_X_pow _
  · split_ifs with h
    · exact hG.map _
    · exact Polynomial.monic_X_pow _

/-- The coefficients of a product of the values of a polynomial at all variables. -/
theorem coeff_prod_aeval_X {n : ℕ} (F : Polynomial U) (r : Fin n → ℕ) :
    (∏ i, Polynomial.aeval (X i : MvPolynomial (Fin n) U) F).coeff
      (Finsupp.equivFunOnFinite.symm r) = ∏ i, F.coeff (r i) := by
  classical
  obtain ⟨b, hb⟩ : ∃ b, F.natDegree < b ∧ ∀ i, r i < b :=
    ⟨F.natDegree + ∑ i, r i + 1, by omega, fun i => by
      have := Finset.single_le_sum (f := r) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega⟩
  have hF : ∀ i, Polynomial.aeval (X i : MvPolynomial (Fin n) U) F =
      ∑ t ∈ Finset.range b, monomial (Finsupp.single i t) (F.coeff t) := fun i => by
    rw [Polynomial.aeval_eq_sum_range' hb.1]
    exact Finset.sum_congr rfl fun t _ => by
      rw [X_pow_eq_monomial, smul_monomial, smul_eq_mul, mul_one]
  simp_rw [hF, Finset.prod_univ_sum, ← monomial_sum_prod, ← Finsupp.equivFunOnFinite_symm_eq_sum,
    coeff_sum, coeff_monomial, EmbeddingLike.apply_eq_iff_eq]
  rw [Finset.sum_ite_eq_of_mem' _ _ _ (by simpa using hb.2)]

/-- The products of one more coefficient of a factor than the degree of the other one. -/
theorem coeffSpan_pow_succ_le (hG : G.Monic) (hk : G.natDegree = k)
    (h : F * G = H.map (algebraMap R U)) :
    coeffSpan R F ^ (k + 1) ≤ coeffSpan R F ^ k := by
  nontriviality U
  have key : ∏ i : Fin (k + 1), Polynomial.aeval (X i : MvPolynomial (Fin (k + 1)) U) F ∈
      coeffsIn (Fin (k + 1)) (coeffSpan R F ^ k) := by
    refine mem_coeffsIn_of_vandermonde_mul ?_
    rw [vandermonde_eq_sum (R := R) hG hk, Finset.sum_mul]
    refine sum_mem fun i _ => ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have hH : Polynomial.aeval (X i : MvPolynomial (Fin (k + 1)) U) F *
        Polynomial.aeval (X i : MvPolynomial (Fin (k + 1)) U) G =
        MvPolynomial.map (algebraMap R U) (Polynomial.aeval (X i) H) := by
      rw [← map_mul, h, Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map,
        Polynomial.hom_eval₂, MvPolynomial.map_X]
      congr 1
      ext x : 1
      simp [MvPolynomial.algebraMap_eq]
    have he := prod_aeval_X_mem_coeffsIn (R := R) F (Finset.univ.erase i)
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      Nat.add_sub_cancel] at he
    have := map_mul_mem_coeffsIn (Polynomial.aeval (X i) H * ((-1) ^ (i + k : ℕ) *
          ((Matrix.vandermonde fun i => (X i : MvPolynomial (Fin (k + 1)) R)).submatrix
            i.succAbove (Fin.last k).succAbove).det)) he
    rw [map_mul, ← hH] at this
    convert this using 1
    ring
  rw [Submodule.span_pow, Submodule.span_le]
  intro u hu
  obtain ⟨f, rfl⟩ := Set.mem_pow.mp hu
  choose r hr using fun i => (f i).2
  have := key (Finsupp.equivFunOnFinite.symm r)
  rwa [coeff_prod_aeval_X, Finset.prod_congr rfl fun i _ => hr i, ← List.prod_ofFn] at this

/-- The products of as many coefficients of a factor as the degree of the other one span the
algebra generated by these coefficients. -/
theorem coeffSpan_pow_eq_top (hF : F.Monic) (hG : G.Monic) (hk : G.natDegree = k)
    (h : F * G = H.map (algebraMap R U)) (hgen : Algebra.adjoin R (Set.range F.coeff) = ⊤) :
    coeffSpan R F ^ k = ⊤ := by
  have h1 : (1 : U) ∈ coeffSpan R F ^ k := by
    have := Submodule.pow_mem_pow (coeffSpan R F)
      (Submodule.subset_span ⟨F.natDegree, hF.coeff_natDegree⟩ : (1 : U) ∈ coeffSpan R F) k
    rwa [one_pow] at this
  have hmul : ∀ u ∈ Algebra.adjoin R (Set.range F.coeff), ∀ v ∈ coeffSpan R F ^ k,
      u * v ∈ coeffSpan R F ^ k := by
    intro u hu
    induction hu using Algebra.adjoin_induction with
    | mem x hx =>
      exact fun v hv => coeffSpan_pow_succ_le hG hk h
        (pow_succ' (coeffSpan R F) k ▸ Submodule.mul_mem_mul (Submodule.subset_span hx) hv)
    | algebraMap r =>
      intro v hv
      rw [← Algebra.smul_def]
      exact Submodule.smul_mem _ _ hv
    | add x y _ _ hx hy => exact fun v hv => by rw [add_mul]; exact add_mem (hx v hv) (hy v hv)
    | mul x y _ _ hx hy => exact fun v hv => by rw [mul_assoc]; exact hx _ (hy v hv)
  exact eq_top_iff.mpr fun u _ => by simpa using hmul u (hgen ▸ trivial) 1 h1

/-- A product of coefficients of a polynomial. -/
def coeffProd (F : Polynomial U) {m k : ℕ} (b : Sym (Fin (m + 1)) k) : U :=
  (b.1.map fun i : Fin (m + 1) => F.coeff i).prod

/-- The products of coefficients below the top one span the algebra. -/
theorem span_coeffProd_eq_top {m : ℕ} (hF : F.Monic) (hm : F.natDegree ≤ m) (hG : G.Monic)
    (hk : G.natDegree = k) (h : F * G = H.map (algebraMap R U))
    (hgen : Algebra.adjoin R (Set.range F.coeff) = ⊤) :
    Submodule.span R (Set.range (coeffProd F : Sym (Fin (m + 1)) k → U)) = ⊤ := by
  have hW : coeffSpan R F = Submodule.span R (Set.range fun i : Fin (m + 1) => F.coeff i) := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono ?_)
    · rintro _ ⟨r, rfl⟩
      by_cases hr : r < m + 1
      · exact Submodule.subset_span ⟨⟨r, hr⟩, rfl⟩
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
        exact zero_mem _
    · rintro _ ⟨i, rfl⟩
      exact ⟨i, rfl⟩
  rw [eq_top_iff, ← coeffSpan_pow_eq_top hF hG hk h hgen, hW, Submodule.span_pow,
    Submodule.span_le]
  intro u hu
  obtain ⟨f, rfl⟩ := Set.mem_pow.mp hu
  choose r hr using fun i => (f i).2
  refine Submodule.subset_span ⟨⟨Finset.univ.val.map r, by simp⟩, ?_⟩
  change ((Finset.univ.val.map r).map fun i : Fin (m + 1) => F.coeff i).prod = _
  rw [Multiset.map_map, List.prod_ofFn]
  exact Finset.prod_congr rfl fun i _ => hr i

end Spanning

section Independence

/-- A spanning family of as many elements as there are given characters is independent. -/
theorem linearIndependent_of_characters {A U P B : Type*} [CommRing A] [IsDomain A] [CommRing U]
    [Algebra A U] [Fintype P] [Fintype B] {u : B → U} (hu : Submodule.span A (Set.range u) = ⊤)
    {φ : P → U →ₐ[A] A} (hφ : Function.Injective φ) (hc : Fintype.card P = Fintype.card B) :
    LinearIndependent A u := by
  classical
  let e := Fintype.equivOfCardEq hc
  let M : Matrix B B A := Matrix.of fun i b => φ (e.symm i) (u b)
  refine Fintype.linearIndependent_iff.mpr fun r hr => ?_
  have hM : M.mulVec r = 0 := by
    funext i
    have := congrArg (φ (e.symm i)) hr
    simpa [Matrix.mulVec, dotProduct, M, mul_comm] using this
  by_contra! h
  obtain ⟨b, hb⟩ := h
  obtain ⟨c, hc0, hc⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr
    (Matrix.exists_mulVec_eq_zero_iff.mp ⟨r, fun h0 => hb (congrFun h0 b), hM⟩)
  have hli := (linearIndependent_algHom_toLinearMap A U A).comp _ (hφ.comp e.symm.injective)
  refine hc0 (funext (Fintype.linearIndependent_iff.mp hli c ?_))
  refine LinearMap.ext_on_range hu fun b => ?_
  simpa [Matrix.vecMul, dotProduct, M] using congrFun hc b

end Independence

section Generation

open Polynomial UniversalFactorizationRing

variable {R : Type*} [CommRing R] (m k : ℕ) {n : ℕ} (hn : n = m + k) (p : MonicDegreeEq R n)

/-- The map given by a factorisation sends the first universal factor to the first factor. -/
theorem map_symm_factor₁ {S : Type*} [CommRing S] [Algebra R S]
    (q : {q : MonicDegreeEq S m × MonicDegreeEq S k // q.1.1 * q.2.1 = p.1.map (algebraMap R S)}) :
    (factor₁ m k hn p).1.map ((homEquiv S m k hn p).symm q : _ →+* S) = q.1.1.1 :=
  congrArg (fun q => q.1.1.1) ((homEquiv S m k hn p).apply_symm_apply q)

/-- The map given by a factorisation sends the second universal factor to the second factor. -/
theorem map_symm_factor₂ {S : Type*} [CommRing S] [Algebra R S]
    (q : {q : MonicDegreeEq S m × MonicDegreeEq S k // q.1.1 * q.2.1 = p.1.map (algebraMap R S)}) :
    (factor₂ m k hn p).1.map ((homEquiv S m k hn p).symm q : _ →+* S) = q.1.2.1 :=
  congrArg (fun q => q.1.2.1) ((homEquiv S m k hn p).apply_symm_apply q)

/-- The universal factorisation ring is generated by the coefficients of the first factor. -/
theorem adjoin_coeff_factor₁ :
    Algebra.adjoin R (Set.range (factor₁ m k hn p).1.coeff) = ⊤ := by
  let F := factor₁ m k hn p
  let G := factor₂ m k hn p
  let A := Algebra.adjoin R (Set.range F.1.coeff)
  let ι : A →+* UniversalFactorizationRing m k hn p := A.val
  have hinj : Function.Injective ι := Subtype.val_injective
  have lift_mem : ∀ {r : ℕ} (Q : A[X]) (Q' : MonicDegreeEq (UniversalFactorizationRing m k hn p) r),
      Q.map ι = Q'.1 → Q.coeff r = 1 ∧ ∀ i > r, Q.coeff i = 0 := by
    intro r Q Q' h
    refine ⟨hinj ?_, fun i hi => hinj ?_⟩
    · rw [← coeff_map, h, Q'.2.1, map_one]
    · rw [← coeff_map, h, Q'.2.2 i hi, map_zero]
  obtain ⟨F', hF'⟩ : ∃ Q : A[X], Q.map ι = F.1 :=
    (mem_lifts _).mp ((lifts_iff_coeff_lifts _).mpr fun r =>
      ⟨⟨F.1.coeff r, Algebra.subset_adjoin ⟨r, rfl⟩⟩, rfl⟩)
  have hFm : F'.Monic := MonicDegreeEq.monic ⟨F', lift_mem F' F hF'⟩
  have hp : (p.1.map (algebraMap R A)).map ι = F.1 * G.1 := by
    rw [Polynomial.map_map, factor₁_mul_factor₂]
    rfl
  have hdiv : (p.1.map (algebraMap R A) /ₘ F').map ι = G.1 := by
    rw [map_divByMonic _ hFm, hp, hF', mul_divByMonic_cancel_left _ F.monic]
  have hr : F' * (p.1.map (algebraMap R A) /ₘ F') = p.1.map (algebraMap R A) := by
    refine map_injective _ hinj ?_
    rw [Polynomial.map_mul, hF', hdiv, hp]
  let q : {q : MonicDegreeEq A m × MonicDegreeEq A k // q.1.1 * q.2.1 = p.1.map (algebraMap R A)} :=
    ⟨(⟨F', lift_mem F' F hF'⟩, ⟨_, lift_mem _ G hdiv⟩), hr⟩
  have hf : A.val.comp ((homEquiv A m k hn p).symm q) = AlgHom.id R _ := by
    apply (homEquiv _ m k hn p).injective
    refine Subtype.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
    · change F.1.map (ι.comp ((homEquiv A m k hn p).symm q : _ →+* A)) =
        F.1.map (RingHom.id _)
      rw [← Polynomial.map_map, map_symm_factor₁, hF', Polynomial.map_id]
    · change G.1.map (ι.comp ((homEquiv A m k hn p).symm q : _ →+* A)) =
        G.1.map (RingHom.id _)
      rw [← Polynomial.map_map, map_symm_factor₂, hdiv, Polynomial.map_id]
  refine eq_top_iff.mpr fun u _ => ?_
  rw [← AlgHom.id_apply (R := R) u, ← hf]
  exact ((homEquiv A m k hn p).symm q u).2

end Generation

section Basis

open Polynomial UniversalFactorizationRing

variable {R : Type*} [CommRing R] (m k : ℕ) {n : ℕ} (hn : n = m + k)

/-- The products of coefficients of the first factor span the universal factorisation ring. -/
theorem span_coeffProd_factor₁ [Nontrivial R] (p : MonicDegreeEq R n) :
    Submodule.span R (Set.range (coeffProd (factor₁ m k hn p).1 : Sym (Fin (m + 1)) k → _)) =
      ⊤ := by
  nontriviality UniversalFactorizationRing m k hn p
  exact span_coeffProd_eq_top (factor₁ m k hn p).monic (factor₁ m k hn p).natDegree.le
    (factor₂ m k hn p).monic (factor₂ m k hn p).natDegree (factor₁_mul_factor₂ m k hn p)
    (adjoin_coeff_factor₁ m k hn p)

/-- The monic polynomial with some of the variables as its roots. -/
noncomputable def rootPoly {n : ℕ} (s : Finset (Fin n)) {r : ℕ} (hs : s.card = r) :
    MonicDegreeEq (MvPolynomial (Fin n) ℤ) r :=
  MonicDegreeEq.mk (∏ i ∈ s, (X - C (MvPolynomial.X i))) (monic_prod_X_sub_C _ _)
    (by rw [natDegree_finsetProd_X_sub_C_eq_card, hs])

/-- The products of coefficients are independent for the polynomial whose roots are variables. -/
theorem linearIndependent_coeffProd_root :
    LinearIndependent (MvPolynomial (Fin n) ℤ) (coeffProd
      (factor₁ m k hn (rootPoly Finset.univ (Finset.card_fin n))).1 : Sym (Fin (m + 1)) k → _) := by
  have hc : ∀ s : {s : Finset (Fin n) // s.card = m}, s.1ᶜ.card = k := fun s => by
    rw [Finset.card_compl, s.2, Fintype.card_fin]
    omega
  refine linearIndependent_of_characters (P := {s : Finset (Fin n) // s.card = m})
    (span_coeffProd_factor₁ m k hn _) (φ := fun s => (homEquiv _ m k hn _).symm
      ⟨(rootPoly s.1 s.2, rootPoly s.1ᶜ (hc s)), ?_⟩) ?_ ?_
  · rw [Algebra.algebraMap_self, Polynomial.map_id]
    exact Finset.prod_mul_prod_compl _ _
  · intro s t hst
    have h := congrArg (fun q => q.1.1.1) ((homEquiv _ m k hn _).symm.injective hst)
    refine Subtype.ext (Finset.ext fun i => ?_)
    have hroot : ∀ u : {u : Finset (Fin n) // u.card = m},
        i ∈ u.1 ↔ (rootPoly u.1 u.2).1.eval (MvPolynomial.X i) = 0 := fun u => by
      simp [rootPoly, eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero, MvPolynomial.X_inj]
    rw [hroot, hroot, show (rootPoly s.1 s.2).1 = (rootPoly t.1 t.2).1 from h]
  · rw [Fintype.card_finset_len, Sym.card_sym_eq_choose, Fintype.card_fin, Fintype.card_fin, hn,
      Nat.choose_symm_add, Nat.add_right_comm, Nat.add_sub_cancel]

variable {m k hn} in
/-- Independence of the products of coefficients can be checked on one factorisation. -/
theorem linearIndependent_coeffProd_of_factorization {p : MonicDegreeEq R n} {S T : Type*}
    [CommRing S] [CommRing T] [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    (hinj : Function.Injective (algebraMap R S))
    (q : {q : MonicDegreeEq T m × MonicDegreeEq T k // q.1.1 * q.2.1 = p.1.map (algebraMap R T)})
    (hq : LinearIndependent S (coeffProd q.1.1.1 : Sym (Fin (m + 1)) k → T)) :
    LinearIndependent R (coeffProd (factor₁ m k hn p).1 : Sym (Fin (m + 1)) k → _) := by
  refine LinearIndependent.of_comp ((homEquiv T m k hn p).symm q).toLinearMap ?_
  have h : ((homEquiv T m k hn p).symm q).toLinearMap ∘ coeffProd (factor₁ m k hn p).1 =
      (coeffProd q.1.1.1 : Sym (Fin (m + 1)) k → T) := by
    funext b
    simp only [Function.comp_apply, AlgHom.toLinearMap_apply, coeffProd, map_multiset_prod,
      Multiset.map_map, ← map_symm_factor₁ m k hn p q, coeff_map]
    rfl
  rw [h]
  exact hq.restrict_scalars fun r r' hr => hinj (by simpa [Algebra.smul_def] using hr)

open TensorProduct in
/-- The products of coefficients of the first factor are independent. -/
theorem linearIndependent_coeffProd_factor₁ [Nontrivial R] (p : MonicDegreeEq R n) :
    LinearIndependent R (coeffProd (factor₁ m k hn p).1 : Sym (Fin (m + 1)) k → _) := by
  obtain ⟨S, _, _, _, _, _, hS⟩ := p.monic.exists_splits_map
  obtain ⟨s, hs⟩ : ∃ s : Fin n → S, p.1.map (algebraMap R S) = ∏ i, (X - C (s i)) := by
    obtain ⟨r, hr⟩ := splits_iff_exists_multiset.mp hS
    rw [(p.monic.map _).leadingCoeff, C_1, one_mul] at hr
    obtain ⟨l, rfl⟩ := r.exists_rep
    have hl : l.length = n := by
      have := congrArg natDegree hr
      rw [p.monic.natDegree_map, p.natDegree] at this
      exact (this.trans (natDegree_multiset_prod_X_sub_C_eq_card _)).symm
    subst hl
    exact ⟨l.get, hr.trans (Fin.prod_univ_fun_getElem l fun x => X - C x).symm⟩
  let A := MvPolynomial (Fin n) ℤ
  let := (MvPolynomial.aeval s : A →ₐ[ℤ] S).toRingHom.toAlgebra
  let p₀ : MonicDegreeEq A n := rootPoly Finset.univ (Finset.card_fin n)
  let ι : UniversalFactorizationRing m k hn p₀ →+* S ⊗[A] UniversalFactorizationRing m k hn p₀ :=
    Algebra.TensorProduct.includeRight.toRingHom
  refine linearIndependent_coeffProd_of_factorization (S := S)
    (FaithfulSMul.algebraMap_injective R S)
    ⟨((factor₁ m k hn p₀).map ι, (factor₂ m k hn p₀).map ι), ?_⟩ ?_
  · change (factor₁ m k hn p₀).1.map ι * (factor₂ m k hn p₀).1.map ι = _
    rw [← Polynomial.map_mul, factor₁_mul_factor₂, IsScalarTower.algebraMap_eq R S,
      ← Polynomial.map_map, hs]
    have h1 : (rootPoly Finset.univ (Finset.card_fin n)).1.map (algebraMap A S) =
        ∏ i, (X - C (s i)) := by
      rw [rootPoly, MonicDegreeEq.mk_coe, Polynomial.map_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Polynomial.map_sub, map_X, map_C]
      congr 2
      exact MvPolynomial.aeval_X s i
    rw [← h1, UniversalFactorizationRing.monicDegreeEq_coe, Polynomial.map_map, Polynomial.map_map]
    congr 1
    exact RingHom.ext fun x => (Algebra.TensorProduct.tmul_one_eq_one_tmul x).symm
  · let b := (Module.Basis.mk (linearIndependent_coeffProd_root m k hn)
      (span_coeffProd_factor₁ m k hn p₀).ge).baseChange S
    have hb : ⇑b = coeffProd ((factor₁ m k hn p₀).1.map ι) := by
      funext c
      rw [Module.Basis.baseChange_apply, Module.Basis.mk_apply]
      change ι (coeffProd (factor₁ m k hn p₀).1 c) = _
      simp only [coeffProd, map_multiset_prod, Multiset.map_map, coeff_map]
      rfl
    exact hb ▸ b.linearIndependent

/-- The universal factorisation ring of a monic polynomial into factors of degrees `m` and `k` is
free over the coefficients: the products of `k` coefficients of the first factor are a basis. -/
theorem free_universalFactorizationRing (p : MonicDegreeEq R n) :
    Module.Free R (UniversalFactorizationRing m k hn p) := by
  rcases subsingleton_or_nontrivial R with h | h
  · exact Module.Free.of_subsingleton' R _
  exact .of_basis (Module.Basis.mk (linearIndependent_coeffProd_factor₁ m k hn p)
    (span_coeffProd_factor₁ m k hn p).ge)

variable {m k hn} in
/-- A ring over the coefficients that is generated by those of a factorisation and maps to the
universal factorisation ring is free. -/
theorem free_of_factorization {p : MonicDegreeEq R n} {U : Type*} [CommRing U] (α : R →+* U)
    (F : MonicDegreeEq U m) (G : MonicDegreeEq U k) (h : F.1 * G.1 = p.1.map α)
    (hgen : ∀ S : Subring U, (∀ r, α r ∈ S) → (∀ i, F.1.coeff i ∈ S) → (∀ i, G.1.coeff i ∈ S) →
      S = ⊤) (φ : U →+* UniversalFactorizationRing m k hn p) (hφ : φ.comp α = algebraMap R _)
    (h₁ : F.1.map φ = (factor₁ m k hn p).1) (h₂ : G.1.map φ = (factor₂ m k hn p).1) :
    letI := α.toAlgebra; Module.Free R U := by
  let := α.toAlgebra
  have := free_universalFactorizationRing m k hn p
  let ψ := (homEquiv U m k hn p).symm ⟨(F, G), h⟩
  let φ' : U →ₐ[R] UniversalFactorizationRing m k hn p :=
    { φ with commutes' := RingHom.congr_fun hφ }
  have hid : φ'.comp ψ = AlgHom.id R _ := by
    apply (homEquiv _ m k hn p).injective
    refine Subtype.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
    · change (factor₁ m k hn p).1.map (φ.comp (ψ : _ →+* U)) =
        (factor₁ m k hn p).1.map (RingHom.id _)
      rw [← Polynomial.map_map, map_symm_factor₁, h₁, Polynomial.map_id]
    · change (factor₂ m k hn p).1.map (φ.comp (ψ : _ →+* U)) =
        (factor₂ m k hn p).1.map (RingHom.id _)
      rw [← Polynomial.map_map, map_symm_factor₂, h₂, Polynomial.map_id]
  have hsurj : Function.Surjective ψ := RingHom.range_eq_top.mp (hgen (ψ : _ →+* U).range
    (fun r => ⟨algebraMap R _ r, ψ.commutes r⟩)
    (fun i => ⟨(factor₁ m k hn p).1.coeff i, by
      rw [← coeff_map, map_symm_factor₁]⟩)
    (fun i => ⟨(factor₂ m k hn p).1.coeff i, by
      rw [← coeff_map, map_symm_factor₂]⟩))
  have hleft : Function.LeftInverse φ' ψ := DFunLike.congr_fun hid
  exact .of_equiv (AlgEquiv.ofBijective ψ ⟨hleft.injective, hsurj⟩).toLinearEquiv

end Basis

end Checks.UniversalFactorization
