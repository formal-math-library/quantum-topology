/-
Quotients of modules with derivations that are supported on the zero section.
-/
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.Nilpotent.Exp

/-!
# Quotients with support on the zero section

Let derivations along the coordinates of an affine space over `B` act on a module `M` such that the
eigenvectors of a weighted Euler operator generate `M`. A submodule `U` over `B` that contains all
derivatives contains a largest submodule `core U` over the polynomials. The quotient by it is
supported on the zero section, where it has the values `M ⧸ U`.
-/

noncomputable section

open Finset

namespace MvPolynomial

variable {B M ι : Type*} [CommRing B] [AddCommGroup M] [Module B M] [Module (MvPolynomial ι B) M]

variable (ι) in
/-- The largest submodule over the polynomials in a submodule over their coefficients. -/
def core (U : Submodule B M) : Submodule (MvPolynomial ι B) M where
  carrier := {m | ∀ r : MvPolynomial ι B, r • m ∈ U}
  add_mem' ha hb r := by rw [smul_add]; exact add_mem (ha r) (hb r)
  zero_mem' r := by rw [smul_zero]; exact zero_mem U
  smul_mem' s m hm r := by rw [smul_smul]; exact hm (r * s)

variable {U : Submodule B M}

theorem core_le {m : M} (hm : m ∈ core ι U) : m ∈ U := by
  simpa using hm 1

/-- Operators that preserve `U` preserve its core. -/
theorem map_mem_core {D : M →+ M} (d : Derivation ℤ (MvPolynomial ι B) (MvPolynomial ι B))
    (hD : ∀ (r : MvPolynomial ι B) m, D (r • m) = d r • m + r • D m) (hDU : ∀ m ∈ U, D m ∈ U)
    {m : M} (hm : m ∈ core ι U) : D m ∈ core ι U := fun r => by
  rw [← sub_eq_iff_eq_add'.2 (hD r m)]
  exact sub_mem (hDU _ (hm r)) (hm (d r))

section Exponential

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The first terms of the exponential series. -/
private def expSum (t : R) (n : ℕ) : R := ∑ k ∈ range n, (k.factorial : ℚ)⁻¹ • t ^ k

private theorem exists_expSum_mul (t : R) (n : ℕ) :
    ∃ g, expSum t n * expSum (-t) n = 1 + g * t ^ n := by
  let π := Ideal.Quotient.mkₐ ℚ (Ideal.span {t ^ n})
  have h0 : π t ^ n = 0 := by
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
  have h1 (x : R) (hx : π x ^ n = 0) : π (expSum x n) = IsNilpotent.exp (π x) := by
    rw [IsNilpotent.exp_eq_sum hx, expSum, map_sum]
    simp only [map_smul, map_pow]
  have h2 : π (expSum t n * expSum (-t) n - 1) = 0 := by
    rw [map_sub, map_mul, h1 t h0, h1 (-t) (by rw [map_neg, neg_pow, h0, mul_zero]), map_neg,
      IsNilpotent.exp_mul_exp_neg_self ⟨n, h0⟩, map_one, sub_self]
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq_zero_iff_mem.1 h2)
  exact ⟨g, by rw [hg, add_sub_cancel]⟩

variable [Algebra ℚ B]

private theorem derivation_expSum (d : Derivation ℤ (MvPolynomial ι B) (MvPolynomial ι B))
    (t : MvPolynomial ι B) (n : ℕ) : d (expSum t (n + 1)) = expSum t n * d t := by
  rw [expSum, sum_range_succ', map_add, map_sum, expSum, sum_mul]
  have h1 (k : ℕ) : d (((k + 1).factorial : ℚ)⁻¹ • t ^ (k + 1)) =
      (k.factorial : ℚ)⁻¹ • t ^ k * d t := by
    have h2 : ((k + 1).factorial : ℚ)⁻¹ * (k + 1 : ℕ) = (k.factorial : ℚ)⁻¹ := by
      rw [Nat.factorial_succ, Nat.cast_mul]
      field_simp
    rw [map_rat_smul, Derivation.leibniz_pow, Nat.add_sub_cancel, ← Nat.cast_smul_eq_nsmul ℚ,
      smul_smul, h2, smul_mul_assoc, smul_eq_mul]
  simp [h1]

variable {t : MvPolynomial ι B} {m : M} {n k : ℕ}

/-- Rational multiples of powers preserve the core. -/
private theorem smul_pow_smul_mem (q : ℚ) (h : t ^ n • m ∈ core ι U) (hk : n ≤ k) :
    (q • t ^ k) • m ∈ core ι U := by
  rw [Algebra.smul_def, ← Nat.sub_add_cancel hk, pow_add, mul_smul, mul_smul]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ h)

/-- The sums of the exponential series become constant modulo the core. -/
private theorem expSum_smul_sub_mem (h : t ^ n • m ∈ core ι U) (hk : n ≤ k) :
    expSum t k • m - expSum t n • m ∈ core ι U := by
  induction k, hk using Nat.le_induction with
  | base => rw [sub_self]; exact zero_mem _
  | succ k hk ih =>
    rw [expSum, sum_range_succ, add_smul, add_sub_right_comm]
    exact add_mem ih (smul_pow_smul_mem _ h hk)

/-- Connections after multiplication by an exponential. -/
private theorem expSum_smul_sub_apply_mem {D : M →+ M}
    (d : Derivation ℤ (MvPolynomial ι B) (MvPolynomial ι B))
    (hD : ∀ (r : MvPolynomial ι B) m, D (r • m) = d r • m + r • D m) (h : t ^ n • m ∈ core ι U) :
    expSum t (n + 1) • (D m + d t • m) - D (expSum t (n + 1) • m) ∈ core ι U := by
  have h1 : expSum t (n + 1) • (D m + d t • m) - D (expSum t (n + 1) • m) =
      d t • ((n.factorial : ℚ)⁻¹ • t ^ n) • m := by
    have h2 : expSum t (n + 1) = expSum t n + (n.factorial : ℚ)⁻¹ • t ^ n := sum_range_succ _ n
    have h3 := derivation_expSum d t n
    rw [hD, h3, h2]
    module
  rw [h1]
  exact Submodule.smul_mem _ _ (smul_pow_smul_mem _ h le_rfl)

end Exponential

variable [IsScalarTower B (MvPolynomial ι B) M]

/-- The quotient by the core is supported on the zero section. -/
theorem exists_pow_smul_mem_core [Fintype ι] [Algebra ℚ B] {δ : ι → M →+ M}
    (hδ : ∀ i (r : MvPolynomial ι B) m, δ i (r • m) = pderiv i r • m + r • δ i m)
    {w : ι → ℕ} (hw : ∀ i, 0 < w i)
    (hE : AddSubgroup.closure {m : M | ∃ μ : ℚ, ∑ i, w i • (X i : MvPolynomial ι B) • δ i m =
      algebraMap ℚ B μ • m} = ⊤) (hU : ∀ i m, δ i m ∈ U) (m : M) :
    ∃ n : ℕ, ∀ a ∈ idealOfVars ι B ^ n, a • m ∈ core ι U := by
  -- eigenvectors with large eigenvalues are derivatives
  have h1 (m : M) (μ : ℚ) (hμ : 0 < μ + ∑ i, w i) (hm : ∑ i, w i • (X i : MvPolynomial ι B) •
      δ i m = algebraMap ℚ B μ • m) : m ∈ U := by
    have h2 : algebraMap ℚ B (μ + ∑ i, w i) • m =
        ∑ i, w i • δ i ((X i : MvPolynomial ι B) • m) := by
      simp only [hδ, pderiv_X_self, one_smul, smul_add, sum_add_distrib, hm, map_add, add_smul,
        map_sum, map_natCast, Nat.cast_sum, sum_smul, Nat.cast_smul_eq_nsmul, add_comm]
    have h3 : algebraMap ℚ B (μ + ∑ i, w i)⁻¹ • algebraMap ℚ B (μ + ∑ i, w i) • m = m := by
      rw [smul_smul, ← map_mul, inv_mul_cancel₀ hμ.ne', map_one, one_smul]
    rw [← h3, h2]
    exact U.smul_mem _ (sum_mem fun i _ => nsmul_mem (hU i _) _)
  -- monomials shift the eigenvalues
  have h2 (m : M) (μ : ℚ) (hm : ∑ i, w i • (X i : MvPolynomial ι B) • δ i m = algebraMap ℚ B μ • m)
      (a : ι →₀ ℕ) (ha : -μ < a.degree) : monomial a (1 : B) • m ∈ U := by
    have h3 : a.degree ≤ ∑ i, w i * a i := by
      rw [Finsupp.degree_eq_sum]
      exact sum_le_sum fun i _ => Nat.le_mul_of_pos_left _ (hw i)
    have h4 (i : ι) : w i • (X i : MvPolynomial ι B) • δ i (monomial a (1 : B) • m) =
        (w i * a i) • monomial a (1 : B) • m +
          monomial a (1 : B) • w i • (X i : MvPolynomial ι B) • δ i m := by
      rw [hδ, smul_add, smul_smul, X_mul_pderiv_monomial, smul_add, smul_assoc, ← mul_smul,
        smul_comm (X i), smul_comm (w i) (monomial a (1 : B))]
    refine h1 _ (μ + (∑ i, w i * a i : ℕ)) ?_ ?_
    · have h5 : (a.degree : ℚ) ≤ (∑ i, w i * a i : ℕ) := Nat.cast_le.2 h3
      linarith [Nat.cast_nonneg (α := ℚ) (∑ i, w i)]
    · simp only [h4, sum_add_distrib, ← smul_sum, hm, map_add, map_natCast, add_smul,
        Nat.cast_smul_eq_nsmul, ← sum_smul]
      rw [add_comm, smul_comm (monomial a (1 : B)) (algebraMap ℚ B μ)]
  have h3 : m ∈ AddSubgroup.closure {m : M | ∃ μ : ℚ, ∑ i, w i • (X i : MvPolynomial ι B) • δ i m =
      algebraMap ℚ B μ • m} := hE ▸ AddSubgroup.mem_top m
  induction h3 using AddSubgroup.closure_induction with
  | mem m hm =>
    obtain ⟨μ, hm⟩ := hm
    obtain ⟨n, hn⟩ := exists_nat_gt (-μ)
    refine ⟨n, fun a ha r => ?_⟩
    have h3 : r * a ∈ idealOfVars ι B ^ n := Ideal.mul_mem_left _ r ha
    rw [smul_smul, (r * a).as_sum, sum_smul]
    refine sum_mem fun s hs => ?_
    have h4 : -μ < s.degree := hn.trans_le (by
      exact_mod_cast (mem_pow_idealOfVars_iff n _).1 h3 s hs)
    rw [← mul_one (coeff s (r * a)), ← smul_eq_mul, ← smul_monomial, smul_assoc]
    exact U.smul_mem _ (h2 m μ hm s h4)
  | zero => exact ⟨0, fun a _ => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨n, hn⟩ := hx
    obtain ⟨k, hk⟩ := hy
    refine ⟨max n k, fun a ha => ?_⟩
    rw [smul_add]
    exact add_mem (hn a (Ideal.pow_le_pow_right (le_max_left n k) ha))
      (hk a (Ideal.pow_le_pow_right (le_max_right n k) ha))
  | neg x _ hx =>
    obtain ⟨n, hn⟩ := hx
    exact ⟨n, fun a ha => by simpa using hn a ha⟩

/-- On elements that are killed by the coordinates a polynomial acts by its constant coefficient. -/
private theorem smul_eq_constantCoeff_smul {m : M} (hm : ∀ a ∈ idealOfVars ι B, a • m = 0)
    (r : MvPolynomial ι B) : r • m = constantCoeff r • m := by
  have h1 : r - C (constantCoeff r) ∈ idealOfVars ι B := by
    rw [← pow_one (idealOfVars ι B), mem_pow_idealOfVars_iff']
    intro x hx
    obtain rfl : x = 0 := (Finsupp.degree_eq_zero_iff x).1 (Nat.lt_one_iff.1 hx)
    simp [constantCoeff_eq]
  have h2 := hm _ h1
  rwa [sub_smul, ← algebraMap_eq, algebraMap_smul, sub_eq_zero] at h2

/-- If the coordinates take an element of `U` to the core, it is in the core. -/
private theorem mem_core_of_forall {m : M} (hm : m ∈ U)
    (h : ∀ a ∈ idealOfVars ι B, a • m ∈ core ι U) : m ∈ core ι U := fun r => by
  have h1 := smul_eq_constantCoeff_smul (m := (core ι U).mkQ m)
    (fun a ha => (Submodule.Quotient.mk_eq_zero _).2 (h a ha)) r
  have h2 : r • m - constantCoeff r • m ∈ core ι U := (Submodule.Quotient.eq _).1 h1
  simpa using add_mem (core_le h2) (U.smul_mem (constantCoeff r) hm)

/-- The elements of the quotient by the core that are killed by the coordinates embed into
`M ⧸ U`. -/
theorem exists_torsion_injective {κ : Type*} (χ : M ⧸ U →ₗ[B] κ →₀ B)
    (hχ : Function.Injective χ) :
    ∃ ψ : Submodule.torsionBySet (MvPolynomial ι B) (M ⧸ core ι U) (idealOfVars ι B)
        →ₗ[MvPolynomial ι B] κ →₀ MvPolynomial ι B ⧸ idealOfVars ι B, Function.Injective ψ := by
  let g : M ⧸ core ι U →ₗ[B] M ⧸ U :=
    (Submodule.mapQ ((core ι U).restrictScalars B) U LinearMap.id fun m hm => core_le hm) ∘ₗ
      (Submodule.Quotient.restrictScalarsEquiv B (core ι U)).symm.toLinearMap
  have hg (m : M) : g (Submodule.Quotient.mk m) = Submodule.Quotient.mk m := rfl
  let j : (κ →₀ B) →ₗ[B] κ →₀ MvPolynomial ι B ⧸ idealOfVars ι B :=
    Finsupp.mapRange.linearMap (Algebra.linearMap B _)
  have hj : Function.Injective j := by
    refine Finsupp.mapRange_injective _ (map_zero _)
      ((injective_iff_map_eq_zero (Algebra.linearMap B _)).2 fun b hb => ?_)
    have h1 : C b ∈ idealOfVars ι B ^ 1 := by
      rw [pow_one]
      exact Ideal.Quotient.eq_zero_iff_mem.1 hb
    simpa using (C_mem_pow_idealOfVars_iff 1 b).1 h1
  refine ⟨{
    toFun := fun t => j (χ (g t))
    map_add' := fun t u => by simp
    map_smul' := fun r t => ?_ }, (injective_iff_map_eq_zero _).2 ?_⟩
  · have h1 : (r • t : M ⧸ core ι U) = constantCoeff r • (t : M ⧸ core ι U) :=
      smul_eq_constantCoeff_smul (fun a ha => (Submodule.mem_torsionBySet_iff _ _).1 t.2 ⟨a, ha⟩) r
    have h2 (x : κ →₀ MvPolynomial ι B ⧸ idealOfVars ι B) : r • x = constantCoeff r • x := by
      refine smul_eq_constantCoeff_smul (fun a ha => Finsupp.ext fun k => ?_) r
      obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (x k)
      rw [Finsupp.smul_apply, ← hs]
      exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_right s _ ha)
    rw [Submodule.coe_smul, h1, map_smul, map_smul, map_smul, RingHom.id_apply, h2]
  · rintro ⟨t, ht⟩ h
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ t
    have h1 : g (Submodule.Quotient.mk m) = 0 := hχ (hj (by simpa using h))
    rw [hg, Submodule.Quotient.mk_eq_zero] at h1
    refine Subtype.ext ((Submodule.Quotient.mk_eq_zero _).2 (mem_core_of_forall h1 fun a ha => ?_))
    exact (Submodule.Quotient.mk_eq_zero _).1 ((Submodule.mem_torsionBySet_iff _ _).1 ht ⟨a, ha⟩)

/-- Multiplication by an exponential, followed by the value in `M ⧸ U`. -/
private theorem exists_expSum_eq [Algebra ℚ B] {t : MvPolynomial ι B}
    (ht : ∀ m : M, ∃ n, t ^ n • m ∈ core ι U) :
    ∃ φ : M →ₗ[B] M ⧸ U, ∀ m n, t ^ n • m ∈ core ι U → φ m = U.mkQ (expSum t n • m) := by
  choose N hN using ht
  have h1 (m : M) {n k : ℕ} (h : t ^ n • m ∈ core ι U) (hk : n ≤ k) :
      U.mkQ (expSum t k • m) = U.mkQ (expSum t n • m) :=
    (Submodule.Quotient.eq U).2 (core_le (expSum_smul_sub_mem h hk))
  have h2 (m : M) (n : ℕ) (h : t ^ n • m ∈ core ι U) :
      U.mkQ (expSum t (N m) • m) = U.mkQ (expSum t n • m) := by
    rw [← h1 m (hN m) (le_max_left _ n), ← h1 m h (le_max_right (N m) n)]
  refine ⟨{
    toFun := fun m => U.mkQ (expSum t (N m) • m)
    map_add' := fun x y => ?_
    map_smul' := fun b x => ?_ }, h2⟩
  · have h3 : N x ≤ N (x + y) + N x + N y := by omega
    have h4 : N y ≤ N (x + y) + N x + N y := by omega
    have h5 : N (x + y) ≤ N (x + y) + N x + N y := by omega
    rw [← h1 _ (hN _) h3, ← h1 _ (hN _) h4, ← h1 _ (hN _) h5, smul_add, map_add]
  · have h3 : t ^ N x • b • x ∈ core ι U := by
      rw [smul_comm]
      exact Submodule.smul_of_tower_mem _ b (hN x)
    rw [h2 _ _ h3, smul_comm, map_smul, RingHom.id_apply]

/-- Modulo the core, the elements of `U` are sums of derivatives. -/
private theorem exists_add_sum_mem_core [Fintype ι] [Algebra ℚ B] {δ : ι → M →+ M}
    (hδ : ∀ i (r : MvPolynomial ι B) m, δ i (r • m) = pderiv i r • m + r • δ i m)
    (hU : ∀ i m, δ i m ∈ U) (n : ℕ) {v : M} (hv : v ∈ U)
    (h : ∀ a ∈ idealOfVars ι B ^ (n + 1), a • v ∈ core ι U) :
    ∃ b : ι → M, v + ∑ i, δ i (b i) ∈ core ι U := by
  induction n generalizing v with
  | zero => exact ⟨0, by simpa using mem_core_of_forall hv (by simpa using h)⟩
  | succ n ih =>
    have h1 : ∀ a ∈ idealOfVars ι B ^ (n + 1),
        a • ((n + 1) • v + ∑ i, δ i ((X i : MvPolynomial ι B) • v)) ∈ core ι U := by
      intro a ha
      rw [pow_idealOfVars_eq_span] at ha
      induction ha using Submodule.span_induction with
      | mem a ha =>
        obtain ⟨x, hx, rfl⟩ := ha
        have h2 (i : ι) : monomial x (1 : B) • δ i ((X i : MvPolynomial ι B) • v) =
            δ i ((monomial x (1 : B) * X i) • v) - x i • monomial x (1 : B) • v := by
          rw [mul_smul, hδ i (monomial x 1), smul_smul, mul_comm _ (X i), X_mul_pderiv_monomial,
            smul_assoc, add_sub_cancel_left]
        have h3 : ∑ i, x i = n + 1 := by rw [← Finsupp.degree_eq_sum]; exact hx
        rw [smul_add, smul_sum, sum_congr rfl fun i _ => h2 i, sum_sub_distrib, ← sum_smul, h3,
          smul_comm, add_sub_cancel]
        refine sum_mem fun i _ => map_mem_core ((pderiv i).restrictScalars ℤ) (hδ i)
          (fun m _ => hU i m) (h _ ?_)
        rw [pow_succ, pow_idealOfVars_eq_span]
        exact Ideal.mul_mem_mul (Ideal.subset_span ⟨x, hx, rfl⟩) (Ideal.subset_span ⟨i, rfl⟩)
      | zero => simp
      | add a b _ _ ha hb => rw [add_smul]; exact add_mem ha hb
      | smul r a _ ha => rw [smul_eq_mul, mul_smul]; exact Submodule.smul_mem _ _ ha
    obtain ⟨b, hb⟩ := ih (v := (n + 1) • v + ∑ i, δ i ((X i : MvPolynomial ι B) • v))
      (add_mem (nsmul_mem hv _) (sum_mem fun i _ => hU i _)) h1
    let q : MvPolynomial ι B := C (algebraMap ℚ B (n + 1 : ℕ)⁻¹)
    have h2 : q • (n + 1) • v = v := by
      rw [← Nat.cast_smul_eq_nsmul (MvPolynomial ι B), smul_smul, ← map_natCast C,
        ← map_natCast (algebraMap ℚ B), ← map_mul, ← map_mul, inv_mul_cancel₀ (by positivity),
        map_one, map_one, one_smul]
    have h3 (i : ι) (m : M) : δ i (q • m) = q • δ i m := by rw [hδ, pderiv_C, zero_smul, zero_add]
    refine ⟨fun i => q • ((X i : MvPolynomial ι B) • v + b i), ?_⟩
    have h4 := Submodule.smul_mem _ q hb
    rw [smul_add, smul_add, h2, add_assoc, ← smul_add, ← sum_add_distrib, smul_sum] at h4
    simpa only [h3, map_add] using h4

/-- Multiplication by `exp (-f)`, `f = ∑ cᵢ xᵢ`, followed by the value in `M ⧸ U`. -/
theorem exists_expValue [Fintype ι] [Algebra ℚ B] {δ : ι → M →+ M}
    (hδ : ∀ i (r : MvPolynomial ι B) m, δ i (r • m) = pderiv i r • m + r • δ i m)
    (hU : ∀ i m, δ i m ∈ U)
    (hK : ∀ m : M, ∃ n : ℕ, ∀ a ∈ idealOfVars ι B ^ n, a • m ∈ core ι U) (c : ι → B) :
    ∃ φ : M →ₗ[B] M ⧸ U, (∀ m, ∃ N : ℕ, ∀ n ≥ N, φ m = U.mkQ
        ((∑ l ∈ range n, (l.factorial : ℚ)⁻¹ • (-∑ i, C (c i) * X i) ^ l : MvPolynomial ι B) • m)) ∧
      Function.Surjective φ ∧ (∀ i m, φ (δ i m - c i • m) = 0) ∧
      (∀ (D : M →+ M) (d : Derivation ℤ (MvPolynomial ι B) (MvPolynomial ι B)),
        (∀ (r : MvPolynomial ι B) m, D (r • m) = d r • m + r • D m) → (∀ m ∈ U, D m ∈ U) →
        ∀ m u, φ m = U.mkQ u → φ (D m - d (∑ i, C (c i) * X i) • m) = U.mkQ (D u)) ∧
      ∀ (p : Ideal B) m, φ m ∈ p • (⊤ : Submodule B (M ⧸ U)) →
        ∃ a : ι → M, m + ∑ i, (δ i (a i) - c i • a i) ∈
          (core ι U).restrictScalars B ⊔ p • (⊤ : Submodule B M) := by
  set f : MvPolynomial ι B := ∑ i, C (c i) * X i with hf
  have hfI : f ∈ idealOfVars ι B :=
    sum_mem fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
  have hfi (i : ι) : pderiv i f = C (c i) := by
    classical simp [hf, pderiv_X, Pi.single_apply]
  -- large powers of `f` take elements to the core
  have h1 (m : M) : ∃ n, ∀ k ≥ n, f ^ k • m ∈ core ι U ∧ (-f) ^ k • m ∈ core ι U := by
    obtain ⟨n, hn⟩ := hK m
    exact ⟨n, fun k hk => ⟨hn _ (Ideal.pow_le_pow_right hk (Ideal.pow_mem_pow hfI k)),
      hn _ (Ideal.pow_le_pow_right hk (Ideal.pow_mem_pow (neg_mem hfI) k))⟩⟩
  obtain ⟨φ, hφ⟩ := exists_expSum_eq (t := -f) fun m => (h1 m).imp fun n hn => (hn n le_rfl).2
  have h2 (D : M →+ M) (d : Derivation ℤ (MvPolynomial ι B) (MvPolynomial ι B))
      (hD : ∀ (r : MvPolynomial ι B) m, D (r • m) = d r • m + r • D m) (hDU : ∀ m ∈ U, D m ∈ U)
      (m u : M) (hu : φ m = U.mkQ u) : φ (D m - d f • m) = U.mkQ (D u) := by
    obtain ⟨n, hn⟩ := h1 m
    obtain ⟨k, hk⟩ := h1 (D m - d f • m)
    have h3 := expSum_smul_sub_apply_mem d hD (hn (n + k) (by omega)).2
    rw [map_neg, neg_smul, ← sub_eq_add_neg] at h3
    rw [hφ m (n + k + 1) (hn _ (by omega)).2] at hu
    have h4 := hDU _ ((Submodule.Quotient.eq U).1 hu)
    rw [hφ _ (n + k + 1) (hk _ (by omega)).2]
    refine (Submodule.Quotient.eq U).2 ?_
    simpa using add_mem (core_le h3) h4
  refine ⟨φ, fun m => (h1 m).imp fun N hN n hn => hφ m n (hN n hn).2, fun v => ?_,
    fun i m => ?_, h2, fun p m hm => ?_⟩
  · obtain ⟨v, rfl⟩ := U.mkQ_surjective v
    obtain ⟨n, hn⟩ := h1 v
    obtain ⟨g, hg⟩ := exists_expSum_mul f n
    refine ⟨expSum f n • v, ?_⟩
    rw [hφ _ n (by rw [smul_comm]; exact Submodule.smul_mem _ _ (hn n le_rfl).2), smul_smul,
      mul_comm, hg]
    refine (Submodule.Quotient.eq U).2 (core_le (ι := ι) ?_)
    rw [add_smul, one_smul, add_sub_cancel_left, mul_smul]
    exact Submodule.smul_mem _ _ (hn n le_rfl).1
  · obtain ⟨u, hu⟩ := U.mkQ_surjective (φ m)
    have h3 := h2 (δ i) ((pderiv i).restrictScalars ℤ) (hδ i) (fun m _ => hU i m) m u hu.symm
    rw [Derivation.restrictScalars_apply, hfi, ← algebraMap_eq, algebraMap_smul] at h3
    rw [h3]
    exact (Submodule.Quotient.mk_eq_zero U).2 (hU i u)
  · obtain ⟨n, hn⟩ := h1 m
    rw [hφ m n (hn n le_rfl).2, ← U.range_mkQ, ← Submodule.map_top, ← Submodule.map_smul''] at hm
    obtain ⟨q, hq, hqm⟩ := hm
    have h3 := (Submodule.Quotient.eq U).1 hqm.symm
    obtain ⟨l, hl⟩ := hK (expSum (-f) n • m - q)
    obtain ⟨b, hb⟩ := exists_add_sum_mem_core hδ hU l h3 fun a ha =>
      hl a (Ideal.pow_le_pow_right l.le_succ ha)
    choose N hN using fun i => h1 (b i)
    have hk (i : ι) : N i ≤ n + ∑ i, N i :=
      (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)).trans (Nat.le_add_left _ n)
    set k := n + ∑ i, N i with hkn
    set e := expSum f (k + 1)
    have h4 (i : ι) : e • (δ i (b i) + c i • b i) - δ i (e • b i) ∈ core ι U := by
      have h5 := expSum_smul_sub_apply_mem ((pderiv i).restrictScalars ℤ) (hδ i) (hN i k (hk i)).1
      rwa [Derivation.restrictScalars_apply, hfi, ← algebraMap_eq, algebraMap_smul] at h5
    have h5 : m - e • expSum (-f) n • m ∈ core ι U := by
      obtain ⟨g, hg⟩ := exists_expSum_mul f (k + 1)
      have h6 := Submodule.smul_mem _ e
        (expSum_smul_sub_mem (hn n le_rfl).2 (show n ≤ k + 1 by omega))
      have h7 := Submodule.smul_mem _ g (hn (k + 1) (by omega)).1
      rw [smul_sub, smul_smul, hg, add_smul, one_smul, mul_smul] at h6
      convert sub_mem h6 h7 using 1
      abel
    have h6 : e • q ∈ p • (⊤ : Submodule B M) :=
      Submodule.smul_top_le_comap_smul_top p (Algebra.lsmul B B M e) hq
    refine ⟨fun i => e • b i, ?_⟩
    have h7 := sub_mem (add_mem h5 (Submodule.smul_mem _ e hb))
      (sum_mem fun i (_ : i ∈ univ) => h4 i)
    convert Submodule.add_mem_sup (S := (core ι U).restrictScalars B) h7 h6 using 1
    simp only [smul_add, smul_sub, smul_sum, sum_sub_distrib, sum_add_distrib, smul_comm e (c _)]
    abel

end MvPolynomial

end
