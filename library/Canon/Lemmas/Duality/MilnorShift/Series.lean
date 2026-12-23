/-
Inverting a Laurent polynomial in the shift on cochains with support bounded below.
-/
import Canon.Lemmas.Duality.MilnorShift.Shift
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Geometric series in the shift

On the cochains with support bounded below, an operator that moves supports up by at least one
step can be summed as a geometric series: the sum is finite on every singular simplex, since a
simplex lies below some height.  Hence `1 - E` is bijective on these cochains for every such
operator `E` that is local in the height.  Over a field, a non-zero finite combination of powers
of the shift is a unit times a power of the shift times such a `1 - E`; so a cochain with
support bounded below which is killed, up to a coboundary, by a non-zero Laurent polynomial in
the shift is itself a coboundary.  By reversal the same holds for supports bounded above.

## Main statements

* `ShiftData.exists_sub_eq_of_mem_above`, `ShiftData.eq_zero_of_sub_eq_zero_of_mem_above`:
  surjectivity and injectivity of `1 - E` on cochains with support bounded below.
* `ShiftData.exists_eq_coboundary_of_act_eq_coboundary_above`,
  `ShiftData.eq_zero_of_act_eq_zero_above`: torsion classes with support bounded below vanish.
* `ShiftData.exists_eq_coboundary_of_act_eq_coboundary_below`,
  `ShiftData.eq_zero_of_act_eq_zero_below`: the same for supports bounded above.
-/

universe u v w

open CategoryTheory Simplicial Opposite

namespace AlgebraicTopology.MilnorShift

namespace ShiftData

variable {X : Type u} [TopologicalSpace X] (D : ShiftData X)
  {R : Type w} [CommRing R] {A : Type v} [AddCommGroup A] [Module R A]

/-! ### Operators that raise supports -/

/-- The singular simplex `σ` lies at height at most `d`. -/
def IsBelow {n : ℕ} (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) (d : ℝ) : Prop :=
  ∀ x ∈ simplexRange σ, D.height x ≤ d

/-- A cochain supported at height at least `m` vanishes on the simplices that lie at height
less than `m`. -/
theorem eq_zero_of_supportedIn_upper_of_isBelow {n : ℕ} {φ : singularCochain X A n} {S : Set X}
    {m : ℝ} (h : SupportedIn φ (D.upper S m)) {σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌}
    {d : ℝ} (hσ : D.IsBelow σ d) (hd : d < m) : φ σ = 0 := by
  refine h σ (Set.disjoint_left.2 fun x hx hx' => ?_)
  have h1 := hσ x hx
  have h2 : m ≤ D.height x := hx'.2
  linarith

/-- The operator `E` on cochains **raises supports**: a cochain supported in the part of a
support above `m` goes to a cochain supported in the part above `m + 1`. -/
def Raises {n : ℕ} (E : singularCochain X A n →ₗ[R] singularCochain X A n) : Prop :=
  ∀ S ∈ D.supports, ∀ (m : ℝ) (φ : singularCochain X A n),
    SupportedIn φ (D.upper S m) → SupportedIn (E φ) (D.upper S (m + 1))

/-- The operator `E` on cochains is **local in the height**: if a cochain vanishes on all the
simplices that lie at height at most `d`, so does its image. -/
def IsLocal {n : ℕ} (E : singularCochain X A n →ₗ[R] singularCochain X A n) : Prop :=
  ∀ (d : ℝ) (φ : singularCochain X A n), (∀ σ, D.IsBelow σ d → φ σ = 0) →
    ∀ σ, D.IsBelow σ d → E φ σ = 0

variable {D}

/-- The powers of an operator that raises supports raise supports by the exponent. -/
theorem Raises.pow {n : ℕ} {E : singularCochain X A n →ₗ[R] singularCochain X A n}
    (hE : D.Raises E) {S : Set X} (hS : S ∈ D.supports) {m : ℝ} {φ : singularCochain X A n}
    (h : SupportedIn φ (D.upper S m)) (k : ℕ) :
    SupportedIn ((E ^ k) φ) (D.upper S (m + k)) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply]
    have := hE S hS _ _ ih
    push_cast
    rwa [add_assoc] at this

/-- **Injectivity of `1 - E`.**  If `E` raises supports, a cochain `φ` with support bounded
below and `φ - E φ = 0` vanishes. -/
theorem eq_zero_of_sub_eq_zero_of_mem_above {n : ℕ}
    {E : singularCochain X A n →ₗ[R] singularCochain X A n} (hE : D.Raises E)
    {φ : singularCochain X A n} (h : φ ∈ D.above R A n) (h0 : φ - E φ = 0) : φ = 0 := by
  obtain ⟨S, hS, m, hφ⟩ := h
  have hfix : E φ = φ := (sub_eq_zero.1 h0).symm
  have hpow : ∀ k : ℕ, (E ^ k) φ = φ := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ, Module.End.mul_apply, hfix, ih]
  funext σ
  obtain ⟨d, hd⟩ := D.exists_forall_height_le σ
  obtain ⟨k, hk⟩ := exists_nat_gt (d - m)
  have h1 := hE.pow hS hφ k
  rw [hpow] at h1
  exact D.eq_zero_of_supportedIn_upper_of_isBelow h1 hd (by linarith)

/-- **Surjectivity of `1 - E`: the geometric series.**  If `E` raises supports and is local in
the height, every cochain `φ` with support bounded below is `ψ - E ψ` for a cochain `ψ` with
support bounded below, the sum of the cochains `E ^ k φ`, which is finite on every simplex. -/
theorem exists_sub_eq_of_mem_above {n : ℕ}
    {E : singularCochain X A n →ₗ[R] singularCochain X A n} (hE : D.Raises E)
    (hloc : D.IsLocal E) {φ : singularCochain X A n} (h : φ ∈ D.above R A n) :
    ∃ ψ ∈ D.above R A n, ψ - E ψ = φ := by
  classical
  obtain ⟨S, hS, m, hφ⟩ := h
  -- a height above each simplex, and the number of terms needed on it
  choose d hd using fun σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌ => D.exists_forall_height_le σ
  choose N hN using fun σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌ => exists_nat_gt (d σ - m)
  -- the partial sums
  set P : ℕ → singularCochain X A n := fun K => ∑ k ∈ Finset.range K, (E ^ k) φ with hP
  -- terms of high order vanish on a simplex below a given height
  have hvan : ∀ (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) (e : ℝ), D.IsBelow σ e →
      ∀ k : ℕ, e - m < k → (E ^ k) φ σ = 0 := fun σ e he k hk =>
    D.eq_zero_of_supportedIn_upper_of_isBelow (hE.pow hS hφ k) he (by linarith)
  -- the partial sums are stationary on a simplex below a given height
  have hstat : ∀ (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) (e : ℝ), D.IsBelow σ e →
      ∀ K K' : ℕ, e - m < K → K ≤ K' → P K σ = P K' σ := by
    intro σ e he K K' hK hKK'
    rw [hP]
    simp only [Finset.sum_apply]
    refine Finset.sum_subset (Finset.range_subset_range.2 hKK') fun k _ hk => ?_
    rw [Finset.mem_range, not_lt] at hk
    exact hvan σ e he k (lt_of_lt_of_le hK (by exact_mod_cast hk))
  set ψ : singularCochain X A n := fun σ => P (N σ) σ with hψ
  -- on a simplex below `e` the sum agrees with every long enough partial sum
  have hψP : ∀ (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) (e : ℝ), D.IsBelow σ e →
      ∀ K : ℕ, e - m < K → ψ σ = P K σ := by
    intro σ e he K hK
    change P (N σ) σ = P K σ
    rw [hstat σ (d σ) (hd σ) (N σ) (max (N σ) K) (hN σ) (le_max_left _ _),
      hstat σ e he K (max (N σ) K) hK (le_max_right _ _)]
  refine ⟨ψ, ⟨S, hS, m, ?_⟩, ?_⟩
  · intro σ hσ
    change P (N σ) σ = 0
    rw [hP]
    simp only [Finset.sum_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    refine (hE.pow hS hφ k) σ (hσ.mono_right (D.upper_mono subset_rfl ?_))
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  · funext σ
    set K := N σ with hK
    have hloc' : E (ψ - P K) σ = 0 := by
      refine hloc (d σ) (ψ - P K) (fun σ' hσ' => ?_) σ (hd σ)
      rw [Pi.sub_apply, hψP σ' (d σ) hσ' K (hN σ), sub_self]
    have hEψ : E ψ σ = E (P K) σ := by
      have h1 : E ψ = E (ψ - P K) + E (P K) := by rw [← map_add, sub_add_cancel]
      rw [h1, Pi.add_apply, hloc', zero_add]
    have htel : P K - E (P K) = φ - (E ^ K) φ := by
      rw [hP]
      simp only [map_sum]
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ k : ℕ, (E ^ k) φ - E ((E ^ k) φ) = (E ^ k) φ - (E ^ (k + 1)) φ := by
        intro k
        rw [pow_succ', Module.End.mul_apply]
      simp only [hterm]
      rw [Finset.sum_range_sub']
      rfl
    have h2 : (ψ - E ψ) σ = (P K - E (P K)) σ := by
      rw [Pi.sub_apply, Pi.sub_apply, hEψ]
    rw [h2, htel, Pi.sub_apply, hvan σ (d σ) (hd σ) K (hN σ), sub_zero]

variable (D)

/-! ### Non-negative powers of the shift -/

/-- The non-negative powers of the shift are local in the height. -/
theorem isBelow_shiftPow_eq_zero {n : ℕ} {i : ℤ} (hi : 0 ≤ i) {d : ℝ}
    {φ : singularCochain X A n} (h : ∀ σ, D.IsBelow σ d → φ σ = 0)
    {σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌} (hσ : D.IsBelow σ d) :
    D.shiftPow R A i n φ σ = 0 := by
  rw [shiftPow, singularCochainMap_apply]
  refine h _ fun x hx => ?_
  rw [simplexRange_map] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  change D.height ((D.τ ^ (-i)) y) ≤ d
  rw [D.height_zpow]
  have h1 := hσ y hy
  have h2 : ((-i : ℤ) : ℝ) ≤ 0 := by
    push_cast
    have : (0 : ℝ) ≤ i := by exact_mod_cast hi
    linarith
  linarith

variable (R A) in
/-- The combination `∑ i ∈ s, q i • t ^ (i - a)` of powers of the shift, as an operator on
cochains. -/
noncomputable def tail (q : ℤ → R) (s : Finset ℤ) (a : ℤ) (n : ℕ) :
    singularCochain X A n →ₗ[R] singularCochain X A n :=
  ∑ i ∈ s, q i • D.shiftPow R A (i - a) n

/-- The value of the tail of a finite combination of powers of the shift. -/
theorem tail_apply (q : ℤ → R) (s : Finset ℤ) (a : ℤ) (n : ℕ) (φ : singularCochain X A n) :
    D.tail R A q s a n φ = ∑ i ∈ s, q i • D.shiftPow R A (i - a) n φ := by
  rw [tail, LinearMap.sum_apply]
  rfl

/-- The operators `∑ i ∈ s, q i • t ^ (i - a)` commute with the coboundary. -/
theorem tail_coboundary (q : ℤ → R) (s : Finset ℤ) (a : ℤ) (n : ℕ) (φ : singularCochain X A n) :
    D.tail R A q s a (n + 1) (singularCoboundary R X A n φ) =
      singularCoboundary R X A n (D.tail R A q s a n φ) := by
  rw [tail_apply, tail_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [shiftPow_coboundary, map_smul]

/-- If all the exponents in `s` are greater than `a`, the operator
`∑ i ∈ s, q i • t ^ (i - a)` raises supports. -/
theorem raises_tail (q : ℤ → R) {s : Finset ℤ} {a : ℤ} (hs : ∀ i ∈ s, a < i) (n : ℕ) :
    D.Raises (D.tail R A q s a n) := by
  intro S hS m φ hφ
  rw [tail_apply]
  refine SupportedIn.sum s fun i hi => SupportedIn.smul (q i) ?_
  refine (D.supportedIn_shiftPow_upper (i - a) hS hφ).mono (D.upper_mono subset_rfl ?_)
  have h1 : (1 : ℤ) ≤ i - a := by linarith [hs i hi]
  have h2 : (1 : ℝ) ≤ ((i - a : ℤ) : ℝ) := by exact_mod_cast h1
  linarith

/-- If all the exponents in `s` are greater than `a`, the operator
`∑ i ∈ s, q i • t ^ (i - a)` is local in the height. -/
theorem isLocal_tail (q : ℤ → R) {s : Finset ℤ} {a : ℤ} (hs : ∀ i ∈ s, a < i) (n : ℕ) :
    D.IsLocal (D.tail R A q s a n) := by
  intro d φ hφ σ hσ
  rw [tail_apply, Finset.sum_apply]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [Pi.smul_apply, D.isBelow_shiftPow_eq_zero (by linarith [hs i hi]) hφ hσ, smul_zero]

/-! ### Torsion cochains with support bounded below -/

section Field

variable {𝕜 : Type w} [Field 𝕜] {V : Type v} [AddCommGroup V] [Module 𝕜 V]

/-- A non-zero finite combination `q` of powers of the shift factors, on cochains, as a unit
times a power of the shift times `1 - E`, where `E` raises supports: with `a` the lowest
exponent of `q`, the operator `E = -(q a)⁻¹ • ∑ i ≠ a, q i • t ^ (i - a)` satisfies
`q • φ = q a • t ^ a • (φ - E φ)`. -/
theorem act_eq_smul_shiftPow_sub (q : ℤ →₀ 𝕜) (a : ℤ) (ha : q a ≠ 0) (n : ℕ)
    (φ : singularCochain X V n) :
    D.act 𝕜 V q n φ = q a • D.shiftPow 𝕜 V a n
      (φ - (-(q a)⁻¹ • D.tail 𝕜 V q (q.support.erase a) a n) φ) := by
  have hmem : a ∈ q.support := Finsupp.mem_support_iff.2 ha
  rw [act_apply, Finsupp.sum, ← Finset.add_sum_erase _ _ hmem, LinearMap.smul_apply, tail_apply,
    map_sub, map_smul, map_sum, smul_sub, smul_smul, mul_neg, mul_inv_cancel₀ ha, neg_one_smul,
    sub_neg_eq_add]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, ← shiftPow_add_apply, add_sub_cancel]

/-- **Torsion cochains with support bounded below are coboundaries.**  Over a field, let `q` be
a non-zero finite combination of powers of the shift.  If `φ` has support bounded below and
`q • φ` is the coboundary of a cochain with support bounded below, then `φ` is the coboundary of
a cochain with support bounded below. -/
theorem exists_eq_coboundary_of_act_eq_coboundary_above {q : ℤ →₀ 𝕜} (hq : q ≠ 0) {n : ℕ}
    {φ : singularCochain X V (n + 1)} (hφ : φ ∈ D.above 𝕜 V (n + 1))
    {γ : singularCochain X V n} (hγ : γ ∈ D.above 𝕜 V n)
    (h : D.act 𝕜 V q (n + 1) φ = singularCoboundary 𝕜 X V n γ) :
    ∃ γ' ∈ D.above 𝕜 V n, φ = singularCoboundary 𝕜 X V n γ' := by
  have hne : q.support.Nonempty := Finsupp.support_nonempty_iff.2 hq
  set a := q.support.min' hne with ha
  have hqa : q a ≠ 0 := Finsupp.mem_support_iff.1 (Finset.min'_mem _ hne)
  have hlt : ∀ i ∈ q.support.erase a, a < i := fun i hi =>
    lt_of_le_of_ne (Finset.min'_le _ _ (Finset.mem_of_mem_erase hi))
      (Finset.ne_of_mem_erase hi).symm
  set E : ∀ k, singularCochain X V k →ₗ[𝕜] singularCochain X V k := fun k =>
    -(q a)⁻¹ • D.tail 𝕜 V q (q.support.erase a) a k with hE
  have hraise : ∀ k, D.Raises (E k) := fun k S hS m ψ hψ => by
    have := D.raises_tail (R := 𝕜) (A := V) q hlt k S hS m ψ hψ
    exact this.smul (-(q a)⁻¹)
  have hlocal : ∀ k, D.IsLocal (E k) := fun k d ψ hψ σ hσ => by
    have := D.isLocal_tail (R := 𝕜) (A := V) q hlt k d ψ hψ σ hσ
    change (-(q a)⁻¹ • D.tail 𝕜 V q (q.support.erase a) a k ψ) σ = 0
    rw [Pi.smul_apply, this, smul_zero]
  have hEδ : ∀ ψ : singularCochain X V n,
      E (n + 1) (singularCoboundary 𝕜 X V n ψ) = singularCoboundary 𝕜 X V n (E n ψ) := by
    intro ψ
    change -(q a)⁻¹ • D.tail 𝕜 V q (q.support.erase a) a (n + 1) (singularCoboundary 𝕜 X V n ψ) =
      singularCoboundary 𝕜 X V n (-(q a)⁻¹ • D.tail 𝕜 V q (q.support.erase a) a n ψ)
    rw [tail_coboundary, map_smul]
  -- `φ - E φ` is the coboundary of `γ₁`
  set γ₁ : singularCochain X V n := (q a)⁻¹ • D.shiftPow 𝕜 V (-a) n γ with hγ₁
  have hγ₁mem : γ₁ ∈ D.above 𝕜 V n :=
    Submodule.smul_mem _ _ (D.shiftPow_mem_above (-a) hγ)
  have h1 : φ - E (n + 1) φ = singularCoboundary 𝕜 X V n γ₁ := by
    have h2 := D.act_eq_smul_shiftPow_sub q a hqa (n + 1) φ
    rw [h] at h2
    have h3 : (q a)⁻¹ • D.shiftPow 𝕜 V (-a) (n + 1) (singularCoboundary 𝕜 X V n γ) =
        φ - E (n + 1) φ := by
      rw [h2, map_smul, shiftPow_neg_shiftPow, smul_smul, inv_mul_cancel₀ hqa, one_smul]
    rw [← h3, hγ₁, map_smul, shiftPow_coboundary]
  obtain ⟨γ', hγ', e⟩ := exists_sub_eq_of_mem_above (hraise n) (hlocal n) hγ₁mem
  refine ⟨γ', hγ', ?_⟩
  have hmem : φ - singularCoboundary 𝕜 X V n γ' ∈ D.above 𝕜 V (n + 1) :=
    Submodule.sub_mem _ hφ (D.coboundary_mem_above hγ')
  have h0 : (φ - singularCoboundary 𝕜 X V n γ') -
      E (n + 1) (φ - singularCoboundary 𝕜 X V n γ') = 0 := by
    rw [map_sub, hEδ, sub_sub_sub_comm, h1, ← map_sub, e, sub_self]
  exact sub_eq_zero.1 (eq_zero_of_sub_eq_zero_of_mem_above (hraise (n + 1)) hmem h0)

/-- Over a field, a cochain with support bounded below that is killed by a non-zero finite
combination of powers of the shift vanishes. -/
theorem eq_zero_of_act_eq_zero_above {q : ℤ →₀ 𝕜} (hq : q ≠ 0) {n : ℕ}
    {φ : singularCochain X V n} (hφ : φ ∈ D.above 𝕜 V n) (h : D.act 𝕜 V q n φ = 0) : φ = 0 := by
  have hne : q.support.Nonempty := Finsupp.support_nonempty_iff.2 hq
  set a := q.support.min' hne with ha
  have hqa : q a ≠ 0 := Finsupp.mem_support_iff.1 (Finset.min'_mem _ hne)
  have hlt : ∀ i ∈ q.support.erase a, a < i := fun i hi =>
    lt_of_le_of_ne (Finset.min'_le _ _ (Finset.mem_of_mem_erase hi))
      (Finset.ne_of_mem_erase hi).symm
  have hraise : D.Raises (-(q a)⁻¹ • D.tail 𝕜 V q (q.support.erase a) a n) :=
    fun S hS m ψ hψ => (D.raises_tail (R := 𝕜) (A := V) q hlt n S hS m ψ hψ).smul (-(q a)⁻¹)
  have h2 := D.act_eq_smul_shiftPow_sub q a hqa n φ
  rw [h] at h2
  have h3 : φ - (-(q a)⁻¹ • D.tail 𝕜 V q (q.support.erase a) a n) φ = 0 := by
    have h4 := congrArg (fun ψ => (q a)⁻¹ • D.shiftPow 𝕜 V (-a) n ψ) h2
    simp only [map_zero, smul_zero, map_smul] at h4
    rw [shiftPow_neg_shiftPow, smul_smul, inv_mul_cancel₀ hqa, one_smul] at h4
    exact h4.symm
  exact eq_zero_of_sub_eq_zero_of_mem_above hraise hφ h3

/-- **Torsion cochains with support bounded above are coboundaries.**  Over a field, let `q` be
a non-zero finite combination of powers of the shift.  If `φ` has support bounded above and
`q • φ` is the coboundary of a cochain with support bounded above, then `φ` is the coboundary of
a cochain with support bounded above. -/
theorem exists_eq_coboundary_of_act_eq_coboundary_below {q : ℤ →₀ 𝕜} (hq : q ≠ 0) {n : ℕ}
    {φ : singularCochain X V (n + 1)} (hφ : φ ∈ D.below 𝕜 V (n + 1))
    {γ : singularCochain X V n} (hγ : γ ∈ D.below 𝕜 V n)
    (h : D.act 𝕜 V q (n + 1) φ = singularCoboundary 𝕜 X V n γ) :
    ∃ γ' ∈ D.below 𝕜 V n, φ = singularCoboundary 𝕜 X V n γ' := by
  have hq' : q.mapDomain (fun i => -i) ≠ 0 := by
    intro h0
    exact hq (Finsupp.mapDomain_injective neg_injective (h0.trans Finsupp.mapDomain_zero.symm))
  have hact : D.reverse.act 𝕜 V (q.mapDomain fun i => -i) (n + 1) φ =
      singularCoboundary 𝕜 X V n γ := by
    rw [reverse_act, ← Finsupp.mapDomain_comp]
    have : ((fun i : ℤ => -i) ∘ fun i : ℤ => -i) = id := by
      funext i
      simp
    rw [this, Finsupp.mapDomain_id]
    exact h
  rw [← reverse_above] at hφ hγ ⊢
  exact D.reverse.exists_eq_coboundary_of_act_eq_coboundary_above hq' hφ hγ hact

/-- Over a field, a cochain with support bounded above that is killed by a non-zero finite
combination of powers of the shift vanishes. -/
theorem eq_zero_of_act_eq_zero_below {q : ℤ →₀ 𝕜} (hq : q ≠ 0) {n : ℕ}
    {φ : singularCochain X V n} (hφ : φ ∈ D.below 𝕜 V n) (h : D.act 𝕜 V q n φ = 0) : φ = 0 := by
  have hq' : q.mapDomain (fun i => -i) ≠ 0 := by
    intro h0
    exact hq (Finsupp.mapDomain_injective neg_injective (h0.trans Finsupp.mapDomain_zero.symm))
  have hact : D.reverse.act 𝕜 V (q.mapDomain fun i => -i) n φ = 0 := by
    rw [reverse_act, ← Finsupp.mapDomain_comp]
    have : ((fun i : ℤ => -i) ∘ fun i : ℤ => -i) = id := by
      funext i
      simp
    rw [this, Finsupp.mapDomain_id]
    exact h
  rw [← reverse_above] at hφ
  exact D.reverse.eq_zero_of_act_eq_zero_above hq' hφ hact

end Field

end ShiftData

end AlgebraicTopology.MilnorShift
