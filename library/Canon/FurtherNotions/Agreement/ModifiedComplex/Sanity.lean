/-
Tests for the invariant Υ of a complex.
-/
import Canon.Lemmas.FurtherNotions.Upsilon.SeriesRing
import Canon.FurtherNotions.Agreement.ModifiedComplex
import Mathlib.Tactic.LinearCombination

/-!
# Tests for Υ of a complex

* `substitute_variables`, `differential_monomial`: the variables in place of themselves change
  nothing, and in the `t`-modified complex `U ^ i V ^ j` becomes `v ^ ((2 - t) i + t j)`.
* `differential_single_apply`: that differential lowers the degree by one.
* `mem_nonTorsionDegrees_iff`: the degrees of the non-torsion classes, read at `v = 1`.
* `IsUpsilonOfComplex.unique`: a complex has at most one `Υ`.
* `isUpsilonOfComplex_point_iff`, `isUpsilonOfComplex_rightTrefoil_iff`,
  `isUpsilonOfComplex_leftTrefoil_iff`, `isUpsilonOfComplex_torusKnot_iff`: the values for the
  unknot, the trefoils and the torus knot `T(3, 4)`.
* `isUpsilonOfComplex_staircase_iff`: the value for every staircase.
* `isUpsilonOfComplex_torsion_iff`, `not_isUpsilonOfComplex_acyclic`: torsion classes do not count,
  and without other classes there is no `Υ`.
* `isUpsilonOfComplex_symm`: the exchange of `U` and `V` and of the gradings exchanges the values at
  `t` and `2 - t`.  With the variables alone exchanged the left trefoil has no `Υ`:
  `not_isUpsilonOfComplex_exchanged`.
* `isUpsilonOfComplex_equiv`: other names for the generators change nothing.
-/

noncomputable section

namespace FurtherNotions.UpsilonOfComplexSanity

open IsUpsilonOfComplex FurtherNotions.Upsilon MvPolynomial

open scoped NNReal

variable {G : Type*}

/-- The coefficients of a differential with other elements in place of the variables. -/
theorem substitute_single_apply (δ : Module.End (MvPolynomial (Fin 2) (ZMod 2))
    (G →₀ MvPolynomial (Fin 2) (ZMod 2))) {R : Type*} [CommRing R] [Algebra (ZMod 2) R] (p q : R)
    (x y : G) :
    substitute δ p q (Finsupp.single x 1) y = aeval ![p, q] (δ (Finsupp.single x 1) y) := by
  rw [substitute, Finsupp.linearCombination_single, one_smul, Finsupp.mapRange_apply]

/-- **Powers of `v` in place of the variables.** -/
theorem aeval_powers {R : Type*} [CommRing R] [Algebra (ZMod 2) R] (S : SeriesRing R) {t β : ℝ}
    (ht : t ∈ S.exponents) (ht2 : 2 - t ∈ S.exponents) {p : MvPolynomial (Fin 2) (ZMod 2)}
    (h : ∀ k, p.coeff k ≠ 0 → k 0 * (2 - t) + k 1 * t = β) :
    aeval ![S.v (2 - t), S.v t] p = (aeval ![(1 : ZMod 2), 1] p) • S.v β := by
  have h7 : ∀ {α : ℝ} (_ : α ∈ S.exponents) (i : ℕ), i * α ∈ S.exponents := fun hα i => by
    simpa using nsmul_mem hα i
  rw [aeval_def, aeval_def, eval₂_eq', eval₂_eq', Finset.sum_smul]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Fin.prod_univ_two, Fin.prod_univ_two, ← Algebra.smul_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one]
  rw [S.v_pow ht2, S.v_pow ht, S.v_mul_v (h7 ht2 _) (h7 ht _), h k (mem_support_iff.1 hk)]
  rfl

variable {δ : Module.End (MvPolynomial (Fin 2) (ZMod 2)) (G →₀ MvPolynomial (Fin 2) (ZMod 2))}
  {M : G → ℤ} {A : G → ℚ}

/-- The differential lowers the Maslov grading by one and keeps the Alexander grading, when `U` has
the bidegree `(-2, -1)` and `V` the bidegree `(0, 1)`. -/
def IsBigraded (δ : Module.End (MvPolynomial (Fin 2) (ZMod 2)) (G →₀ MvPolynomial (Fin 2) (ZMod 2)))
    (M : G → ℤ) (A : G → ℚ) : Prop :=
  ∀ x y k, (δ (Finsupp.single x 1) y).coeff k ≠ 0 →
    M y - M x + 1 = 2 * k 0 ∧ A x - A y = k 1 - k 0

/-- **The differential lowers the degree by one.**  Over the long power series its coefficients are
powers of `v` given by the degrees `M - t A`. -/
theorem differential_single_apply (h : IsBigraded δ M A) (t : Set.Icc (0 : ℝ) 2) (x y : G) :
    differential δ t (Finsupp.single x 1) y = substitute δ (1 : ZMod 2) 1 (Finsupp.single x 1) y •
        SeriesRing.longPowerSeries.v ((M y - t * A y) - (M x - t * A x) + 1) ∧
      (substitute δ (1 : ZMod 2) 1 (Finsupp.single x 1) y ≠ 0 →
        0 ≤ (M y - t * A y : ℝ) - (M x - t * A x) + 1) := by
  have key : ∀ k : Fin 2 →₀ ℕ, (δ (Finsupp.single x 1) y).coeff k ≠ 0 →
      (k 0 * (2 - t) + k 1 * t : ℝ) = (M y - t * A y) - (M x - t * A x) + 1 := fun k hk => by
    obtain ⟨h1, h2⟩ := h x y k hk
    have h3 : (M y - M x + 1 : ℝ) = 2 * k 0 := by exact_mod_cast h1
    have h4 : (A x - A y : ℝ) = k 1 - k 0 := by exact_mod_cast h2
    linear_combination -h3 - t * h4
  rw [substitute_single_apply]
  constructor
  · have h1 := aeval_powers SeriesRing.longPowerSeries
      (SeriesRing.mem_exponents_longPowerSeries.2 t.2.1)
      (SeriesRing.mem_exponents_longPowerSeries.2 (sub_nonneg.2 t.2.2)) key
    rw [← h1, differential, substitute_single_apply]
    have h2 := SeriesRing.longPowerSeries_v (.mk t t.2.1)
    have h3 := SeriesRing.longPowerSeries_v (.mk (2 - t) (sub_nonneg.2 t.2.2))
    rw [NNReal.coe_mk] at h2 h3
    rw [h2, h3]
  · intro hne
    rw [aeval_def, eval₂_eq'] at hne
    obtain ⟨k, hk, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    rw [← key k (mem_support_iff.1 hk)]
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 t.2.2))
      (mul_nonneg (Nat.cast_nonneg _) t.2.1)

/-- **The value at `v = 1`.**  For a bigraded complex `g` is the degree of a homogeneous non-torsion
class exactly if some cycle of generators of degree at least `g` is not a boundary at `v = 1`. -/
theorem mem_nonTorsionDegrees_iff (h : IsBigraded δ M A) (t : Set.Icc (0 : ℝ) 2) (g : ℝ) :
    g ∈ nonTorsionDegrees δ M A t ↔ ∃ u : G →₀ ZMod 2, (∀ x, u x ≠ 0 → g ≤ M x - t * A x) ∧
      substitute δ (1 : ZMod 2) 1 u = 0 ∧
        u ∉ LinearMap.range (substitute δ (1 : ZMod 2) 1) := by
  have hQ := exists_isHomogeneous_iff (S := SeriesRing.longPowerSeries)
    (gr := fun x => M x - t * A x) (d := differential δ t) (D := substitute δ (1 : ZMod 2) 1)
    (fun x y => (differential_single_apply h t x y).1)
    (fun x y hxy => SeriesRing.mem_exponents_longPowerSeries.2
      ((differential_single_apply h t x y).2 hxy))
    (fun F y => by
      obtain ⟨n, hn⟩ := exists_nat_ge (∑ x ∈ F, |(M x - t * A x : ℝ) - (M y - t * A y)|)
      refine ⟨n, fun x hx => SeriesRing.mem_exponents_longPowerSeries.2 ?_⟩
      have h1 := Finset.single_le_sum (f := fun x => |(M x - t * A x : ℝ) - (M y - t * A y)|)
        (fun _ _ => abs_nonneg _) hx
      have h2 := neg_abs_le ((M x - t * A x : ℝ) - (M y - t * A y))
      linarith) g
  simp only [SeriesRing.mem_exponents_longPowerSeries, sub_nonneg] at hQ
  refine Iff.trans ?_ hQ
  refine exists_congr fun c => and_congr ?_ (and_congr_right fun _ => ?_)
  · refine forall_congr' fun x => ⟨fun hx α hα => ?_, fun hx α hα => ?_⟩
    · have h0 := SeriesRing.mem_exponents_longPowerSeries.1
        (of_not_not fun h => hα (SeriesRing.longPowerSeries.coeff_eq_zero _ _ h))
      lift α to ℝ≥0 using h0
      rw [SeriesRing.longPowerSeries_coeff] at hα
      exact hx α hα
    · refine hx α ?_
      rw [SeriesRing.longPowerSeries_coeff]
      exact hα
  · refine ⟨fun hc n => ?_, fun hc β hβ => ?_⟩
    · rw [← NNReal.coe_natCast, SeriesRing.longPowerSeries_v]
      exact hc n
    · obtain ⟨n, hn⟩ := exists_nat_ge β
      refine hc n ?_
      have h1 : HahnSeries.single (n : ℝ≥0) (1 : ZMod 2) =
          HahnSeries.single (n - β) 1 * HahnSeries.single β 1 := by
        rw [HahnSeries.single_mul_single, tsub_add_cancel_of_le hn, mul_one]
      rw [← NNReal.coe_natCast, SeriesRing.longPowerSeries_v, h1, mul_smul]
      exact Submodule.smul_mem _ _ hβ

/-- A complex has at most one `Υ`. -/
theorem IsUpsilonOfComplex.unique {f f' : Set.Icc (0 : ℝ) 2 → ℝ}
    (h : IsUpsilonOfComplex δ M A f) (h' : IsUpsilonOfComplex δ M A f') : f = f' :=
  funext fun t => (h t).unique (h' t)

/-- The function is read off the degrees of the cycles at `v = 1` that are no boundaries. -/
theorem isUpsilonOfComplex_iff (h : IsBigraded δ M A) {ν f : Set.Icc (0 : ℝ) 2 → ℝ}
    (hν : ∀ (t : Set.Icc (0 : ℝ) 2) (g : ℝ), (∃ u : G →₀ ZMod 2,
      (∀ x, u x ≠ 0 → g ≤ M x - t * A x) ∧ substitute δ (1 : ZMod 2) 1 u = 0 ∧
        u ∉ LinearMap.range (substitute δ (1 : ZMod 2) 1)) ↔ g ≤ ν t) :
    IsUpsilonOfComplex δ M A f ↔ f = ν := by
  have hset : ∀ t, nonTorsionDegrees δ M A t = Set.Iic (ν t) := fun t =>
    Set.ext fun g => (mem_nonTorsionDegrees_iff h t g).trans (hν t g)
  refine ⟨fun hf => funext fun t => (hf t).unique (hset t ▸ isGreatest_Iic), ?_⟩
  rintro rfl t
  exact hset t ▸ isGreatest_Iic

/-- **The variables themselves** in place of `U` and `V` give the differential back. -/
theorem substitute_variables : substitute δ (X 0) (X 1) = δ :=
  Finsupp.lhom_ext' fun x => LinearMap.ext_ring <| Finsupp.ext fun y => by
    have h : ![X 0, X 1] = (X : Fin 2 → MvPolynomial (Fin 2) (ZMod 2)) :=
      funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
    rw [LinearMap.comp_apply, Finsupp.lsingle_apply, substitute_single_apply, h, aeval_X_left,
      AlgHom.id_apply]
    rfl

/-- **Monomials.**  The coefficient `U ^ i V ^ j` becomes `v ^ ((2 - t) i + t j)`. -/
theorem differential_monomial {x y : G} {i j : ℕ}
    (h : δ (Finsupp.single x 1) = Finsupp.single y (X 0 ^ i * X 1 ^ j)) (t : Set.Icc (0 : ℝ) 2) :
    differential δ t (Finsupp.single x 1) = Finsupp.single y (HahnSeries.single
      (.mk ((2 - t) * i + t * j) (add_nonneg (mul_nonneg (sub_nonneg.2 t.2.2) i.cast_nonneg)
        (mul_nonneg t.2.1 j.cast_nonneg))) 1) := by
  rw [differential, substitute, Finsupp.linearCombination_single, one_smul, h,
    Finsupp.mapRange_single]
  congr 1
  suffices h : (i * .mk (2 - t) (sub_nonneg.2 t.2.2) + j * .mk t t.2.1 : ℝ≥0) =
      .mk ((2 - t) * i + t * j) (add_nonneg (mul_nonneg (sub_nonneg.2 t.2.2) i.cast_nonneg)
        (mul_nonneg t.2.1 j.cast_nonneg)) by
    simpa [HahnSeries.single_pow, HahnSeries.single_mul_single] using
      congrArg (fun α => HahnSeries.single α (1 : ZMod 2)) h
  ext
  push_cast
  ring

/-- **One generator**: the complex of the unknot, with its generator in bidegree `(0, 0)`, has the
function `0`.  A generator in bidegree `(m, a)` gives `m - t a`. -/
theorem isUpsilonOfComplex_point_iff [Unique G] (f : Set.Icc (0 : ℝ) 2 → ℝ) :
    IsUpsilonOfComplex (0 : Module.End (MvPolynomial (Fin 2) (ZMod 2))
      (G →₀ MvPolynomial (Fin 2) (ZMod 2))) M A f ↔
        f = fun t : Set.Icc (0 : ℝ) 2 => (M default - t * A default : ℝ) := by
  refine isUpsilonOfComplex_iff (fun x y k hk => (hk (by simp)).elim) fun t g => ?_
  have h0 : substitute (0 : Module.End (MvPolynomial (Fin 2) (ZMod 2))
      (G →₀ MvPolynomial (Fin 2) (ZMod 2))) (1 : ZMod 2) 1 = 0 :=
    Finsupp.lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext fun y =>
      (substitute_single_apply _ _ _ x y).trans (map_zero _))
  rw [h0]
  constructor
  · rintro ⟨u, hu, -, hne⟩
    refine hu default fun h => hne ⟨0, ?_⟩
    exact Finsupp.ext fun x => by rw [Unique.eq_default x, h]; rfl
  · refine fun hg => ⟨Finsupp.single default 1, fun x _ => ?_, rfl, ?_⟩
    · rw [Unique.eq_default x]
      exact hg
    · rintro ⟨v, hv⟩
      simpa using DFunLike.congr_fun hv default

/-- **Symmetry.**  The exchange of `U` and `V`, of the gradings `M` and `M - 2 A`, and of `A` and
`-A`, exchanges the values at `t` and `2 - t`. -/
theorem isUpsilonOfComplex_symm {f : Set.Icc (0 : ℝ) 2 → ℝ} {A : G → ℤ}
    (h : IsUpsilonOfComplex δ M (fun x => A x) f) :
    IsUpsilonOfComplex (substitute δ (X 1) (X 0)) (fun x => M x - 2 * A x) (fun x => -A x)
      fun t => f ⟨2 - t, sub_nonneg.2 t.2.2, sub_le_self _ t.2.1⟩ := by
  intro t
  have hd : differential (substitute δ (X 1) (X 0)) t =
      differential δ ⟨2 - t, sub_nonneg.2 t.2.2, sub_le_self _ t.2.1⟩ := by
    refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring <| Finsupp.ext fun y => ?_
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
    rw [differential, differential, substitute_single_apply, substitute_single_apply,
      substitute_single_apply, ← AlgHom.comp_apply]
    congr 1
    refine algHom_ext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · simp
    · simp
  have hset : nonTorsionDegrees (substitute δ (X 1) (X 0)) (fun x => M x - 2 * A x)
      (fun x => -A x) t = nonTorsionDegrees δ M (fun x => A x)
        ⟨2 - t, sub_nonneg.2 t.2.2, sub_le_self _ t.2.1⟩ := by
    unfold nonTorsionDegrees
    rw [hd]
    refine Set.ext fun g => exists_congr fun c => and_congr_left fun _ => ?_
    refine forall_congr' fun x => forall₂_congr fun α _ => ?_
    push_cast
    rw [show (M x - 2 * A x - t * -A x - α : ℝ) = M x - (2 - t) * A x - α by ring]
  rw [hset]
  exact h _

/-- **Other names for the generators** change nothing. -/
theorem isUpsilonOfComplex_equiv {H : Type*} (e : G ≃ H)
    {δ' : Module.End (MvPolynomial (Fin 2) (ZMod 2)) (H →₀ MvPolynomial (Fin 2) (ZMod 2))}
    (h : ∀ x y, δ' (Finsupp.single (e x) 1) (e y) = δ (Finsupp.single x 1) y) (M : H → ℤ)
    (A : H → ℚ) (f : Set.Icc (0 : ℝ) 2 → ℝ) :
    IsUpsilonOfComplex δ' M A f ↔ IsUpsilonOfComplex δ (M ∘ e) (A ∘ e) f := by
  refine forall_congr' fun t => ?_
  let E := Finsupp.domLCongr (M := HahnSeries ℝ≥0 (ZMod 2)) (R := HahnSeries ℝ≥0 (ZMod 2)) e
  have hEe : ∀ c x, E c (e x) = c x := fun c x => by
    simp [E, Finsupp.domLCongr_apply, Finsupp.domCongr_apply]
  have hE : ∀ c, differential δ' t (E c) = E (differential δ t c) := fun c => by
    have key : differential δ' t ∘ₗ E.toLinearMap = E.toLinearMap ∘ₗ differential δ t := by
      refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring <| Finsupp.ext fun y => ?_
      obtain ⟨y, rfl⟩ := e.surjective y
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.lsingle_apply]
      rw [Finsupp.domLCongr_single, hEe, differential, differential, substitute_single_apply,
        substitute_single_apply, h]
    exact LinearMap.congr_fun key c
  suffices hset : nonTorsionDegrees δ' M A t = nonTorsionDegrees δ (M ∘ e) (A ∘ e) t by rw [hset]
  refine Set.ext fun g => (E.toEquiv.exists_congr fun c => ?_).symm
  refine and_congr (e.forall_congr fun x => ?_) (and_congr ?_ (forall_congr' fun β => ?_))
  · show _ ↔ ∀ α ∈ (E c (e x)).support, _
    rw [hEe]
    rfl
  · show _ ↔ differential δ' t (E c) = 0
    rw [hE, E.map_eq_zero_iff]
  · refine not_congr ⟨fun ⟨b, hb⟩ => ⟨E b, ?_⟩, fun ⟨b, hb⟩ => ⟨E.symm b, E.injective ?_⟩⟩
    · rw [hE, hb, map_smul]
      rfl
    · rw [← hE, E.apply_symm_apply, hb, map_smul]
      rfl

/-- The staircase with the steps `U ^ a i` and `V ^ b i`: the `n` generators of the second kind go
to the sum of two neighbours among the `n + 1` of the first kind. -/
def staircase {n : ℕ} (a b : Fin n → ℕ) : Module.End (MvPolynomial (Fin 2) (ZMod 2))
    (Fin (n + 1) ⊕ Fin n →₀ MvPolynomial (Fin 2) (ZMod 2)) :=
  Finsupp.linearCombination _ <| Sum.elim 0 fun i =>
    Finsupp.single (.inl i.castSucc) (X 0 ^ a i) + Finsupp.single (.inl i.succ) (X 1 ^ b i)

theorem staircase_inr {n : ℕ} (a b : Fin n → ℕ) (i : Fin n) :
    staircase a b (Finsupp.single (.inr i) 1) =
      Finsupp.single (.inl i.castSucc) (X 0 ^ a i) + Finsupp.single (.inl i.succ) (X 1 ^ b i) := by
  simp [staircase]

theorem isBigraded_staircase {n : ℕ} {a b : Fin n → ℕ} {M : Fin (n + 1) ⊕ Fin n → ℤ}
    {A : Fin (n + 1) ⊕ Fin n → ℚ}
    (h : ∀ i, M (.inl i.castSucc) - M (.inr i) + 1 = 2 * a i ∧
      A (.inr i) - A (.inl i.castSucc) = -a i ∧ M (.inl i.succ) - M (.inr i) + 1 = 0 ∧
        A (.inr i) - A (.inl i.succ) = b i) : IsBigraded (staircase a b) M A := by
  rintro (x | i) y k hk
  · simp [staircase] at hk
  · rw [staircase_inr, Finsupp.add_apply, coeff_add, Finsupp.single_apply,
      Finsupp.single_apply] at hk
    obtain ⟨h1, h2, h3, h4⟩ := h i
    by_cases hy : Sum.inl i.castSucc = y
    · subst hy
      rw [if_pos rfl, if_neg (by simp [Fin.ext_iff]), coeff_zero, add_zero, coeff_X_pow] at hk
      obtain rfl : Finsupp.single 0 (a i) = k := of_not_not fun h => hk (if_neg h)
      simp [h1, h2]
    · rw [if_neg hy, coeff_zero, zero_add] at hk
      by_cases hy' : Sum.inl i.succ = y
      · subst hy'
        rw [if_pos rfl, coeff_X_pow] at hk
        obtain rfl : Finsupp.single 1 (b i) = k := of_not_not fun h => hk (if_neg h)
        simp [h3, h4]
      · rw [if_neg hy', coeff_zero] at hk
        exact (hk rfl).elim

/-- **Staircases**, the complexes of the L-space knots: the value at `t` is the greatest of the
degrees `M - t A` of the generators of the first kind. -/
theorem isUpsilonOfComplex_staircase_iff {n : ℕ} {a b : Fin n → ℕ} {M : Fin (n + 1) ⊕ Fin n → ℤ}
    {A : Fin (n + 1) ⊕ Fin n → ℚ} (h : IsBigraded (staircase a b) M A)
    (f : Set.Icc (0 : ℝ) 2 → ℝ) : IsUpsilonOfComplex (staircase a b) M A f ↔
      f = fun t : Set.Icc (0 : ℝ) 2 => Finset.univ.sup' Finset.univ_nonempty fun i =>
        (M (.inl i) - t * A (.inl i) : ℝ) := by
  refine isUpsilonOfComplex_iff h fun t g => ?_
  have hl : ∀ i, substitute (staircase a b) (1 : ZMod 2) 1 (Finsupp.single (.inl i) 1) = 0 :=
    fun i => Finsupp.ext fun y => by
      rw [substitute_single_apply]
      simp [staircase]
  have hr : ∀ i, substitute (staircase a b) (1 : ZMod 2) 1 (Finsupp.single (.inr i) 1) =
      Finsupp.single (.inl i.castSucc) 1 + Finsupp.single (.inl i.succ) 1 :=
    fun i => Finsupp.ext fun y => by
      rw [substitute_single_apply, staircase_inr, Finsupp.add_apply, Finsupp.add_apply, map_add,
        Finsupp.single_apply, Finsupp.single_apply, Finsupp.single_apply, Finsupp.single_apply,
        apply_ite (aeval _), apply_ite (aeval _)]
      simp
  rw [Finset.le_sup'_iff]
  simp only [Finset.mem_univ, true_and]
  constructor
  · rintro ⟨u, hu, hc, hne⟩
    by_contra! hlt
    refine hne ⟨0, Finsupp.ext ?_⟩
    rintro (i | i)
    · exact (of_not_not fun h => (hu _ h).not_gt (hlt i)).symm
    · have hi : Finsupp.linearCombination (ZMod 2)
          (Sum.elim (fun j => if j ≤ i.castSucc then (1 : ZMod 2) else 0) 0) ∘ₗ
            substitute (staircase a b) (1 : ZMod 2) 1 = Finsupp.lapply (.inr i) := by
        refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
        obtain k | k := x
        · simp [hl]
        · have h2 : (1 + 1 : ZMod 2) = 0 := by decide
          rcases lt_trichotomy k i with hk | rfl | hk
          · simp [hr, hk.le, hk.ne', Fin.succ_le_castSucc_iff.2 hk, h2]
          · simp [hr]
          · simp [hr, hk.not_ge, hk.ne, hk.le]
      simpa [hc] using LinearMap.congr_fun hi u
  · rintro ⟨i, hi⟩
    refine ⟨Finsupp.single (.inl i) 1, fun x hx => ?_, hl i, ?_⟩
    · obtain rfl : .inl i = x := of_not_not fun h => hx (Finsupp.single_eq_of_ne' h)
      exact hi
    · rintro ⟨v, hv⟩
      have hs : Finsupp.linearCombination (ZMod 2) (Sum.elim (1 : Fin (n + 1) → ZMod 2) 0) ∘ₗ
          substitute (staircase a b) (1 : ZMod 2) 1 = 0 := by
        refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
        obtain i | i := x
        · simp [hl]
        · simp [hr]
          decide
      have := LinearMap.congr_fun hs v
      simp [hv] at this

/-- **The right trefoil** has `Υ(t) = -1 + |1 - t|`. -/
theorem isUpsilonOfComplex_rightTrefoil_iff (f : Set.Icc (0 : ℝ) 2 → ℝ) :
    IsUpsilonOfComplex (staircase ![1] ![1]) (Sum.elim ![0, -2] ![-1]) (Sum.elim ![1, -1] ![0]) f ↔
      f = fun t : Set.Icc (0 : ℝ) 2 => -1 + |1 - (t : ℝ)| := by
  rw [isUpsilonOfComplex_staircase_iff (isBigraded_staircase (by simp))]
  refine Eq.congr_right (funext fun t => ?_)
  suffices h : max (-t : ℝ) (-2 + t) = -1 + |1 - (t : ℝ)| by simpa [Fin.univ_succ] using h
  obtain h | h := le_total (t : ℝ) 1
  · rw [abs_of_nonneg (by linarith), max_eq_left (by linarith)]
    ring
  · rw [abs_of_nonpos (by linarith), max_eq_right (by linarith)]
    ring

/-- **The torus knot `T(3, 4)`**: `Υ(t)` is `-3 t` for `t ≤ 2 / 3`, then `-2` as far as `4 / 3`, and
then `-6 + 3 t`. -/
theorem isUpsilonOfComplex_torusKnot_iff (f : Set.Icc (0 : ℝ) 2 → ℝ) :
    IsUpsilonOfComplex (staircase ![1, 2] ![2, 1]) (Sum.elim ![0, -2, -6] ![-1, -5])
      (Sum.elim ![3, 0, -3] ![2, -2]) f ↔
        f = fun t : Set.Icc (0 : ℝ) 2 =>
          if (t : ℝ) ≤ 2 / 3 then (-3 * t : ℝ) else if (t : ℝ) ≤ 4 / 3 then -2 else -6 + 3 * t := by
  rw [isUpsilonOfComplex_staircase_iff (isBigraded_staircase (by
    norm_num [Fin.forall_fin_succ]))]
  refine Eq.congr_right (funext fun t => ?_)
  suffices h : max (-(t * 3) : ℝ) (max (-2) (-6 + t * 3)) =
      if (t : ℝ) ≤ 2 / 3 then (-3 * t : ℝ) else if (t : ℝ) ≤ 4 / 3 then -2 else -6 + 3 * t by
    simpa [Fin.univ_succ] using h
  split_ifs with h1 h2
  · rw [max_eq_left (a := (-2 : ℝ)) (by linarith), max_eq_left (by linarith)]
    ring
  · rw [max_eq_left (a := (-2 : ℝ)) (by linarith), max_eq_right (by linarith)]
  · rw [max_eq_right (a := (-2 : ℝ)) (by linarith), max_eq_right (by linarith)]
    ring

/-- **The left trefoil** has `Υ(t) = 1 - |1 - t|`. -/
theorem isUpsilonOfComplex_leftTrefoil_iff (f : Set.Icc (0 : ℝ) 2 → ℝ) :
    IsUpsilonOfComplex (Finsupp.linearCombination _
      ![Finsupp.single 1 (X 0), 0, Finsupp.single (1 : Fin 3) (X 1)]) ![0, 1, 2] ![-1, 0, 1] f ↔
        f = fun t : Set.Icc (0 : ℝ) 2 => 1 - |1 - (t : ℝ)| := by
  have hD : substitute (Finsupp.linearCombination _ ![Finsupp.single 1 (X 0), 0,
      Finsupp.single (1 : Fin 3) (X 1)]) (1 : ZMod 2) 1 =
        Finsupp.lsingle 1 ∘ₗ (Finsupp.lapply 0 + Finsupp.lapply 2) := by
    refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring <| Finsupp.ext fun y => ?_
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, substitute_single_apply]
    fin_cases x <;> simp [Finsupp.single_apply, apply_ite]
  refine isUpsilonOfComplex_iff ?_ fun t g => ?_
  · intro x y k hk
    fin_cases x <;> fin_cases y <;> simp at hk
    · obtain rfl : Finsupp.single 0 1 = k := of_not_not fun h => hk (by rw [coeff_X, if_neg h])
      simp
    · obtain rfl : Finsupp.single 1 1 = k := of_not_not fun h => hk (by rw [coeff_X, if_neg h])
      simp
  · have h2 : ∀ i : ZMod 2, i + i = 0 := by decide
    rw [hD]
    constructor
    · rintro ⟨u, hu, hc, hne⟩
      have hc' : u 0 + u 2 = 0 := by simpa using DFunLike.congr_fun hc 1
      have h02 : u 0 = u 2 := by rw [← sub_eq_zero, sub_eq_add_neg, ZMod.neg_eq_self_mod_two, hc']
      have h0 : u 0 ≠ 0 := fun h0 => hne ⟨Finsupp.single 0 (u 1), Finsupp.ext fun x => by
        fin_cases x <;> simp [h0, ← h02]⟩
      have h3 := hu 0 h0
      have h4 := hu 2 (h02 ▸ h0)
      simp at h3 h4
      rw [le_sub_comm, abs_le]
      constructor <;> linarith
    · intro hg
      rw [le_sub_comm, abs_le] at hg
      refine ⟨Finsupp.single 0 1 + Finsupp.single 2 1, fun x hx => ?_, ?_, ?_⟩
      · fin_cases x
        · simp; linarith
        · simp at hx
        · simp; linarith
      · simp [h2]
      · rintro ⟨v, hv⟩
        simpa using DFunLike.congr_fun hv 0

/-- **The variables are not interchangeable**: with `V` in place of `U` and `U` in place of `V` the
left trefoil has no homogeneous non-torsion class at `t = 0`, so no `Υ`. -/
theorem not_isUpsilonOfComplex_exchanged (f : Set.Icc (0 : ℝ) 2 → ℝ) :
    ¬ IsUpsilonOfComplex (Finsupp.linearCombination _
      ![Finsupp.single 1 (X 1), 0, Finsupp.single (1 : Fin 3) (X 0)]) ![0, 1, 2] ![-1, 0, 1] f := by
  intro h
  obtain ⟨c, hc, hd, hne⟩ := (h ⟨0, by simp⟩).1
  have hδ : ∀ c, differential (Finsupp.linearCombination _
      ![Finsupp.single 1 (X 1), 0, Finsupp.single (1 : Fin 3) (X 0)]) ⟨0, by simp⟩ c =
        Finsupp.single 1 (c 0 + c 2 * HahnSeries.single 2 1) := fun c => by
    have h2 : (.mk (2 : ℝ) zero_le_two : ℝ≥0) = 2 := rfl
    have h3 : (.mk (0 : ℝ) le_rfl : ℝ≥0) = 0 := rfl
    simp [differential, substitute, Finsupp.linearCombination_apply, Finsupp.sum_fintype,
      Fin.sum_univ_three, h2, h3]
  rw [hδ, Finsupp.single_eq_zero] at hd
  have h2 : c 2 = 0 := HahnSeries.ext (funext fun α => of_not_not fun hα => hα (by
    have h3 := hc 2 α hα
    have h4 : (c 0).coeff (α + 2) = 0 := of_not_not fun h => by
      have h5 := hc 0 _ h
      simp at h3 h5
      linarith
    have h5 := congrArg (fun r => r.coeff (α + 2)) hd
    simpa [HahnSeries.coeff_mul_single_add, h4] using h5))
  have h0 : c 0 = 0 := by simpa [h2] using hd
  refine hne 0 ⟨Finsupp.single 0 (c 1), ?_⟩
  rw [hδ]
  ext x
  fin_cases x <;> simp [h0, h2]

/-- **Torsion classes do not count.**  The generator `1` goes to `U` times the generator `2`, whose
class is torsion, and whose degree `m - t a` may be as high as we like. -/
theorem isUpsilonOfComplex_torsion_iff (m a : ℤ) (f : Set.Icc (0 : ℝ) 2 → ℝ) :
    IsUpsilonOfComplex (Finsupp.linearCombination _ ![0, Finsupp.single (2 : Fin 3) (X 0), 0])
      ![0, m - 1, m] ![0, a - 1, a] f ↔ f = 0 := by
  have hD : substitute (Finsupp.linearCombination _ ![0, Finsupp.single (2 : Fin 3) (X 0), 0])
      (1 : ZMod 2) 1 = Finsupp.lsingle 2 ∘ₗ Finsupp.lapply 1 := by
    refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring <| Finsupp.ext fun y => ?_
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, substitute_single_apply]
    fin_cases x <;> simp [Finsupp.single_apply, apply_ite]
  refine isUpsilonOfComplex_iff ?_ fun t g => ?_
  · intro x y k hk
    fin_cases x <;> fin_cases y <;> simp at hk
    obtain rfl : Finsupp.single 0 1 = k := of_not_not fun h => hk (by rw [coeff_X, if_neg h])
    simp
  · rw [hD]
    constructor
    · rintro ⟨u, hu, hc, hne⟩
      have hc' : u 1 = 0 := by simpa using DFunLike.congr_fun hc 2
      have h0 : u 0 ≠ 0 := fun h0 => hne ⟨Finsupp.single 1 (u 2), Finsupp.ext fun x => by
        fin_cases x <;> simp [h0, hc']⟩
      simpa using hu 0 h0
    · intro hg
      refine ⟨Finsupp.single 0 1, fun x hx => ?_, ?_, ?_⟩
      · obtain rfl : 0 = x := of_not_not fun h => hx (Finsupp.single_eq_of_ne' h)
        simpa using hg
      · simp
      · rintro ⟨v, hv⟩
        simpa using DFunLike.congr_fun hv 0

/-- **Without non-torsion classes there is no `Υ`.** -/
theorem not_isUpsilonOfComplex_acyclic (m a : ℤ) (f : Set.Icc (0 : ℝ) 2 → ℝ) :
    ¬ IsUpsilonOfComplex (Finsupp.linearCombination _ ![Finsupp.single (1 : Fin 2) (X 0), 0])
      ![m - 1, m] ![a - 1, a] f := by
  have hD : substitute (Finsupp.linearCombination _ ![Finsupp.single (1 : Fin 2) (X 0), 0])
      (1 : ZMod 2) 1 = Finsupp.lsingle 1 ∘ₗ Finsupp.lapply 0 := by
    refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring <| Finsupp.ext fun y => ?_
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, substitute_single_apply]
    fin_cases x <;> simp [Finsupp.single_apply, apply_ite]
  intro h
  obtain ⟨u, -, hc, hne⟩ := (mem_nonTorsionDegrees_iff (fun x y k hk => by
    fin_cases x <;> fin_cases y <;> simp at hk
    obtain rfl : Finsupp.single 0 1 = k := of_not_not fun h => hk (by rw [coeff_X, if_neg h])
    simp) ⟨0, by simp⟩ _).1 (h ⟨0, by simp⟩).1
  rw [hD] at hc hne
  have hc' : u 0 = 0 := by simpa using DFunLike.congr_fun hc 1
  exact hne ⟨Finsupp.single 0 (u 1), Finsupp.ext fun x => by fin_cases x <;> simp [hc']⟩

end FurtherNotions.UpsilonOfComplexSanity

end
