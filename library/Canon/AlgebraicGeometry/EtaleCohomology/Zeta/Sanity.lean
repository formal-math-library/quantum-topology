import Canon.AlgebraicGeometry.EtaleCohomology.Zeta
import Canon.AlgebraicGeometry.EtaleCohomology.CupProduct.Sanity
import Canon.AlgebraicGeometry.EtaleCohomology.LFunction.Sanity
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.PowerSeries.WellKnown

universe u

open CategoryTheory Limits Polynomial AlgebraicGeometry
open scoped TensorProduct Manifold

noncomputable section

namespace ZetaSanity

/-- `Spec k` of a field is a point. -/
instance (k : Type u) [Field k] : Unique (Spec (.of k)) :=
  inferInstanceAs (Unique (PrimeSpectrum k))

/-- The point of `Spec k` is closed. -/
theorem mem_closedPoints_spec {k : Type u} [Field k] (x : Spec (.of k)) :
    x ∈ closedPoints (Spec (.of k)) := by
  change IsClosed ({x} : Set (Spec (.of k)))
  rw [show ({x} : Set (Spec (.of k))) = Set.univ from
    Set.eq_univ_of_forall fun y => Subsingleton.elim y x]
  exact isClosed_univ

/-- The closed point of `Spec k`. -/
def specClosedPoint (k : Type u) [Field k] : closedPoints (Spec (.of k)) :=
  ⟨default, mem_closedPoints_spec _⟩

/-- `det(t - c) = t - c` on the line `K`. -/
theorem charpoly_smul_id_self {K : Type*} [Field K] (c : K) :
    (c • LinearMap.id : Module.End K K).charpoly = X - C c := by
  rw [← LinearMap.charpoly_toMatrix _ (Module.Basis.singleton Unit K), Matrix.charpoly,
    Matrix.det_unique]
  simp only [Matrix.charmatrix, Matrix.scalar_apply, map_smul,
      LinearMap.toMatrix_id_eq_basis_toMatrix, Module.Basis.coe_singleton, RingHom.mapMatrix_apply,
      PUnit.default_eq_unit, Matrix.sub_apply, Matrix.diagonal_apply_eq, Matrix.map_apply,
      Matrix.smul_apply, Module.Basis.toMatrix_apply, Pi.one_apply, Module.Basis.singleton_repr,
      smul_eq_mul, mul_one]

/-- `tr(1^j | K) = 1`. -/
theorem trace_one_pow_self (K : Type*) [Field K] (j : ℕ) :
    LinearMap.trace K K ((1 : Module.End K K) ^ j) = 1 := by
  rw [one_pow, LinearMap.trace_one, Module.finrank_self, Nat.cast_one]

/-- `1 - t` as `-(t - 1)`. -/
theorem natDegree_one_sub_X : (1 - X : ℚ[X]).natDegree = 1 := by
  rw [show (1 - X : ℚ[X]) = C (-1) * X + C 1 by simp only [C_neg, map_one, neg_mul, one_mul]; ring,
    natDegree_linear (by norm_num)]

/-- `1 - 2t` has degree `1`. -/
theorem natDegree_one_sub_two_X : (1 - C 2 * X : ℚ[X]).natDegree = 1 := by
  rw [show (1 - C 2 * X : ℚ[X]) = C (-2) * X + C 1 by simp only [C_neg, neg_mul, map_one]; ring,
    natDegree_linear (by norm_num)]

/-- `exp(N₁t + N₂t²/2 + ⋯)` has `t²`-coefficient `N₂/2 + N₁²/2`. -/
theorem coeff_two_zetaExp {K : Type*} [Field K] [CharZero K] (N : ℕ → K) :
    PowerSeries.coeff 2 (PowerSeries.zetaExp N) = N 2 / 2 + N 1 ^ 2 / 2 := by
  set c : PowerSeries K := PowerSeries.mk fun m => N (m + 1) / (m + 1)
  have hb : PowerSeries.mk (fun m => N m / m) = PowerSeries.X * c := by
    ext n
    cases n with
    | zero => simp only [PowerSeries.coeff_mk, CharP.cast_eq_zero, div_zero,
        PowerSeries.coeff_zero_eq_constantCoeff, map_mul, PowerSeries.constantCoeff_X, zero_mul]
    | succ n => simp only [PowerSeries.coeff_mk, Nat.cast_add, Nat.cast_one,
        PowerSeries.coeff_succ_X_mul, c]
  have hs : PowerSeries.HasSubst (PowerSeries.mk fun m => N m / (m : K)) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp only [PowerSeries.constantCoeff_mk,
        CharP.cast_eq_zero, div_zero])
  rw [PowerSeries.zetaExp, PowerSeries.coeff_subst' hs,
    finsum_eq_sum_of_support_subset (s := Finset.range 3)]
  · rw [hb]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, mul_pow,
      PowerSeries.coeff_one, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_exp]
    simp only [Nat.factorial, Nat.cast_one, ne_eq, one_ne_zero, not_false_eq_true, div_self,
        eq_ratCast, Rat.cast_one, zero_le, ↓reduceIte, tsub_zero, OfNat.ofNat_ne_zero, smul_eq_mul,
        mul_zero, add_zero, Nat.succ_eq_add_one, zero_add, mul_one, Nat.one_le_ofNat,
        Nat.add_one_sub_one, PowerSeries.coeff_mk, Nat.reduceAdd, one_mul, Nat.cast_ofNat, one_div,
        map_inv₀, Rat.cast_ofNat, Std.le_refl, tsub_self, PowerSeries.coeff_zero_eq_constantCoeff,
        map_pow, PowerSeries.constantCoeff_mk, CharP.cast_eq_zero, div_one, c]
    ring
  · intro d hd
    by_contra h
    apply hd
    simp only [Finset.coe_range, Set.mem_Iio, not_lt] at h
    simp only [hb, mul_pow, PowerSeries.coeff_X_pow_mul', show ¬ d ≤ 2 by omega, if_false,
      smul_zero]

/-- `exp(Σ_{m ≥ 1} t^m / m) = (1 - t)⁻¹` has `t²`-coefficient `1` (not `1/2`, the
logarithm, nor `3/2`, the exponent without `1/m`). -/
theorem coeff_two_zetaExp_one : PowerSeries.coeff 2 (PowerSeries.zetaExp fun _ => (1 : ℚ)) = 1 := by
  rw [coeff_two_zetaExp]; norm_num

/-- Degenerate case: `N_0 = 0`. -/
theorem pointCountOver_zero {k : Type} [Field k] [Finite k] {X₀ : Scheme.{0}}
    (f : X₀ ⟶ Spec (.of k)) : f.pointCountOver 0 = 0 := by
  rw [Scheme.Hom.pointCountOver, finiteFieldPointCount, dif_pos rfl]

/-- `Spec 𝔽_q` has exactly one `𝔽_{q^m}`-point over `𝔽_q`, for every `m ≥ 1`. -/
theorem pointCountOver_id (k : Type) [Field k] [Finite k] {m : ℕ} (hm : m ≠ 0) :
    Scheme.Hom.pointCountOver (𝟙 (Spec (.of k))) m = 1 := by
  rw [Scheme.Hom.pointCountOver, finiteFieldPointCount, dif_neg hm]
  exact Nat.card_eq_one_iff_unique.2
    ⟨⟨fun a b => Over.mkIdTerminal.hom_ext a b⟩, ⟨Over.mkIdTerminal.from _⟩⟩

/-- `Z(Spec 𝔽_q, t) = (1 - t)⁻¹` through `t²`: the coefficient of `t²` is `1`. -/
theorem coeff_two_weilZeta_spec (k : Type) [Field k] [Finite k] :
    PowerSeries.coeff 2 (Scheme.Hom.weilZeta (𝟙 (Spec (.of k)))) = 1 := by
  change PowerSeries.coeff 2 (PowerSeries.zetaExp fun m =>
    (Scheme.Hom.pointCountOver (𝟙 (Spec (.of k))) m : ℚ)) = 1
  rw [coeff_two_zetaExp, pointCountOver_id k two_ne_zero,
    pointCountOver_id k one_ne_zero]
  norm_num

/-- Agreement: over `ℚ`, `zetaExp` is the library's `PowerSeries.zetaOfCounts`. -/
theorem zetaOfCounts_eq_zetaExp (N : ℕ → ℚ) : PowerSeries.zetaOfCounts N = PowerSeries.zetaExp N :=
  rfl

/-- Agreement: `N_m` is the library's `finiteFieldPointCount` of `X₀` as an object over `Spec k`,
for every `m`, `m = 0` included. -/
theorem pointCountOver_eq_finiteFieldPointCount {k : Type} [Field k] [Finite k] {X₀ : Scheme.{0}}
    (f : X₀ ⟶ Spec (.of k)) (m : ℕ) : f.pointCountOver m = finiteFieldPointCount (Over.mk f) m :=
  rfl

/-- Agreement: `Z(X₀, t)` is the library's `zetaSeries` of `X₀` as an object over `Spec k`. -/
theorem weilZeta_eq_zetaSeries {k : Type} [Field k] [Finite k] {X₀ : Scheme.{0}}
    (f : X₀ ⟶ Spec (.of k)) : f.weilZeta = zetaSeries (Over.mk f) :=
  rfl

/-- `exp(Σ_{m ≥ 1} N_m t^m / m)` has constant term `1`, so it is a unit of `K⟦t⟧`. -/
theorem constantCoeff_zetaExp {K : Type*} [Field K] [CharZero K] (N : ℕ → K) :
    PowerSeries.constantCoeff (PowerSeries.zetaExp N) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.zetaExp,
    PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' (by
      simp only [PowerSeries.constantCoeff_mk, CharP.cast_eq_zero, div_zero])),
    finsum_eq_single _ 0 (fun d hd => by
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, PowerSeries.constantCoeff_mk,
        CharP.cast_eq_zero, div_zero, zero_pow hd, smul_zero])]
  simp

/-- `zetaExp` is injective on sequences with `N 0 = 0`: from `Z = exp(g)`, `Z' = g' Z` with `Z` a
unit, so `Z` determines `g' = Σ_{m ≥ 1} N_m t^{m-1}`. -/
theorem zetaExp_inj {K : Type*} [Field K] [CharZero K] {N N' : ℕ → K} (h0 : N 0 = 0)
    (h0' : N' 0 = 0) : PowerSeries.zetaExp N = PowerSeries.zetaExp N' ↔ N = N' := by
  refine ⟨fun h => funext fun m => ?_, congrArg _⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [h0, h0']
  have hd : ∀ L : ℕ → K, PowerSeries.derivative K (PowerSeries.zetaExp L) =
      PowerSeries.zetaExp L * PowerSeries.derivative K (PowerSeries.mk fun m => L m / (m : K)) :=
    fun L => by
      rw [PowerSeries.zetaExp, PowerSeries.derivative_subst
        (PowerSeries.HasSubst.of_constantCoeff_zero' (by
          simp only [PowerSeries.constantCoeff_mk, CharP.cast_eq_zero, div_zero])),
        PowerSeries.derivative_exp]
  have hu : IsUnit (PowerSeries.zetaExp N') :=
    PowerSeries.isUnit_iff_constantCoeff.2 (by rw [constantCoeff_zetaExp]; exact isUnit_one)
  have h' := hd N
  rw [h, hd N'] at h'
  have hc := congrArg (PowerSeries.coeff (m - 1)) (hu.mul_left_cancel h')
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hm.ne'
  simp only [PowerSeries.coeff_derivative, PowerSeries.coeff_mk, Nat.add_sub_cancel,
    Nat.cast_add_one] at hc
  rw [div_mul_cancel₀ _ (Nat.cast_add_one_ne_zero j),
    div_mul_cancel₀ _ (Nat.cast_add_one_ne_zero j)] at hc
  exact hc.symm

/-- `Z(X₀, t)` determines, and is determined by, `(N_m)_{m ≥ 1}`. -/
theorem weilZeta_eq_iff {k : Type} [Field k] [Finite k] {X₀ Y₀ : Scheme.{0}}
    (f : X₀ ⟶ Spec (.of k)) (g : Y₀ ⟶ Spec (.of k)) :
    f.weilZeta = g.weilZeta ↔ ∀ m, 1 ≤ m → f.pointCountOver m = g.pointCountOver m := by
  change PowerSeries.zetaExp (fun m => (f.pointCountOver m : ℚ)) =
      PowerSeries.zetaExp (fun m => (g.pointCountOver m : ℚ)) ↔ _
  rw [zetaExp_inj (by rw [pointCountOver_zero, Nat.cast_zero])
    (by rw [pointCountOver_zero, Nat.cast_zero])]
  refine ⟨fun h m _ => Nat.cast_injective (congrFun h m), fun h => funext fun m => ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [pointCountOver_zero, pointCountOver_zero]
  · rw [h m hm]

/-- The same closed points as `D`, with the constant sheaf `K`: stalks `K`, Frobenius `1`. -/
def _root_.AlgebraicGeometry.ClosedPointFrobenius.trivialize {K : Type} [Field K] {k : Type u}
    [Field k] [Fintype k] {X₀ : Scheme.{u}} {f₀ : X₀ ⟶ Spec (.of k)}
    (D : ClosedPointFrobenius K f₀) : ClosedPointFrobenius K f₀ where
  deg_pos := D.deg_pos
  finite_deg_le := D.finite_deg_le
  Stalk _ := K
  frob _ := 1
  isUnit_frob _ := isUnit_one
  exists_finrank_le := ⟨1, fun _ => (Module.finrank_self K).le⟩

/-- `Spec k` over itself with the constant sheaf `ℚ`. -/
def specTrivial (k : Type) [Field k] [Fintype k] : ClosedPointFrobenius ℚ (𝟙 (Spec (.of k))) where
  deg_pos x := by rw [Scheme.Hom.residueDegree_id]; exact one_pos
  finite_deg_le _ := Set.toFinite _
  Stalk _ := ℚ
  frob _ := 1
  isUnit_frob _ := isUnit_one
  exists_finrank_le := ⟨1, fun _ => (Module.finrank_self ℚ).le⟩

/-- With constant stalks, `Σ_{x ∈ U^{F^m}} Tr(F_x^m) = Σ_{deg x₀ ∣ m} deg x₀`, the number of
`x ∈ U^{F^m}`: each closed point of degree `d ∣ m` counts `d` times. -/
theorem zetaFunction_trivialize {K : Type} [Field K] [CharZero K] {k : Type u} [Field k]
    [Fintype k] {X₀ : Scheme.{u}} {f₀ : X₀ ⟶ Spec (.of k)} (D : ClosedPointFrobenius K f₀) :
    D.trivialize.zetaFunction = PowerSeries.zetaExp fun m =>
      ∑ x ∈ (D.finite_deg_le m).toFinset.filter
        (fun x : closedPoints X₀ => f₀.residueDegree x ∣ m), (f₀.residueDegree x : K) := by
  unfold ClosedPointFrobenius.zetaFunction
  congr 1
  funext m
  refine Finset.sum_congr rfl fun x _ => ?_
  exact (congrArg (fun t => (f₀.residueDegree x : K) * t) (trace_one_pow_self K _)).trans
    (mul_one _)

/-- On `Spec 𝔽_q`, `Z(U₀, ℚ, t) = Z(U₀, t)`. -/
theorem zetaFunction_specTrivial (k : Type) [Field k] [Fintype k] :
    (specTrivial k).zetaFunction = Scheme.Hom.weilZeta (𝟙 (Spec (.of k))) := by
  unfold ClosedPointFrobenius.zetaFunction
  change _ = PowerSeries.zetaExp fun m => (Scheme.Hom.pointCountOver (𝟙 (Spec (.of k))) m : ℚ)
  congr 1
  funext m
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [pointCountOver_zero, Finset.sum_eq_zero]
    · simp only [CharP.cast_eq_zero]
    · intro x hx
      have h := (Set.Finite.mem_toFinset _).1 (Finset.mem_filter.1 hx).1
      change Scheme.Hom.residueDegree (𝟙 (Spec (.of k))) x.1 ≤ 0 at h
      rw [Scheme.Hom.residueDegree_id] at h
      exact absurd h (by norm_num)
  · rw [Finset.sum_eq_single_of_mem (specClosedPoint k) (Finset.mem_filter.2
      ⟨(Set.Finite.mem_toFinset _).2 (show Scheme.Hom.residueDegree (𝟙 (Spec (.of k)))
        (specClosedPoint k).1 ≤ m by rw [Scheme.Hom.residueDegree_id]; exact hm),
        by rw [Scheme.Hom.residueDegree_id]; exact one_dvd m⟩)
      (fun b _ hb => (hb (Subsingleton.elim _ _)).elim),
      Scheme.Hom.residueDegree_id, pointCountOver_id k hm.ne']
    simp only [Nat.cast_one, one_mul, Nat.div_one]
    exact trace_one_pow_self ℚ m

/-- At a closed point of degree `2`: `Spec 𝔽₄` over `𝔽₂` with `F_{x₀} = 4` on `ℚ` has
`Z = (1 - 4t²)⁻¹`, so the `t²`-coefficient is `deg x₀ · Tr(F_{x₀}^{2/2}) / 2 = 4`, the value of the
Euler product (`LFunctionSanity.lFunction_f4Point_coeff_two`). Dropping the weight `deg x₀` gives
`2`; the exponent `m` in place of `m / deg x₀` gives `16`. -/
theorem coeff_two_zetaFunction_f4Point :
    PowerSeries.coeff 2 LFunctionSanity.f4Point.zetaFunction = 4 := by
  have h1 : ∀ x : closedPoints (Spec (.of LFunctionSanity.F4)),
      LFunctionSanity.f4Map.residueDegree x.1 = 2 :=
    fun x => LFunctionSanity.residueDegree_f4Map _
  have hN1 : ∑ x ∈ (LFunctionSanity.f4Point.finite_deg_le 1).toFinset.filter
      (fun x : closedPoints (Spec (.of LFunctionSanity.F4)) =>
        LFunctionSanity.f4Map.residueDegree x ∣ 1),
      (LFunctionSanity.f4Map.residueDegree x : ℚ) *
        LinearMap.trace ℚ (LFunctionSanity.f4Point.Stalk x)
          (LFunctionSanity.f4Point.frob x ^ (1 / LFunctionSanity.f4Map.residueDegree x)) = 0 :=
    Finset.sum_eq_zero fun x hx => by
      have := (Finset.mem_filter.1 hx).2; rw [h1] at this; norm_num at this
  have hN2 : ∑ x ∈ (LFunctionSanity.f4Point.finite_deg_le 2).toFinset.filter
      (fun x : closedPoints (Spec (.of LFunctionSanity.F4)) =>
        LFunctionSanity.f4Map.residueDegree x ∣ 2),
      (LFunctionSanity.f4Map.residueDegree x : ℚ) *
        LinearMap.trace ℚ (LFunctionSanity.f4Point.Stalk x)
          (LFunctionSanity.f4Point.frob x ^ (2 / LFunctionSanity.f4Map.residueDegree x)) = 8 := by
    rw [Finset.sum_eq_single_of_mem (LFunctionSanity.specClosedPoint LFunctionSanity.F4) ?_
      (fun b _ hb => (hb (Subsingleton.elim _ _)).elim)]
    swap
    · refine Finset.mem_filter.2 ⟨(Set.Finite.mem_toFinset _).2 ?_, ?_⟩
      · change LFunctionSanity.f4Map.residueDegree
          (LFunctionSanity.specClosedPoint LFunctionSanity.F4).1 ≤ 2
        rw [h1]
      · rw [h1]
    rw [h1]
    change (2 : ℚ) * LinearMap.trace ℚ ℚ (((4 : ℚ) • LinearMap.id : Module.End ℚ ℚ) ^ (2 / 2)) = 8
    rw [Nat.div_self two_pos]
    erw [pow_one]
    rw [map_smul, LinearMap.trace_id, Module.finrank_self]
    norm_num
  rw [ClosedPointFrobenius.zetaFunction, coeff_two_zetaExp, hN1, hN2]
  norm_num

/-- `(1 - t)⁻¹ = P₀⁻¹`, `P₀ = 1 - t`: the zeta function of a point. -/
def pointFactorization (q : ℕ) : PowerSeries.WeilFactorization q (PowerSeries.mk 1) where
  P r := if r = 0 then 1 - X else 1
  bound := 0
  eq_one r hr := if_neg (by omega)
  coeff_zero r := by split_ifs <;> simp only [coeff_sub, coeff_one_zero, coeff_X_zero, sub_zero]
  norm_root r α hα := by
    split_ifs at hα with h
    · subst h
      rw [mem_aroots] at hα
      have h1 : α = 1 := by
        have h2 := hα.2
        simp only [aeval_sub, map_one, aeval_X] at h2
        linear_combination -h2
      simp only [h1, norm_one, CharP.cast_eq_zero, neg_zero, zero_div, Real.rpow_zero]
    · simp only [aroots_one, Multiset.notMem_zero] at hα
  mul_prod_even := by
    simp only [zero_add, Finset.range_one, Finset.filter_singleton, Even.zero, ↓reduceIte,
        Finset.prod_singleton, coe_sub, coe_one, coe_X, PowerSeries.mk_one_mul_one_sub_eq_one,
        Nat.not_odd_zero, Finset.prod_empty]

/-- `((1 - t)(1 - 2t))⁻¹ = (P₀P₂)⁻¹`: the zeta function of `ℙ¹` over `𝔽₂`. -/
def projectiveLineFactorization : PowerSeries.WeilFactorization 2
    ((((1 - X) * (1 - C 2 * X) : ℚ[X]) : PowerSeries ℚ)⁻¹) where
  P r := if r = 0 then 1 - X else if r = 2 then 1 - C 2 * X else 1
  bound := 2
  eq_one r hr := by rw [if_neg (by omega), if_neg (by omega)]
  coeff_zero r := by split_ifs <;> simp only [coeff_sub, coeff_one_zero, coeff_X_zero, sub_zero,
      mul_coeff_zero, coeff_C_zero, mul_zero]
  norm_root r α hα := by
    split_ifs at hα with h0 h2
    · subst h0
      rw [mem_aroots] at hα
      have h1 : α = 1 := by
        have h2 := hα.2
        simp only [aeval_sub, map_one, aeval_X] at h2
        linear_combination -h2
      simp only [h1, norm_one, Nat.cast_ofNat, CharP.cast_eq_zero, neg_zero, zero_div,
          Real.rpow_zero]
    · subst h2
      rw [mem_aroots] at hα
      have h1 : (1 : ℂ) - 2 * α = 0 := by simpa only [aeval_sub, map_one, map_mul, aeval_C,
          eq_ratCast, Rat.cast_ofNat, aeval_X] using hα.2
      have h2 : α = 1 / 2 := by linear_combination (-1 / 2 : ℂ) * h1
      rw [h2, show (-((2 : ℕ) : ℝ) / 2) = -1 by norm_num, Real.rpow_neg_one]
      norm_num
    · simp only [aroots_one, Multiset.notMem_zero] at hα
  mul_prod_even := by
    rw [show (Finset.range (2 + 1)).filter Even = {0, 2} by decide,
      show (Finset.range (2 + 1)).filter Odd = {1} by decide]
    rw [Finset.prod_pair (by norm_num), Finset.prod_singleton, if_pos rfl, if_neg (by norm_num),
      if_pos rfl, if_neg (by norm_num), if_neg (by norm_num), Polynomial.coe_one,
      ← Polynomial.coe_mul]
    exact PowerSeries.inv_mul_cancel _ (by
      rw [Polynomial.constantCoeff_coe]
      simp only [mul_coeff_zero, coeff_sub, coeff_one_zero, coeff_X_zero, sub_zero, coeff_C_zero,
        mul_zero, mul_one, ne_eq, one_ne_zero, not_false_eq_true])

/-- The law at `r = 2`: the roots of `P₂` have absolute value `q⁻¹` (its reciprocal roots, the
eigenvalues on `H²`, have weight `2`: absolute value `q`). -/
theorem WeilFactorization.norm_root_two {q : ℕ} {Z : PowerSeries ℚ}
    (F : PowerSeries.WeilFactorization q Z) : ∀ α ∈ (F.P 2).aroots ℂ, ‖α‖ = (q : ℝ)⁻¹ := by
  intro α hα
  rw [F.norm_root 2 α hα, show (-((2 : ℕ) : ℝ) / 2) = -1 by norm_num, Real.rpow_neg_one]

/-- A point has `β₀ = 1` (and `β₁ = 0`). -/
theorem bettiNumber_point (q : ℕ) :
    (pointFactorization q).bettiNumber 0 = 1 ∧ (pointFactorization q).bettiNumber 1 = 0 := by
  refine ⟨?_, ?_⟩
  · change (if (0 : ℕ) = 0 then (1 - X : ℚ[X]) else 1).natDegree = 1
    rw [if_pos rfl, natDegree_one_sub_X]
  · change (if (1 : ℕ) = 0 then (1 - X : ℚ[X]) else 1).natDegree = 0
    rw [if_neg one_ne_zero, natDegree_one]

/-- `ℙ¹` over `𝔽₂` has `β₀ = β₂ = 1`, `β₁ = 0`; `χ = 2`. -/
theorem bettiNumber_projectiveLine :
    projectiveLineFactorization.bettiNumber 0 = 1 ∧ projectiveLineFactorization.bettiNumber 1 = 0 ∧
      projectiveLineFactorization.bettiNumber 2 = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · change (if (0 : ℕ) = 0 then (1 - X : ℚ[X]) else if (0 : ℕ) = 2 then 1 - C 2 * X
      else 1).natDegree = 1
    rw [if_pos rfl, natDegree_one_sub_X]
  · change (if (1 : ℕ) = 0 then (1 - X : ℚ[X]) else if (1 : ℕ) = 2 then 1 - C 2 * X
      else 1).natDegree = 0
    rw [if_neg one_ne_zero, if_neg (by norm_num), natDegree_one]
  · change (if (2 : ℕ) = 0 then (1 - X : ℚ[X]) else if (2 : ℕ) = 2 then 1 - C 2 * X
      else 1).natDegree = 1
    rw [if_neg two_ne_zero, if_pos rfl, natDegree_one_sub_two_X]

/-- Agreement: for `H(X × X) = H(X) ⊗ H(X)` with `p^* a = a ⊗ 1`, `q^* b = 1 ⊗ b`, the Künneth map
is `a ⊗ b ↦ a ⊗ b`, i.e. `TensorProduct.lift (TensorProduct.mk _ _ _)`. -/
theorem kunnethMap_includeLeft_includeRight (K A : Type*) [CommRing K] [CommRing A] [Algebra K A] :
    AlgHom.kunnethMap (Algebra.TensorProduct.includeLeft : A →ₐ[K] A ⊗[K] A)
      Algebra.TensorProduct.includeRight = TensorProduct.lift (TensorProduct.mk K A A) := by
  apply TensorProduct.ext'
  intro a b
  simp only [AlgHom.kunnethMap, Algebra.TensorProduct.toLinearMap_includeLeft,
      Algebra.TensorProduct.toLinearMap_includeRight, TensorProduct.AlgebraTensorModule.mk_apply,
      TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, LinearMap.flip_apply, LinearMap.coe_mk,
      AddHom.coe_mk, LinearMap.mul_apply_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      one_mul, TensorProduct.mk_apply]

/-- Pulling back along the diagonal `p = q = id`: the Künneth map is the cup product
`a ⊗ b ↦ ab`. -/
theorem kunnethMap_id (K A : Type*) [CommRing K] [CommRing A] [Algebra K A] :
    AlgHom.kunnethMap (AlgHom.id K A) (AlgHom.id K A) = LinearMap.mul' K A := by
  apply TensorProduct.ext'
  intro a b
  simp only [AlgHom.kunnethMap, AlgHom.toLinearMap_id, LinearMap.compl₁₂_id_id,
      TensorProduct.lift.tmul, LinearMap.mul_apply_apply, LinearMap.mul'_apply]

section Orientation

variable {n : ℕ} (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) 1 M]

/-- Degenerate case: with coefficients `ℤ/1 = 0` every manifold carries an orientation. -/
def sheafOrientationWithZModOne : Manifold.SheafOrientationWith (n := n) M (ZMod 1) :=
  haveI : Subsingleton (ZMod 1) := inferInstanceAs (Subsingleton (Fin 1))
  (fullyFaithfulSheafToPresheaf _ _).preimageIso
    ((Functor.isZero _ fun _ =>
        @ModuleCat.isZero_of_subsingleton _ _ _ (Module.subsingleton (ZMod 1) _)).iso
      (Functor.isZero _ fun _ =>
        @ModuleCat.isZero_of_subsingleton _ _ _ (Module.subsingleton (ZMod 1) _)))

/-- Degenerate case: every manifold is `ℤ/1`-orientable (not so with `ℤ`: the coefficients
matter). -/
theorem isSheafOrientableWith_zmod_one : Manifold.IsSheafOrientableWith (n := n) M (ZMod 1) :=
  ⟨sheafOrientationWithZModOne M⟩

/-- Agreement: for `R = ℤ` an orientation `ℤ → o` is the library's `ℤ' ≅ ℤ` read backwards. -/
theorem nonempty_sheafOrientationWith_int_iff :
    Nonempty (Manifold.SheafOrientationWith (n := n) M ℤ) ↔
      Nonempty (Manifold.SheafOrientation (n := n) M) :=
  ⟨fun ⟨o⟩ => ⟨o.symm⟩, fun ⟨o⟩ => ⟨o.symm⟩⟩

end Orientation

/-- `ℝⁿ` has a `ℤ`-orientation `ℤ ≅ o`, over the nonzero ring `ℤ` (the library's
`ℤ' ≅ ℤ` of `ℝⁿ`, read backwards). -/
theorem nonempty_sheafOrientationWith_euclidean_int (n : ℕ) :
    Nonempty (Manifold.SheafOrientationWith (n := n) (EuclideanSpace ℝ (Fin n)) ℤ) :=
  (nonempty_sheafOrientationWith_int_iff _).2
    (CupProductSanity.nonempty_sheafOrientation_euclidean n)

/-- `ℝⁿ` is `ℤ`-orientable. -/
theorem isSheafOrientableWith_euclidean_int (n : ℕ) :
    Manifold.IsSheafOrientableWith (n := n) (EuclideanSpace ℝ (Fin n)) ℤ :=
  nonempty_sheafOrientationWith_euclidean_int n

/-- Agreement: `1` is a fixed point of `x ↦ x²` and `2` is not. -/
theorem isFixedPt_sq : Function.IsFixedPt (fun x : ℝ => x ^ 2) 1 ∧
    ¬ Function.IsFixedPt (fun x : ℝ => x ^ 2) 2 := by
  refine ⟨by norm_num [Function.IsFixedPt], by norm_num [Function.IsFixedPt]⟩

/-- `0` is a nondegenerate fixed point of the constant map `0` (`1 - df = 1`). -/
theorem isNondegenerateFixedPt_const :
    Function.IsNondegenerateFixedPt 𝓘(ℝ, ℝ) (fun _ : ℝ => (0 : ℝ)) 0 := by
  refine ⟨rfl, mdifferentiableAt_const, ?_⟩
  have hd : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : ℝ => (0 : ℝ)) 0 = 0 := mfderiv_const
  convert isUnit_one (M := ℝ →L[ℝ] ℝ)
  ext
  simp only [hd, one_apply_eq_self]
  show (ContinuousLinearMap.id ℝ ℝ - (0 : ℝ →L[ℝ] ℝ)) 1 = 1
  simp only [sub_zero, ContinuousLinearMap.id_apply]

/-- Non-instance: for `id`, `1 - df = 0` is not invertible. -/
theorem not_isNondegenerateFixedPt_id :
    ¬ Function.IsNondegenerateFixedPt 𝓘(ℝ, ℝ) (id : ℝ → ℝ) 0 := by
  rintro ⟨-, -, h⟩
  have hd : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (id : ℝ → ℝ) 0 = ContinuousLinearMap.id ℝ ℝ := mfderiv_id
  have hz : ¬ IsUnit (0 : ℝ →L[ℝ] ℝ) := fun h0 => by
    have := congrArg (fun g : ℝ →L[ℝ] ℝ => g 1) ((isUnit_zero_iff (M₀ := ℝ →L[ℝ] ℝ)).1 h0)
    simp only [zero_apply, one_apply_eq_self, zero_ne_one] at this
  rw [hd] at h
  simp only [sub_self] at h
  exact hz h

/-- Non-instance: `|x|` is not differentiable at its fixed point `0` (its `mfderiv` is the junk
`0`, so without the differentiability clause `0` would count as nondegenerate). -/
theorem not_isNondegenerateFixedPt_abs :
    ¬ Function.IsNondegenerateFixedPt 𝓘(ℝ, ℝ) (abs : ℝ → ℝ) 0 :=
  fun ⟨_, h, _⟩ => not_differentiableAt_abs_zero (mdifferentiableAt_iff_differentiableAt.1 h)

/-- Non-instance: `1` is not fixed by the constant map `0`, though `1 - df = 1` there. -/
theorem not_isNondegenerateFixedPt_const_one :
    ¬ Function.IsNondegenerateFixedPt 𝓘(ℝ, ℝ) (fun _ : ℝ => (0 : ℝ)) 1 :=
  fun ⟨h, _⟩ => zero_ne_one h

/-- `4` on `ℚ` satisfies ⟨2⟩ for `q = 4`: `4^{1/2} < 4 < 4^{3/2}`. -/
theorem satisfiesWeightBound_four :
    Module.End.SatisfiesWeightBound 4 2 ((4 : ℚ) • LinearMap.id : Module.End ℚ ℚ) := by
  refine ⟨fun i => ⟨_, rfl⟩, fun α hα β hβ => ?_⟩
  rw [charpoly_smul_id_self, aroots_X_sub_C, Multiset.mem_singleton] at hα
  subst hα
  erw [minpoly.eq_X_sub_C (AlgebraicClosure ℚ) (4 : ℚ)] at hβ
  have h4 : β = 4 := by simpa only [aeval_sub, aeval_X, aeval_C, eq_ratCast, Rat.cast_ofNat,
      sub_eq_zero] using hβ
  subst h4
  rw [show (((2 : ℤ) : ℝ) - 1) / 2 = 1 / 2 by norm_num, show (((2 : ℤ) : ℝ) + 1) / 2 = 3 / 2 by
    norm_num, show ‖(4 : ℂ)‖ = 4 by norm_num, show ((4 : ℕ) : ℝ) = 4 by norm_num]
  constructor
  · simpa only [one_div,
      Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 4)
      (by norm_num : (1 / 2 : ℝ) < 1)
  · simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 4)
      (by norm_num : (1 : ℝ) < 3 / 2)

/-- Non-instance: the bounds are strict, so `4` fails ⟨1⟩ for `q = 4` (`|4| = 4^{(1+1)/2}`). -/
theorem not_satisfiesWeightBound_four_one :
    ¬ Module.End.SatisfiesWeightBound 4 1 ((4 : ℚ) • LinearMap.id : Module.End ℚ ℚ) := by
  rintro ⟨-, h⟩
  have := (h (algebraMap ℚ (AlgebraicClosure ℚ) 4)
    (by rw [charpoly_smul_id_self, aroots_X_sub_C]; exact Multiset.mem_singleton_self _) 4
    (by rw [minpoly.eq_X_sub_C]; simp only [aeval_sub, aeval_X, aeval_C, eq_ratCast, Rat.cast_ofNat,
        sub_self])).2
  rw [show (((1 : ℤ) : ℝ) + 1) / 2 = 1 by norm_num, Real.rpow_one] at this
  norm_num at this

/-- Non-instance: `√2` on `ℝ` does not act rationally (`det(t - √2)` has constant term `-√2`),
although `|±√2| = √2` lies in `(2^0, 2^1)`. -/
theorem not_satisfiesWeightBound_sqrt_two :
    ¬ Module.End.SatisfiesWeightBound 2 1 ((√2 : ℝ) • LinearMap.id : Module.End ℝ ℝ) := by
  rintro ⟨h, -⟩
  obtain ⟨r, hr⟩ := h 0
  rw [charpoly_smul_id_self] at hr
  simp only [coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, eq_ratCast] at hr
  exact irrational_sqrt_two.ne_rat (-r) (by push_cast; linarith)

/-- Degenerate case: on the zero space (`charpoly = 1`, no eigenvalues) every endomorphism
satisfies ⟨n⟩, for every `q` and `n`. -/
theorem satisfiesWeightBound_of_subsingleton {K V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] [Subsingleton V] (q : ℕ) (n : ℤ) (φ : Module.End K V) :
    φ.SatisfiesWeightBound q n := by
  have h1 : φ.charpoly = 1 := Polynomial.eq_one_of_monic_natDegree_zero φ.charpoly_monic
    (by rw [LinearMap.charpoly_natDegree, Module.finrank_zero_of_subsingleton])
  refine ⟨fun i => ?_, fun α hα => ?_⟩
  · rw [h1, coeff_one]
    split_ifs
    · exact ⟨1, map_one _⟩
    · exact ⟨0, map_zero _⟩
  · rw [h1, aroots_one] at hα
    exact absurd hα (Multiset.notMem_zero α)

end ZetaSanity
