/-
The formal fibre integral of a perturbed quadratic exponent exists.
-/
import Canon.Lemmas.FieldTheory.BVBFV.FormalIntegral.Frame
import Canon.Lemmas.FieldTheory.BVBFV.Gaussian.AdaptedBasis
import Mathlib.RingTheory.LaurentSeries
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean

/-!
# Existence of the formal fibre integral

Let the values lie in a complete valued field over the complex numbers, in which the root of
Planck's constant has order one, such as the formal Laurent series in this root.  Let the classical
part of an action have no linear term on a Lagrangian subspace, and a nondegenerate quadratic term.
Then the stationary phase series of the exponential of the action converges, whatever the terms of
higher order are, and so the fibre integral exists.  It commutes with the Laplacians.

## Main results

* `isOrderFiltration_orderStep`: the orders of a complete valued field.
* `IsPerturbation.existsUnique_isBVPushforward`: the fibre integral exists.
* `IsPerturbation.isBVPushforward_laplacian`: the fibre integral of the Laplacian.
* `existsUnique_isBVPushforward_formal`, `isBVPushforward_laplacian_formal`: the same with values in
  the Laurent series.
-/

open Module Filter Topology
open BVBFV
open scoped WithZero

noncomputable section

namespace Supplements.FibreIntegral

section Filtration

variable {K : Type*} [Field K] [Valued K ℤᵐ⁰]

/-- A series in a complete valued field converges when its terms have growing orders. -/
theorem summable_of_eventually_le [CompleteSpace K] {f : ℕ → K}
    (h : ∀ N : ℤ, ∀ᶠ k in atTop, Valued.v (f k) ≤ WithZero.exp N) : Summable f := by
  have : NonarchimedeanAddGroup K :=
    { is_nonarchimedean := fun U hU => by
        obtain ⟨γ, hγ⟩ := Valued.mem_nhds_zero.1 hU
        exact ⟨⟨Valued.v.restrict.ltAddSubgroup γ, Valued.isOpen_ball _ _⟩, hγ⟩ }
  refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
  rw [Nat.cofinite_eq_atTop, tendsto_def]
  intro U hU
  obtain ⟨γ, hγ⟩ := Valued.mem_nhds_zero.1 hU
  have h0 : MonoidWithZeroHom.ValueGroup₀.embedding γ.1 ≠ 0 := by simp
  filter_upwards [h (WithZero.log (MonoidWithZeroHom.ValueGroup₀.embedding γ.1) - 1)] with k hk
  refine hγ ?_
  rw [Set.mem_ofPred_eq, Valuation.restrict_lt_iff_lt_embedding]
  refine lt_of_le_of_lt hk ?_
  conv_rhs => rw [← WithZero.exp_log h0]
  rw [WithZero.exp_lt_exp]
  omega

variable [Algebra ℂ K]

/-- The elements whose order is at least `-a / 3`. -/
def orderStep (hc : ∀ z : ℂ, Valued.v (algebraMap ℂ K z) ≤ 1) (a : ℤ) : Submodule ℂ K where
  carrier := {x | Valued.v x ^ 3 ≤ WithZero.exp a}
  add_mem' {x y} hx hy := by
    rcases le_max_iff.1 (Valued.v.map_add x y) with h | h
    · exact (pow_le_pow_left' h 3).trans hx
    · exact (pow_le_pow_left' h 3).trans hy
  zero_mem' := by simp
  smul_mem' z x hx := by
    rw [Set.mem_ofPred_eq, Algebra.smul_def, map_mul, mul_pow]
    exact mul_le_of_le_one_of_le (pow_le_one' (hc z) 3) hx

/-- **The orders of a complete valued field** over the complex numbers give a filtration in which
series of growing orders converge. -/
theorem isOrderFiltration_orderStep [CompleteSpace K]
    (hc : ∀ z : ℂ, Valued.v (algebraMap ℂ K z) ≤ 1) {s : K}
    (hs : Valued.v s = WithZero.exp (-1)) : IsOrderFiltration (orderStep hc) s where
  ne_zero := (Valuation.ne_zero_iff _).1 (hs ▸ WithZero.exp_ne_zero)
  gradedMonoid :=
    { one_mem := by
        show Valued.v (1 : K) ^ 3 ≤ WithZero.exp 0
        simp
      mul_mem := fun i j x y hx hy => by
        show Valued.v (x * y) ^ 3 ≤ WithZero.exp (i + j)
        rw [map_mul, mul_pow, WithZero.exp_add]
        exact mul_le_mul' hx hy }
  monotone := fun i j hij x hx => le_trans hx (WithZero.exp_le_exp.2 hij)
  mem := by
    show Valued.v s ^ 3 ≤ _
    rw [hs, ← WithZero.exp_nsmul]
    exact le_rfl
  inv_mem := by
    show Valued.v s⁻¹ ^ 3 ≤ _
    rw [map_inv₀, hs, ← WithZero.exp_neg, ← WithZero.exp_nsmul]
    exact le_rfl
  summable := fun a f hf => summable_of_eventually_le fun N => by
    filter_upwards [eventually_ge_atTop (a - 3 * N).toNat] with k hk
    have h1 : Valued.v (f k) ^ 3 ≤ WithZero.exp N ^ 3 := le_trans (hf k) (by
      rw [← WithZero.exp_nsmul, WithZero.exp_le_exp, nsmul_eq_mul]
      push_cast
      omega)
    exact le_of_pow_le_pow_left₀ three_ne_zero zero_le h1

end Filtration

variable {V : ℤ → Type} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]
  {V₀ : ℤ → Type} [∀ g, AddCommGroup (V₀ g)] [∀ g, Module ℝ (V₀ g)]
  {b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ} {Φ : ∀ g, V₀ g →ₗ[ℝ] V g} {L : ∀ g, Submodule ℝ (V g)}

/-- **The matrix of a nondegenerate form of degree zero** in an adapted basis is invertible. -/
theorem det_ne_zero_of_nondegenerate {m : ℕ} {u : GradedBasis V₀} {e f : Fin m → Σ g, V g}
    {v : GradedBasis V} (had : IsAdapted b Φ L u e f v) {Q : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ}
    (hdeg : ∀ g h, ∀ x ∈ L g, ∀ y ∈ L h, Q g h x y ≠ 0 → g + h = 0)
    (hQ : ∀ g, ∀ x ∈ L g, (∀ h, ∀ y ∈ L h, Q g h x y = 0) → x = 0) :
    (Matrix.of fun r s => Q (e r).1 (e s).1 (e r).2 (e s).2).det ≠ 0 := by
  classical
  intro hdet
  obtain ⟨c, hc, hcq⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hdet
  refine hc (funext fun t => ?_)
  set k := (e t).1 with hk
  have hval (G : ∀ g, V g →ₗ[ℝ] ℝ) (p : Σ g, V g) :
      G k (componentMap k p.1 p.2) = if p.1 = k then G p.1 p.2 else 0 := by
    obtain ⟨g, z⟩ := p
    split_ifs with h
    · dsimp only at h
      subst h
      rw [componentMap_self]
      rfl
    · simp [componentMap, show ¬ g = k from h]
  set x : V k := ∑ r, c r • componentMap k (e r).1 (e r).2
  have hx : x ∈ L k := Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ <| by
    have h1 (p : Σ g, V g) (hp : p.2 ∈ L p.1) : componentMap k p.1 p.2 ∈ L k := by
      obtain ⟨g, z⟩ := p
      by_cases hg : g = k
      · subst hg
        simpa using hp
      · simp [componentMap, hg]
    exact h1 _ (had.mem r)
  have hG (G : ∀ g, V g →ₗ[ℝ] ℝ) :
      G k x = ∑ r, c r * if (e r).1 = k then G (e r).1 (e r).2 else 0 := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun r _ => (map_smul _ _ _).trans (congrArg _ (hval G (e r)))
  have hx0 : x = 0 := hQ _ _ hx fun h y hy => by
    rw [had.linear_expansion (fun h => Q k h x) hy]
    refine Finset.sum_eq_zero fun s _ => smul_eq_zero_of_right _ ?_
    have h1 : ∑ r, c r * Q (e r).1 (e s).1 (e r).2 (e s).2 = 0 := congrFun hcq s
    refine (hG fun g => (Q g (e s).1).flip (e s).2).trans ?_
    by_cases hk : k + (e s).1 = 0
    · refine (Finset.sum_congr rfl fun r _ => ?_).trans h1
      split_ifs with hr
      · rfl
      · exact congrArg _ (by_contra fun h =>
          hr (by have := hdeg _ _ _ (had.mem r) _ (had.mem s) (Ne.symm h); omega))
    · refine Finset.sum_eq_zero fun r _ => mul_eq_zero_of_right _ ?_
      split_ifs with hr
      · exact by_contra fun h => hk (hr ▸ hdeg _ _ _ (had.mem r) _ (had.mem s) h)
      · rfl
  have h1 := hG fun g => (b g (f t).1).flip (f t).2
  rw [hx0, map_zero, Finset.sum_eq_single t] at h1
  · simpa [hk, had.dual] using h1.symm
  · intro r _ hr
    simp [had.dual, hr]
  · simp

variable {B : GradedSpace.{0}} {Q : ∀ g h, V g → V h → ℝ}

namespace IsPerturbation

variable {K : Type*} [Field K] [Algebra ℂ K] [TopologicalSpace K] [IsTopologicalDivisionRing K]
  [T2Space K] {F : ℤ → Submodule ℂ K} {s : K}
  {A : List ((GradedSpace.ofDegrees V).prod B).Point → K} (hA : IsPerturbation F L Q A)
  (hF : IsOrderFiltration F s)
  {P : GradedBasis V → List ((GradedSpace.ofDegrees V).prod B).Point → K}
  (hP : ∀ v, P v ∈ formalFunctions _ K) {a : ℤ} (hPa : ∀ v l, P v l ∈ F a)

include hA hF hP hPa

/-- **The fibre integral of a perturbed quadratic exponent exists**, if the quadratic term is
nondegenerate on `L`. -/
theorem existsUnique_isBVPushforward (hb : IsOddSymplectic b)
    (hb₀ : IsOddSymplectic fun g h => (b g h).compl₁₂ (Φ g) (Φ h))
    (hL : IsLagrangianIn b L (orthogonal b fun k => LinearMap.range (Φ k))) (hQe : IsEvenForm Q)
    (hQdeg : ∀ g h, ∀ x ∈ L g, ∀ y ∈ L h, Q g h x y ≠ 0 → g + h = 0)
    (hQ : ∀ g, ∀ x ∈ L g, (∀ h, ∀ y ∈ L h, Q g h x y = 0) → x = 0)
    (hΨ : IsHalfDensity fun v => mul (exp ((algebraMap ℂ K Complex.I * (s ^ 2)⁻¹) • A)) (P v)) :
    ∃! Ψ₀, IsBVPushforward b Φ L Q s
      (fun v => mul (exp ((algebraMap ℂ K Complex.I * (s ^ 2)⁻¹) • A)) (P v)) Ψ₀ := by
  have hframe (u : GradedBasis V₀) : ∃ (m : ℕ) (e f : Fin m → Σ g, V g) (v : GradedBasis V)
      (F₀ : List ((GradedSpace.ofDegrees V₀).prod B).Point → K),
      IsFibreFrame b Φ L u e f v ∧ IsFrameValue Q s e ((fibreMap Φ e).comap
        (mul (exp ((algebraMap ℂ K Complex.I * (s ^ 2)⁻¹) • A)) (P v))) F₀ := by
    obtain ⟨m, e, f, v, hv⟩ := hb.exists_adapted_basis hb₀ (fun _ _ _ _ => rfl) hL u
    obtain ⟨F₀, hF₀⟩ := hA.exists_isFrameValue (Φ := Φ) hF hQe (hP v) (hPa v) hv.mem (by
      obtain ⟨Q', hQ', -⟩ := hQe
      obtain rfl := funext fun g => funext fun k => funext fun x => funext fun y => hQ' g k x y
      exact det_ne_zero_of_nondegenerate hv hQdeg hQ)
    exact ⟨m, e, f, v, F₀, isFibreFrame_iff_isAdapted.2 hv, hF₀⟩
  choose m e f v F₀ hf hF₀ using hframe
  have h : IsBVPushforward b Φ L Q s
      (fun v => mul (exp ((algebraMap ℂ K Complex.I * (s ^ 2)⁻¹) • A)) (P v)) F₀ :=
    isBVPushforward_of_isFrameValue hF.ne_zero hb hb₀ hL hQe hΨ
      (fun v => mul_mem (exp_mem (Submodule.smul_mem _ _ hA.mem)) (hP v))
      fun u => ⟨m u, e u, f u, v u, hf u, hF₀ u⟩
  exact ⟨F₀, h, fun F₁ h₁ => h₁.unique h⟩

/-- **The fibre integral of the Laplacian** of a perturbed quadratic exponent is the Laplacian of
the fibre integral. -/
theorem isBVPushforward_laplacian
    {Ψ₀ : GradedBasis V₀ → List ((GradedSpace.ofDegrees V₀).prod B).Point → K}
    (h : IsBVPushforward b Φ L Q s
      (fun v => mul (exp ((algebraMap ℂ K Complex.I * (s ^ 2)⁻¹) • A)) (P v)) Ψ₀) :
    IsBVPushforward b Φ L Q s
      (fun v => laplacian b (mul (exp ((algebraMap ℂ K Complex.I * (s ^ 2)⁻¹) • A)) (P v)))
      fun u => laplacian (fun g h => (b g h).compl₁₂ (Φ g) (Φ h)) (Ψ₀ u) := by
  obtain ⟨hs, hb, hb₀, hL, hQ, hΨ, hΨv, hframe, hval⟩ := h
  refine isBVPushforward_of_isFrameValue hs hb hb₀ hL hQ (fun v v' => ?_)
    (fun v => FurtherNotions.OddSymplectic.laplacian_mem hb (hΨv v)) fun u => ?_
  · have h1 (c : ℝ) (f : List ((GradedSpace.ofDegrees V).prod B).Point → K) :
        c • f = algebraMap ℝ K c • f := funext fun l => Algebra.smul_def c (f l)
    refine (congrArg (laplacian b) (hΨ v v')).trans ?_
    rw [h1, laplacian_smul hb, h1]
  · obtain ⟨m, e, f, v, hf⟩ := hframe u
    exact ⟨m, e, f, v, hf, hA.isFrameValue_laplacian hF hQ (hP v) (hPa v) hb hb₀ hL
      (isFibreFrame_iff_isAdapted.1 hf) (hval u m e f v hf)⟩

end IsPerturbation

section LaurentSeries

/-- The real numbers act on the Laurent series through the complex numbers. -/
theorem algebra_laurentSeries_eq :
    (inferInstance : Algebra ℝ (LaurentSeries ℂ)) = Algebra.complexToReal :=
  Algebra.algebra_ext _ _ fun r => by
    show HahnSeries.ofPowerSeries ℤ ℂ (algebraMap ℝ (PowerSeries ℂ) r) =
      HahnSeries.ofPowerSeries ℤ ℂ (algebraMap ℂ (PowerSeries ℂ) r)
    rw [PowerSeries.algebraMap_apply, PowerSeries.algebraMap_apply]
    rfl

/-- A function with values in the Laurent series is formal when its coefficients are. -/
theorem mem_formalFunctions_of_coeff {W : GradedSpace.{0}} {f : List W.Point → LaurentSeries ℂ}
    (hf : ∀ n, (fun l => (f l).coeff n) ∈ formalFunctions W ℂ) :
    f ∈ @formalFunctions W (LaurentSeries ℂ) _ Algebra.complexToReal := by
  refine ⟨fun pre post i v v' => ?_, fun pre post i c v => ?_, fun pre post x y => ?_⟩
  · ext n
    exact (hf n).1 pre post i v v'
  · ext n
    refine ((hf n).2.1 pre post i c v).trans ?_
    show _ = (algebraMap ℂ (LaurentSeries ℂ) c * f (pre ++ ⟨i, v⟩ :: post)).coeff n
    rw [LaurentSeries.algebraMap_apply, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul]
    exact (Complex.coe_smul c _).symm
  · ext n
    refine ((hf n).2.2 pre post x y).trans ?_
    rcases Int.units_eq_one_or (W.degree x.1 * W.degree y.1).negOnePow with h | h
    · simp [koszulSign, h]
    · simp only [koszulSign, h, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
      exact (neg_one_mul _).trans
        (congrArg (HahnSeries.coeff · n) (neg_one_mul (f (pre ++ y :: x :: post)))).symm

/-- The complex numbers have no negative orders. -/
theorem valuation_algebraMap_le (z : ℂ) : Valued.v (algebraMap ℂ (LaurentSeries ℂ) z) ≤ 1 := by
  rw [LaurentSeries.algebraMap_apply]
  exact (LaurentSeries.valuation_le_iff_coeff_lt_eq_zero ℂ (D := 0)).2 fun n hn =>
    HahnSeries.coeff_single_of_ne hn.ne

/-- A Laurent series lies in a step of the filtration when its coefficients of low orders are
zero. -/
theorem mem_orderStep_of_coeff {x : LaurentSeries ℂ} {k a : ℤ} (hx : ∀ n < k, x.coeff n = 0)
    (hk : -3 * k ≤ a) : x ∈ orderStep valuation_algebraMap_le a :=
  (pow_le_pow_left' ((LaurentSeries.valuation_le_iff_coeff_lt_eq_zero ℂ).2 hx) 3).trans (by
    rw [← WithZero.exp_nsmul, WithZero.exp_le_exp, nsmul_eq_mul]
    push_cast
    omega)

variable {A P : List ((GradedSpace.ofDegrees V).prod B).Point → LaurentSeries ℂ}
  (hA : ∀ n, (fun l => (A l).coeff n) ∈ formalFunctions _ ℂ) (hdeg : HasDegree 0 A)
  (h0 : A [] = 0) (hA₀ : ∀ l, ∀ n < 0, (A l).coeff n = 0)
  (hA₁ : ∀ g, ∀ x ∈ L g, ∀ n < 2, (A [leftPoint B x]).coeff n = 0)
  (hA₂ : ∀ g h, ∀ x ∈ L g, ∀ y ∈ L h, (A [leftPoint B x, leftPoint B y]).coeff 0 = Q g h x y)

include hA hdeg h0 hA₀ hA₁ hA₂ in
/-- **A formal action is a perturbation** of the quadratic term of its classical part, if its terms
of the orders zero and one have no linear term on `L`. -/
theorem isPerturbation_laurentSeries :
    IsPerturbation (orderStep valuation_algebraMap_le) L Q A where
  mem := mem_formalFunctions_of_coeff hA
  twist_eq k := by rw [twist_of_hasDegree hdeg, koszulSign_zero_right, one_smul]
  nil := h0
  bounded l := mem_orderStep_of_coeff (hA₀ l) (by norm_num)
  linear g x hx := mem_orderStep_of_coeff (hA₁ g x hx) (by norm_num)
  quadratic g h x hx y hy := mem_orderStep_of_coeff (k := 1) (fun n hn => by
    show (_ - algebraMap ℂ (LaurentSeries ℂ) (Q g h x y : ℂ)).coeff n = 0
    rw [LaurentSeries.algebraMap_apply, HahnSeries.coeff_sub, HahnSeries.C_apply]
    obtain rfl | hn' := eq_or_ne n 0
    · rw [hA₂ g h x hx y hy, HahnSeries.coeff_single_same, sub_self]
    · rw [hA₀ _ n (by omega), HahnSeries.coeff_single_of_ne hn', sub_self]) (by norm_num)

variable (hP : ∀ n, (fun l => (P l).coeff n) ∈ formalFunctions _ ℂ) {N : ℤ}
  (hPN : ∀ l, ∀ n < N, (P l).coeff n = 0) {T : GradedBasis V → ℂ}

/-- The integrand in the two descriptions of the exponential. -/
theorem smul_mul_exponential_eq (v : GradedBasis V) :
    T v • mul (exponential ((HahnSeries.single (-2) Complex.I : LaurentSeries ℂ) • A)
      (by simp [h0])) P = mul (@exp _ (LaurentSeries ℂ) _ Algebra.complexToReal
        ((algebraMap ℂ (LaurentSeries ℂ) Complex.I * (HahnSeries.single 1 1 ^ 2)⁻¹) • A))
          (algebraMap ℂ (LaurentSeries ℂ) (T v) • P) := by
  rw [show algebraMap ℂ (LaurentSeries ℂ) Complex.I * (HahnSeries.single 1 1 ^ 2)⁻¹ =
    HahnSeries.single (-2) Complex.I by
      rw [LaurentSeries.algebraMap_apply, HahnSeries.C_apply, HahnSeries.single_pow,
        HahnSeries.inv_single, HahnSeries.single_mul_single]
      simp, mul_smul', exponential_eq_exp, ← algebra_laurentSeries_eq]
  funext l
  rw [Pi.smul_apply, Pi.smul_apply, LaurentSeries.algebraMap_apply, smul_eq_mul,
    HahnSeries.C_mul_eq_smul]

include hA hdeg hA₀ hA₁ hA₂ hP hPN

/-- **The formal fibre integral exists.**  Let the action `A` be a power series in the root of a
formal Planck's constant `ħ`, with formal functions as coefficients.  Let its classical part have no
linear term on the Lagrangian subspace `L` and the nondegenerate quadratic term `Q`, and let the
term of order one have no linear term there.  Then the half-density `T exp (i A / ħ) P`, with `P` a
Laurent series of formal functions, has exactly one fibre integral over `L`. -/
theorem existsUnique_isBVPushforward_formal (hb : IsOddSymplectic b)
    (hb₀ : IsOddSymplectic fun g h => (b g h).compl₁₂ (Φ g) (Φ h))
    (hL : IsLagrangianIn b L (orthogonal b fun k => LinearMap.range (Φ k)))
    (hQe : IsEvenForm Q) (hQ : ∀ g, ∀ x ∈ L g, (∀ h, ∀ y ∈ L h, Q g h x y = 0) → x = 0)
    (hT : IsHalfDensity T) :
    ∃! Ψ₀, IsBVPushforward b Φ L Q (HahnSeries.single 1 1)
      (fun v => T v • mul (exponential ((HahnSeries.single (-2) Complex.I : LaurentSeries ℂ) • A)
        (by simp [h0])) P) Ψ₀ := by
  simp only [smul_mul_exponential_eq h0]
  refine (isPerturbation_laurentSeries hA hdeg h0 hA₀ hA₁ hA₂).existsUnique_isBVPushforward
    (isOrderFiltration_orderStep _ (LaurentSeries.valuation_single_zpow ℂ 1))
    (fun v => Submodule.smul_mem _ _ (mem_formalFunctions_of_coeff hP))
    (a := -3 * N) (fun v l => ?_) hb hb₀ hL hQe (fun g h x hx y hy hne => ?_) hQ fun v v' => ?_
  · rw [Pi.smul_apply, smul_eq_mul, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (mem_orderStep_of_coeff (hPN l) le_rfl)
  · by_contra hgh
    refine hne (Complex.ofReal_injective ((hA₂ g h x hx y hy).symm.trans ?_))
    rw [hdeg [leftPoint B x, leftPoint B y] (by simpa [GradedSpace.listDegree, leftPoint,
      GradedSpace.prod, GradedSpace.ofDegrees] using hgh)]
    rfl
  · dsimp only
    rw [hT v v', mul_smul', mul_smul']
    funext l
    show algebraMap ℂ (LaurentSeries ℂ) (|berezinian v v'| ^ (1 / 2 : ℝ) • T v) * _ =
      algebraMap ℂ (LaurentSeries ℂ) (|berezinian v v'| ^ (1 / 2 : ℝ) : ℝ) * (_ * _)
    rw [Complex.real_smul, map_mul, mul_assoc]

/-- **The formal fibre integral commutes with the Laplacians.** -/
theorem isBVPushforward_laplacian_formal
    {Ψ₀ : GradedBasis V₀ → List ((GradedSpace.ofDegrees V₀).prod B).Point → LaurentSeries ℂ}
    (h : IsBVPushforward b Φ L Q (HahnSeries.single 1 1)
      (fun v => T v • mul (exponential ((HahnSeries.single (-2) Complex.I : LaurentSeries ℂ) • A)
        (by simp [h0])) P) Ψ₀) :
    IsBVPushforward b Φ L Q (HahnSeries.single 1 1) (fun v => laplacian b (T v •
        mul (exponential ((HahnSeries.single (-2) Complex.I : LaurentSeries ℂ) • A)
          (by simp [h0])) P))
      fun u => laplacian (fun g h => (b g h).compl₁₂ (Φ g) (Φ h)) (Ψ₀ u) := by
  simp only [smul_mul_exponential_eq h0] at h ⊢
  have h1 := (isPerturbation_laurentSeries hA hdeg h0 hA₀ hA₁ hA₂).isBVPushforward_laplacian
    (isOrderFiltration_orderStep _ (LaurentSeries.valuation_single_zpow ℂ 1))
    (fun v => Submodule.smul_mem _ _ (mem_formalFunctions_of_coeff hP)) (a := -3 * N)
    (fun v l => by
      rw [Pi.smul_apply, smul_eq_mul, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ (mem_orderStep_of_coeff (hPN l) le_rfl)) h
  rw [← algebra_laurentSeries_eq] at h1 ⊢
  exact h1

end LaurentSeries

end Supplements.FibreIntegral
