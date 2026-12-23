/-
Tests for bundles and connections on the formal disc.
-/
import Canon.AlgebraicGeometry.FormalDisc.Connection
import Canon.AffineGroup.LieAlgebra
import Canon.RingTheory.LaurentSeries.Derivation.Sanity
import Canon.Lemmas.Hopf.GeneralLinearTwo
import Canon.Lemmas.CharacterStack.QuadraticTorsor
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.LinearAlgebra.Contraction
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.Etale.Field
import Mathlib.Algebra.TrivSqZeroExt.Basic

/-!
# Tests for connections on the formal disc

* the forms with coefficients in `k` are the Lie algebra, and for a group of finite type the
  forms with coefficients in `S` are `𝔤 ⊗ S`;
* gauge transformations act; for `𝔾ₘ` they subtract the logarithmic derivative, constant ones
  act by `Ad` alone, and for `GL₂` an upper triangular unipotent one is computed;
* the trivial torsor is a family on the punctured disc; a section over a cover is the same as a
  map of torsors to the trivial one; the square root of `t` is a `μ₂`-torsor over `k⸨t⸩` that
  is not a family on the punctured disc;
* the square roots of `-1` over `ℚ` are families on the disc and on the punctured disc without
  a section;
* connections are `𝔤 ⊗ R⟦t⟧` and `𝔤 ⊗ R⸨t⸩`; for `𝔾ₘ` they are the series themselves.
-/

noncomputable section

namespace FormalDisc.Tests

open scoped LaurentSeries PowerSeries TensorProduct
open WithConv

universe u

open AffineGroup

section Forms

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {S : Type u} [CommRing S] [Algebra k S]

theorem mem_lieForms_iff_mem_lieAlgebra (D : H →ₗ[k] k) :
    D ∈ lieForms k H k ↔ toConv D ∈ AffineGroup.lieAlgebra k H :=
  Iff.rfl

/-- The span of `1` and of the products of two functions vanishing at the unit. -/
def tangentKernel (k H : Type u) [Field k] [CommRing H] [HopfAlgebra k H] : Submodule k H :=
  Submodule.span k (insert 1 (Set.range fun p : H × H =>
    (p.1 - algebraMap k H (Coalgebra.counit p.1)) *
      (p.2 - algebraMap k H (Coalgebra.counit p.2))))

theorem mul_eq_add_smul (a b : H) :
    a * b = (a - algebraMap k H (Coalgebra.counit a)) *
        (b - algebraMap k H (Coalgebra.counit b)) + Coalgebra.counit (R := k) a • b +
      Coalgebra.counit (R := k) b • a -
        (Coalgebra.counit (R := k) a * Coalgebra.counit (R := k) b) • (1 : H) := by
  simp only [Algebra.smul_def, map_mul]
  ring

theorem mem_lieForms_iff (φ : H →ₗ[k] S) :
    φ ∈ lieForms k H S ↔ tangentKernel k H ≤ LinearMap.ker φ := by
  constructor
  · intro hφ
    rw [tangentKernel, Submodule.span_le]
    rintro _ (rfl | ⟨⟨a, b⟩, rfl⟩)
    · have h := hφ 1 1
      simp only [mul_one, Bialgebra.counit_one, map_one, one_mul] at h
      change φ 1 = 0
      linear_combination -h
    · change φ _ = 0
      rw [hφ]
      simp only [map_sub, Bialgebra.counit_algebraMap, sub_self, map_zero, zero_mul, mul_zero,
        add_zero]
  · intro hN a b
    have h1 : φ 1 = 0 := hN (Submodule.subset_span (Set.mem_insert _ _))
    have h2 : φ ((a - algebraMap k H (Coalgebra.counit a)) *
        (b - algebraMap k H (Coalgebra.counit b))) = 0 :=
      hN (Submodule.subset_span (Set.mem_insert_of_mem _ ⟨(a, b), rfl⟩))
    rw [mul_eq_add_smul (k := k) a b, map_sub, map_add, map_add, map_smul, map_smul, map_smul, h1, h2,
      smul_zero, zero_add, sub_zero, Algebra.smul_def, Algebra.smul_def]
    ring

theorem finite_quotient_tangentKernel [Algebra.FiniteType k H] :
    Module.Finite k (H ⧸ tangentKernel k H) := by
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := k) (A := H)
  have hone : (1 : H) ∈ tangentKernel k H := Submodule.subset_span (Set.mem_insert _ _)
  let T : Subalgebra k H := (Submodule.span k (s : Set H) ⊔ tangentKernel k H).toSubalgebra
    (Submodule.mem_sup_right hone) fun x y hx hy => by
      rw [mul_eq_add_smul (k := k) x y]
      refine Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_
        (Submodule.smul_mem _ _ hy)) (Submodule.smul_mem _ _ hx))
        (Submodule.smul_mem _ _ (Submodule.mem_sup_right hone))
      exact Submodule.mem_sup_right
        (Submodule.subset_span (Set.mem_insert_of_mem _ ⟨(x, y), rfl⟩))
  have hT : ∀ h : H, h ∈ Submodule.span k (s : Set H) ⊔ tangentKernel k H := fun h =>
    (Algebra.adjoin_le fun x hx => Submodule.mem_sup_left (Submodule.subset_span hx) :
      Algebra.adjoin k (s : Set H) ≤ T) (hs ▸ Algebra.mem_top)
  refine Module.Finite.of_surjective
    ((tangentKernel k H).mkQ ∘ₗ (Submodule.span k (s : Set H)).subtype) ?_
  intro q
  obtain ⟨h, rfl⟩ := (tangentKernel k H).mkQ_surjective q
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (hT h)
  refine ⟨⟨y, hy⟩, ?_⟩
  simp [(Submodule.Quotient.mk_eq_zero _).2 hz]

/-- For a group of finite type the forms with coefficients in `S` are `𝔤 ⊗ S`. -/
theorem exists_equiv_lieForms [Algebra.FiniteType k H] :
    ∃ e : lieForms k H k ⊗[k] S ≃ lieForms k H S,
      ∀ (X : lieForms k H k) (s : S) (h : H), (e (X ⊗ₜ s)).1 h = X.1 h • s := by
  set N := tangentKernel k H
  have : Module.Finite k (H ⧸ N) := finite_quotient_tangentKernel
  have hV : lieForms k H k = N.dualAnnihilator := by
    ext X
    rw [Submodule.mem_dualAnnihilator, mem_lieForms_iff]
    exact ⟨fun h w hw => h hw, fun h w hw => h w hw⟩
  let E1 : lieForms k H k ≃ₗ[k] Module.Dual k (H ⧸ N) :=
    (LinearEquiv.ofEq _ _ hV).trans N.dualQuotEquivDualAnnihilator.symm
  have hE1 : ∀ (X : lieForms k H k) (h : H), E1 X (N.mkQ h) = X.1 h := by
    intro X h
    have := N.dualQuotEquivDualAnnihilator.apply_symm_apply (LinearEquiv.ofEq _ _ hV X)
    exact congrArg (fun f : N.dualAnnihilator => f.1 h) this
  let E3 : (H ⧸ N →ₗ[k] S) ≃ lieForms k H S :=
    { toFun := fun ψ => ⟨ψ ∘ₗ N.mkQ, (mem_lieForms_iff _).2 fun w hw => by
        simp [(Submodule.Quotient.mk_eq_zero N).2 hw]⟩
      invFun := fun φ => N.liftQ φ.1 ((mem_lieForms_iff _).1 φ.2)
      left_inv := fun ψ => Submodule.linearMap_qext _ (Submodule.liftQ_mkQ _ _ _)
      right_inv := fun φ => Subtype.ext (by simp [Submodule.liftQ_mkQ]) }
  refine ⟨(E1.rTensor S).toEquiv.trans ((dualTensorHomEquiv k (H ⧸ N) S).toEquiv.trans E3), ?_⟩
  intro X s h
  simp only [Equiv.trans_apply, LinearEquiv.coe_toEquiv, LinearEquiv.rTensor_tmul]
  change E1 X (N.mkQ h) • s = X.1 h • s
  rw [hE1]

/-- Connections on the disc are the elements of `𝔤 ⊗ R⟦t⟧`. -/
theorem exists_equiv_connection [Algebra.FiniteType k H] {R : Type u} [CommRing R]
    [Algebra k R] :
    ∃ e : lieForms k H k ⊗[k] R⟦X⟧ ≃ Connection k H R,
      ∀ (X : lieForms k H k) (s : R⟦X⟧) (h : H), (e (X ⊗ₜ s)).1 h = X.1 h • s :=
  exists_equiv_lieForms

/-- Connections on the punctured disc are the elements of `𝔤 ⊗ R⸨t⸩`. -/
theorem exists_equiv_puncturedConnection [Algebra.FiniteType k H] {R : Type u} [CommRing R]
    [Algebra k R] :
    letI : Module k R⸨X⸩ := Algebra.toModule
    ∃ e : lieForms k H k ⊗[k] R⸨X⸩ ≃ PuncturedConnection k H R,
      ∀ (X : lieForms k H k) (s : R⸨X⸩) (h : H),
        (e (X ⊗ₜ s)).1 h = algebraMap k R⸨X⸩ (X.1 h) * s :=
  exists_equiv_lieForms.imp fun _ he X s h => (he X s h).trans (Algebra.smul_def _ _)

end Forms

section Action

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {R : Type u} [CommRing R] [Algebra k R]

omit [Algebra.FiniteType k H] in
theorem logDerivative_eq_zero {S : Type u} [CommRing S] [Algebra k S] (D : Derivation k S S)
    (g : Points k H S) (hg : ∀ x, D (g.hom x) = 0) : logDerivative D g = 0 := by
  have e : toConv ((D : S →ₗ[k] S) ∘ₗ g.hom.toLinearMap) = 0 :=
    WithConv.ofConv_injective (LinearMap.ext hg)
  rw [logDerivative, e, zero_mul]

theorem connection_gauge_one (φ : Connection k H R) : Connection.gauge 1 φ = φ :=
  AffineGroup.gauge_one _ φ

theorem connection_gauge_mul (g h : Points k H R⟦X⟧) (φ : Connection k H R) :
    Connection.gauge (g * h) φ = Connection.gauge g (Connection.gauge h φ) :=
  AffineGroup.gauge_mul _ g h φ

theorem puncturedConnection_gauge_one (φ : PuncturedConnection k H R) :
    AffineGroup.gauge (LaurentSeries.derivationT k R) 1 φ = φ :=
  AffineGroup.gauge_one _ φ

theorem puncturedConnection_gauge_mul (g h : Points k H R⸨X⸩)
    (φ : PuncturedConnection k H R) :
    AffineGroup.gauge (LaurentSeries.derivationT k R) (g * h) φ =
      AffineGroup.gauge (LaurentSeries.derivationT k R) g (AffineGroup.gauge (LaurentSeries.derivationT k R) h φ) :=
  AffineGroup.gauge_mul _ g h φ

/-- A point with constant coefficients acts by the adjoint action alone. -/
theorem gauge_of_derivative_eq_zero (g : Points k H R⸨X⸩)
    (hg : ∀ x, LaurentSeries.derivationT k R (g.hom x) = 0) (φ : PuncturedConnection k H R) :
    toConv (AffineGroup.gauge (LaurentSeries.derivationT k R) g φ).1 = g.toLinear * toConv φ.1 * g⁻¹.toLinear := by
  have h : logDerivative (LaurentSeries.derivationT k R) g = 0 :=
    logDerivative_eq_zero _ g hg
  rw [toConv_gauge, h, sub_zero]

end Action

section Multiplicative

open LaurentPolynomial

variable {k : Type u} [Field k] {R : Type u} [CommRing R] [Algebra k R]

theorem gauge_multiplicative (D : Derivation k R R) (g : Points k k[T;T⁻¹] R)
    (φ : lieForms k k[T;T⁻¹] R) :
    (AffineGroup.gauge D g φ).1 (T 1) = φ.1 (T 1) - D (g.hom (T 1)) * g⁻¹.hom (T 1) := by
  have hu : g.hom (T 1) * g⁻¹.hom (T 1) = 1 := by
    rw [Points.inv_hom_apply, LaurentPolynomial.antipode_T, ← map_mul, ← T_add]
    simp
  change (g.toLinear * toConv φ.1 * g⁻¹.toLinear - logDerivative D g).ofConv (T 1) = _
  simp only [logDerivative, WithConv.ofConv_sub, LinearMap.sub_apply, LinearMap.convMul_apply,
    LaurentPolynomial.comul_T, TensorProduct.map_tmul, LinearMap.mul'_apply]
  change g.hom (T 1) * φ.1 (T 1) * g⁻¹.hom (T 1) - D (g.hom (T 1)) * g⁻¹.hom (T 1) = _
  linear_combination φ.1 (T 1) * hu

/-- On the disc the gauge transformation by a unit `u` is `f ↦ f - u'/u`. -/
theorem connection_gauge_multiplicative (g : Points k k[T;T⁻¹] R⟦X⟧)
    (φ : Connection k k[T;T⁻¹] R) :
    (Connection.gauge g φ).1 (T 1) =
      φ.1 (T 1) - PowerSeries.derivative R (g.hom (T 1)) * g⁻¹.hom (T 1) :=
  gauge_multiplicative _ g φ

/-- On the punctured disc the gauge transformation by `t` subtracts `t⁻¹`. -/
theorem puncturedConnection_gauge_t (g : Points k k[T;T⁻¹] R⸨X⸩)
    (hg : g.hom (T 1) = HahnSeries.single 1 1) (φ : PuncturedConnection k k[T;T⁻¹] R) :
    (AffineGroup.gauge (LaurentSeries.derivationT k R) g φ).1 (T 1) = φ.1 (T 1) - HahnSeries.single (-1) 1 := by
  have hu : g.hom (T 1) * g⁻¹.hom (T 1) = 1 := by
    rw [Points.inv_hom_apply, LaurentPolynomial.antipode_T, ← map_mul, ← T_add]
    simp
  have hinv : g⁻¹.hom (T 1) = HahnSeries.single (-1) 1 := by
    calc g⁻¹.hom (T 1) =
        (HahnSeries.single (-1) 1 * HahnSeries.single 1 1) * g⁻¹.hom (T 1) := by
          rw [HahnSeries.single_mul_single, neg_add_cancel, mul_one]
          exact (one_mul _).symm
      _ = HahnSeries.single (-1) 1 := by rw [mul_assoc, ← hg, hu, mul_one]
  rw [gauge_multiplicative, hg, hinv, LaurentSeries.DerivationTests.derivationT_single,
    HahnSeries.single_mul_single]
  simp

/-- A form on `𝔾ₘ` takes `n` times the value at the coordinate at its `n`-th power. -/
theorem lieForms_multiplicative_T {S : Type u} [CommRing S] [Algebra k S]
    (φ : lieForms k k[T;T⁻¹] S) (n : ℤ) : φ.1 (T n) = n • φ.1 (T 1) := by
  let e : ℤ →+ S := AddMonoidHom.mk' (fun n => φ.1 (T n)) fun a b => by
    change φ.1 (T (a + b)) = φ.1 (T a) + φ.1 (T b)
    rw [T_add, φ.2, LaurentPolynomial.counit_T, LaurentPolynomial.counit_T, map_one, one_mul,
      mul_one, add_comm]
  calc φ.1 (T n) = e n := rfl
    _ = e (n • (1 : ℤ)) := by simp
    _ = n • e 1 := map_zsmul e n 1

/-- The forms on `𝔾ₘ` are their values at the coordinate, and every value occurs. -/
theorem lieForms_multiplicative_bijective (S : Type u) [CommRing S] [Algebra k S] :
    Function.Bijective (fun φ : lieForms k k[T;T⁻¹] S => φ.1 (T 1)) := by
  refine ⟨fun φ ψ h => Subtype.ext (LinearMap.ext fun p => ?_), fun s => ?_⟩
  · induction p using LaurentPolynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, hp, hq]
    | C_mul_T n a =>
      rw [← LaurentPolynomial.smul_eq_C_mul, map_smul, map_smul, lieForms_multiplicative_T φ,
        lieForms_multiplicative_T ψ]
      exact congrArg (fun x => a • n • x) h
  · let L : k[T;T⁻¹] →ₗ[k] S := Finsupp.linearCombination k (fun n : ℤ => n • s) ∘ₗ
      (AddMonoidAlgebra.coeffLinearEquiv k).toLinearMap
    have hL : ∀ n, L (T n) = n • s := fun n => by
      simp [L, show (T n : k[T;T⁻¹]).coeff = Finsupp.single n 1 from rfl]
    refine ⟨⟨L, fun a b => ?_⟩, by simp [hL]⟩
    induction a using LaurentPolynomial.induction_on' with
    | add p q hp hq => simp only [add_mul, map_add, hp, hq]; ring
    | C_mul_T m c =>
      induction b using LaurentPolynomial.induction_on' with
      | add p q hp hq => simp only [mul_add, map_add, hp, hq]; ring
      | C_mul_T n d =>
        simp only [← LaurentPolynomial.smul_eq_C_mul, smul_mul_smul_comm, ← T_add, map_smul, hL,
          LaurentPolynomial.counit_T]
        simp only [zsmul_eq_mul, Int.cast_add, smul_eq_mul, mul_one]
        simp only [Algebra.smul_def, map_mul]
        ring

/-- On the disc every series is the connection `∇₀ + f dt` of exactly one form on `𝔾ₘ`. -/
theorem connection_multiplicative_bijective :
    Function.Bijective (fun φ : Connection k k[T;T⁻¹] R => φ.1 (T 1)) :=
  lieForms_multiplicative_bijective R⟦X⟧

/-- On the punctured disc every series, poles included, gives exactly one connection for `𝔾ₘ`. -/
theorem puncturedConnection_multiplicative_bijective :
    Function.Bijective (fun φ : PuncturedConnection k k[T;T⁻¹] R => φ.1 (T 1)) :=
  lieForms_multiplicative_bijective R⸨X⸩

end Multiplicative

section TrivialGroup

variable {k : Type u} [Field k] {R : Type u} [CommRing R] [Algebra k R]

/-- A form on the trivial group is zero: its Leibniz rule at `1 * 1` reads `φ 1 = φ 1 + φ 1`. -/
theorem lieForms_trivialGroup_eq_zero {S : Type u} [CommRing S] [Algebra k S]
    (φ : lieForms k k S) : φ = 0 := by
  refine Subtype.ext (LinearMap.ext_ring ?_)
  simpa using φ.2 1 1

/-- The trivial group has only the connection `∇₀` on the disc. -/
theorem connection_trivialGroup : Subsingleton (Connection k k R) :=
  ⟨fun φ ψ => (lieForms_trivialGroup_eq_zero φ).trans (lieForms_trivialGroup_eq_zero ψ).symm⟩

/-- The trivial group has only the connection `∇₀` on the punctured disc. -/
theorem puncturedConnection_trivialGroup : Subsingleton (PuncturedConnection k k R) :=
  ⟨fun φ ψ => (lieForms_trivialGroup_eq_zero φ).trans (lieForms_trivialGroup_eq_zero ψ).symm⟩

end TrivialGroup

section GeneralLinear

open HopfPoint

variable {k : Type u} [Field k] {R : Type u} [CommRing R] [Algebra k R]

instance finiteType_gLTwo : Algebra.FiniteType k (GLTwo k) :=
  have : Algebra.FinitePresentation (MvPolynomial (Fin 2 × Fin 2) k) (GLTwo k) :=
    IsLocalization.Away.finitePresentation (GLTwo.det k)
  Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType k (MvPolynomial (Fin 2 × Fin 2) k))
    inferInstance

/-- The gauge transform of `diag (1, 0)` by `1 + u e₀₁` has upper right entry `-u - u'`. -/
theorem gauge_upper_unipotent (g : Points k (GLTwo k) R⸨X⸩) (u : R⸨X⸩)
    (hg : ∀ i j, g.hom (GLTwo.x i j) = !![1, u; 0, 1] i j)
    (φ : PuncturedConnection k (GLTwo k) R)
    (hφ : ∀ i j, φ.1 (GLTwo.x i j) = !![1, 0; 0, 0] i j) :
    (AffineGroup.gauge (LaurentSeries.derivationT k R) g φ).1 (GLTwo.x 0 1) =
      -u - LaurentSeries.derivationT k R u := by
  have hd : g.hom GLTwo.dinv = 1 := by
    have := congrArg g.hom (GLTwo.det_mul_dinv (k := k))
    simpa [hg] using this
  have hi : ∀ i j, g⁻¹.hom (GLTwo.x i j) = !![1, -u; 0, 1] i j := by
    intro i j
    rw [Points.inv_hom_apply, GLTwo.antipode_x]
    fin_cases i <;> fin_cases j <;> simp [hg, hd]
  change (g.toLinear * toConv φ.1 * g⁻¹.toLinear -
    logDerivative (LaurentSeries.derivationT k R) g).ofConv (GLTwo.x 0 1) = _
  simp only [logDerivative, WithConv.ofConv_sub, LinearMap.sub_apply, LinearMap.convMul_apply,
    GLTwo.comul_x, TensorProduct.map_tmul, LinearMap.mul'_apply, Fin.sum_univ_two,
    map_add, Points.toLinear_apply]
  simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
    Derivation.coeFn_coe, hg, hi, hφ]
  simp

/-- The gauge transform of `diag (1, 0)` by `1 + u e₀₁` has upper right entry `-u - u'` on the disc too. -/
theorem connection_gauge_upper_unipotent (g : Points k (GLTwo k) R⟦X⟧) (u : R⟦X⟧)
    (hg : ∀ i j, g.hom (GLTwo.x i j) = !![1, u; 0, 1] i j)
    (φ : Connection k (GLTwo k) R)
    (hφ : ∀ i j, φ.1 (GLTwo.x i j) = !![1, 0; 0, 0] i j) :
    (Connection.gauge g φ).1 (GLTwo.x 0 1) =
      -u - PowerSeries.derivationT k R u := by
  have hd : g.hom GLTwo.dinv = 1 := by
    have := congrArg g.hom (GLTwo.det_mul_dinv (k := k))
    simpa [hg] using this
  have hi : ∀ i j, g⁻¹.hom (GLTwo.x i j) = !![1, -u; 0, 1] i j := by
    intro i j
    rw [Points.inv_hom_apply, GLTwo.antipode_x]
    fin_cases i <;> fin_cases j <;> simp [hg, hd]
  change (g.toLinear * toConv φ.1 * g⁻¹.toLinear -
    logDerivative (PowerSeries.derivationT k R) g).ofConv (GLTwo.x 0 1) = _
  simp only [logDerivative, WithConv.ofConv_sub, LinearMap.sub_apply, LinearMap.convMul_apply,
    GLTwo.comul_x, TensorProduct.map_tmul, LinearMap.mul'_apply, Fin.sum_univ_two,
    map_add, Points.toLinear_apply]
  simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
    Derivation.coeFn_coe, hg, hi, hφ]
  simp

end GeneralLinear

section PuncturedBundle

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {R : Type u} [CommRing R] [Algebra k R]

/-- The section `s ↦ (s, 1)` of the trivial torsor. -/
def unitSection (k H S : Type u) [Field k] [CommRing H] [HopfAlgebra k H] [CommRing S]
    [Algebra k S] : S ⊗[k] H →ₐ[k] S :=
  Algebra.TensorProduct.lift (AlgHom.id k S)
    ((Algebra.ofId k S).comp (Bialgebra.counitAlgHom k H)) fun _ _ => Commute.all _ _

theorem unitSection_comp_str (k H S : Type u) [Field k] [CommRing H] [HopfAlgebra k H]
    [CommRing S] [Algebra k S] :
    (unitSection k H S).comp (Torsor.trivial k H S).str = AlgHom.id k S :=
  AlgHom.ext fun s => by
    change unitSection k H S (s ⊗ₜ[k] 1) = s
    simp [unitSection]

/-- The trivial family on the punctured disc. -/
def trivialPuncturedBundle : PuncturedBundle k H R where
  torsor := Torsor.trivial k H R⸨X⸩
  etale_locally_trivial := by
    refine ⟨R, inferInstance, inferInstance, AlgHom.id k R, ?_, ?_, unitSection k H R⸨X⸩, ?_⟩
    · exact RingHom.Etale.of_bijective Function.bijective_id
    · exact RingHom.FaithfullyFlat.of_bijective Function.bijective_id
    · refine (unitSection_comp_str k H R⸨X⸩).trans ?_
      ext x n
      simp

theorem nonempty_bundle : Nonempty (Bundle k H R) :=
  ⟨Torsor.trivial k H R⟦X⟧⟩

/-- A section over a base change gives a map of torsors to the trivial torsor there, and
conversely. -/
theorem exists_section_iff_exists_isHom {S T : Type u} [CommRing S] [Algebra k S] [CommRing T]
    [Algebra k T] (P : Torsor k H S) (f : S →ₐ[k] T) :
    (∃ p : P.carrier →ₐ[k] T, p.comp P.str = f) ↔
      ∃ φ, Torsor.IsHom f P (Torsor.trivial k H T) φ := by
  constructor
  · rintro ⟨p, hp⟩
    refine ⟨(Algebra.TensorProduct.map p (AlgHom.id k H)).comp P.coact, fun r => ?_, fun b => ?_⟩
    · change Algebra.TensorProduct.map p (AlgHom.id k H) (P.coact (P.str r)) = f r ⊗ₜ[k] (1 : H)
      rw [P.coact_str, Algebra.TensorProduct.map_tmul, map_one,
        show p (P.str r) = f r from AlgHom.congr_fun hp r]
    · have key : ∀ z : P.carrier ⊗[k] H,
          Torsor.trivialCoact k H T (Algebra.TensorProduct.map p (AlgHom.id k H) z) =
            (TensorProduct.assoc k T H H).symm
              ((p.toLinearMap.rTensor (H ⊗[k] H))
                ((Coalgebra.comul (R := k) (A := H)).lTensor P.carrier z)) := by
        intro z
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul x h =>
          rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Torsor.trivialCoact_tmul]
          rfl
        | add x y hx hy => simp only [map_add, hx, hy]
      change Torsor.trivialCoact k H T (Algebra.TensorProduct.map p (AlgHom.id k H) (P.coact b)) = _
      rw [key, ← P.coassoc b]
      generalize P.coact b = z
      induction z using TensorProduct.induction_on with
      | zero => simp only [map_zero]; rfl
      | tmul x h =>
        change (TensorProduct.assoc k T H H).symm (p.toLinearMap.rTensor (H ⊗[k] H)
            (TensorProduct.assoc k P.carrier H H (P.coact x ⊗ₜ[k] h))) =
          Algebra.TensorProduct.map p (AlgHom.id k H) (P.coact x) ⊗ₜ[k] h
        generalize P.coact x = w
        induction w using TensorProduct.induction_on with
        | zero => simp
        | tmul y h' => rfl
        | add a c ha hc => simp only [map_add, TensorProduct.add_tmul, ha, hc]
      | add x y hx hy => simp only [map_add, hx, hy]; rfl
  · rintro ⟨φ, h, -⟩
    refine ⟨(Algebra.TensorProduct.lift (AlgHom.id k T)
      ((Algebra.ofId k T).comp (Bialgebra.counitAlgHom k H)) fun _ _ => Commute.all _ _).comp φ,
      AlgHom.ext fun r => ?_⟩
    change (Algebra.TensorProduct.lift (AlgHom.id k T)
      ((Algebra.ofId k T).comp (Bialgebra.counitAlgHom k H)) fun _ _ => Commute.all _ _)
        (φ (P.str r)) = f r
    rw [h r]
    change (Algebra.TensorProduct.lift (AlgHom.id k T)
      ((Algebra.ofId k T).comp (Bialgebra.counitAlgHom k H)) fun _ _ => Commute.all _ _)
        (f r ⊗ₜ[k] (1 : H)) = f r
    simp

end PuncturedBundle

section SquareRoot

open SquareRootTorsor

variable (k : Type u) [Field k] [CharZero k]

/-- The square root of `t` is not a family of bundles on the punctured disc. -/
theorem sqrtTorsor_ne_torsor (P : PuncturedBundle k (MuTwo k) k) :
    P.torsor ≠ sqrtTorsor k := by
  intro hP
  obtain ⟨R', _, _, f, -, hff, hp⟩ := P.etale_locally_trivial
  rw [hP] at hp
  obtain ⟨p, hp⟩ := hp
  have hp' : ∀ r, p (square k r) = LaurentSeries.mapCoeffAlgHom f r := fun r =>
    AlgHom.congr_fun hp r
  have : Nontrivial R' := hff.injective.nontrivial
  obtain ⟨M, hM⟩ := Ideal.exists_maximal R'
  let _ := Ideal.Quotient.field M
  let q : R' →ₐ[k] R' ⧸ M := Ideal.Quotient.mkₐ k M
  let p' : k⸨X⸩ →ₐ[k] R'⸨X⸩ := p
  let z : (R' ⧸ M)⸨X⸩ := LaurentSeries.mapCoeffAlgHom q (p' (HahnSeries.single 1 1))
  have hz : z * z = HahnSeries.single 1 1 := by
    change LaurentSeries.mapCoeffAlgHom q _ * LaurentSeries.mapCoeffAlgHom q _ = _
    rw [← map_mul, ← map_mul, HahnSeries.single_mul_single, one_mul]
    have e : square k (HahnSeries.single 1 1) = HahnSeries.single (1 + 1) 1 := by
      change HahnSeries.embDomain _ _ = _
      rw [HahnSeries.embDomain_single]
      rfl
    rw [← e, show p' (square k (HahnSeries.single 1 1)) = _ from hp' _]
    ext n
    simp only [LaurentSeries.coeff_mapCoeffAlgHom, HahnSeries.coeff_single]
    split_ifs <;> simp
  have hz0 : z ≠ 0 := fun h => by
    rw [h, zero_mul] at hz
    exact HahnSeries.single_ne_zero one_ne_zero hz.symm
  have ho := congrArg HahnSeries.order hz
  rw [HahnSeries.order_mul hz0 hz0, HahnSeries.order_single one_ne_zero] at ho
  omega

end SquareRoot

section Extension

open SquareRootTorsor

open TrivSqZeroExt

variable (k : Type u) [Field k] [CharZero k]

omit [CharZero k] in
theorem mem_span_range_le_ker {C E : Type u} [CommRing C] [Algebra k C] [CommRing E] [Algebra k E]
    {S : Type u} [CommRing S] [Algebra k S] (str : S →ₐ[k] C) (θ : C ⊗[k] C →ₐ[k] E)
    (h : ∀ r, θ (str r ⊗ₜ 1) = θ (1 ⊗ₜ str r)) :
    Ideal.span (Set.range fun r => str r ⊗ₜ[k] (1 : C) - (1 : C) ⊗ₜ[k] str r) ≤
      RingHom.ker θ.toRingHom := by
  rw [Ideal.span_le]
  rintro _ ⟨r, rfl⟩
  simp [h r]

/-- The fibre at `t = 0` of a family of `μ₂`-bundles on the disc has no tangent vectors along the
fibre: a dual-number point of the bundle over the origin is constant. -/
theorem bundle_dualNumber_point_eq (P : Bundle k (MuTwo k) k)
    (ρ : P.carrier →ₐ[k] TrivSqZeroExt k k)
    (hρ : ∀ r, ρ (P.str r) = inl (PowerSeries.constantCoeff r)) (b : P.carrier) :
    (ρ b).snd = 0 := by
  let ρ₀ : P.carrier →ₐ[k] TrivSqZeroExt k k :=
    (inlAlgHom k k k).comp ((fstHom k k k).comp ρ)
  let θ : P.carrier ⊗[k] P.carrier →ₐ[k] TrivSqZeroExt k k :=
    Algebra.TensorProduct.lift ρ₀ ρ fun _ _ => Commute.all _ _
  have hθ : ∀ x, canonicalMap P.coact x = 0 → θ x = 0 := fun x hx =>
    mem_span_range_le_ker k P.str θ (fun r => by simp [θ, ρ₀, hρ])
      (P.ker_canonicalMap ▸ (hx : x ∈ RingHom.ker (canonicalMap P.coact)))
  suffices ∀ z : P.carrier ⊗[k] MuTwo k, ∃ w, canonicalMap P.coact w = z ∧ (θ w).snd = 0 by
    obtain ⟨w, hw, hw'⟩ := this (P.coact b)
    have h0 := hθ (w - 1 ⊗ₜ b) (by rw [map_sub, hw]; simp [canonicalMap, ← Algebra.TensorProduct.one_def])
    rw [map_sub, sub_eq_zero] at h0
    rw [h0] at hw'
    simpa [θ] using hw'
  intro z
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | add x y hx hy =>
    obtain ⟨v, hv, hv'⟩ := hx
    obtain ⟨w, hw, hw'⟩ := hy
    exact ⟨v + w, by simp [hv, hw], by simp [hv', hw']⟩
  | tmul c x =>
    induction x using MonoidAlgebra.induction_on with
    | of g =>
      obtain ⟨w, hw⟩ := P.canonicalMap_surjective (1 ⊗ₜ MonoidAlgebra.of k _ g)
      have hg : g * g = 1 := (by decide : ∀ a : Multiplicative (ZMod 2), a * a = 1) g
      have h0 := hθ (w * w - 1) (by
        rw [map_sub, map_mul, hw, map_one, Algebra.TensorProduct.tmul_mul_tmul, ← map_mul, hg,
          one_mul, map_one, Algebra.TensorProduct.one_def, sub_self])
      rw [map_sub, map_mul, map_one, sub_eq_zero] at h0
      have h1 := congrArg fst h0
      have h2 := congrArg snd h0
      simp at h1 h2
      have hne : (θ w).fst ≠ 0 := fun e => by simp [e] at h1
      have hb : (θ w).snd = 0 := by
        have : (2 * (θ w).fst) * (θ w).snd = 0 := by linear_combination h2
        simpa [hne] using this
      exact ⟨(c ⊗ₜ 1) * w, by rw [map_mul, hw]; simp [canonicalMap],
        by simp [θ, ρ₀] at hb ⊢; simp [hb]⟩
    | add x y hx hy =>
      obtain ⟨v, hv, hv'⟩ := hx
      obtain ⟨w, hw, hw'⟩ := hy
      exact ⟨v + w, by simp [hv, hw, TensorProduct.tmul_add], by simp [hv', hw']⟩
    | smul r x hx =>
      obtain ⟨v, hv, hv'⟩ := hx
      exact ⟨r • v, by simp [hv, TensorProduct.tmul_smul], by simp [hv']⟩

/-- The cover `y ^ 2 = t` of the disc is no family of bundles: the square roots of `t`, a bundle
on the punctured disc, do not extend across the origin. -/
theorem not_bundle_sqrt_t : ¬ ∃ (P : Bundle k (MuTwo k) k)
    (e : P.carrier ≃ₐ[k] QuadraticAlgebra k⟦X⟧ PowerSeries.X 0),
    ∀ r, e (P.str r) = algebraMap k⟦X⟧ _ r := fun ⟨P, e, he⟩ => by
  let η : QuadraticAlgebra k⟦X⟧ PowerSeries.X 0 →ₐ[k] TrivSqZeroExt k k :=
    { toFun := fun f => inl (PowerSeries.constantCoeff f.re) + inr (PowerSeries.constantCoeff f.im)
      map_one' := by ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
      map_mul' := fun f g => by ext <;> simp
      map_zero' := by ext <;> simp
      map_add' := fun f g => by ext <;> simp
      commutes' := fun c => by
        ext <;> simp [IsScalarTower.algebraMap_apply k k⟦X⟧ (QuadraticAlgebra k⟦X⟧ PowerSeries.X 0),
          QuadraticAlgebra.algebraMap_eq, TrivSqZeroExt.algebraMap_eq_inl] }
  have h := bundle_dualNumber_point_eq k P (η.comp e.toAlgHom)
    (fun r => by ext <;> simp [η, he, QuadraticAlgebra.algebraMap_eq]) (e.symm ⟨0, 1⟩)
  simp [η] at h

end Extension

section GaussianTwist

open SquareRootTorsor QuadraticTorsor

/-- A family of bundles on the disc need not be trivial: the square roots of `-1` over `ℚ⟦t⟧`
have no point. -/
theorem exists_bundle_without_section : ∃ P : Bundle ℚ (MuTwo ℚ) ℚ,
    ¬ ∃ p : P.carrier →ₐ[ℚ] ℚ⟦X⟧, p.comp P.str = AlgHom.id ℚ ℚ⟦X⟧ := by
  refine ⟨QuadraticTorsor.torsor ℚ (-1 : ℚ⟦X⟧ˣ), fun h => ?_⟩
  obtain ⟨z, hz⟩ := (exists_section_iff ℚ _ _).1 h
  have h0 := congrArg PowerSeries.constantCoeff hz
  simp at h0
  nlinarith [mul_self_nonneg (PowerSeries.constantCoeff z)]

/-- A family of bundles on the punctured disc need only be trivial étale locally on the
parameters: the square roots of `-1` over `ℚ⸨t⸩` have no point, but get one over `ℚ(i)⸨t⸩`. -/
theorem exists_puncturedBundle_without_section : ∃ P : PuncturedBundle ℚ (MuTwo ℚ) ℚ,
    ¬ ∃ p : P.torsor.carrier →ₐ[ℚ] ℚ⸨X⸩, p.comp P.torsor.str = AlgHom.id ℚ ℚ⸨X⸩ := by
  let L : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {Complex.I}
  have hI : IsIntegral ℚ Complex.I := by
    refine ⟨Polynomial.X ^ 2 + 1, by monicity!, ?_⟩
    simp
  have : FiniteDimensional ℚ L := IntermediateField.adjoin.finiteDimensional hI
  let i : L := ⟨Complex.I, IntermediateField.mem_adjoin_simple_self ℚ Complex.I⟩
  have hi : i * i = -1 := Subtype.ext Complex.I_mul_I
  let f : ℚ →ₐ[ℚ] L := Algebra.ofId ℚ L
  have het : f.toRingHom.Etale := by
    rw [show f.toRingHom = algebraMap ℚ L from rfl, RingHom.etale_algebraMap]
    exact ⟨Algebra.FormallyEtale.of_isSeparable ℚ L,
      Algebra.FinitePresentation.of_finiteType.1 inferInstance⟩
  have hff : f.toRingHom.FaithfullyFlat := by
    rw [show f.toRingHom = algebraMap ℚ L from rfl, RingHom.faithfullyFlat_algebraMap_iff]
    infer_instance
  refine ⟨⟨QuadraticTorsor.torsor ℚ (-1 : ℚ⸨X⸩ˣ), L, inferInstance, inferInstance, f, het, hff,
    (exists_section_iff ℚ _ _).2 ⟨HahnSeries.C i, ?_⟩⟩, fun h => ?_⟩
  · rw [← map_mul, hi]
    ext n
    simp [HahnSeries.C_apply]
  · obtain ⟨z, hz⟩ := (exists_section_iff ℚ _ _).1 h
    have hz0 : z ≠ 0 := fun h0 => by simp [h0] at hz
    have hord : z.order = 0 := by
      have ho := congrArg HahnSeries.order hz
      rw [HahnSeries.order_mul hz0 hz0] at ho
      simp at ho
      omega
    have hc := congrArg HahnSeries.leadingCoeff hz
    rw [HahnSeries.leadingCoeff_mul] at hc
    have hneg : HahnSeries.leadingCoeff (-1 : ℚ⸨X⸩) = -1 := by
      rw [HahnSeries.leadingCoeff_neg, HahnSeries.leadingCoeff_eq, HahnSeries.order_one,
        HahnSeries.coeff_one, if_pos rfl]
    simp at hc
    nlinarith [mul_self_nonneg z.leadingCoeff]

end GaussianTwist

end FormalDisc.Tests

end
