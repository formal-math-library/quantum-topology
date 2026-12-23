/-
The Plancherel measure of the multiplicative group acting on itself.
-/
import Canon.Lemmas.Comodule.WeightDecomposition
import Canon.Lemmas.Links3.Comodule.Character
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# The Plancherel measure of the multiplicative group

Let the multiplicative group of the `p`-adic numbers act on itself.  A representation of the dual
group, the multiplicative group over the complex numbers, is a comodule over the Laurent
polynomials.  Its character is the Laurent polynomial `∑ d_n T ^ n`, where `d_n` is the dimension of
the part of weight `n` (`coeff_comoduleCharacter`).  Its Hecke operator is `∑ d_n S ^ n`, where `S`
is the translation by `p`.  Here the translation by `p ^ n` is the convolution with the
characteristic function of the elements of valuation `n` (`setIntegral_coset`).

The inner product of the images of the characteristic function of the units under two Hecke
operators is the integral of the product of the characters over the unit circle
(`plancherel_padic`).  So the Plancherel measure of this function is the Haar measure of the circle.
-/

noncomputable section

open MeasureTheory LaurentPolynomial Published3
open scoped ComplexConjugate InnerProductSpace

namespace ComplementaryLemmas.TorusPlancherel

/-- The value of a function on the multiplicative group at a nonzero complex number. -/
def point (t : ℂˣ) : ℂ[T;T⁻¹] →ₐ[ℂ] ℂ :=
  AddMonoidAlgebra.lift ℂ ℂ ℤ ((Units.coeHom ℂ).comp (zpowersHom ℂˣ t))

/-- The coefficients of the character are the dimensions of the weight spaces. -/
theorem coeff_comoduleCharacter (V : FDComod ℂ ℂ[T;T⁻¹]) (n : ℤ) :
    (comoduleCharacter V).coeff n =
      Module.finrank ℂ (FDComod.weightSpace (BialgHom.id ℂ ℂ[T;T⁻¹]) V n) := by
  classical
  have h : LinearMap.IsProj (FDComod.weightSpace (BialgHom.id ℂ ℂ[T;T⁻¹]) V n)
      (FDComod.act (FDComod.weightFunctional (BialgHom.id ℂ ℂ[T;T⁻¹]) n) V) :=
    ⟨FDComod.act_weightFunctional_mem _ V n, fun v hv => by
      rw [FDComod.act_weightFunctional_eq _ V hv, if_pos rfl]⟩
  rw [← h.trace, ← apply_comoduleCharacter]
  rfl

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The operator `∑ p_n S ^ n` of a Laurent polynomial `p` and an invertible operator `S`. -/
def heckeOperator (S : (H →L[ℂ] H)ˣ) : ℂ[T;T⁻¹] →ₐ[ℂ] (H →L[ℂ] H) :=
  AddMonoidAlgebra.lift ℂ (H →L[ℂ] H) ℤ ((Units.coeHom _).comp (zpowersHom _ S))

/-- The restriction of a Laurent polynomial to the circle. -/
def restrict (p : ℂ[T;T⁻¹]) : C(UnitAddCircle, ℂ) :=
  Finsupp.linearCombination ℂ fourier p.coeff

/-- The restriction of a Laurent polynomial takes its values at the points of the circle. -/
theorem restrict_apply (p : ℂ[T;T⁻¹]) (t : UnitAddCircle) :
    restrict p t = point (Circle.toUnits t.toCircle) p := by
  rw [restrict, point, AddMonoidAlgebra.lift_apply, Finsupp.linearCombination_apply, Finsupp.sum,
    Finsupp.sum, ContinuousMap.sum_apply]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp [AddCircle.toCircle_zsmul]

/-- The value of `∑ p_n S ^ n` at a vector. -/
theorem heckeOperator_apply (S : (H →L[ℂ] H)ˣ) (e : H) (p : ℂ[T;T⁻¹]) :
    heckeOperator S p e = Finsupp.linearCombination ℂ
      (fun n : ℤ => ((S ^ n : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) e) p.coeff := by
  rw [heckeOperator, AddMonoidAlgebra.lift_apply, Finsupp.linearCombination_apply, Finsupp.sum,
    Finsupp.sum, sum_apply]
  rfl

/-- The Fourier series of the restriction of a Laurent polynomial. -/
theorem toLp_restrict (p : ℂ[T;T⁻¹]) :
    ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ (restrict p) =
      Finsupp.linearCombination ℂ (fourierLp (T := 1) 2) p.coeff := by
  rw [restrict, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum,
    Finsupp.sum, map_sum]
  exact Finset.sum_congr rfl fun n _ => map_smul _ _ _

/-- The product of two Laurent polynomials is integrable on the circle. -/
theorem integrable_mul (p q : ℂ[T;T⁻¹]) : Integrable (fun t : UnitAddCircle =>
    conj (point (Circle.toUnits t.toCircle) p) * point (Circle.toUnits t.toCircle) q)
      AddCircle.haarAddCircle := by
  simp only [← restrict_apply]
  exact (Continuous.integrable_of_hasCompactSupport (by fun_prop)
    (HasCompactSupport.of_compactSpace _))

/-- If the vectors `S ^ n e` are orthonormal, then the Haar measure of the circle is the spectral
measure of `e`. -/
theorem inner_heckeOperator (S : (H →L[ℂ] H)ˣ) (e : H)
    (h : Orthonormal ℂ fun n : ℤ => ((S ^ n : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) e) (p q : ℂ[T;T⁻¹]) :
    ⟪heckeOperator S p e, heckeOperator S q e⟫_ℂ = ∫ t : UnitAddCircle,
      conj (point (Circle.toUnits t.toCircle) p) * point (Circle.toUnits t.toCircle) q
        ∂AddCircle.haarAddCircle := by
  rw [heckeOperator_apply, heckeOperator_apply, h.inner_finsupp_eq_sum_left,
    ← (orthonormal_fourier (T := 1)).inner_finsupp_eq_sum_left, ← toLp_restrict, ← toLp_restrict,
    ContinuousMap.inner_toLp]
  simp only [restrict_apply, mul_comm]

section Translation

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G] {μ : Measure G}
  [μ.IsMulLeftInvariant]

variable (μ) in
/-- The translation `f ↦ f (g⁻¹ x)` of the square integrable functions on a group. -/
def translation : G →* (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) where
  toFun g :=
    { toFun := fun f => DomMulAct.mk g⁻¹ • f
      map_add' := smul_add _
      map_smul' := fun c f => smul_comm _ c f
      cont := continuous_const_smul _ }
  map_one' := by
    ext1 f
    exact (congr_arg (fun g => DomMulAct.mk g • f) inv_one).trans (one_smul Gᵈᵐᵃ f)
  map_mul' g h := by
    ext1 f
    exact (congr_arg (fun g => DomMulAct.mk g • f) (mul_inv_rev g h)).trans
      (mul_smul (DomMulAct.mk g⁻¹) (DomMulAct.mk h⁻¹) f)

/-- The characteristic functions of disjoint translates of a set of measure one are orthonormal. -/
theorem orthonormal_translation {K : Set G} (hK : MeasurableSet K) (h1 : μ K = 1) (g : G)
    (hg : Pairwise fun m n : ℤ => Disjoint ((fun x => (g ^ m)⁻¹ * x) ⁻¹' K)
      ((fun x => (g ^ n)⁻¹ * x) ⁻¹' K)) :
    Orthonormal ℂ fun n : ℤ => translation μ (g ^ n)
      (indicatorConstLp 2 hK (h1.trans_ne ENNReal.one_ne_top) (1 : ℂ)) := by
  have h (n : ℤ) : μ ((fun x => (g ^ n)⁻¹ * x) ⁻¹' K) = 1 := by rw [measure_preimage_mul, h1]
  rw [orthonormal_iff_ite]
  intro m n
  refine (L2.inner_indicatorConstLp_one_indicatorConstLp_one (𝕜 := ℂ)
    (hK.preimage (measurable_const_mul (g ^ m)⁻¹)) (hK.preimage (measurable_const_mul (g ^ n)⁻¹))
    ((h m).trans_ne ENNReal.one_ne_top) ((h n).trans_ne ENNReal.one_ne_top)).trans ?_
  split_ifs with e
  · rw [e, Set.inter_self, measureReal_def, h]
    simp
  · rw [(hg e).inter_eq]
    simp

/-- The characteristic function of the coset `g K` acts by convolution on the functions that are
invariant under `K`, and it acts as the translation by `g`. -/
theorem setIntegral_coset {K : Set G} (hK : MeasurableSet K) (h1 : μ K = 1) (f : G → ℂ)
    (hf : ∀ k ∈ K, ∀ x, f (k⁻¹ * x) = f x) (g x : G) :
    ∫ y in (fun y => g⁻¹ * y) ⁻¹' K, f (y⁻¹ * x) ∂μ = f (g⁻¹ * x) := by
  have h : Set.EqOn (fun y => f (y⁻¹ * x)) (fun _ => f (g⁻¹ * x))
      ((fun y => g⁻¹ * y) ⁻¹' K) := fun y hy => by
    simpa [mul_assoc] using hf (g⁻¹ * y) hy (g⁻¹ * x)
  rw [setIntegral_congr_fun (hK.preimage (measurable_const_mul g⁻¹)) h, setIntegral_const,
    measureReal_def, measure_preimage_mul, h1, ENNReal.toReal_one, one_smul]

end Translation

section Padic

variable (p : ℕ) [Fact p.Prime]

/-- The units of the ring of `p`-adic integers, as a subset of the multiplicative group. -/
def integralUnits : Set ℚ_[p]ˣ :=
  {u | ‖(u : ℚ_[p])‖ = 1}

/-- The units of the `p`-adic integers are compact. -/
theorem isCompact_integralUnits : IsCompact (integralUnits p) := by
  have h : integralUnits p = (PadicInt.subring p).toSubmonoid.units := by
    ext u
    refine ⟨fun hu => ⟨le_of_eq hu, ?_⟩, fun hu => le_antisymm hu.1 ?_⟩
    · have hu' : ‖(u⁻¹ : ℚ_[p]ˣ).1‖ = 1 := by
        rw [Units.val_inv_eq_inv_val, norm_inv, show ‖(u : ℚ_[p])‖ = 1 from hu, inv_one]
      exact hu'.le
    · have hu' : ‖(u⁻¹ : ℚ_[p]ˣ).1‖ ≤ 1 := hu.2
      rw [Units.val_inv_eq_inv_val, norm_inv] at hu'
      exact (inv_le_one₀ (norm_pos_iff.2 u.ne_zero)).1 hu'
  rw [h]
  exact Submonoid.units_isCompact (isCompact_iff_compactSpace.2 (PadicInt.compactSpace p))

/-- The units of the `p`-adic integers are open in the multiplicative group. -/
theorem isOpen_integralUnits : IsOpen (integralUnits p) := by
  have h : integralUnits p = Units.val ⁻¹' Metric.sphere (0 : ℚ_[p]) 1 := by
    ext u
    simp [integralUnits]
  rw [h]
  exact (IsUltrametricDist.isOpen_sphere 0 one_ne_zero).preimage Units.continuous_val

/-- The prime as an element of the multiplicative group. -/
def prime : ℚ_[p]ˣ :=
  Units.mk0 (p : ℚ_[p]) (by exact_mod_cast (Fact.out : p.Prime).ne_zero)

/-- There is an invariant measure for which the units have measure one. -/
theorem exists_measure [MeasurableSpace ℚ_[p]ˣ] [BorelSpace ℚ_[p]ˣ] :
    ∃ μ : Measure ℚ_[p]ˣ, μ.IsMulLeftInvariant ∧ μ (integralUnits p) = 1 :=
  ⟨Measure.haarMeasure ⟨⟨integralUnits p, isCompact_integralUnits p⟩, by
    rw [(isOpen_integralUnits p).interior_eq]
    exact ⟨1, norm_one⟩⟩, inferInstance, Measure.haarMeasure_self⟩

/-- The sets of elements of different valuations are disjoint. -/
theorem pairwise_disjoint : Pairwise fun m n : ℤ =>
    Disjoint ((fun x => (prime p ^ m)⁻¹ * x) ⁻¹' integralUnits p)
      ((fun x => (prime p ^ n)⁻¹ * x) ⁻¹' integralUnits p) := by
  have h (m : ℤ) (x : ℚ_[p]ˣ) (hx : (prime p ^ m)⁻¹ * x ∈ integralUnits p) :
      ‖(x : ℚ_[p])‖ = (p : ℝ) ^ (-m) := by
    have h1 : ‖((prime p ^ m)⁻¹ * x : ℚ_[p]ˣ).1‖ = 1 := hx
    have h2 : (x : ℚ_[p]) = (prime p : ℚ_[p]) ^ m * ((prime p ^ m)⁻¹ * x : ℚ_[p]ˣ).1 := by
      rw [← Units.val_zpow_eq_zpow_val, ← Units.val_mul, mul_inv_cancel_left]
    rw [h2, norm_mul, h1, mul_one]
    exact Padic.norm_p_zpow m
  intro m n hmn
  rw [Set.disjoint_left]
  intro x hm hn
  have h3 := (h m x hm).symm.trans (h n x hn)
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  exact hmn (neg_injective (zpow_right_injective₀ (by linarith) hp.ne' h3))

variable [MeasurableSpace ℚ_[p]ˣ] [BorelSpace ℚ_[p]ˣ] (μ : Measure ℚ_[p]ˣ)
  [μ.IsMulLeftInvariant]

/-- The Hecke operator of a representation of the dual group: the sum of the translations by
`p ^ n`, each taken as often as the weight `n` occurs. -/
def padicHecke (V : FDComod ℂ ℂ[T;T⁻¹]) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  heckeOperator (Units.map (translation μ) (toUnits (prime p))) (comoduleCharacter V)

/-- The characteristic function of the units of the `p`-adic integers. -/
def padicBasic (h1 : μ (integralUnits p) = 1) : Lp ℂ 2 μ :=
  indicatorConstLp 2 (isOpen_integralUnits p).measurableSet (h1.trans_ne ENNReal.one_ne_top) 1

/-- **The Plancherel measure of the characteristic function of the units is the Haar measure of the
circle.** -/
theorem plancherel_padic (h1 : μ (integralUnits p) = 1) (V W : FDComod ℂ ℂ[T;T⁻¹]) :
    ⟪padicHecke p μ V (padicBasic p μ h1), padicHecke p μ W (padicBasic p μ h1)⟫_ℂ =
      ∫ t : UnitAddCircle, conj (point (Circle.toUnits t.toCircle) (comoduleCharacter V)) *
        point (Circle.toUnits t.toCircle) (comoduleCharacter W) ∂AddCircle.haarAddCircle := by
  refine inner_heckeOperator _ _ ?_ _ _
  simp only [← map_zpow]
  exact orthonormal_translation (isOpen_integralUnits p).measurableSet h1 (prime p)
    (pairwise_disjoint p)

end Padic

end ComplementaryLemmas.TorusPlancherel
