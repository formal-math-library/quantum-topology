/-
Fourier coefficients of partial derivatives on the torus.
-/
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Topology.Algebra.Group.Quotient

/-!
# Fourier coefficients of partial derivatives on the torus

On the torus `UnitAddTorus d` of Mathlib, with its Fourier coefficients
`UnitAddTorus.mFourierCoeff`:

* `UnitAddTorus.mFourierCoeff_translate`: translating a function by `a` multiplies its `n`-th
  Fourier coefficient by the value at `a` of the `n`-th exponential monomial;
* `UnitAddTorus.mFourierCoeff_of_hasDerivAt`: if the continuous function `g` is the derivative of
  the continuous function `f` in the direction of the `j`-th coordinate, then the `n`-th Fourier
  coefficient of `g` is `2 π i n j` times that of `f`;
* `UnitAddTorus.eq_const_of_mFourierCoeff_eq_zero`: a continuous function whose Fourier
  coefficients of non-zero index vanish is constant;
* `UnitAddTorus.eq_const_of_hasDerivAt_zero`: a continuous function whose derivatives in all
  coordinate directions vanish is constant;

and the versions of these for real-valued functions, read as complex-valued ones.

As an application, on the three-dimensional torus the system `curl a - grad b = μ a`,
`div a = μ b` has only constant solutions when `μ ^ 2 < 4 π ^ 2`
(`UnitAddTorus.eq_of_curl_sub_grad_eq_smul`): the Fourier coefficients of index `n` of a solution
are annihilated by `μ ^ 2 - 4 π ^ 2 |n| ^ 2`.  The same holds for continuously differentiable
functions on `ℝ³` that are periodic of period one in every coordinate, with values in a real
normed space (`UnitAddTorus.eq_of_periodic_curl_sub_grad_eq_smul`), since such functions come
from functions on the torus (`UnitAddTorus.descend`), and for `μ ≠ 0` the only solution is zero
(`UnitAddTorus.eq_zero_of_periodic_curl_sub_grad_eq_smul`).

The twisted system, in which every partial derivative `∂ⱼ` is replaced by `∂ⱼ + i τⱼ` for real
numbers `τⱼ`, is treated in the same way for complex-valued functions: the Fourier coefficients
of index `n` of a solution are annihilated by `μ ^ 2 - |2 π n + τ| ^ 2`
(`UnitAddTorus.eq_of_twisted_curl_sub_grad_eq_mul`,
`UnitAddTorus.eq_of_periodic_twisted_curl_sub_grad_eq_mul`), and for functions with values in a
normed space after applying a functional on which the zeroth order terms act by `i τⱼ`
(`UnitAddTorus.eq_of_periodic_twisted_curl_sub_grad_eq_smul`).

The coefficient of a derivative is found by differentiating under the integral sign the Fourier
coefficient of the translates of `f` along the `j`-th coordinate, which is an exponential function
of the time by the invariance of the measure under translations.

The Fourier coefficients are integrals for the measure of total mass one on the circle, which
Mathlib declares locally in the file defining them; the same instances are made available here.
-/

open MeasureTheory

attribute [local instance] instMeasureSpaceUnitAddCircle
  instIsAddHaarMeasureUnitAddCircleVolume instIsProbabilityMeasureUnitAddCircleVolume

namespace UnitAddTorus

variable {d : Type*} [Fintype d]

/-- The exponential monomials are characters of the torus. -/
theorem mFourier_apply_add (n : d → ℤ) (x y : UnitAddTorus d) :
    mFourier n (x + y) = mFourier n x * mFourier n y := by
  simp only [mFourier, ContinuousMap.coe_mk, Pi.add_apply, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [fourier_apply, fourier_apply, fourier_apply, smul_add, AddCircle.toCircle_add]
  rfl

/-- The value of an exponential monomial at a point with one non-zero coordinate. -/
theorem mFourier_apply_single [DecidableEq d] (n : d → ℤ) (j : d) (a : UnitAddCircle) :
    mFourier n (Pi.single j a) = fourier (n j) a := by
  simp only [mFourier, ContinuousMap.coe_mk]
  rw [Finset.prod_eq_single j]
  · rw [Pi.single_eq_same]
  · intro i _ hij
    rw [Pi.single_eq_of_ne hij, fourier_eval_zero]
  · intro h
    exact absurd (Finset.mem_univ j) h

/-- The Fourier coefficients of a translate: translating a function by `a` multiplies its `n`-th
Fourier coefficient by the value at `a` of the `n`-th exponential monomial. -/
theorem mFourierCoeff_translate (f : UnitAddTorus d → ℂ) (a : UnitAddTorus d) (n : d → ℤ) :
    mFourierCoeff (fun y => f (y + a)) n = mFourier n a * mFourierCoeff f n := by
  unfold mFourierCoeff
  have h1 : ∀ y : UnitAddTorus d, mFourier (-n) y • f (y + a) =
      mFourier n a * (mFourier (-n) (y + a) • f (y + a)) := by
    intro y
    rw [mFourier_apply_add, smul_eq_mul, smul_eq_mul]
    have h2 : mFourier n a * mFourier (-n) a = 1 := by
      rw [← mFourier_add, add_neg_cancel, mFourier_zero,
        ContinuousMap.one_apply]
    calc mFourier (-n) y * f (y + a) = (mFourier n a * mFourier (-n) a) *
          (mFourier (-n) y * f (y + a)) := by rw [h2, one_mul]
      _ = mFourier n a * (mFourier (-n) y * mFourier (-n) a * f (y + a)) := by ring
  simp_rw [h1]
  rw [integral_const_mul]
  congr 1
  exact integral_add_right_eq_self (fun y => mFourier (-n) y • f y) a


omit [Fintype d] in
/-- If `g` is the derivative of `f` in the direction of the `j`-th coordinate at every point of
the torus, then along every line in that direction `f` is differentiable at every time. -/
theorem hasDerivAt_apply_add_single [DecidableEq d] {f g : UnitAddTorus d → ℂ} (j : d)
    (h : ∀ y : UnitAddTorus d,
      HasDerivAt (fun t : ℝ => f (y + Pi.single j (t : UnitAddCircle))) (g y) 0)
    (y : UnitAddTorus d) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (y + Pi.single j (s : UnitAddCircle)))
      (g (y + Pi.single j (t : UnitAddCircle))) t := by
  have h0 : HasDerivAt (fun s : ℝ => f (y + Pi.single j (t : UnitAddCircle) +
      Pi.single j (s : UnitAddCircle))) (g (y + Pi.single j (t : UnitAddCircle))) (t - t) := by
    rw [sub_self]
    exact h _
  have h1 := h0.comp_sub_const t t
  refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  show f (y + Pi.single j (s : UnitAddCircle)) =
    f (y + Pi.single j (t : UnitAddCircle) + Pi.single j (((s - t : ℝ)) : UnitAddCircle))
  congr 1
  rw [add_assoc, ← Pi.single_add, ← AddCircle.coe_add]
  congr 3
  ring

/-- Differentiation under the integral sign for the Fourier coefficients of the translates of a
function along a coordinate direction. -/
theorem hasDerivAt_mFourierCoeff_translate [DecidableEq d] (f g : C(UnitAddTorus d, ℂ)) (j : d)
    (h : ∀ y : UnitAddTorus d,
      HasDerivAt (fun t : ℝ => f (y + Pi.single j (t : UnitAddCircle))) (g y) 0)
    (n : d → ℤ) :
    HasDerivAt (fun t : ℝ => mFourierCoeff (fun y => f (y + Pi.single j (t : UnitAddCircle))) n)
      (mFourierCoeff g n) 0 := by
  have hcont : ∀ t : ℝ, Continuous fun y : UnitAddTorus d =>
      mFourier (-n) y • f (y + Pi.single j (t : UnitAddCircle)) := fun t =>
    (mFourier (-n)).continuous.smul (f.continuous.comp (continuous_id.add continuous_const))
  have hcont' : Continuous fun y : UnitAddTorus d => mFourier (-n) y • g y :=
    (mFourier (-n)).continuous.smul g.continuous
  have hF_int : Integrable (fun y : UnitAddTorus d =>
      mFourier (-n) y • f (y + Pi.single j (((0 : ℝ)) : UnitAddCircle))) volume :=
    (hcont 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hbound : ∀ (y : UnitAddTorus d) (t : ℝ),
      ‖mFourier (-n) y • g (y + Pi.single j (t : UnitAddCircle))‖ ≤ ‖g‖ := by
    intro y t
    rw [norm_smul]
    calc ‖mFourier (-n) y‖ * ‖g (y + Pi.single j (t : UnitAddCircle))‖
        ≤ 1 * ‖g‖ := by
          refine mul_le_mul ?_ (g.norm_coe_le_norm _) (norm_nonneg _) zero_le_one
          exact ((mFourier (-n)).norm_coe_le_norm y).trans mFourier_norm.le
      _ = ‖g‖ := one_mul _
  have hdiff : ∀ (y : UnitAddTorus d) (t : ℝ),
      HasDerivAt (fun s : ℝ => mFourier (-n) y • f (y + Pi.single j (s : UnitAddCircle)))
        (mFourier (-n) y • g (y + Pi.single j (t : UnitAddCircle))) t := fun y t =>
    (hasDerivAt_apply_add_single j h y t).const_smul (mFourier (-n) y)
  have hF'_meas : AEStronglyMeasurable (fun y : UnitAddTorus d =>
      mFourier (-n) y • g (y + Pi.single j (((0 : ℝ)) : UnitAddCircle))) volume :=
    ((mFourier (-n)).continuous.smul
      (g.continuous.comp (continuous_id.add continuous_const))).aestronglyMeasurable
  have hF_meas : ∀ᶠ t : ℝ in nhds 0, AEStronglyMeasurable (fun y : UnitAddTorus d =>
      mFourier (-n) y • f (y + Pi.single j (t : UnitAddCircle))) volume :=
    Filter.Eventually.of_forall fun t => (hcont t).aestronglyMeasurable
  have hb : ∀ᵐ y : UnitAddTorus d, ∀ t ∈ (Set.univ : Set ℝ),
      ‖mFourier (-n) y • g (y + Pi.single j (t : UnitAddCircle))‖ ≤ ‖g‖ :=
    Filter.Eventually.of_forall fun y t _ => hbound y t
  have hd : ∀ᵐ y : UnitAddTorus d, ∀ t ∈ (Set.univ : Set ℝ),
      HasDerivAt (fun s : ℝ => mFourier (-n) y • f (y + Pi.single j (s : UnitAddCircle)))
        (mFourier (-n) y • g (y + Pi.single j (t : UnitAddCircle))) t :=
    Filter.Eventually.of_forall fun y t _ => hdiff y t
  have hbi : Integrable (fun _ : UnitAddTorus d => ‖g‖) volume := integrable_const _
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ) (E := ℂ)
    (μ := (volume : Measure (UnitAddTorus d)))
    (F := fun (t : ℝ) (y : UnitAddTorus d) =>
      mFourier (-n) y • f (y + Pi.single j (t : UnitAddCircle)))
    (F' := fun (t : ℝ) (y : UnitAddTorus d) =>
      mFourier (-n) y • g (y + Pi.single j (t : UnitAddCircle)))
    (x₀ := (0 : ℝ)) (s := Set.univ) (bound := fun _ => ‖g‖) Filter.univ_mem
  have key2 := key hF_meas hF_int hF'_meas
  have key3 := key2 hb hbi
  have key4 := (key3 hd).2
  have h3 : (∫ y : UnitAddTorus d, mFourier (-n) y •
      g (y + Pi.single j (((0 : ℝ)) : UnitAddCircle))) = mFourierCoeff g n := by
    unfold mFourierCoeff
    congr 1
    funext y
    rw [AddCircle.coe_zero, Pi.single_zero, add_zero]
  rw [← h3]
  exact key4

/-- **The Fourier coefficients of a partial derivative.** If the continuous function `g` on the
torus is the derivative of the continuous function `f` in the direction of the `j`-th coordinate,
then the `n`-th Fourier coefficient of `g` is `2 π i n j` times that of `f`. -/
theorem mFourierCoeff_of_hasDerivAt [DecidableEq d] (f g : C(UnitAddTorus d, ℂ)) (j : d)
    (h : ∀ y : UnitAddTorus d,
      HasDerivAt (fun t : ℝ => f (y + Pi.single j (t : UnitAddCircle))) (g y) 0)
    (n : d → ℤ) :
    mFourierCoeff g n = (2 * Real.pi * Complex.I * n j) * mFourierCoeff f n := by
  have hd1 := hasDerivAt_mFourierCoeff_translate f g j h n
  have hΦ : ∀ t : ℝ, mFourierCoeff (fun y => f (y + Pi.single j (t : UnitAddCircle))) n =
      Complex.exp (2 * Real.pi * Complex.I * n j * t) * mFourierCoeff f n := by
    intro t
    rw [mFourierCoeff_translate, mFourier_apply_single, fourier_coe_apply]
    simp
  have hd2 : HasDerivAt
      (fun t : ℝ => Complex.exp (2 * Real.pi * Complex.I * n j * t) * mFourierCoeff f n)
      ((2 * Real.pi * Complex.I * n j) * mFourierCoeff f n) 0 := by
    have h5 : HasDerivAt (fun t : ℝ => (2 * Real.pi * Complex.I * n j) * (t : ℂ))
        (2 * Real.pi * Complex.I * n j) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp).const_mul
        (2 * Real.pi * Complex.I * (n j : ℂ))
    have h6 := h5.cexp
    have h4 : HasDerivAt (fun t : ℝ => Complex.exp (2 * Real.pi * Complex.I * n j * t))
        (2 * Real.pi * Complex.I * n j) 0 := by
      simpa using h6
    exact h4.mul_const _
  exact hd1.unique (hd2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => hΦ t))

/-- A continuous function on the torus all of whose Fourier coefficients of non-zero index vanish
is constant, equal to its Fourier coefficient of index zero. -/
theorem eq_const_of_mFourierCoeff_eq_zero (f : C(UnitAddTorus d, ℂ))
    (h : ∀ n : d → ℤ, n ≠ 0 → mFourierCoeff f n = 0) (y : UnitAddTorus d) :
    f y = mFourierCoeff f 0 := by
  have hsum : Summable (mFourierCoeff f) :=
    summable_of_ne_finset_zero (s := {0}) fun n hn => h n (by simpa using hn)
  have h1 := hasSum_mFourier_series_apply_of_summable hsum y
  have h2 : HasSum (fun i : d → ℤ => mFourierCoeff f i • mFourier i y) (mFourierCoeff f 0) := by
    have h3 := hasSum_single (f := fun i : d → ℤ => mFourierCoeff f i • mFourier i y) 0
      (fun n hn => by simp only [h n hn, zero_smul])
    simpa [mFourier_zero] using h3
  exact h1.unique h2

/-- A continuous function on the torus whose derivative in every coordinate direction vanishes
everywhere is constant. -/
theorem eq_const_of_hasDerivAt_zero [DecidableEq d] (f : C(UnitAddTorus d, ℂ))
    (h : ∀ (j : d) (y : UnitAddTorus d),
      HasDerivAt (fun t : ℝ => f (y + Pi.single j (t : UnitAddCircle))) 0 0)
    (y : UnitAddTorus d) : f y = mFourierCoeff f 0 := by
  refine eq_const_of_mFourierCoeff_eq_zero f (fun n hn => ?_) y
  obtain ⟨j, hj⟩ : ∃ j, n j ≠ 0 := by
    by_contra hcon
    exact hn (funext fun j => not_not.mp (not_exists.mp hcon j))
  have h1 := mFourierCoeff_of_hasDerivAt f 0 j (h j) n
  have h2 : mFourierCoeff (⇑(0 : C(UnitAddTorus d, ℂ))) n = 0 := by
    simp [mFourierCoeff]
  rw [h2] at h1
  have h3 : (2 * Real.pi * Complex.I * (n j : ℂ)) ≠ 0 := by
    have := Real.pi_ne_zero
    simp [Complex.I_ne_zero, hj, this]
  exact (mul_eq_zero.mp h1.symm).resolve_left h3

/-- A continuous function on the torus all of whose Fourier coefficients vanish is zero. -/
theorem eq_zero_of_mFourierCoeff_eq_zero (f : C(UnitAddTorus d, ℂ))
    (h : ∀ n : d → ℤ, mFourierCoeff f n = 0) (y : UnitAddTorus d) : f y = 0 :=
  (eq_const_of_mFourierCoeff_eq_zero f (fun n _ => h n) y).trans (h 0)

/-- The Fourier coefficients of a partial derivative, for real-valued functions read as
complex-valued ones. -/
theorem mFourierCoeff_ofReal_of_hasDerivAt [DecidableEq d] (f g : C(UnitAddTorus d, ℝ)) (j : d)
    (h : ∀ y : UnitAddTorus d,
      HasDerivAt (fun t : ℝ => f (y + Pi.single j (t : UnitAddCircle))) (g y) 0)
    (n : d → ℤ) :
    mFourierCoeff (fun y => (g y : ℂ)) n =
      (2 * Real.pi * Complex.I * n j) * mFourierCoeff (fun y => (f y : ℂ)) n :=
  mFourierCoeff_of_hasDerivAt
    ⟨fun y => (f y : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
    ⟨fun y => (g y : ℂ), Complex.continuous_ofReal.comp g.continuous⟩ j
    (fun y => (h y).ofReal_comp) n

/-- A real-valued continuous function on the torus all of whose Fourier coefficients of non-zero
index vanish is constant. -/
theorem eq_const_of_mFourierCoeff_ofReal_eq_zero (f : C(UnitAddTorus d, ℝ))
    (h : ∀ n : d → ℤ, n ≠ 0 → mFourierCoeff (fun y => (f y : ℂ)) n = 0) (y y' : UnitAddTorus d) :
    f y = f y' := by
  have h1 := eq_const_of_mFourierCoeff_eq_zero
    ⟨fun y => (f y : ℂ), Complex.continuous_ofReal.comp f.continuous⟩ h
  exact Complex.ofReal_injective ((h1 y).trans (h1 y').symm)

section Projection

variable {d : Type*}

/-- The projection of the Euclidean space `ℝᵈ` onto the torus `ℝᵈ / ℤᵈ`. -/
def ofEuclidean (x : EuclideanSpace ℝ d) : UnitAddTorus d := fun i => (x i : UnitAddCircle)

/-- The projection of `ℝᵈ` onto the torus is additive. -/
theorem ofEuclidean_add (x y : EuclideanSpace ℝ d) :
    ofEuclidean (x + y) = ofEuclidean x + ofEuclidean y := by
  funext i
  simp [ofEuclidean]

/-- The projection of a multiple of a coordinate vector. -/
theorem ofEuclidean_single [DecidableEq d] (j : d) (t : ℝ) :
    ofEuclidean (EuclideanSpace.single j t) = Pi.single j (t : UnitAddCircle) := by
  funext i
  by_cases h : i = j
  · subst h
    simp [ofEuclidean]
  · simp [ofEuclidean, h]

/-- The projection of `ℝᵈ` onto the torus is an open quotient map. -/
theorem isOpenQuotientMap_ofEuclidean :
    IsOpenQuotientMap (ofEuclidean : EuclideanSpace ℝ d → UnitAddTorus d) := by
  have h1 : IsOpenQuotientMap (Pi.map fun (_ : d) (t : ℝ) => (t : UnitAddCircle)) :=
    IsOpenQuotientMap.piMap fun _ => QuotientAddGroup.isOpenQuotientMap_mk
  exact h1.comp (EuclideanSpace.equiv d ℝ).toHomeomorph.isOpenQuotientMap

variable [Fintype d] [DecidableEq d] {α : Type*}

/-- A function on `ℝᵈ` that is periodic of period one in every coordinate takes the same value
at two points with the same image in the torus. -/
theorem eq_of_ofEuclidean_eq {u : EuclideanSpace ℝ d → α}
    (hu : ∀ (j : d) (x : EuclideanSpace ℝ d), u (x + EuclideanSpace.single j 1) = u x)
    {x y : EuclideanSpace ℝ d} (h : ofEuclidean x = ofEuclidean y) : u x = u y := by
  -- the periods of `u` form a subgroup
  let P : AddSubgroup (EuclideanSpace ℝ d) :=
    { carrier := {v | ∀ x, u (x + v) = u x}
      zero_mem' := fun x => by rw [add_zero]
      add_mem' := fun {v w} hv hw x => by rw [← add_assoc, hw, hv]
      neg_mem' := fun {v} hv x => by
        have := hv (x + -v)
        rw [neg_add_cancel_right] at this
        exact this.symm }
  have hP : ∀ j : d, EuclideanSpace.single j (1 : ℝ) ∈ P := fun j x => hu j x
  have hmem : y - x ∈ P := by
    have h1 : y - x = ∑ i, (EuclideanSpace.basisFun d ℝ).repr (y - x) i •
        EuclideanSpace.basisFun d ℝ i := ((EuclideanSpace.basisFun d ℝ).sum_repr (y - x)).symm
    rw [h1]
    refine P.sum_mem fun i _ => ?_
    have h2 : ((y i - x i : ℝ) : UnitAddCircle) = 0 := by
      have := congrFun h i
      simp only [ofEuclidean] at this
      rw [AddCircle.coe_sub, this, sub_self]
    obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 h2
    have h3 : (EuclideanSpace.basisFun d ℝ).repr (y - x) i •
        EuclideanSpace.basisFun d ℝ i = m • EuclideanSpace.single i (1 : ℝ) := by
      rw [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
      have h4 : (y - x) i = (m : ℝ) := by
        have h5 : (y - x) i = y i - x i := rfl
        rw [h5, ← hm]
        simp
      rw [h4]
      exact (Int.cast_smul_eq_zsmul ℝ m _)
    rw [h3]
    exact P.zsmul_mem (hP i) m
  have := hmem x
  rw [add_sub_cancel] at this
  exact this.symm

/-- The function on the torus induced by a function `u` on `ℝᵈ`: its value at a point of the
torus is the value of `u` at a chosen point of `ℝᵈ` over it.  For a function that is periodic of
period one in every coordinate the choice does not matter (`descend_ofEuclidean`). -/
noncomputable def descend (u : EuclideanSpace ℝ d → α) (q : UnitAddTorus d) : α :=
  u (Function.surjInv isOpenQuotientMap_ofEuclidean.surjective q)

/-- The function induced on the torus by a periodic function `u` takes at the image of `x` the
value `u x`. -/
theorem descend_ofEuclidean {u : EuclideanSpace ℝ d → α}
    (hu : ∀ (j : d) (x : EuclideanSpace ℝ d), u (x + EuclideanSpace.single j 1) = u x)
    (x : EuclideanSpace ℝ d) : descend u (ofEuclidean x) = u x :=
  eq_of_ofEuclidean_eq hu (Function.surjInv_eq isOpenQuotientMap_ofEuclidean.surjective _)

/-- The function induced on the torus by a continuous periodic function is continuous. -/
theorem continuous_descend [TopologicalSpace α] {u : EuclideanSpace ℝ d → α}
    (hu : ∀ (j : d) (x : EuclideanSpace ℝ d), u (x + EuclideanSpace.single j 1) = u x)
    (hc : Continuous u) : Continuous (descend u) := by
  refine isOpenQuotientMap_ofEuclidean.isQuotientMap.continuous_iff.2 ?_
  have h : descend u ∘ ofEuclidean = u := funext fun x => descend_ofEuclidean hu x
  rw [h]
  exact hc

/-- The derivatives in the coordinate directions of a function that is periodic of period one in
every coordinate are periodic as well. -/
theorem fderiv_apply_add_single {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : EuclideanSpace ℝ d → F}
    (hu : ∀ (j : d) (x : EuclideanSpace ℝ d), u (x + EuclideanSpace.single j 1) = u x)
    (v : EuclideanSpace ℝ d) (j : d) (x : EuclideanSpace ℝ d) :
    fderiv ℝ u (x + EuclideanSpace.single j 1) v = fderiv ℝ u x v := by
  have h : (fun z : EuclideanSpace ℝ d => u (z + EuclideanSpace.single j 1)) = u :=
    funext fun z => hu j z
  rw [← fderiv_comp_add_right, h]

/-- Along a line in a coordinate direction, the function induced on the torus by a periodic
differentiable function `u` has the derivative induced by the partial derivative of `u`. -/
theorem hasDerivAt_descend {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : EuclideanSpace ℝ d → F} (hd : Differentiable ℝ u)
    (hu : ∀ (j : d) (x : EuclideanSpace ℝ d), u (x + EuclideanSpace.single j 1) = u x)
    (j : d) (y : UnitAddTorus d) :
    HasDerivAt (fun t : ℝ => descend u (y + Pi.single j (t : UnitAddCircle)))
      (descend (fun x => fderiv ℝ u x (EuclideanSpace.single j 1)) y) 0 := by
  obtain ⟨x, rfl⟩ := isOpenQuotientMap_ofEuclidean.surjective y
  rw [descend_ofEuclidean (fun k z => fderiv_apply_add_single hu _ k z)]
  have h1 : (fun t : ℝ => descend u (ofEuclidean x + Pi.single j (t : UnitAddCircle))) =
      fun t : ℝ => u (x + t • EuclideanSpace.single j (1 : ℝ)) := by
    funext t
    have h2 : t • EuclideanSpace.single j (1 : ℝ) = EuclideanSpace.single j t := by
      ext i
      by_cases h : i = j
      · subst h
        simp
      · simp [h]
    rw [h2, ← ofEuclidean_single, ← ofEuclidean_add, descend_ofEuclidean hu]
  rw [h1]
  have h3 : HasDerivAt (fun t : ℝ => x + t • EuclideanSpace.single j (1 : ℝ))
      (EuclideanSpace.single j (1 : ℝ)) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single j (1 : ℝ))).const_add x
    simpa using this
  have h4 : HasFDerivAt u (fderiv ℝ u x) (x + (0 : ℝ) • EuclideanSpace.single j (1 : ℝ)) := by
    rw [zero_smul, add_zero]
    exact (hd x).hasFDerivAt
  exact h4.comp_hasDerivAt 0 h3

end Projection

section Eigen

variable {d : Type*} [Fintype d]

/-- The `n`-th Fourier coefficient of a real-valued continuous function on the torus, read as a
complex-valued one, as a real linear map. -/
noncomputable def mFourierCoeffReal (n : d → ℤ) : C(UnitAddTorus d, ℝ) →ₗ[ℝ] ℂ where
  toFun f := mFourierCoeff (fun y => (f y : ℂ)) n
  map_add' f g := by
    have hi : ∀ h : C(UnitAddTorus d, ℝ), Integrable (fun y : UnitAddTorus d =>
        mFourier (-n) y • (h y : ℂ)) volume := fun h =>
      ((mFourier (-n)).continuous.smul
        (Complex.continuous_ofReal.comp h.continuous)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    unfold mFourierCoeff
    rw [← integral_add (hi f) (hi g)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [ContinuousMap.add_apply, Complex.ofReal_add, smul_add]
  map_smul' c f := by
    unfold mFourierCoeff
    rw [RingHom.id_apply, Complex.real_smul, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [ContinuousMap.smul_apply, smul_eq_mul, Complex.ofReal_mul]
    ring

/-- The value of `mFourierCoeffReal`. -/
theorem mFourierCoeffReal_apply (n : d → ℤ) (f : C(UnitAddTorus d, ℝ)) :
    mFourierCoeffReal n f = mFourierCoeff (fun y => (f y : ℂ)) n :=
  rfl

/-- **Small eigenvalues of the curl, gradient and divergence system on the torus.**  Let `a₀`,
`a₁`, `a₂` and `b` be continuous functions on the three-dimensional torus with continuous partial
derivatives `da i j = ∂ⱼ aᵢ` and `db j = ∂ⱼ b`, such that `curl a - grad b = μ a` and
`div a = μ b` with `μ ^ 2 < 4 π ^ 2`.  Then `a₀`, `a₁`, `a₂` and `b` are constant: their Fourier
coefficients of index `n` are annihilated by `μ ^ 2 - 4 π ^ 2 |n| ^ 2`. -/
theorem eq_of_curl_sub_grad_eq_smul {μ : ℝ} (hμ : μ ^ 2 < 4 * Real.pi ^ 2)
    (a : Fin 3 → C(UnitAddTorus (Fin 3), ℝ)) (b : C(UnitAddTorus (Fin 3), ℝ))
    (da : Fin 3 → Fin 3 → C(UnitAddTorus (Fin 3), ℝ)) (db : Fin 3 → C(UnitAddTorus (Fin 3), ℝ))
    (hda : ∀ (i j : Fin 3) (y : UnitAddTorus (Fin 3)),
      HasDerivAt (fun t : ℝ => a i (y + Pi.single j (t : UnitAddCircle))) (da i j y) 0)
    (hdb : ∀ (j : Fin 3) (y : UnitAddTorus (Fin 3)),
      HasDerivAt (fun t : ℝ => b (y + Pi.single j (t : UnitAddCircle))) (db j y) 0)
    (h1 : ∀ (i : Fin 3) (y : UnitAddTorus (Fin 3)),
      da (i + 2) (i + 1) y - da (i + 1) (i + 2) y - db i y = μ * a i y)
    (h2 : ∀ y : UnitAddTorus (Fin 3), da 0 0 y + da 1 1 y + da 2 2 y = μ * b y) :
    (∀ (i : Fin 3) (y y' : UnitAddTorus (Fin 3)), a i y = a i y') ∧
      ∀ y y' : UnitAddTorus (Fin 3), b y = b y' := by
  -- all Fourier coefficients of non-zero index vanish
  have key : ∀ n : Fin 3 → ℤ, n ≠ 0 →
      (∀ i, mFourierCoeffReal n (a i) = 0) ∧ mFourierCoeffReal n b = 0 := by
    intro n hn
    have hA : ∀ i j, mFourierCoeffReal n (da i j) =
        (2 * Real.pi * Complex.I * n j) * mFourierCoeffReal n (a i) := fun i j =>
      mFourierCoeff_ofReal_of_hasDerivAt (a i) (da i j) j (hda i j) n
    have hB : ∀ j, mFourierCoeffReal n (db j) =
        (2 * Real.pi * Complex.I * n j) * mFourierCoeffReal n b := fun j =>
      mFourierCoeff_ofReal_of_hasDerivAt b (db j) j (hdb j) n
    have e : ∀ i : Fin 3,
        (2 * Real.pi * Complex.I * n (i + 1)) * mFourierCoeffReal n (a (i + 2)) -
          (2 * Real.pi * Complex.I * n (i + 2)) * mFourierCoeffReal n (a (i + 1)) -
          (2 * Real.pi * Complex.I * n i) * mFourierCoeffReal n b =
        μ * mFourierCoeffReal n (a i) := by
      intro i
      have h := congrArg (mFourierCoeffReal n)
        (ContinuousMap.ext (h1 i) : da (i + 2) (i + 1) - da (i + 1) (i + 2) - db i = μ • a i)
      rw [map_sub, map_sub, map_smul, hA, hA, hB, Complex.real_smul] at h
      exact h
    have e3 : (2 * Real.pi * Complex.I * n 0) * mFourierCoeffReal n (a 0) +
        (2 * Real.pi * Complex.I * n 1) * mFourierCoeffReal n (a 1) +
        (2 * Real.pi * Complex.I * n 2) * mFourierCoeffReal n (a 2) =
        μ * mFourierCoeffReal n b := by
      have h := congrArg (mFourierCoeffReal n)
        (ContinuousMap.ext h2 : da 0 0 + da 1 1 + da 2 2 = μ • b)
      rw [map_add, map_add, map_smul, hA, hA, hA, Complex.real_smul] at h
      exact h
    have e0 := e 0
    have e1 := e 1
    have e2 := e 2
    have i01 : (0 : Fin 3) + 1 = 1 := rfl
    have i02 : (0 : Fin 3) + 2 = 2 := rfl
    have i11 : (1 : Fin 3) + 1 = 2 := rfl
    have i12 : (1 : Fin 3) + 2 = 0 := rfl
    have i21 : (2 : Fin 3) + 1 = 0 := rfl
    have i22 : (2 : Fin 3) + 2 = 1 := rfl
    rw [i01, i02] at e0
    rw [i11, i12] at e1
    rw [i21, i22] at e2
    -- the square of the symbol
    have hS : ((μ : ℂ) ^ 2 + ((2 * Real.pi * Complex.I * n 0) ^ 2 +
        (2 * Real.pi * Complex.I * n 1) ^ 2 + (2 * Real.pi * Complex.I * n 2) ^ 2)) ≠ 0 := by
      have hsq : (1 : ℝ) ≤ (n 0 : ℝ) ^ 2 + (n 1 : ℝ) ^ 2 + (n 2 : ℝ) ^ 2 := by
        have hex : ∃ j, n j ≠ 0 := by
          by_contra hcon
          exact hn (funext fun j => not_not.mp (not_exists.mp hcon j))
        obtain ⟨j, hj⟩ := hex
        have hj1 : (1 : ℝ) ≤ (n j : ℝ) ^ 2 := by
          have : (1 : ℤ) ≤ n j ^ 2 := by
            have := sq_nonneg (n j)
            have h0 : n j ^ 2 ≠ 0 := pow_ne_zero 2 hj
            omega
          exact_mod_cast this
        have p0 := sq_nonneg (n 0 : ℝ)
        have p1 := sq_nonneg (n 1 : ℝ)
        have p2 := sq_nonneg (n 2 : ℝ)
        fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hj1 <;> linarith
      have hreal :
          μ ^ 2 - 4 * Real.pi ^ 2 * ((n 0 : ℝ) ^ 2 + (n 1 : ℝ) ^ 2 + (n 2 : ℝ) ^ 2) ≠ 0 := by
        have hpi : 0 ≤ 4 * Real.pi ^ 2 := by positivity
        nlinarith
      have hc : ((μ : ℂ) ^ 2 + ((2 * Real.pi * Complex.I * n 0) ^ 2 +
          (2 * Real.pi * Complex.I * n 1) ^ 2 + (2 * Real.pi * Complex.I * n 2) ^ 2)) =
          ((μ ^ 2 - 4 * Real.pi ^ 2 * ((n 0 : ℝ) ^ 2 + (n 1 : ℝ) ^ 2 + (n 2 : ℝ) ^ 2) : ℝ) :
            ℂ) := by
        push_cast
        linear_combination
          (4 * (Real.pi : ℂ) ^ 2 * ((n 0 : ℂ) ^ 2 + (n 1 : ℂ) ^ 2 + (n 2 : ℂ) ^ 2)) * Complex.I_sq
      rw [hc]
      exact_mod_cast hreal
    have z0 : ((μ : ℂ) ^ 2 + ((2 * Real.pi * Complex.I * n 0) ^ 2 +
        (2 * Real.pi * Complex.I * n 1) ^ 2 + (2 * Real.pi * Complex.I * n 2) ^ 2)) *
        mFourierCoeffReal n (a 0) = 0 := by
      linear_combination (-(μ : ℂ)) * e0 - (2 * Real.pi * Complex.I * n 1) * e2 +
        (2 * Real.pi * Complex.I * n 2) * e1 + (2 * Real.pi * Complex.I * n 0) * e3
    have z1 : ((μ : ℂ) ^ 2 + ((2 * Real.pi * Complex.I * n 0) ^ 2 +
        (2 * Real.pi * Complex.I * n 1) ^ 2 + (2 * Real.pi * Complex.I * n 2) ^ 2)) *
        mFourierCoeffReal n (a 1) = 0 := by
      linear_combination (-(μ : ℂ)) * e1 - (2 * Real.pi * Complex.I * n 2) * e0 +
        (2 * Real.pi * Complex.I * n 0) * e2 + (2 * Real.pi * Complex.I * n 1) * e3
    have z2 : ((μ : ℂ) ^ 2 + ((2 * Real.pi * Complex.I * n 0) ^ 2 +
        (2 * Real.pi * Complex.I * n 1) ^ 2 + (2 * Real.pi * Complex.I * n 2) ^ 2)) *
        mFourierCoeffReal n (a 2) = 0 := by
      linear_combination (-(μ : ℂ)) * e2 - (2 * Real.pi * Complex.I * n 0) * e1 +
        (2 * Real.pi * Complex.I * n 1) * e0 + (2 * Real.pi * Complex.I * n 2) * e3
    have z3 : ((μ : ℂ) ^ 2 + ((2 * Real.pi * Complex.I * n 0) ^ 2 +
        (2 * Real.pi * Complex.I * n 1) ^ 2 + (2 * Real.pi * Complex.I * n 2) ^ 2)) *
        mFourierCoeffReal n b = 0 := by
      linear_combination (-(μ : ℂ)) * e3 - (2 * Real.pi * Complex.I * n 0) * e0 -
        (2 * Real.pi * Complex.I * n 1) * e1 - (2 * Real.pi * Complex.I * n 2) * e2
    refine ⟨fun i => ?_, (mul_eq_zero.1 z3).resolve_left hS⟩
    fin_cases i
    · exact (mul_eq_zero.1 z0).resolve_left hS
    · exact (mul_eq_zero.1 z1).resolve_left hS
    · exact (mul_eq_zero.1 z2).resolve_left hS
  exact ⟨fun i => eq_const_of_mFourierCoeff_ofReal_eq_zero (a i) fun n hn => (key n hn).1 i,
    eq_const_of_mFourierCoeff_ofReal_eq_zero b fun n hn => (key n hn).2⟩

/-- **Small eigenvalues of the curl, gradient and divergence system for periodic functions.**
Let `a₀`, `a₁`, `a₂` and `b` be continuously differentiable real functions on `ℝ³`, periodic of
period one in every coordinate, such that `curl a - grad b = μ a` and `div a = μ b` with
`μ ^ 2 < 4 π ^ 2`.  Then `a₀`, `a₁`, `a₂` and `b` are constant. -/
theorem eq_of_periodic_curl_sub_grad_eq_mul {μ : ℝ} (hμ : μ ^ 2 < 4 * Real.pi ^ 2)
    {a : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ} {b : EuclideanSpace ℝ (Fin 3) → ℝ}
    (ha : ∀ i, ContDiff ℝ 1 (a i)) (hb : ContDiff ℝ 1 b)
    (hpa : ∀ (i j : Fin 3) (x : EuclideanSpace ℝ (Fin 3)),
      a i (x + EuclideanSpace.single j 1) = a i x)
    (hpb : ∀ (j : Fin 3) (x : EuclideanSpace ℝ (Fin 3)), b (x + EuclideanSpace.single j 1) = b x)
    (h1 : ∀ (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)),
      fderiv ℝ (a (i + 2)) x (EuclideanSpace.single (i + 1) 1) -
        fderiv ℝ (a (i + 1)) x (EuclideanSpace.single (i + 2) 1) -
        fderiv ℝ b x (EuclideanSpace.single i 1) = μ * a i x)
    (h2 : ∀ x : EuclideanSpace ℝ (Fin 3),
      ∑ i, fderiv ℝ (a i) x (EuclideanSpace.single i 1) = μ * b x) :
    (∀ (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)), a i x = a i 0) ∧
      ∀ x : EuclideanSpace ℝ (Fin 3), b x = b 0 := by
  -- the partial derivatives are periodic and continuous
  have hpda : ∀ (i j k : Fin 3) (x : EuclideanSpace ℝ (Fin 3)),
      fderiv ℝ (a i) (x + EuclideanSpace.single k 1) (EuclideanSpace.single j 1) =
        fderiv ℝ (a i) x (EuclideanSpace.single j 1) := fun i j k x =>
    fderiv_apply_add_single (hpa i) _ k x
  have hpdb : ∀ (j k : Fin 3) (x : EuclideanSpace ℝ (Fin 3)),
      fderiv ℝ b (x + EuclideanSpace.single k 1) (EuclideanSpace.single j 1) =
        fderiv ℝ b x (EuclideanSpace.single j 1) := fun j k x =>
    fderiv_apply_add_single hpb _ k x
  have hcda : ∀ i j : Fin 3, Continuous fun x : EuclideanSpace ℝ (Fin 3) =>
      fderiv ℝ (a i) x (EuclideanSpace.single j 1) := fun i j =>
    ((ha i).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hcdb : ∀ j : Fin 3, Continuous fun x : EuclideanSpace ℝ (Fin 3) =>
      fderiv ℝ b x (EuclideanSpace.single j 1) := fun j =>
    (hb.continuous_fderiv one_ne_zero).clm_apply continuous_const
  -- the induced functions on the torus
  let a' : Fin 3 → C(UnitAddTorus (Fin 3), ℝ) := fun i =>
    ⟨descend (a i), continuous_descend (hpa i) (ha i).continuous⟩
  let b' : C(UnitAddTorus (Fin 3), ℝ) := ⟨descend b, continuous_descend hpb hb.continuous⟩
  let da' : Fin 3 → Fin 3 → C(UnitAddTorus (Fin 3), ℝ) := fun i j =>
    ⟨descend fun x => fderiv ℝ (a i) x (EuclideanSpace.single j 1),
      continuous_descend (hpda i j) (hcda i j)⟩
  let db' : Fin 3 → C(UnitAddTorus (Fin 3), ℝ) := fun j =>
    ⟨descend fun x => fderiv ℝ b x (EuclideanSpace.single j 1),
      continuous_descend (hpdb j) (hcdb j)⟩
  have ea : ∀ i x, a' i (ofEuclidean x) = a i x := fun i x => descend_ofEuclidean (hpa i) x
  have eb : ∀ x, b' (ofEuclidean x) = b x := fun x => descend_ofEuclidean hpb x
  have eda : ∀ i j x, da' i j (ofEuclidean x) =
      fderiv ℝ (a i) x (EuclideanSpace.single j 1) := fun i j x =>
    descend_ofEuclidean (u := fun z => fderiv ℝ (a i) z (EuclideanSpace.single j 1)) (hpda i j) x
  have edb : ∀ j x, db' j (ofEuclidean x) = fderiv ℝ b x (EuclideanSpace.single j 1) :=
    fun j x =>
    descend_ofEuclidean (u := fun z => fderiv ℝ b z (EuclideanSpace.single j 1)) (hpdb j) x
  have key := eq_of_curl_sub_grad_eq_smul hμ a' b' da' db'
    (fun i j y => hasDerivAt_descend ((ha i).differentiable one_ne_zero) (hpa i) j y)
    (fun j y => hasDerivAt_descend (hb.differentiable one_ne_zero) hpb j y)
    (fun i y => by
      obtain ⟨x, rfl⟩ := isOpenQuotientMap_ofEuclidean.surjective y
      rw [eda, eda, edb, ea]
      exact h1 i x)
    (fun y => by
      obtain ⟨x, rfl⟩ := isOpenQuotientMap_ofEuclidean.surjective y
      rw [eda, eda, eda, eb, ← h2 x, Fin.sum_univ_three])
  refine ⟨fun i x => ?_, fun x => ?_⟩
  · rw [← ea i x, ← ea i 0]
    exact key.1 i _ _
  · rw [← eb x, ← eb 0]
    exact key.2 _ _

/-- **Small eigenvalues of the curl, gradient and divergence system for periodic functions with
values in a normed space.**  Let `a₀`, `a₁`, `a₂` and `b` be continuously differentiable functions
on `ℝ³` with values in a real normed space, periodic of period one in every coordinate, such that
`curl a - grad b = μ a` and `div a = μ b` with `μ ^ 2 < 4 π ^ 2`.  Then `a₀`, `a₁`, `a₂` and `b`
are constant. -/
theorem eq_of_periodic_curl_sub_grad_eq_smul {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {μ : ℝ} (hμ : μ ^ 2 < 4 * Real.pi ^ 2)
    {a : Fin 3 → EuclideanSpace ℝ (Fin 3) → F} {b : EuclideanSpace ℝ (Fin 3) → F}
    (ha : ∀ i, ContDiff ℝ 1 (a i)) (hb : ContDiff ℝ 1 b)
    (hpa : ∀ (i j : Fin 3) (x : EuclideanSpace ℝ (Fin 3)),
      a i (x + EuclideanSpace.single j 1) = a i x)
    (hpb : ∀ (j : Fin 3) (x : EuclideanSpace ℝ (Fin 3)), b (x + EuclideanSpace.single j 1) = b x)
    (h1 : ∀ (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)),
      fderiv ℝ (a (i + 2)) x (EuclideanSpace.single (i + 1) 1) -
        fderiv ℝ (a (i + 1)) x (EuclideanSpace.single (i + 2) 1) -
        fderiv ℝ b x (EuclideanSpace.single i 1) = μ • a i x)
    (h2 : ∀ x : EuclideanSpace ℝ (Fin 3),
      ∑ i, fderiv ℝ (a i) x (EuclideanSpace.single i 1) = μ • b x) :
    (∀ (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)), a i x = a i 0) ∧
      ∀ x : EuclideanSpace ℝ (Fin 3), b x = b 0 := by
  -- apply a continuous linear functional
  have key : ∀ φ : StrongDual ℝ F,
      (∀ (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)), φ (a i x) = φ (a i 0)) ∧
        ∀ x : EuclideanSpace ℝ (Fin 3), φ (b x) = φ (b 0) := by
    intro φ
    have hfd : ∀ (u : EuclideanSpace ℝ (Fin 3) → F), ContDiff ℝ 1 u →
        ∀ x v : EuclideanSpace ℝ (Fin 3),
          fderiv ℝ (fun z => φ (u z)) x v = φ (fderiv ℝ u x v) := by
      intro u hu x v
      have h := (φ.hasFDerivAt.comp x ((hu.differentiable one_ne_zero) x).hasFDerivAt).fderiv
      have h' : fderiv ℝ (fun z => φ (u z)) x = φ.comp (fderiv ℝ u x) := h
      rw [h']
      rfl
    refine eq_of_periodic_curl_sub_grad_eq_mul hμ
      (a := fun i z => φ (a i z)) (b := fun z => φ (b z))
      (fun i => φ.contDiff.comp (ha i)) (φ.contDiff.comp hb)
      (fun i j x => by rw [hpa i j x]) (fun j x => by rw [hpb j x])
      (fun i x => ?_) (fun x => ?_)
    · rw [hfd _ (ha _), hfd _ (ha _), hfd _ hb, ← map_sub, ← map_sub, h1 i x, map_smul,
        smul_eq_mul]
    · have h3 : ∑ i, fderiv ℝ (fun z => φ (a i z)) x (EuclideanSpace.single i 1) =
          φ (∑ i, fderiv ℝ (a i) x (EuclideanSpace.single i 1)) := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ => hfd _ (ha i) x _
      rw [h3, h2 x, map_smul, smul_eq_mul]
  exact ⟨fun i x => SeparatingDual.eq_iff_forall_dual_eq (R := ℝ).2 fun φ => (key φ).1 i x,
    fun x => SeparatingDual.eq_iff_forall_dual_eq (R := ℝ).2 fun φ => (key φ).2 x⟩

/-- For `μ ≠ 0` with `μ ^ 2 < 4 π ^ 2`, the only periodic solution of `curl a - grad b = μ a`
and `div a = μ b` is zero: `μ` is not an eigenvalue of the system. -/
theorem eq_zero_of_periodic_curl_sub_grad_eq_smul {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {μ : ℝ} (hμ : μ ^ 2 < 4 * Real.pi ^ 2) (hμ0 : μ ≠ 0)
    {a : Fin 3 → EuclideanSpace ℝ (Fin 3) → F} {b : EuclideanSpace ℝ (Fin 3) → F}
    (ha : ∀ i, ContDiff ℝ 1 (a i)) (hb : ContDiff ℝ 1 b)
    (hpa : ∀ (i j : Fin 3) (x : EuclideanSpace ℝ (Fin 3)),
      a i (x + EuclideanSpace.single j 1) = a i x)
    (hpb : ∀ (j : Fin 3) (x : EuclideanSpace ℝ (Fin 3)), b (x + EuclideanSpace.single j 1) = b x)
    (h1 : ∀ (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)),
      fderiv ℝ (a (i + 2)) x (EuclideanSpace.single (i + 1) 1) -
        fderiv ℝ (a (i + 1)) x (EuclideanSpace.single (i + 2) 1) -
        fderiv ℝ b x (EuclideanSpace.single i 1) = μ • a i x)
    (h2 : ∀ x : EuclideanSpace ℝ (Fin 3),
      ∑ i, fderiv ℝ (a i) x (EuclideanSpace.single i 1) = μ • b x) :
    (∀ (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)), a i x = 0) ∧
      ∀ x : EuclideanSpace ℝ (Fin 3), b x = 0 := by
  obtain ⟨ca, cb⟩ := eq_of_periodic_curl_sub_grad_eq_smul hμ ha hb hpa hpb h1 h2
  have hfa : ∀ (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)), fderiv ℝ (a i) x = 0 := by
    intro i x
    have h : a i = fun _ => a i 0 := funext (ca i)
    rw [h]
    exact (hasFDerivAt_const (a i 0) x).fderiv
  have hfb : ∀ x : EuclideanSpace ℝ (Fin 3), fderiv ℝ b x = 0 := by
    intro x
    have h : b = fun _ => b 0 := funext cb
    rw [h]
    exact (hasFDerivAt_const (b 0) x).fderiv
  refine ⟨fun i x => ?_, fun x => ?_⟩
  · have h := h1 i x
    rw [hfa, hfa, hfb] at h
    simp only [zero_apply, sub_zero] at h
    exact (smul_eq_zero.1 h.symm).resolve_left hμ0
  · have h := h2 x
    simp only [hfa, zero_apply, Finset.sum_const_zero] at h
    exact (smul_eq_zero.1 h.symm).resolve_left hμ0

end Eigen

section Twisted

variable {d : Type*} [Fintype d]

/-- The `n`-th Fourier coefficient of a complex-valued continuous function on the torus, as a
complex linear map. -/
noncomputable def mFourierCoeffLinear (n : d → ℤ) : C(UnitAddTorus d, ℂ) →ₗ[ℂ] ℂ where
  toFun f := mFourierCoeff f n
  map_add' f g := by
    have hi : ∀ h : C(UnitAddTorus d, ℂ), Integrable (fun y : UnitAddTorus d =>
        mFourier (-n) y • h y) volume := fun h =>
      ((mFourier (-n)).continuous.smul h.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    unfold mFourierCoeff
    rw [← integral_add (hi f) (hi g)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [ContinuousMap.coe_add, Pi.add_apply, smul_add]
  map_smul' c f := by
    unfold mFourierCoeff
    rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul]
    ring

/-- The value of `mFourierCoeffLinear`. -/
theorem mFourierCoeffLinear_apply (n : d → ℤ) (f : C(UnitAddTorus d, ℂ)) :
    mFourierCoeffLinear n f = mFourierCoeff f n :=
  rfl

/-- **Small eigenvalues of the twisted curl, gradient and divergence system on the torus.**  Let
`τ₀`, `τ₁`, `τ₂` be real numbers and let `a₀`, `a₁`, `a₂` and `b` be continuous complex functions
on the three-dimensional torus with continuous partial derivatives `da i j = ∂ⱼ aᵢ` and
`db j = ∂ⱼ b`.  Write `∇ⱼ = ∂ⱼ + i τⱼ` for the twisted derivatives and suppose that
`curl a - grad b = μ a` and `div a = μ b` with all the derivatives twisted.  If `μ ^ 2` is none
of the numbers `|2 π n + τ| ^ 2` for `n ≠ 0` in `ℤ³`, then `a₀`, `a₁`, `a₂` and `b` are constant:
their Fourier coefficients of index `n` are annihilated by `μ ^ 2 - |2 π n + τ| ^ 2`. -/
theorem eq_of_twisted_curl_sub_grad_eq_mul {μ : ℝ} {τ : Fin 3 → ℝ}
    (hμ : ∀ n : Fin 3 → ℤ, n ≠ 0 → μ ^ 2 ≠ ∑ j, (2 * Real.pi * n j + τ j) ^ 2)
    (a : Fin 3 → C(UnitAddTorus (Fin 3), ℂ)) (b : C(UnitAddTorus (Fin 3), ℂ))
    (da : Fin 3 → Fin 3 → C(UnitAddTorus (Fin 3), ℂ)) (db : Fin 3 → C(UnitAddTorus (Fin 3), ℂ))
    (hda : ∀ (i j : Fin 3) (y : UnitAddTorus (Fin 3)),
      HasDerivAt (fun t : ℝ => a i (y + Pi.single j (t : UnitAddCircle))) (da i j y) 0)
    (hdb : ∀ (j : Fin 3) (y : UnitAddTorus (Fin 3)),
      HasDerivAt (fun t : ℝ => b (y + Pi.single j (t : UnitAddCircle))) (db j y) 0)
    (h1 : ∀ (i : Fin 3) (y : UnitAddTorus (Fin 3)),
      (da (i + 2) (i + 1) y + Complex.I * τ (i + 1) * a (i + 2) y) -
        (da (i + 1) (i + 2) y + Complex.I * τ (i + 2) * a (i + 1) y) -
        (db i y + Complex.I * τ i * b y) = μ * a i y)
    (h2 : ∀ y : UnitAddTorus (Fin 3),
      ∑ i, (da i i y + Complex.I * τ i * a i y) = μ * b y) :
    (∀ (i : Fin 3) (y y' : UnitAddTorus (Fin 3)), a i y = a i y') ∧
      ∀ y y' : UnitAddTorus (Fin 3), b y = b y' := by
  -- all Fourier coefficients of non-zero index vanish
  have key : ∀ n : Fin 3 → ℤ, n ≠ 0 →
      (∀ i, mFourierCoeffLinear n (a i) = 0) ∧ mFourierCoeffLinear n b = 0 := by
    intro n hn
    have hA : ∀ i j, mFourierCoeffLinear n (da i j) =
        (2 * Real.pi * Complex.I * n j) * mFourierCoeffLinear n (a i) := fun i j =>
      mFourierCoeff_of_hasDerivAt (a i) (da i j) j (hda i j) n
    have hB : ∀ j, mFourierCoeffLinear n (db j) =
        (2 * Real.pi * Complex.I * n j) * mFourierCoeffLinear n b := fun j =>
      mFourierCoeff_of_hasDerivAt b (db j) j (hdb j) n
    -- the twisted symbol
    obtain ⟨ζ, hζ⟩ : ∃ ζ : Fin 3 → ℂ, ∀ j, ζ j = 2 * Real.pi * Complex.I * n j +
        Complex.I * τ j := ⟨_, fun _ => rfl⟩
    have e : ∀ i : Fin 3,
        ζ (i + 1) * mFourierCoeffLinear n (a (i + 2)) -
          ζ (i + 2) * mFourierCoeffLinear n (a (i + 1)) -
          ζ i * mFourierCoeffLinear n b =
        μ * mFourierCoeffLinear n (a i) := by
      intro i
      have h := congrArg (mFourierCoeffLinear n)
        (ContinuousMap.ext (h1 i) :
          (da (i + 2) (i + 1) + (Complex.I * τ (i + 1)) • a (i + 2)) -
            (da (i + 1) (i + 2) + (Complex.I * τ (i + 2)) • a (i + 1)) -
            (db i + (Complex.I * τ i) • b) = (μ : ℂ) • a i)
      rw [map_sub, map_sub, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
        hA, hA, hB, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul] at h
      rw [hζ, hζ, hζ]
      linear_combination h
    have e3 : ζ 0 * mFourierCoeffLinear n (a 0) + ζ 1 * mFourierCoeffLinear n (a 1) +
        ζ 2 * mFourierCoeffLinear n (a 2) = μ * mFourierCoeffLinear n b := by
      have h := congrArg (mFourierCoeffLinear n)
        (ContinuousMap.ext (fun y => by
            have := h2 y
            rw [Fin.sum_univ_three] at this
            exact this) :
          (da 0 0 + (Complex.I * τ 0) • a 0) + (da 1 1 + (Complex.I * τ 1) • a 1) +
            (da 2 2 + (Complex.I * τ 2) • a 2) = (μ : ℂ) • b)
      rw [map_add, map_add, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
        hA, hA, hA, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul] at h
      rw [hζ, hζ, hζ]
      linear_combination h
    have e0 := e 0
    have e1 := e 1
    have e2 := e 2
    have i01 : (0 : Fin 3) + 1 = 1 := rfl
    have i02 : (0 : Fin 3) + 2 = 2 := rfl
    have i11 : (1 : Fin 3) + 1 = 2 := rfl
    have i12 : (1 : Fin 3) + 2 = 0 := rfl
    have i21 : (2 : Fin 3) + 1 = 0 := rfl
    have i22 : (2 : Fin 3) + 2 = 1 := rfl
    rw [i01, i02] at e0
    rw [i11, i12] at e1
    rw [i21, i22] at e2
    -- the square of the symbol
    have hS : (μ : ℂ) ^ 2 + (ζ 0 ^ 2 + ζ 1 ^ 2 + ζ 2 ^ 2) ≠ 0 := by
      have hc : (μ : ℂ) ^ 2 + (ζ 0 ^ 2 + ζ 1 ^ 2 + ζ 2 ^ 2) =
          ((μ ^ 2 - ∑ j, (2 * Real.pi * n j + τ j) ^ 2 : ℝ) : ℂ) := by
        rw [hζ, hζ, hζ, Fin.sum_univ_three]
        push_cast
        linear_combination
          (((2 * (Real.pi : ℂ) * (n 0 : ℂ) + τ 0) ^ 2 + (2 * (Real.pi : ℂ) * (n 1 : ℂ) + τ 1) ^ 2 +
            (2 * (Real.pi : ℂ) * (n 2 : ℂ) + τ 2) ^ 2)) * Complex.I_sq
      rw [hc]
      exact_mod_cast sub_ne_zero.mpr (hμ n hn)
    have z0 : ((μ : ℂ) ^ 2 + (ζ 0 ^ 2 + ζ 1 ^ 2 + ζ 2 ^ 2)) * mFourierCoeffLinear n (a 0) = 0 := by
      linear_combination (-(μ : ℂ)) * e0 - ζ 1 * e2 + ζ 2 * e1 + ζ 0 * e3
    have z1 : ((μ : ℂ) ^ 2 + (ζ 0 ^ 2 + ζ 1 ^ 2 + ζ 2 ^ 2)) * mFourierCoeffLinear n (a 1) = 0 := by
      linear_combination (-(μ : ℂ)) * e1 - ζ 2 * e0 + ζ 0 * e2 + ζ 1 * e3
    have z2 : ((μ : ℂ) ^ 2 + (ζ 0 ^ 2 + ζ 1 ^ 2 + ζ 2 ^ 2)) * mFourierCoeffLinear n (a 2) = 0 := by
      linear_combination (-(μ : ℂ)) * e2 - ζ 0 * e1 + ζ 1 * e0 + ζ 2 * e3
    have z3 : ((μ : ℂ) ^ 2 + (ζ 0 ^ 2 + ζ 1 ^ 2 + ζ 2 ^ 2)) * mFourierCoeffLinear n b = 0 := by
      linear_combination (-(μ : ℂ)) * e3 - ζ 0 * e0 - ζ 1 * e1 - ζ 2 * e2
    refine ⟨fun i => ?_, (mul_eq_zero.1 z3).resolve_left hS⟩
    fin_cases i
    · exact (mul_eq_zero.1 z0).resolve_left hS
    · exact (mul_eq_zero.1 z1).resolve_left hS
    · exact (mul_eq_zero.1 z2).resolve_left hS
  have hca := fun i => eq_const_of_mFourierCoeff_eq_zero (a i) fun n hn => (key n hn).1 i
  have hcb := eq_const_of_mFourierCoeff_eq_zero b fun n hn => (key n hn).2
  exact ⟨fun i y y' => (hca i y).trans (hca i y').symm, fun y y' => (hcb y).trans (hcb y').symm⟩

/-- **Small eigenvalues of the twisted curl, gradient and divergence system for periodic
functions.**  Let `a₀`, `a₁`, `a₂` and `b` be continuously differentiable complex functions on
`ℝ³`, periodic of period one in every coordinate, such that `curl a - grad b = μ a` and
`div a = μ b` with the derivatives `∂ⱼ` replaced by `∂ⱼ + i τⱼ`.  If `μ ^ 2` is none of the
numbers `|2 π n + τ| ^ 2` for `n ≠ 0` in `ℤ³`, then `a₀`, `a₁`, `a₂` and `b` are constant. -/
theorem eq_of_periodic_twisted_curl_sub_grad_eq_mul {μ : ℝ} {τ : Fin 3 → ℝ}
    (hμ : ∀ n : Fin 3 → ℤ, n ≠ 0 → μ ^ 2 ≠ ∑ j, (2 * Real.pi * n j + τ j) ^ 2)
    {a : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℂ} {b : EuclideanSpace ℝ (Fin 3) → ℂ}
    (ha : ∀ i, ContDiff ℝ 1 (a i)) (hb : ContDiff ℝ 1 b)
    (hpa : ∀ (i j : Fin 3) (x : EuclideanSpace ℝ (Fin 3)),
      a i (x + EuclideanSpace.single j 1) = a i x)
    (hpb : ∀ (j : Fin 3) (x : EuclideanSpace ℝ (Fin 3)), b (x + EuclideanSpace.single j 1) = b x)
    (h1 : ∀ (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)),
      (fderiv ℝ (a (i + 2)) x (EuclideanSpace.single (i + 1) 1) +
          Complex.I * τ (i + 1) * a (i + 2) x) -
        (fderiv ℝ (a (i + 1)) x (EuclideanSpace.single (i + 2) 1) +
          Complex.I * τ (i + 2) * a (i + 1) x) -
        (fderiv ℝ b x (EuclideanSpace.single i 1) + Complex.I * τ i * b x) = μ * a i x)
    (h2 : ∀ x : EuclideanSpace ℝ (Fin 3),
      ∑ i, (fderiv ℝ (a i) x (EuclideanSpace.single i 1) + Complex.I * τ i * a i x) =
        μ * b x) :
    (∀ (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)), a i x = a i 0) ∧
      ∀ x : EuclideanSpace ℝ (Fin 3), b x = b 0 := by
  -- the partial derivatives are periodic and continuous
  have hpda : ∀ (i j k : Fin 3) (x : EuclideanSpace ℝ (Fin 3)),
      fderiv ℝ (a i) (x + EuclideanSpace.single k 1) (EuclideanSpace.single j 1) =
        fderiv ℝ (a i) x (EuclideanSpace.single j 1) := fun i j k x =>
    fderiv_apply_add_single (hpa i) _ k x
  have hpdb : ∀ (j k : Fin 3) (x : EuclideanSpace ℝ (Fin 3)),
      fderiv ℝ b (x + EuclideanSpace.single k 1) (EuclideanSpace.single j 1) =
        fderiv ℝ b x (EuclideanSpace.single j 1) := fun j k x =>
    fderiv_apply_add_single hpb _ k x
  have hcda : ∀ i j : Fin 3, Continuous fun x : EuclideanSpace ℝ (Fin 3) =>
      fderiv ℝ (a i) x (EuclideanSpace.single j 1) := fun i j =>
    ((ha i).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hcdb : ∀ j : Fin 3, Continuous fun x : EuclideanSpace ℝ (Fin 3) =>
      fderiv ℝ b x (EuclideanSpace.single j 1) := fun j =>
    (hb.continuous_fderiv one_ne_zero).clm_apply continuous_const
  -- the induced functions on the torus
  let a' : Fin 3 → C(UnitAddTorus (Fin 3), ℂ) := fun i =>
    ⟨descend (a i), continuous_descend (hpa i) (ha i).continuous⟩
  let b' : C(UnitAddTorus (Fin 3), ℂ) := ⟨descend b, continuous_descend hpb hb.continuous⟩
  let da' : Fin 3 → Fin 3 → C(UnitAddTorus (Fin 3), ℂ) := fun i j =>
    ⟨descend fun x => fderiv ℝ (a i) x (EuclideanSpace.single j 1),
      continuous_descend (hpda i j) (hcda i j)⟩
  let db' : Fin 3 → C(UnitAddTorus (Fin 3), ℂ) := fun j =>
    ⟨descend fun x => fderiv ℝ b x (EuclideanSpace.single j 1),
      continuous_descend (hpdb j) (hcdb j)⟩
  have ea : ∀ i x, a' i (ofEuclidean x) = a i x := fun i x => descend_ofEuclidean (hpa i) x
  have eb : ∀ x, b' (ofEuclidean x) = b x := fun x => descend_ofEuclidean hpb x
  have eda : ∀ i j x, da' i j (ofEuclidean x) =
      fderiv ℝ (a i) x (EuclideanSpace.single j 1) := fun i j x =>
    descend_ofEuclidean (u := fun z => fderiv ℝ (a i) z (EuclideanSpace.single j 1)) (hpda i j) x
  have edb : ∀ j x, db' j (ofEuclidean x) = fderiv ℝ b x (EuclideanSpace.single j 1) :=
    fun j x =>
    descend_ofEuclidean (u := fun z => fderiv ℝ b z (EuclideanSpace.single j 1)) (hpdb j) x
  have key := eq_of_twisted_curl_sub_grad_eq_mul hμ a' b' da' db'
    (fun i j y => hasDerivAt_descend ((ha i).differentiable one_ne_zero) (hpa i) j y)
    (fun j y => hasDerivAt_descend (hb.differentiable one_ne_zero) hpb j y)
    (fun i y => by
      obtain ⟨x, rfl⟩ := isOpenQuotientMap_ofEuclidean.surjective y
      rw [eda, eda, edb, ea, ea, ea, eb]
      exact h1 i x)
    (fun y => by
      obtain ⟨x, rfl⟩ := isOpenQuotientMap_ofEuclidean.surjective y
      rw [eb, ← h2 x]
      exact Finset.sum_congr rfl fun i _ => by rw [eda, ea])
  refine ⟨fun i x => ?_, fun x => ?_⟩
  · rw [← ea i x, ← ea i 0]
    exact key.1 i _ _
  · rw [← eb x, ← eb 0]
    exact key.2 _ _

/-- **Small eigenvalues of a twisted curl, gradient and divergence system with values in a normed
space.**  Let `a₀`, `a₁`, `a₂` and `b` be continuously differentiable functions on `ℝ³` with
values in a real normed space, periodic of period one in every coordinate, such that
`curl a - grad b = μ a` and `div a = μ b` with the derivatives `∂ⱼ` replaced by `∂ⱼ + Tⱼ`, for
continuous linear maps `T₀`, `T₁`, `T₂`.  Let `φ` be a continuous real linear map to the complex
numbers with `φ ∘ Tⱼ = i τⱼ φ` for real numbers `τⱼ`.  If `μ ^ 2` is none of the numbers
`|2 π n + τ| ^ 2` for `n ≠ 0` in `ℤ³`, then `φ ∘ a₀`, `φ ∘ a₁`, `φ ∘ a₂` and `φ ∘ b` are
constant. -/
theorem eq_of_periodic_twisted_curl_sub_grad_eq_smul {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {μ : ℝ} {τ : Fin 3 → ℝ}
    (hμ : ∀ n : Fin 3 → ℤ, n ≠ 0 → μ ^ 2 ≠ ∑ j, (2 * Real.pi * n j + τ j) ^ 2)
    (T : Fin 3 → F →L[ℝ] F) (φ : F →L[ℝ] ℂ)
    (hφ : ∀ (j : Fin 3) (v : F), φ (T j v) = Complex.I * τ j * φ v)
    {a : Fin 3 → EuclideanSpace ℝ (Fin 3) → F} {b : EuclideanSpace ℝ (Fin 3) → F}
    (ha : ∀ i, ContDiff ℝ 1 (a i)) (hb : ContDiff ℝ 1 b)
    (hpa : ∀ (i j : Fin 3) (x : EuclideanSpace ℝ (Fin 3)),
      a i (x + EuclideanSpace.single j 1) = a i x)
    (hpb : ∀ (j : Fin 3) (x : EuclideanSpace ℝ (Fin 3)), b (x + EuclideanSpace.single j 1) = b x)
    (h1 : ∀ (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)),
      (fderiv ℝ (a (i + 2)) x (EuclideanSpace.single (i + 1) 1) + T (i + 1) (a (i + 2) x)) -
        (fderiv ℝ (a (i + 1)) x (EuclideanSpace.single (i + 2) 1) + T (i + 2) (a (i + 1) x)) -
        (fderiv ℝ b x (EuclideanSpace.single i 1) + T i (b x)) = μ • a i x)
    (h2 : ∀ x : EuclideanSpace ℝ (Fin 3),
      ∑ i, (fderiv ℝ (a i) x (EuclideanSpace.single i 1) + T i (a i x)) = μ • b x) :
    (∀ (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)), φ (a i x) = φ (a i 0)) ∧
      ∀ x : EuclideanSpace ℝ (Fin 3), φ (b x) = φ (b 0) := by
  have hfd : ∀ (u : EuclideanSpace ℝ (Fin 3) → F), ContDiff ℝ 1 u →
      ∀ x v : EuclideanSpace ℝ (Fin 3),
        fderiv ℝ (fun z => φ (u z)) x v = φ (fderiv ℝ u x v) := by
    intro u hu x v
    have h := (φ.hasFDerivAt.comp x ((hu.differentiable one_ne_zero) x).hasFDerivAt).fderiv
    have h' : fderiv ℝ (fun z => φ (u z)) x = φ.comp (fderiv ℝ u x) := h
    rw [h']
    rfl
  refine eq_of_periodic_twisted_curl_sub_grad_eq_mul hμ
    (a := fun i z => φ (a i z)) (b := fun z => φ (b z))
    (fun i => φ.contDiff.comp (ha i)) (φ.contDiff.comp hb)
    (fun i j x => by rw [hpa i j x]) (fun j x => by rw [hpb j x])
    (fun i x => ?_) (fun x => ?_)
  · rw [hfd _ (ha _), hfd _ (ha _), hfd _ hb, ← hφ, ← hφ, ← hφ, ← map_add, ← map_add,
      ← map_add, ← map_sub, ← map_sub, h1 i x, map_smul, Complex.real_smul]
  · have h3 : ∑ i, (fderiv ℝ (fun z => φ (a i z)) x (EuclideanSpace.single i 1) +
          Complex.I * τ i * φ (a i x)) =
        φ (∑ i, (fderiv ℝ (a i) x (EuclideanSpace.single i 1) + T i (a i x))) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [hfd _ (ha i) x _, ← hφ, ← map_add]
    rw [h3, h2 x, map_smul, Complex.real_smul]

end Twisted

end UnitAddTorus
