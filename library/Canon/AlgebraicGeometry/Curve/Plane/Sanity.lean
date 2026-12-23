import Canon.AlgebraicGeometry.Curve.Plane
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.Polynomial.Homogenize
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization

open MvPolynomial
open scoped LinearAlgebra.Projectivization

namespace PlaneCurveSanity

variable (k : Type*) [Field k]

/-- The cusp `Y² = X³`. -/
noncomputable def cusp : AffinePlaneCurve k :=
  ⟨X 1 ^ 2 - X 0 ^ 3, fun h => by simpa using congrArg (eval ![1, 0]) h⟩

/-- The hyperbola `XY = 1`. -/
noncomputable def hyperbola : AffinePlaneCurve k :=
  ⟨X 0 * X 1 - 1, fun h => by simpa using congrArg (eval ![0, 0]) h⟩

/-- The double line `X² = 0`. -/
noncomputable def doubleLine : AffinePlaneCurve k :=
  ⟨X 0 ^ 2, pow_ne_zero _ (X_ne_zero _)⟩

/-- The curve `(X² + 1)² = 0` over `ℚ`: no rational points, singular at `(±i, y)`. -/
noncomputable def sqConic : AffinePlaneCurve ℚ :=
  ⟨(X 0 ^ 2 + 1) ^ 2, fun h => by simpa using congrArg (eval ![0, 0]) h⟩

/-- Degenerate case: the constant `1` defines an affine plane curve (the source asks only
`f ≠ 0`), and that curve has no points over any extension. -/
theorem exists_const_curve_points_eq_empty :
    ∃ C : AffinePlaneCurve k, C.eqn = 1 ∧
      ∀ (K : Type*) [Field K] [Algebra k K], C.points K = ∅ := by
  refine ⟨⟨1, one_ne_zero⟩, rfl, fun K _ _ => ?_⟩
  ext x
  simp [AffinePlaneCurve.points]

/-- The origin lies on the cusp `Y² = X³`, and `(1, 0)` does not. -/
theorem cusp_points : (![0, 0] : Fin 2 → k) ∈ (cusp k).points k ∧
    (![1, 0] : Fin 2 → k) ∉ (cusp k).points k := by
  simp [AffinePlaneCurve.points, cusp]

/-- In `k[C]` for the double line `X² = 0`, the class of `X` is a nonzero nilpotent. The ring
`k[X, Y] / (f)` is not reduced, so it is not the ring of functions on the zero set. -/
theorem doubleLine_coordinateRing :
    IsNilpotent (Ideal.Quotient.mk _ (X 0) : (doubleLine k).coordinateRing) ∧
      (Ideal.Quotient.mk _ (X 0) : (doubleLine k).coordinateRing) ≠ 0 := by
  refine ⟨⟨2, ?_⟩, ?_⟩
  · rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span rfl
  · rw [Ne, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    intro h
    have h' : (X 0 : MvPolynomial (Fin 2) k) ^ 2 ∣ X 0 ^ 1 := by simpa [doubleLine] using h
    have := (pow_dvd_pow_iff (X_ne_zero (0 : Fin 2)) (X_prime (R := k)).not_isUnit).mp h'
    omega

/-- For irreducible `f`, the function field `k(C)` is a field. -/
theorem isField_functionField (C : AffinePlaneCurve k) (hC : Irreducible C.eqn) :
    IsField C.functionField := by
  have : (Ideal.span {C.eqn}).IsPrime :=
    (Ideal.span_singleton_prime C.eqn_ne_zero).mpr hC.prime
  exact Field.toIsField _

/-- The cusp `Y² = X³` is singular at the origin, hence not nonsingular. -/
theorem cusp_singular :
    (cusp k).IsSingularPoint (![0, 0] : Fin 2 → k) ∧ ¬ (cusp k).IsNonsingular := by
  refine ⟨?_, fun hC => hC ![0, 0] ?_⟩ <;> refine ⟨by simp [cusp], fun i => ?_⟩ <;>
    fin_cases i <;> simp [cusp, pderiv_X]

/-- The hyperbola `XY = 1` is nonsingular, although `∂f/∂X = Y` and `∂f/∂Y = X` vanish together
at the origin (which is not on the curve). -/
theorem hyperbola_isNonsingular : (hyperbola k).IsNonsingular := by
  rintro x ⟨hf, hd⟩
  have h0 := hd 0
  simp [hyperbola, pderiv_X] at hf h0
  simp [h0] at hf

/-- The curve `(X² + 1)² = 0` over `ℚ` is singular: its singular points `(±i, y)` exist only over
`ℚ̄`. -/
theorem sqConic_not_isNonsingular : ¬ sqConic.IsNonsingular := by
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : AlgebraicClosure ℚ) two_pos
  intro h
  refine h ![i, 0] ⟨by simp [sqConic, hi], fun j => ?_⟩
  fin_cases j <;> simp [sqConic, pderiv_X, hi]

/-- Degenerate case: the constant curve `1 = 0` is nonsingular, vacuously, since it has no
points. -/
theorem constOne_isNonsingular : (⟨1, one_ne_zero⟩ : AffinePlaneCurve k).IsNonsingular := by
  intro x hx
  simp [AffinePlaneCurve.IsSingularPoint] at hx

/-- A projective plane curve from a nonzero homogeneous polynomial of positive degree. -/
noncomputable def ofHom (F : MvPolynomial (Fin 3) k) (n : ℕ) (hF : F.IsHomogeneous n)
    (hne : F ≠ 0) (hn : 0 < n) : ProjectivePlaneCurve k where
  eqn := F
  isHomogeneous := by rw [hF.totalDegree hne]; exact hF
  totalDegree_pos := by rw [hF.totalDegree hne]; omega

/-- The cuspidal cubic `Y²Z = X³`. -/
noncomputable def cuspCubic : ProjectivePlaneCurve k :=
  ofHom k (X 1 ^ 2 * X 2 - X 0 ^ 3) 3
    (by
      apply IsHomogeneous.sub
      · simpa using ((isHomogeneous_X (R := k) (1 : Fin 3)).pow 2).mul
          (isHomogeneous_X (R := k) (2 : Fin 3))
      · simpa using (isHomogeneous_X (R := k) (0 : Fin 3)).pow 3)
    (fun h => by simpa using congrArg (eval ![0, 1, 1]) h) (by norm_num)

/-- The conic `XY = Z²`. -/
noncomputable def conic : ProjectivePlaneCurve k :=
  ofHom k (X 0 * X 1 - X 2 ^ 2) 2
    (by
      apply IsHomogeneous.sub
      · exact (isHomogeneous_X (R := k) (0 : Fin 3)).mul (isHomogeneous_X (R := k) (1 : Fin 3))
      · simpa using (isHomogeneous_X (R := k) (2 : Fin 3)).pow 2)
    (fun h => by simpa using congrArg (eval ![1, 1, 0]) h) (by norm_num)

/-- The line `X = 0`. -/
noncomputable def lineX : ProjectivePlaneCurve k :=
  ofHom k (X 0) 1 (isHomogeneous_X (R := k) (0 : Fin 3)) (X_ne_zero _) (by norm_num)

/-- The double line `X² = 0`. -/
noncomputable def doubleLineP : ProjectivePlaneCurve k :=
  ofHom k (X 0 ^ 2) 2 (by simpa using (isHomogeneous_X (R := k) (0 : Fin 3)).pow 2)
    (pow_ne_zero _ (X_ne_zero _)) (by norm_num)

/-- The quartic `(X² + Z²)² + Y⁴ = 0` over `ℚ`: singular exactly at `(±i : 0 : 1)`. -/
noncomputable def quartic : ProjectivePlaneCurve ℚ :=
  ofHom ℚ ((X 0 ^ 2 + X 2 ^ 2) ^ 2 + X 1 ^ 4) 4
    (by
      apply IsHomogeneous.add
      · have h2 : IsHomogeneous (X 0 ^ 2 + X 2 ^ 2 : MvPolynomial (Fin 3) ℚ) 2 :=
          IsHomogeneous.add (by simpa using (isHomogeneous_X (R := ℚ) (0 : Fin 3)).pow 2)
            (by simpa using (isHomogeneous_X (R := ℚ) (2 : Fin 3)).pow 2)
        simpa using h2.pow 2
      · simpa using (isHomogeneous_X (R := ℚ) (1 : Fin 3)).pow 4)
    (fun h => by simpa using congrArg (eval ![0, 1, 0]) h) (by norm_num)

/-- The point at infinity `(0 : 1 : 0)` lies on the cuspidal cubic `Y²Z = X³`, and `(1 : 0 : 0)`
does not: points are taken in all of `ℙ²`, not only in the chart `Z ≠ 0`. -/
theorem cuspCubic_points :
    Projectivization.mk k (![0, 1, 0] : Fin 3 → k) (fun h => by simpa using congrFun h 1) ∈
        (cuspCubic k).points k ∧
      Projectivization.mk k (![1, 0, 0] : Fin 3 → k) (fun h => by simpa using congrFun h 0) ∉
        (cuspCubic k).points k := by
  constructor
  · obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep k (![0, 1, 0] : Fin 3 → k)
      (fun h => by simpa using congrFun h 1)
    simp only [ProjectivePlaneCurve.points, Set.mem_ofPred_eq, ← ha]
    simp [cuspCubic, ofHom, Units.smul_def]
  · obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep k (![1, 0, 0] : Fin 3 → k)
      (fun h => by simpa using congrFun h 0)
    simp only [ProjectivePlaneCurve.points, Set.mem_ofPred_eq, ← ha]
    simp [cuspCubic, ofHom, Units.smul_def]

/-- Degenerate case: no projective plane curve is defined by the constant `1`. -/
theorem not_exists_eqn_one : ¬ ∃ C : ProjectivePlaneCurve k, C.eqn = 1 := by
  rintro ⟨C, hC⟩
  have h := C.totalDegree_pos
  rw [hC, totalDegree_one] at h
  exact lt_irrefl 0 h

/-- In the homogeneous coordinate ring of the double line `X² = 0`, the class of `X` is a nonzero
nilpotent. -/
theorem doubleLineP_coordinateRing :
    IsNilpotent (Ideal.Quotient.mk _ (X 0) : (doubleLineP k).homogeneousCoordinateRing) ∧
      (Ideal.Quotient.mk _ (X 0) : (doubleLineP k).homogeneousCoordinateRing) ≠ 0 := by
  refine ⟨⟨2, ?_⟩, ?_⟩
  · rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span rfl
  · rw [Ne, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    intro h
    have h' : (X 0 : MvPolynomial (Fin 3) k) ^ 2 ∣ X 0 ^ 1 := by
      simpa [doubleLineP, ofHom] using h
    have := (pow_dvd_pow_iff (X_ne_zero (0 : Fin 3)) (X_prime (R := k)).not_isUnit).mp h'
    omega

instance lineX_isPrime : (Ideal.span {(lineX k).eqn}).IsPrime :=
  (Ideal.span_singleton_prime (X_ne_zero _)).mpr X_prime

/-- In `k(C)` for the line `X = 0`, the degree-zero fraction `Y / Z` is a nonzero function. -/
theorem lineX_functionField_Y_div_Z :
    let _ := MvPolynomial.gradedAlgebra (σ := Fin 3) (R := k)
    ∃ t : (lineX k).functionField, t ≠ 0 ∧ t = IsLocalRing.residue _
      (HomogeneousLocalization.mk (𝒜 := homogeneousSubmodule (Fin 3) k)
        (x := (Ideal.span {(lineX k).eqn}).primeCompl)
        ⟨1, ⟨X 1, isHomogeneous_X (R := k) 1⟩, ⟨X 2, isHomogeneous_X (R := k) 2⟩, by
          rw [Ideal.mem_primeCompl_iff]
          intro h
          obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp h
          simpa [lineX, ofHom] using congrArg (eval ![0, 0, 1]) hc⟩) := by
  let _ := MvPolynomial.gradedAlgebra (σ := Fin 3) (R := k)
  refine ⟨_, ?_, rfl⟩
  rw [Ne, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    not_not, ← HomogeneousLocalization.isUnit_iff_isUnit_val, HomogeneousLocalization.val_mk,
    Localization.mk_eq_mk'_apply, IsLocalization.AtPrime.isUnit_mk'_iff, Ideal.mem_primeCompl_iff]
  intro h
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp h
  simpa [lineX, ofHom] using congrArg (eval ![0, 1, 0]) hc

section FunctionField

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Evaluation at `(0, T, 1)`: the restriction of a form to the line `X = 0`, in the chart
`Z ≠ 0`, with coordinate `T = Y / Z`. -/
noncomputable def evalLineX : MvPolynomial (Fin 3) k →ₐ[k] Polynomial k :=
  aeval ![0, Polynomial.X, 1]

/-- `evalLineX` factors through the constant coefficient in `X`, `H ↦ H(0, Y, Z)`. -/
theorem evalLineX_eq (H : MvPolynomial (Fin 3) k) :
    evalLineX k H = aeval ![Polynomial.X, 1] ((finSuccEquiv k 2 H).coeff 0) := by
  have : evalLineX k = (aeval ![Polynomial.X, (1 : Polynomial k)]).comp
      (((Polynomial.aeval (0 : MvPolynomial (Fin 2) k)).restrictScalars k).comp
        (finSuccEquiv k 2).toAlgHom) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · simp [evalLineX, finSuccEquiv_X_zero]
    · simpa [evalLineX] using congrArg (fun p => aeval ![Polynomial.X, (1 : Polynomial k)]
        (Polynomial.eval 0 p)) (finSuccEquiv_X_succ (R := k) (n := 2) (j := 0)).symm
    · simpa [evalLineX] using congrArg (fun p => aeval ![Polynomial.X, (1 : Polynomial k)]
        (Polynomial.eval 0 p)) (finSuccEquiv_X_succ (R := k) (n := 2) (j := 1)).symm
  rw [this]
  simp [Polynomial.coeff_zero_eq_eval_zero]

/-- A form vanishing at `(0, T, 1)` is divisible by `X`. -/
theorem mem_span_of_evalLineX_eq_zero {H : MvPolynomial (Fin 3) k} {d : ℕ}
    (hH : H ∈ homogeneousSubmodule (Fin 3) k d) (h0 : evalLineX k H = 0) :
    H ∈ Ideal.span {(lineX k).eqn} := by
  rw [evalLineX_eq] at h0
  have hq := IsHomogeneous.finSuccEquiv_coeff_isHomogeneous hH 0 d (zero_add d)
  have hq0 : (finSuccEquiv k 2 H).coeff 0 = 0 := by
    rw [← Polynomial.homogenize_eq_of_isHomogeneous hq h0, Polynomial.homogenize_zero]
  obtain ⟨r, hr⟩ := Polynomial.X_dvd_iff.mpr hq0
  rw [Ideal.mem_span_singleton']
  refine ⟨(finSuccEquiv k 2).symm r, ?_⟩
  apply (finSuccEquiv k 2).injective
  rw [map_mul, AlgEquiv.apply_symm_apply, show (lineX k).eqn = X 0 from rfl,
    finSuccEquiv_X_zero, hr, mul_comm]

/-- Multiples of `X` vanish at `(0, T, 1)`. -/
theorem evalLineX_eq_zero_of_mem {H : MvPolynomial (Fin 3) k}
    (hH : H ∈ Ideal.span {(lineX k).eqn}) : evalLineX k H = 0 := by
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hH
  simp [evalLineX, lineX, ofHom]

/-- A form not divisible by `X` does not vanish at `(0, T, 1)`. -/
theorem evalLineX_ne_zero {H : MvPolynomial (Fin 3) k} {d : ℕ}
    (hH : H ∈ homogeneousSubmodule (Fin 3) k d) (hP : H ∈ (Ideal.span {(lineX k).eqn}).primeCompl) :
    algebraMap (Polynomial k) (RatFunc k) (evalLineX k H) ≠ 0 := by
  rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective (Polynomial k) (RatFunc k))]
  exact fun h => hP (mem_span_of_evalLineX_eq_zero k hH h)

/-- A degree-zero fraction `G / H` on the line `X = 0`, evaluated at `(0, T, 1)`. -/
noncomputable def toRatFunc₀ (f : HomogeneousLocalization.AtPrime
    (homogeneousSubmodule (Fin 3) k) (Ideal.span {(lineX k).eqn})) : RatFunc k :=
  algebraMap _ _ (evalLineX k f.num) / algebraMap _ _ (evalLineX k f.den)

/-- `toRatFunc₀` does not depend on the representative `a / b` of a degree-zero fraction. -/
theorem toRatFunc₀_eq (f : HomogeneousLocalization.AtPrime
    (homogeneousSubmodule (Fin 3) k) (Ideal.span {(lineX k).eqn}))
    (a b : MvPolynomial (Fin 3) k) (hb : b ∈ (Ideal.span {(lineX k).eqn}).primeCompl)
    (hψ : algebraMap (Polynomial k) (RatFunc k) (evalLineX k b) ≠ 0)
    (h : f.val = Localization.mk a ⟨b, hb⟩) :
    toRatFunc₀ k f =
      algebraMap _ _ (evalLineX k a) / algebraMap (Polynomial k) (RatFunc k) (evalLineX k b) := by
  rw [toRatFunc₀, div_eq_div_iff (evalLineX_ne_zero k f.den_mem_deg f.den_mem) hψ]
  rw [f.eq_num_div_den, Localization.mk_eq_mk_iff, Localization.r_iff_exists] at h
  obtain ⟨⟨u, hu⟩, hu'⟩ := h
  have hu0 : u ≠ 0 := fun h0 => hu (h0 ▸ zero_mem _)
  have := congrArg (fun p => algebraMap (Polynomial k) (RatFunc k) (evalLineX k p))
    (mul_left_cancel₀ hu0 hu')
  simp only [map_mul] at this
  linear_combination this

/-- `toRatFunc₀` as a ring homomorphism. -/
noncomputable def toRatFunc₀Hom : HomogeneousLocalization.AtPrime
    (homogeneousSubmodule (Fin 3) k) (Ideal.span {(lineX k).eqn}) →+* RatFunc k where
  toFun := toRatFunc₀ k
  map_one' := by
    rw [toRatFunc₀_eq k 1 1 1 (one_mem _) (by simp)
      (by rw [HomogeneousLocalization.val_one, ← Localization.mk_one]; rfl)]
    simp
  map_mul' f g := by
    have hf := evalLineX_ne_zero k f.den_mem_deg f.den_mem
    have hg := evalLineX_ne_zero k g.den_mem_deg g.den_mem
    rw [toRatFunc₀_eq k (f * g) (f.num * g.num) (f.den * g.den) (mul_mem f.den_mem g.den_mem)
      (by rw [map_mul, map_mul]; exact mul_ne_zero hf hg)
      (by rw [HomogeneousLocalization.val_mul, f.eq_num_div_den, g.eq_num_div_den,
        Localization.mk_mul]; rfl)]
    simp only [toRatFunc₀, map_mul, div_mul_div_comm]
  map_zero' := by
    rw [toRatFunc₀_eq k 0 0 1 (one_mem _) (by simp)
      (by rw [HomogeneousLocalization.val_zero, Localization.mk_zero])]
    simp
  map_add' f g := by
    have hf := evalLineX_ne_zero k f.den_mem_deg f.den_mem
    have hg := evalLineX_ne_zero k g.den_mem_deg g.den_mem
    rw [toRatFunc₀_eq k (f + g) (f.den * g.num + g.den * f.num) (f.den * g.den)
      (mul_mem f.den_mem g.den_mem)
      (by rw [map_mul, map_mul]; exact mul_ne_zero hf hg)
      (by rw [HomogeneousLocalization.val_add, f.eq_num_div_den, g.eq_num_div_den,
        Localization.add_mk]; rfl)]
    simp only [toRatFunc₀, map_mul, map_add]
    rw [div_add_div _ _ hf hg]
    ring

/-- A degree-zero fraction with nonzero image has its numerator outside `(X)`. -/
instance : IsLocalHom (toRatFunc₀Hom k) where
  map_nonunit f hf := by
    rw [← HomogeneousLocalization.isUnit_iff_isUnit_val, f.eq_num_div_den,
      Localization.mk_eq_mk'_apply, IsLocalization.AtPrime.isUnit_mk'_iff,
      Ideal.mem_primeCompl_iff]
    intro hn
    apply hf.ne_zero
    simp [toRatFunc₀Hom, toRatFunc₀, evalLineX_eq_zero_of_mem k hn]

/-- The evaluation map `k(C) → k(T)` for the line `X = 0`. -/
noncomputable def lineXToRatFunc : (lineX k).functionField →ₐ[k] RatFunc k where
  __ := IsLocalRing.ResidueField.lift (toRatFunc₀Hom k)
  commutes' c := by
    change IsLocalRing.ResidueField.lift (toRatFunc₀Hom k) (IsLocalRing.residue _
      (algebraMap _ _ (algebraMap k (homogeneousSubmodule (Fin 3) k 0) c))) = _
    rw [IsLocalRing.ResidueField.lift_residue_apply]
    change toRatFunc₀ k _ = _
    rw [toRatFunc₀_eq k _ (C c) 1 (one_mem _) (by simp) (by
      rw [HomogeneousLocalization.algebraMap_eq]
      exact HomogeneousLocalization.val_mk _)]
    simp [IsScalarTower.algebraMap_apply k (Polynomial k) (RatFunc k)]

/-- On forms in `Y` and `Z`, `evalLineX` is dehomogenisation at `Z = 1`. -/
theorem evalLineX_rename (g : MvPolynomial (Fin 2) k) :
    evalLineX k (rename Fin.succ g) = aeval ![Polynomial.X, 1] g := by
  rw [evalLineX, aeval_rename]
  congr 1

/-- Every `p / q ∈ k(T)` is the image of the fraction of the homogenisations of `p` and `q`. -/
theorem lineXToRatFunc_surjective : Function.Surjective (lineXToRatFunc k) := by
  intro r
  set n := max r.num.natDegree r.denom.natDegree
  have hG : rename Fin.succ (r.num.homogenize n) ∈ homogeneousSubmodule (Fin 3) k n :=
    (Polynomial.isHomogeneous_homogenize _).rename_isHomogeneous
  have hH : rename Fin.succ (r.denom.homogenize n) ∈ homogeneousSubmodule (Fin 3) k n :=
    (Polynomial.isHomogeneous_homogenize _).rename_isHomogeneous
  have hψG : evalLineX k (rename Fin.succ (r.num.homogenize n)) = r.num := by
    rw [evalLineX_rename, Polynomial.aeval_homogenize_X_one _ (le_max_left _ _)]
  have hψH : evalLineX k (rename Fin.succ (r.denom.homogenize n)) = r.denom := by
    rw [evalLineX_rename, Polynomial.aeval_homogenize_X_one _ (le_max_right _ _)]
  have hHP : rename Fin.succ (r.denom.homogenize n) ∈ (Ideal.span {(lineX k).eqn}).primeCompl :=
    fun h => r.denom_ne_zero (hψH ▸ evalLineX_eq_zero_of_mem k h)
  refine ⟨IsLocalRing.residue _ (HomogeneousLocalization.mk ⟨n, ⟨_, hG⟩, ⟨_, hH⟩, hHP⟩), ?_⟩
  change toRatFunc₀ k _ = r
  rw [toRatFunc₀_eq k _ _ _ hHP (evalLineX_ne_zero k hH hHP) (HomogeneousLocalization.val_mk _),
    hψG, hψH, RatFunc.num_div_denom]

/-- The function field of the line `X = 0` is `k(T)`, with `T = Y / Z`. -/
noncomputable def lineXFunctionFieldEquiv : (lineX k).functionField ≃ₐ[k] RatFunc k :=
  AlgEquiv.ofBijective (lineXToRatFunc k)
    ⟨(lineXToRatFunc k).toRingHom.injective, lineXToRatFunc_surjective k⟩

/-- The function field of the line `X = 0` is `k`-isomorphic to `k(T)`. This separates `k(C)`
(transcendence degree `1` over `k`) from the fraction field of `k[C] ≅ k[Y, Z]` (degree `2`). -/
theorem lineX_functionField_equiv_ratFunc :
    Nonempty ((lineX k).functionField ≃ₐ[k] RatFunc k) :=
  ⟨lineXFunctionFieldEquiv k⟩

end FunctionField

/-- The conic `XY = Z²` is nonsingular over every field, including characteristic `2` where
`∂F/∂Z = −2Z` vanishes identically. -/
theorem conic_isNonsingular : (conic k).IsNonsingular := by
  rintro v ⟨hv, hF, hd⟩
  have h0 := hd 0
  have h1 := hd 1
  simp [conic, ofHom, pderiv_X] at hF h0 h1
  simp [h0, h1] at hF
  exact hv (funext fun i => by fin_cases i <;> simp [h0, h1, hF])

/-- The cuspidal cubic `Y²Z = X³` is singular at `(0 : 0 : 1)`. -/
theorem cuspCubic_singular :
    (cuspCubic k).IsSingularPoint (![0, 0, 1] : Fin 3 → k) ∧ ¬ (cuspCubic k).IsNonsingular := by
  refine ⟨?_, fun hC => hC ![0, 0, 1] ?_⟩ <;>
    refine ⟨fun h => by simpa using congrFun h 2, by simp [cuspCubic, ofHom], fun i => ?_⟩ <;>
    fin_cases i <;> simp [cuspCubic, ofHom, pderiv_X]

/-- The quartic `(X² + Z²)² + Y⁴ = 0` over `ℚ` is singular at `(i : 0 : 1)`, a point defined only
over `ℚ̄`. -/
theorem quartic_not_isNonsingular : ¬ quartic.IsNonsingular := by
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : AlgebraicClosure ℚ) two_pos
  intro h
  refine h ![i, 0, 1] ⟨fun h => by simpa using congrFun h 2, by simp [quartic, ofHom, hi],
    fun j => ?_⟩
  fin_cases j <;> simp [quartic, ofHom, pderiv_X, hi]

/-- The discriminant of the model of `Y² = 4X³ − aX − b` is `2¹² (a³ − 27 b²)`. -/
theorem Δ_ofClassical {R : Type*} [CommRing R] (a b : R) :
    (WeierstrassCurve.ofClassical a b).Δ = 4096 * (a ^ 3 - 27 * b ^ 2) := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, WeierstrassCurve.ofClassical]
  ring

/-- Milne's formula: `j(E) = 1728 a³ / (a³ − 27 b²)` for `E : Y² = 4X³ − aX − b`. -/
theorem j_ofClassical {K : Type*} [Field K] (a b : K)
    [(WeierstrassCurve.ofClassical a b).IsElliptic] :
    (WeierstrassCurve.ofClassical a b).j = 1728 * a ^ 3 / (a ^ 3 - 27 * b ^ 2) := by
  have hΔ := (WeierstrassCurve.ofClassical a b).isUnit_Δ.ne_zero
  rw [Δ_ofClassical] at hΔ
  have hD : a ^ 3 - 27 * b ^ 2 ≠ 0 := right_ne_zero_of_mul hΔ
  have h4 : (4096 : K) ≠ 0 := left_ne_zero_of_mul hΔ
  rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ', Δ_ofClassical]
  simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.ofClassical]
  field_simp
  ring

instance : (WeierstrassCurve.ofClassical (4 : ℚ) 0).IsElliptic :=
  ⟨by rw [Δ_ofClassical]; norm_num⟩

/-- `Y² = 4X³ − 4X` has `j = 1728`. -/
theorem j_ofClassical_four_zero : (WeierstrassCurve.ofClassical (4 : ℚ) 0).j = 1728 := by
  rw [j_ofClassical]
  norm_num

/-- Degenerate case: when `a³ = 27 b²` (Milne's `Δ = 0`, a singular cubic), the model is not
elliptic. -/
theorem ofClassical_not_isElliptic {K : Type*} [Field K] (a b : K) (h : a ^ 3 = 27 * b ^ 2) :
    ¬ (WeierstrassCurve.ofClassical a b).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, Δ_ofClassical, h]
  simp

/-- Rescaling `(a, b) ↦ (c⁴ a, c⁶ b)` does not change `j`. -/
theorem j_ofClassical_rescale {K : Type*} [Field K] (a b c : K)
    [(WeierstrassCurve.ofClassical a b).IsElliptic]
    [(WeierstrassCurve.ofClassical (c ^ 4 * a) (c ^ 6 * b)).IsElliptic] :
    (WeierstrassCurve.ofClassical (c ^ 4 * a) (c ^ 6 * b)).j =
      (WeierstrassCurve.ofClassical a b).j := by
  have hΔ := (WeierstrassCurve.ofClassical a b).isUnit_Δ.ne_zero
  have hΔ' := (WeierstrassCurve.ofClassical (c ^ 4 * a) (c ^ 6 * b)).isUnit_Δ.ne_zero
  rw [Δ_ofClassical] at hΔ hΔ'
  have h1 : a ^ 3 - 27 * b ^ 2 ≠ 0 := right_ne_zero_of_mul hΔ
  have h1' : (c ^ 4 * a) ^ 3 - 27 * (c ^ 6 * b) ^ 2 ≠ 0 := right_ne_zero_of_mul hΔ'
  rw [j_ofClassical, j_ofClassical, div_eq_div_iff h1' h1]
  ring

end PlaneCurveSanity
