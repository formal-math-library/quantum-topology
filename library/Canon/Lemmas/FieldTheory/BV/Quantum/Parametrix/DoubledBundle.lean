/-
A generalised Laplacian as an elliptic complex on two copies of the bundle of fields.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.Parametrix.Transpose
import Canon.Lemmas.FieldTheory.BV.Quantum.Parametrix.TransposeSymbol

/-!
# The two term complex of a generalised Laplacian

The transpose of a generalised Laplacian is a generalised Laplacian.  An operator `D` of degree
zero gives the complex `E → E` on two copies of the bundle, the component of degree `p` in degree
`2 p` in the first and `2 p + 1` in the second; for a generalised Laplacian it is elliptic.

## Main definitions and results

* `BVTheory.FieldBundle.double`, `BVTheory.doubleOp`: the bundle and the operator.
* `BVTheory.IsGeneralisedLaplacian.transpose`: transposes.
* `BVTheory.IsGeneralisedLaplacian.isEllipticComplex_doubleOp`: ellipticity.
-/

open scoped Manifold ContDiff Matrix
open MeasureTheory Function

noncomputable section

universe u

namespace BVTheory

attribute [-simp] Fin.natAdd_eq_addNat

/-- The first half of a vector. -/
def firstHalf (N : ℕ) : (Fin (N + N) → ℝ) →L[ℝ] (Fin N → ℝ) :=
  ContinuousLinearMap.pi fun a => ContinuousLinearMap.proj (Fin.castAdd N a)

/-- The second half of a vector. -/
def secondHalf (N : ℕ) : (Fin (N + N) → ℝ) →L[ℝ] (Fin N → ℝ) :=
  ContinuousLinearMap.pi fun a => ContinuousLinearMap.proj (Fin.natAdd N a)

/-- A vector as the first half of one. -/
def inFirst (N : ℕ) : (Fin N → ℝ) →L[ℝ] (Fin (N + N) → ℝ) :=
  ContinuousLinearMap.pi (Fin.append (fun a => ContinuousLinearMap.proj a) fun _ => 0)

/-- A vector as the second half of one. -/
def inSecond (N : ℕ) : (Fin N → ℝ) →L[ℝ] (Fin (N + N) → ℝ) :=
  ContinuousLinearMap.pi (Fin.append (fun _ => 0) fun a => ContinuousLinearMap.proj a)

section halves

variable {N : ℕ} (v : Fin N → ℝ) (w : Fin (N + N) → ℝ) (a : Fin N)

@[simp] theorem firstHalf_apply : firstHalf N w a = w (Fin.castAdd N a) := rfl

@[simp] theorem secondHalf_apply : secondHalf N w a = w (Fin.natAdd N a) := rfl

@[simp] theorem inFirst_castAdd : inFirst N v (Fin.castAdd N a) = v a := by simp [inFirst]

@[simp] theorem inFirst_natAdd : inFirst N v (Fin.natAdd N a) = 0 := by simp [inFirst]

@[simp] theorem inSecond_castAdd : inSecond N v (Fin.castAdd N a) = 0 := by simp [inSecond]

@[simp] theorem inSecond_natAdd : inSecond N v (Fin.natAdd N a) = v a := by simp [inSecond]

end halves

/-- Two copies of a square matrix along the diagonal. -/
def doubleMatrix {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin (N + N)) (Fin (N + N)) ℝ :=
  (Matrix.fromBlocks P 0 0 P).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

/-- Two copies of a bundle of fields, with the degrees `2 p` and `2 p + 1` on the components of
degree `p`. -/
@[reducible] def FieldBundle.double (E : FieldBundle n M) : FieldBundle n M where
  size := E.size + E.size
  degree := Fin.append (fun a => 2 * E.degree a) fun a => 2 * E.degree a + 1
  proj x := doubleMatrix (E.proj x)
  contMDiff_proj i j := by
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp [doubleMatrix, E.contMDiff_proj, contMDiff_const]
  proj_mul_proj x := by
    rw [doubleMatrix, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
    simp [E.proj_mul_proj]
  proj_transpose x := by
    rw [doubleMatrix, Matrix.transpose_submatrix, Matrix.fromBlocks_transpose]
    simp [E.proj_transpose]
  proj_eq_zero x i j h := by
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp [doubleMatrix] at h ⊢ <;> exact E.proj_eq_zero x _ _ (by omega)

variable {E : FieldBundle n M}

/-- The projector of the double bundle on the first half. -/
theorem firstHalf_double_proj (x : M) (w : Fin (E.size + E.size) → ℝ) :
    firstHalf E.size ((E.double.proj x).mulVec w) = (E.proj x).mulVec (firstHalf E.size w) := by
  funext a
  show ∑ j : Fin (E.size + E.size), E.double.proj x (Fin.castAdd E.size a) j * w j = _
  rw [Fin.sum_univ_add]
  simp [doubleMatrix, Matrix.mulVec, dotProduct]

/-- The projector of the double bundle on the second half. -/
theorem secondHalf_double_proj (x : M) (w : Fin (E.size + E.size) → ℝ) :
    secondHalf E.size ((E.double.proj x).mulVec w) = (E.proj x).mulVec (secondHalf E.size w) := by
  funext a
  show ∑ j : Fin (E.size + E.size), E.double.proj x (Fin.natAdd E.size a) j * w j = _
  rw [Fin.sum_univ_add]
  simp [doubleMatrix, Matrix.mulVec, dotProduct]

/-- A vector is determined by its halves. -/
theorem ext_halves {N : ℕ} {w w' : Fin (N + N) → ℝ} (h : firstHalf N w = firstHalf N w')
    (h' : secondHalf N w = secondHalf N w') : w = w' :=
  funext fun i => Fin.addCases (fun a => congrFun h a) (fun a => congrFun h' a) i

/-- The projector of the double bundle on a vector of the second half. -/
theorem double_proj_inSecond (x : M) (v : Fin E.size → ℝ) :
    (E.double.proj x).mulVec (inSecond E.size v) = inSecond E.size ((E.proj x).mulVec v) := by
  refine ext_halves ((firstHalf_double_proj x _).trans ?_) ((secondHalf_double_proj x _).trans ?_)
  · rw [show firstHalf E.size (inSecond E.size v) = 0 from funext fun a => by simp,
      Matrix.mulVec_zero]
    exact funext fun a => by simp
  · rw [show secondHalf E.size (inSecond E.size v) = v from funext fun a => by simp]
    exact funext fun a => by simp

/-- An operator of degree zero as the operator of the two term complex: it takes the first half
of the argument to the second half. -/
def doubleOp (D : FieldOp E) : FieldOp E.double :=
  fun w x => inSecond E.size (D (fun y => firstHalf E.size (w y)) x)

/-- A linear map applied in every point has order zero. -/
theorem isDiffOpOfOrder_pointwise {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (L : V →L[ℝ] W) :
    IsDiffOpOfOrder (𝓡 n) 0 fun (u : M → V) x => L (u x) := by
  refine ⟨fun u hu => L.contMDiff.comp hu, fun u v _ _ => funext fun x => by simp,
    fun c u _ => funext fun x => by simp, fun fs hlen _ u _ => ?_⟩
  obtain ⟨f, rfl⟩ := List.length_eq_one_iff.1 hlen
  funext x
  simp [iteratedCommutator, commutator]

variable [T2Space M] [IsManifold (𝓡 n) ∞ M]

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- The operator of the two term complex is a field operator of degree one. -/
theorem isFieldOperator_doubleOp {D : FieldOp E} (hD : IsFieldOperator 0 D) :
    IsFieldOperator 1 (doubleOp D) := by
  obtain ⟨r, hr⟩ := hD.isDiffOp
  have hfst : ∀ {w : M → Fin E.double.size → ℝ}, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.double.size → ℝ) ∞ w →
      ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ fun y => firstHalf E.size (w y) := fun hw =>
    (firstHalf E.size).contMDiff.comp hw
  refine ⟨⟨_, (isDiffOpOfOrder_pointwise (inSecond E.size)).comp
    (hr.comp (isDiffOpOfOrder_pointwise (firstHalf E.size)))⟩, fun w hw => ?_, fun w hw => ?_,
    fun w hw i x h => ?_⟩
  · have e : (fun y => firstHalf E.size (E.double.projectField w y)) =
        E.projectField fun y => firstHalf E.size (w y) := funext fun y =>
      firstHalf_double_proj y (w y)
    funext x
    show inSecond E.size (D (fun y => firstHalf E.size (E.double.projectField w y)) x) =
      inSecond E.size (D (fun y => firstHalf E.size (w y)) x)
    rw [e, hD.apply_projectField _ (hfst hw)]
  · funext x
    exact (double_proj_inSecond x _).trans
      (congrArg (inSecond E.size) (congrFun (hD.projectField_apply _ (hfst hw)) x))
  · induction i using Fin.addCases with
    | left a => simp [doubleOp]
    | right a =>
      simp only [doubleOp, inSecond_natAdd]
      exact hD.apply_eq_zero _ (hfst hw) a x fun y c hc =>
        h y (Fin.castAdd E.size c) (by simp; omega)

variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M} {D : FieldOp E}

/-- **The transpose of a generalised Laplacian is a generalised Laplacian.** -/
theorem IsGeneralisedLaplacian.transpose (hμ : IsSmoothPositiveDensity n μ)
    (hD : IsGeneralisedLaplacian D) : IsGeneralisedLaplacian (BVTheory.transpose μ D) := by
  obtain ⟨-, hB, -⟩ := hD.isDiffOp.transpose_spec hμ
  refine ⟨by simpa using hD.isFieldOperator.isFieldOperator_transpose hμ, hB, fun x => ?_⟩
  obtain ⟨g, hg, h⟩ := hD.exists_transpose_symbol hμ x
  refine ⟨g, hg, fun f hf v => ?_⟩
  set B := BVTheory.transpose μ D
  have hc : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ fun _ : M => v := contMDiff_const
  have hf1 : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ (f • fun _ : M => v) := hf.smul hc
  have hf2 : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ (f • f • fun _ : M => v) := hf.smul hf1
  set f' : M → ℝ := fun y => f y + -f x with hf'
  have hd : mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f' x = mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f x := by
    refine (((hf x).mdifferentiableAt (by simp)).hasMFDerivAt.add
      (hasMFDerivAt_const (I := 𝓡 n) (I' := 𝓘(ℝ, ℝ)) (-f x) x)).mfderiv.trans ?_
    ext v
    exact add_zero _
  have e : (f' * f') • (fun _ : M => v) = f • f • (fun _ : M => v) +
      ((-2 * f x) • (f • fun _ : M => v) + (f x * f x) • fun _ : M => v) := by
    funext y a
    simp [hf']
    ring
  have hA : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ ((-2 * f x) • (f • fun _ : M => v)) :=
    (contMDiff_const (I' := 𝓘(ℝ, ℝ)) (c := -2 * f x)).smul hf1
  have hB' : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ ((f x * f x) • fun _ : M => v) :=
    (contMDiff_const (I' := 𝓘(ℝ, ℝ)) (c := f x * f x)).smul hc
  have h0 := h f' (hf.add contMDiff_const) (by simp [hf']) _ hc
  rw [hd, e, hB.map_add _ _ hf2 (hA.add hB'), hB.map_add _ _ hA hB', hB.map_smul _ _ hf1,
    hB.map_smul _ _ hc] at h0
  rw [← h0]
  funext a
  simp [FieldOp.symbol, iteratedCommutator, commutator]
  ring

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M] in
/-- **The two term complex of a generalised Laplacian is elliptic.** -/
theorem IsGeneralisedLaplacian.isEllipticComplex_doubleOp (hD : IsGeneralisedLaplacian D)
    (hDf : IsFieldOperator 0 D) : IsEllipticComplex (doubleOp D) := by
  let mask : ℤ → (Fin E.double.size → ℝ) →L[ℝ] (Fin E.double.size → ℝ) := fun p =>
    ContinuousLinearMap.pi fun i => if E.double.degree i = p then ContinuousLinearMap.proj i else 0
  have hon : ∀ p, (doubleOp D).onDegree p = fun w => doubleOp D fun y => mask p (w y) := fun p => by
    funext w
    simp only [FieldOp.onDegree]
    congr 1
    funext y i
    simp only [mask, ContinuousLinearMap.pi_apply]
    split_ifs <;> rfl
  refine ⟨isFieldOperator_doubleOp hDf, fun w hw => ?_, fun _ => 2, fun p => ?_,
    fun x f hf hdf p v hPv hvp hsymb => ?_⟩
  · obtain ⟨r, hr⟩ := hDf.isDiffOp
    funext x i
    have e : (fun y => firstHalf E.size (doubleOp D w y)) = 0 := funext fun y => funext fun a => by
      simp [doubleOp]
    show doubleOp D (doubleOp D w) x i = 0
    simp only [doubleOp] at e ⊢
    rw [e, hr.map_zero]
    simp
  · rw [hon]
    exact ((isDiffOpOfOrder_pointwise (inSecond E.size)).comp
      (hD.isDiffOp.comp ((isDiffOpOfOrder_pointwise (firstHalf E.size)).comp
        (isDiffOpOfOrder_pointwise (mask p))))).mono (by norm_num)
  · obtain ⟨g, hg, hgs⟩ := hD.exists_metric x
    set c : ℝ := -2 * g (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f x)
    have hc : c ≠ 0 := mul_ne_zero (by norm_num) (hg _ hdf).ne'
    have hsym : ∀ q (z : Fin E.double.size → ℝ), ((doubleOp D).onDegree q).symbol 2 f x z =
        inSecond E.size (c • (E.proj x).mulVec (firstHalf E.size (mask q z))) := fun q z => by
      rw [hon, ← hgs f hf]
      simp only [FieldOp.symbol, List.replicate, iteratedCommutator, List.foldr, commutator,
        doubleOp, Pi.sub_apply, Pi.smul_apply', map_smul, map_sub]
      rfl
    have hfst : (E.proj x).mulVec (firstHalf E.size v) = firstHalf E.size v :=
      (firstHalf_double_proj x v).symm.trans (congrArg _ hPv)
    have hsnd : (E.proj x).mulVec (secondHalf E.size v) = secondHalf E.size v :=
      (secondHalf_double_proj x v).symm.trans (congrArg _ hPv)
    have hmask : mask p v = v := funext fun i => by
      simp only [mask, ContinuousLinearMap.pi_apply]
      split_ifs with hi
      · rfl
      · exact (hvp i hi).symm
    rw [hsym, hmask, hfst] at hsymb
    have hv0 : ∀ a, v (Fin.castAdd E.size a) = 0 := fun a => by
      have h := congrFun hsymb (Fin.natAdd E.size a)
      rw [inSecond_natAdd] at h
      exact (mul_eq_zero.1 h).resolve_left hc
    refine ⟨inFirst E.size (c⁻¹ • secondHalf E.size v), ?_⟩
    have hw : mask (p - 1) (inFirst E.size (c⁻¹ • secondHalf E.size v)) =
        inFirst E.size (c⁻¹ • secondHalf E.size v) := funext fun i => by
      show (if E.double.degree i = p - 1 then ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin E.double.size => ℝ) i else 0) (inFirst E.size _) = _
      split_ifs with hi
      · rfl
      · induction i using Fin.addCases with
        | left a =>
          have hd : E.double.degree (Fin.natAdd E.size a) ≠ p := by
            simp at hi ⊢
            omega
          rw [inFirst_castAdd]
          show (0 : ℝ) = c⁻¹ * v (Fin.natAdd E.size a)
          rw [show v (Fin.natAdd E.size a) = 0 from hvp _ hd, mul_zero]
        | right a => exact (inFirst_natAdd _ a).symm
    show ((doubleOp D).onDegree (p - 1)).symbol 2 f x _ = v
    refine (hsym (p - 1) _).trans ?_
    rw [hw]
    funext i
    induction i using Fin.addCases with
    | left a => simp [hv0 a]
    | right a =>
      have e : firstHalf E.size (inFirst E.size (c⁻¹ • secondHalf E.size v)) =
          c⁻¹ • secondHalf E.size v := funext fun b => by simp
      rw [inSecond_natAdd, e, Matrix.mulVec_smul, hsnd, smul_smul, mul_inv_cancel₀ hc, one_smul]
      rfl

end BVTheory
