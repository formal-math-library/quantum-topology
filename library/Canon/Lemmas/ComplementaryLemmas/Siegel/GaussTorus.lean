/-
The product of copies of the torus of the Gaussian integers, with its polarization.
-/
import Canon.AlgebraicGeometry.AbelianVariety.ComplexTorus
import Canon.LinearAlgebra.SymplecticGroup.Similitude
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
import Mathlib.RingTheory.TensorProduct.Free

/-!
# The torus `ℂ^g / ℤ[i]^g`

## Main definitions and statements

* `ComplementaryLemmas.Siegel.gaussTorus g`: the complex torus `ℂ^g / ℤ[i]^g`.
* `ComplementaryLemmas.Siegel.gaussForm g`: the form `Im Σ ū_k v_k` on its rational homology.
* `ComplementaryLemmas.Siegel.exists_gaussForm_real`: it is a polarization.
-/

open TensorProduct
open LinearMap (BilinForm GeneralLinearGroup)
open LinearMap.BilinForm (similitudeGroup)
open IsDedekindDomain (FiniteAdeleRing)

noncomputable section

namespace ComplementaryLemmas.Siegel

/-- The basis `e_k, i e_k` of `ℂ^g` over the real numbers. -/
def gaussBasis (g : ℕ) : Module.Basis (Σ _ : Fin g, Fin 2) ℝ (Fin g → ℂ) :=
  Pi.basis fun _ => Complex.basisOneI

/-- The complex torus `ℂ^g / ℤ[i]^g`. -/
def gaussTorus (g : ℕ) : ComplexTorus.{0} where
  V := Fin g → ℂ
  L := Submodule.span ℤ (Set.range (gaussBasis g))
  isFull := by
    let e := Fintype.equivFin (Σ _ : Fin g, Fin 2)
    refine ⟨⟨_, (gaussBasis g).reindex e, ((gaussBasis g).reindex e).linearIndependent, ?_⟩, ?_⟩
    · rw [Module.Basis.range_reindex]
    · rw [Submodule.span_span_of_tower, (gaussBasis g).span_eq]

/-- The basis of the lattice. -/
def latticeBasis (g : ℕ) : Module.Basis (Σ _ : Fin g, Fin 2) ℤ (gaussTorus g).L :=
  Module.Basis.span (M := Fin g → ℂ) ((gaussBasis g).linearIndependent.restrict_scalars' ℤ)

/-- The basis of the lattice consists of the vectors `e_k` and `i e_k`. -/
theorem coe_latticeBasis (g : ℕ) (i) : ((latticeBasis g i).1 : Fin g → ℂ) = gaussBasis g i :=
  congrArg Subtype.val (Module.Basis.span_apply
    ((gaussBasis g).linearIndependent.restrict_scalars' ℤ) i)

/-- The basis of the rational homology. -/
def homologyBasis (g : ℕ) : Module.Basis (Σ _ : Fin g, Fin 2) ℚ (ℚ ⊗[ℤ] (gaussTorus g).L) :=
  Algebra.TensorProduct.basis ℚ (latticeBasis g)

/-- The form is `1` on `e_k` and `i e_k`, and `0` on other pairs. -/
def gaussMatrix (g : ℕ) : Matrix (Σ _ : Fin g, Fin 2) (Σ _ : Fin g, Fin 2) ℚ :=
  fun i j => if i.1 = j.1 then !![0, 1; -1, 0] i.2 j.2 else 0

/-- The form `Im Σ ū_k v_k` on the rational homology. -/
def gaussForm (g : ℕ) : BilinForm ℚ (ℚ ⊗[ℤ] (gaussTorus g).L) :=
  Matrix.toBilin (homologyBasis g) (gaussMatrix g)

/-- The form `Im Σ ū_k v_k` on `ℂ^g`. -/
def gaussFormReal (g : ℕ) : BilinForm ℝ (Fin g → ℂ) :=
  LinearMap.mk₂ ℝ (fun u v => ∑ k, ((u k).re * (v k).im - (u k).im * (v k).re))
    (fun u u' v => by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by simp; ring)
    (fun c u v => by
      rw [smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by simp; ring)
    (fun u v v' => by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by simp; ring)
    (fun c u v => by
      rw [smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by simp; ring)

/-- The value of the real form. -/
theorem gaussFormReal_apply (g : ℕ) (u v : Fin g → ℂ) :
    gaussFormReal g u v = ∑ k, ((u k).re * (v k).im - (u k).im * (v k).re) :=
  rfl

/-- The values of the real form on the basis. -/
theorem gaussFormReal_basis (g : ℕ) (i j) :
    gaussFormReal g (gaussBasis g i) (gaussBasis g j) = gaussMatrix g i j := by
  obtain ⟨k, a⟩ := i
  obtain ⟨l, b⟩ := j
  rw [gaussFormReal_apply, gaussBasis, Pi.basis_apply, Pi.basis_apply, Finset.sum_eq_single k]
  · by_cases h : k = l
    · subst h
      fin_cases a <;> fin_cases b <;> simp [gaussMatrix]
    · simp [gaussMatrix, h]
  · intro m _ hm
    simp [hm]
  · simp

/-- A real form on `ℂ^g` extends the form on the lattice with the same values on the basis. -/
theorem eq_toBilin {g : ℕ} {E : BilinForm ℝ (Fin g → ℂ)} {M : Matrix _ _ ℚ}
    (hE : ∀ i j, E (gaussBasis g i) (gaussBasis g j) = M i j) (l m : (gaussTorus g).L) :
    E l.1 m.1 = Matrix.toBilin (homologyBasis g) M (1 ⊗ₜ l) (1 ⊗ₜ m) := by
  have h (l : (gaussTorus g).L) :
      (l.1 : Fin g → ℂ) = ∑ i, ((latticeBasis g).repr l i : ℝ) • gaussBasis g i := by
    conv_lhs => rw [← (latticeBasis g).sum_repr l]
    rw [AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← coe_latticeBasis]
    exact (Int.cast_smul_eq_zsmul ℝ _ _).symm
  rw [h l, h m, Matrix.toBilin_apply]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, hE,
    homologyBasis, Algebra.TensorProduct.basis_repr_tmul, smul_eq_mul, one_smul,
    Finsupp.mapRange_apply, eq_intCast, Finset.mul_sum]
  push_cast
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Multiplication by `i` preserves the real form. -/
theorem gaussFormReal_I (g : ℕ) (u v : Fin g → ℂ) :
    gaussFormReal g (Complex.I • u) (Complex.I • v) = gaussFormReal g u v := by
  rw [gaussFormReal_apply, gaussFormReal_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp
  ring

/-- The form `E(u, iu)` is positive. -/
theorem gaussFormReal_pos {g : ℕ} {u : Fin g → ℂ} (hu : u ≠ 0) :
    0 < gaussFormReal g u (Complex.I • u) := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hu
  have h (k) : (u k).re * ((Complex.I • u) k).im - (u k).im * ((Complex.I • u) k).re =
      Complex.normSq (u k) := by
    rw [Complex.normSq_apply]
    simp
  simp only [gaussFormReal_apply, h]
  exact Finset.sum_pos' (fun _ _ => Complex.normSq_nonneg _)
    ⟨k, Finset.mem_univ k, Complex.normSq_pos.2 hk⟩

/-- Multiplication by `i` has square `-1`. -/
theorem I_smul_I_smul {g : ℕ} (u : Fin g → ℂ) : Complex.I • Complex.I • u = -u := by
  rw [smul_smul, Complex.I_mul_I, neg_one_smul]

/-- The form is a polarization of the torus. -/
theorem exists_gaussForm_real (g : ℕ) : ∃ E : BilinForm ℝ (gaussTorus g).V,
    (∀ l m : (gaussTorus g).L, E l m = gaussForm g (1 ⊗ₜ l) (1 ⊗ₜ m)) ∧
      (Complex.I • LinearMap.id : (gaussTorus g).V →ₗ[ℂ] (gaussTorus g).V).restrictScalars ℝ ∈
        E.posComplexStructures :=
  ⟨gaussFormReal g, eq_toBilin (gaussFormReal_basis g), LinearMap.ext I_smul_I_smul,
    gaussFormReal_I g, fun _ => gaussFormReal_pos⟩

/-- A real form on the universal cover of a torus is determined by its values on the lattice. -/
theorem eq_zero_of_lattice (X : ComplexTorus.{0}) {E : BilinForm ℝ X.V}
    (h : ∀ l m : X.L, E l m = 0) (u v : X.V) : E u v = 0 := by
  have h' (l : X.L) : E l = 0 := LinearMap.ext_on X.isFull.2 fun m hm => h l ⟨m, hm⟩
  have : E = 0 := LinearMap.ext_on X.isFull.2 fun l hl => h' ⟨l, hl⟩
  rw [this]
  rfl

/-- The matrix of the form is alternating. -/
theorem gaussMatrix_swap (g : ℕ) (i j) : gaussMatrix g j i = -gaussMatrix g i j := by
  obtain ⟨k, a⟩ := i
  obtain ⟨l, b⟩ := j
  by_cases h : k = l
  · subst h
    fin_cases a <;> fin_cases b <;> simp [gaussMatrix]
  · simp [gaussMatrix, h, Ne.symm h]

/-- The form on the rational homology is alternating. -/
theorem isAlt_gaussForm (g : ℕ) : (gaussForm g).IsAlt := by
  intro x
  have h : gaussForm g x x = -gaussForm g x x := by
    rw [gaussForm, Matrix.toBilin_apply, ← Finset.sum_neg_distrib]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [gaussMatrix_swap g i j]
    ring
  linarith

/-- The values on the basis of the form with a given matrix. -/
theorem toBilin_basis {g : ℕ} (M : Matrix _ _ ℚ) (i j) :
    Matrix.toBilin (homologyBasis g) M (homologyBasis g i) (homologyBasis g j) = M i j := by
  rw [← LinearMap.BilinForm.toMatrix_apply, LinearMap.BilinForm.toMatrix_toBilin]

/-- The ring of finite adeles has more than one element. -/
theorem nontrivial_adeles : Nontrivial (FiniteAdeleRing ℤ ℚ) :=
  let v : IsDedekindDomain.HeightOneSpectrum ℤ :=
    ⟨Ideal.span {2}, (Ideal.span_singleton_prime two_ne_zero).2 Int.prime_two, by simp⟩
  ⟨⟨0, 1, fun h => zero_ne_one (α := v.adicCompletion ℚ)
    (congrArg (fun a : FiniteAdeleRing ℤ ℚ => a v) h)⟩⟩

/-- In dimension two, the automorphism that doubles one vector of the basis and fixes the others is
no similitude. -/
theorem exists_not_mem_similitudeGroup (R : Type) [CommRing R] [Algebra ℚ R] [Nontrivial R] :
    ∃ f : GeneralLinearGroup R (R ⊗[ℚ] (ℚ ⊗[ℤ] (gaussTorus 2).L)),
      ∀ ν, (f, ν) ∉ similitudeGroup ((gaussForm 2).baseChange R) := by
  let B := Algebra.TensorProduct.basis R (homologyBasis 2)
  let u : Rˣ := Units.map (algebraMap ℚ R : ℚ →* R) (Units.mk0 2 two_ne_zero)
  let w (i : Σ _ : Fin 2, Fin 2) : Rˣ := if i = ⟨0, 0⟩ then u else 1
  let f := B.equiv (B.unitsSMul w) (Equiv.refl _)
  have hf (i) : f (B i) = (w i : R) • B i := by
    rw [B.equiv_apply, Equiv.refl_apply, Module.Basis.unitsSMul_apply]
    rfl
  refine ⟨LinearMap.GeneralLinearGroup.ofLinearEquiv f, fun ν h => ?_⟩
  have hB (i j) : (gaussForm 2).baseChange R (B i) (B j) = algebraMap ℚ R (gaussMatrix 2 i j) := by
    rw [Algebra.TensorProduct.basis_apply, Algebra.TensorProduct.basis_apply,
      LinearMap.BilinForm.baseChange_tmul, gaussForm, toBilin_basis, mul_one,
      Algebra.algebraMap_eq_smul_one]
  have h (i j) : (w i : R) * (w j * algebraMap ℚ R (gaussMatrix 2 i j)) =
      ν * algebraMap ℚ R (gaussMatrix 2 i j) := by
    have h : (gaussForm 2).baseChange R (f (B i)) (f (B j)) =
      ν * (gaussForm 2).baseChange R (B i) (B j) := h (B i) (B j)
    rwa [hf, hf, map_smul, map_smul, LinearMap.smul_apply, hB, smul_eq_mul, smul_eq_mul,
      mul_left_comm] at h
  have h0 : (u : R) = ν := by simpa [w, gaussMatrix] using h ⟨0, 0⟩ ⟨0, 1⟩
  have h1 : 1 = (ν : R) := by simpa [w, gaussMatrix] using h ⟨1, 0⟩ ⟨1, 1⟩
  have h2 : algebraMap ℚ R 2 = algebraMap ℚ R 1 := by rw [map_one, h1]; exact h0
  exact absurd ((algebraMap ℚ R).injective h2) (by norm_num)

/-- There is a form with the property of a polarization, except that it is not alternating. -/
theorem exists_not_isAlt : ∃ s : BilinForm ℚ (ℚ ⊗[ℤ] (gaussTorus 1).L), ¬ s.IsAlt ∧
    ∃ E : BilinForm ℝ (gaussTorus 1).V, (∀ l m : (gaussTorus 1).L, E l m = s (1 ⊗ₜ l) (1 ⊗ₜ m)) ∧
      (Complex.I • LinearMap.id : (gaussTorus 1).V →ₗ[ℂ] (gaussTorus 1).V).restrictScalars ℝ ∈
        E.definiteComplexStructures := by
  let J : (Fin 1 → ℂ) →ₗ[ℝ] Fin 1 → ℂ := (Complex.I • LinearMap.id : _ →ₗ[ℂ] _).restrictScalars ℝ
  let E : BilinForm ℝ (Fin 1 → ℂ) := gaussFormReal 1 + (gaussFormReal 1).compl₂ J
  have hE (u v) : E u v = gaussFormReal 1 u v + gaussFormReal 1 u (Complex.I • v) := rfl
  have hI (u v) : E (Complex.I • u) (Complex.I • v) = E u v := by
    rw [hE, hE, gaussFormReal_I, gaussFormReal_I]
  have hpos (u) (hu : u ≠ 0) : 0 < E u (Complex.I • u) := by
    have h : gaussFormReal 1 u u = 0 := by
      rw [gaussFormReal_apply]
      exact Finset.sum_eq_zero fun k _ => by ring
    rw [hE, I_smul_I_smul, map_neg, h, neg_zero, add_zero]
    exact gaussFormReal_pos hu
  refine ⟨Matrix.toBilin (homologyBasis 1) (gaussMatrix 1 + 1), fun h => ?_, E,
    eq_toBilin fun i j => ?_, Or.inl ⟨LinearMap.ext I_smul_I_smul, hI, hpos⟩⟩
  · have h := h (homologyBasis 1 ⟨0, 0⟩)
    rw [toBilin_basis] at h
    simp [gaussMatrix] at h
  · obtain ⟨k, a⟩ := i
    obtain ⟨l, b⟩ := j
    rw [hE, gaussFormReal_basis, Matrix.add_apply, Rat.cast_add, add_right_inj, gaussFormReal_apply,
      gaussBasis, Pi.basis_apply, Pi.basis_apply]
    fin_cases k
    fin_cases l
    fin_cases a <;> fin_cases b <;> simp

end ComplementaryLemmas.Siegel
