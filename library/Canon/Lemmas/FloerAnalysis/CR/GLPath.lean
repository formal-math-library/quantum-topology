/-
Null homotopies of loops of invertible matrices.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Topology.Separation.Lemmas

/-!
# Smooth null homotopies of families of invertible matrices

A smooth family of invertible matrices with a parameter space of small dimension is smoothly
homotopic to the identity, through invertible matrices and relative to a set where it is the
identity, as soon as its determinant is smoothly homotopic to one in the same way.  The proof is
an induction on the size: a vector outside the complex lines of the first column gives shears
that move the column to the first basis vector, and the first row is then scaled away.

## Main results

* `FloerAnalysis.exists_smooth_nullhomotopy`: a loop in `GL_d(ℂ)` whose determinant has no
  winding is smoothly null homotopic through loops.
* `FloerAnalysis.exists_smooth_path_of_det_pos`: a real matrix of positive determinant is joined to
  the identity by a smooth path that is constant outside `[0, 1]`.
-/

open Matrix Module Set
open scoped ContDiff ComplexOrder

namespace FloerAnalysis

section Family

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The product of two families of matrices with smooth entries has smooth entries. -/
theorem contDiff_matrix_mul_entry {l m n : Type*} [Fintype m] {P : E → Matrix l m 𝕜}
    {Q : E → Matrix m n 𝕜} (hP : ∀ i j, ContDiff ℝ ∞ fun x => P x i j)
    (hQ : ∀ i j, ContDiff ℝ ∞ fun x => Q x i j) (i : l) (j : n) :
    ContDiff ℝ ∞ fun x => (P x * Q x) i j := by
  simp only [Matrix.mul_apply]
  exact ContDiff.sum fun k _ => (hP i k).mul (hQ k j)

/-- The rank one perturbation of the identity by a column `u` and a row `φ`. -/
private def shear {n : Type*} [DecidableEq n] (u φ : n → 𝕜) : Matrix n n 𝕜 :=
  1 + vecMulVec u φ

private theorem shear_det {n : Type*} [Fintype n] [DecidableEq n] {u φ : n → 𝕜}
    (h : φ ⬝ᵥ u = 0) : (shear u φ).det = 1 := by
  rw [shear, vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow, h, add_zero]

private theorem shear_mul_neg {n : Type*} [Fintype n] [DecidableEq n] {u φ : n → 𝕜}
    (h : φ ⬝ᵥ u = 0) : shear (-u) φ * shear u φ = 1 := by
  simp [shear, mul_add, add_mul, vecMulVec_mul_vecMulVec, h, add_assoc]

private theorem shear_mulVec {n : Type*} [Fintype n] [DecidableEq n] (u φ v : n → 𝕜) :
    shear u φ *ᵥ v = v + (φ ⬝ᵥ v) • u := by
  simp [shear, add_mulVec, vecMulVec_mulVec]

/-- The row that is one on two independent vectors: a combination of their conjugates. -/
private noncomputable def dualRow {n : Type*} [Fintype n] (w v : n → 𝕜) : n → 𝕜 :=
  let c := (star v ⬝ᵥ w) / (star v ⬝ᵥ v)
  let u := w - c • v
  (1 / (star v ⬝ᵥ v)) • star v + ((1 - c) / (star u ⬝ᵥ u)) • star u

private theorem dualRow_apply {n : Type*} [Fintype n] {w v : n → 𝕜} (hv : v ≠ 0)
    (hw : ∀ c : 𝕜, c • v ≠ w) : dualRow w v ⬝ᵥ v = 1 ∧ dualRow w v ⬝ᵥ w = 1 := by
  have hvv : star v ⬝ᵥ v ≠ 0 := mt dotProduct_star_self_eq_zero.1 hv
  set c := (star v ⬝ᵥ w) / (star v ⬝ᵥ v) with hc
  set u := w - c • v with hu
  have hu0 : u ≠ 0 := sub_ne_zero.2 (hw c).symm
  have huu : star u ⬝ᵥ u ≠ 0 := mt dotProduct_star_self_eq_zero.1 hu0
  have hvu : star v ⬝ᵥ u = 0 := by
    rw [hu, dotProduct_sub, dotProduct_smul, smul_eq_mul, hc, div_mul_cancel₀ _ hvv, sub_self]
  have huv : star u ⬝ᵥ v = 0 := by
    have := congrArg star hvu
    rwa [star_dotProduct, star_star, star_zero] at this
  have huw : star u ⬝ᵥ w = star u ⬝ᵥ u := by
    conv_rhs => arg 2; rw [hu]
    rw [dotProduct_sub, dotProduct_smul, huv, smul_zero, sub_zero]
  have hdef : dualRow w v =
      (1 / (star v ⬝ᵥ v)) • star v + ((1 - c) / (star u ⬝ᵥ u)) • star u := rfl
  constructor
  · rw [hdef, add_dotProduct, smul_dotProduct, smul_dotProduct, huv, smul_zero, add_zero,
      smul_eq_mul, one_div, inv_mul_cancel₀ hvv]
  · rw [hdef, add_dotProduct, smul_dotProduct, smul_dotProduct, huw, smul_eq_mul, smul_eq_mul,
      div_mul_cancel₀ _ huu, hc]
    field_simp
    ring

private theorem contDiff_dotProduct {n : Type*} [Fintype n] {f g : E → n → 𝕜}
    (hf : ∀ i, ContDiff ℝ ∞ fun x => f x i) (hg : ∀ i, ContDiff ℝ ∞ fun x => g x i) :
    ContDiff ℝ ∞ fun x => f x ⬝ᵥ g x :=
  ContDiff.sum fun i _ => (hf i).mul (hg i)

private theorem contDiff_dualRow {n : Type*} [Fintype n] (w : n → 𝕜) {v : E → n → 𝕜}
    (hv : ∀ i, ContDiff ℝ ∞ fun x => v x i) (hv0 : ∀ x, v x ≠ 0)
    (hw : ∀ x, ∀ c : 𝕜, c • v x ≠ w) (i : n) :
    ContDiff ℝ ∞ fun x => dualRow w (v x) i := by
  have hcj {f : E → 𝕜} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ fun x => star (f x) :=
    (RCLike.conjCLE (K := 𝕜)).contDiff.comp hf
  have hvv := contDiff_dotProduct (fun i => hcj (hv i)) hv
  have hvv0 : ∀ x, star (v x) ⬝ᵥ v x ≠ 0 := fun x => mt dotProduct_star_self_eq_zero.1 (hv0 x)
  have hc : ContDiff ℝ ∞ fun x => (star (v x) ⬝ᵥ w) / (star (v x) ⬝ᵥ v x) :=
    by
      simp only [div_eq_mul_inv]
      exact (contDiff_dotProduct (f := fun x => star (v x)) (g := fun _ => w)
        (fun i => hcj (hv i)) fun _ => contDiff_const).mul (hvv.inv hvv0)
  have hu : ∀ i, ContDiff ℝ ∞ fun x =>
      (w - ((star (v x) ⬝ᵥ w) / (star (v x) ⬝ᵥ v x)) • v x) i := fun i =>
    contDiff_const.sub (hc.mul (hv i))
  have huu := contDiff_dotProduct (fun i => hcj (hu i)) hu
  have huu0 := fun x => mt dotProduct_star_self_eq_zero.1
    (sub_ne_zero.2 (hw x ((star (v x) ⬝ᵥ w) / (star (v x) ⬝ᵥ v x))).symm)
  simp only [dualRow, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.star_apply, div_eq_mul_inv]
  simp only [div_eq_mul_inv] at hc hu huu huu0
  exact ((contDiff_const.mul (hvv.inv hvv0)).mul (hcj (hv i))).add
    (((contDiff_const.sub hc).mul (huu.inv huu0)).mul (hcj (hu i)))

/-- The matrix with the blocks `1` and `M`. -/
private def extend {k : ℕ} (M : Matrix (Fin k) (Fin k) 𝕜) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) 𝕜 :=
  of fun i j => Fin.cases (Fin.cases 1 (fun _ => 0) j)
    (fun i' => Fin.cases 0 (fun j' => M i' j') j) i

private theorem extend_det {k : ℕ} (M : Matrix (Fin k) (Fin k) 𝕜) :
    (extend M).det = M.det := by
  rw [det_succ_column_zero, Fin.sum_univ_succ]
  have h : (extend M).submatrix (Fin.succAbove 0) Fin.succ = M := by ext i j; simp [extend]
  rw [h]
  simp [extend]

private theorem extend_one {k : ℕ} : extend (1 : Matrix (Fin k) (Fin k) 𝕜) = 1 := by
  ext i j
  refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;>
    simp [extend, one_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]

private theorem exists_notMem_lines [FiniteDimensional ℝ E] {k : ℕ}
    (hdim : finrank ℝ E + finrank ℝ 𝕜 < (k + 2) * finrank ℝ 𝕜)
    {v : E → Fin (k + 2) → 𝕜} (hv : ∀ i, ContDiff ℝ ∞ fun x => v x i) :
    ∃ w : Fin (k + 2) → 𝕜, (∀ x, ∀ c : 𝕜, c • v x ≠ w) ∧
      ∀ c : 𝕜, c • Pi.single 0 1 ≠ w := by
  set f : E × 𝕜 → Fin (k + 2) → 𝕜 := fun p => p.2 • v p.1 with hf
  have hfs : ContDiff ℝ 1 f :=
    contDiff_snd.smul ((contDiff_pi.2 fun i => (hv i).of_le (by simp)).comp contDiff_fst)
  have hd : Dense (range f)ᶜ := hfs.dense_compl_range_of_finrank_lt_finrank (by
    rw [finrank_prod, finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    simpa using hdim)
  have ho : IsOpen {w : Fin (k + 2) → 𝕜 | w 1 ≠ 0} :=
    isOpen_ne_fun (continuous_apply 1) continuous_const
  obtain ⟨w, hw1, hw2⟩ := hd.exists_mem_open ho ⟨Pi.single 1 1, by simp⟩
  refine ⟨w, fun x c h => hw1 ⟨(x, c), h⟩, fun c h => hw2 ?_⟩
  rw [← h]
  simp

/-- A smooth family of invertible matrices, with few parameters, is homotopic to the identity
through invertible matrices, relative to a set on which it is the identity, as soon as its
determinant is homotopic to one in this way. -/
theorem exists_nullhomotopy_of_det [FiniteDimensional ℝ E]
    (hdim : finrank ℝ E < finrank ℝ 𝕜) :
    ∀ (d : ℕ) (L : E → Matrix (Fin d) (Fin d) 𝕜) (S : Set E) (p : ℝ × E → 𝕜),
    (∀ i j, ContDiff ℝ ∞ fun x => L x i j) → (∀ x ∈ S, L x = 1) →
    ContDiff ℝ ∞ p → (∀ a, p a ≠ 0) → (∀ x, p (0, x) = 1) → (∀ x, p (1, x) = (L x).det) →
    (∀ s, ∀ x ∈ S, p (s, x) = 1) →
    ∃ P : ℝ × E → Matrix (Fin d) (Fin d) 𝕜,
      (∀ i j, ContDiff ℝ ∞ fun a => P a i j) ∧ (∀ a, (P a).det ≠ 0) ∧
      (∀ x, P (0, x) = 1) ∧ (∀ x, P (1, x) = L x) ∧ ∀ s, ∀ x ∈ S, P (s, x) = 1
  | 0, L, S, _, _, _, _, _, _, _, _ =>
    ⟨fun _ => 1, fun i => i.elim0, fun _ => by simp, fun _ => rfl,
      fun _ => Subsingleton.elim _ _, fun _ _ _ => rfl⟩
  | 1, L, S, p, _, _, hp, hp0, hs0, hs1, hpS => by
    refine ⟨fun a => diagonal fun _ => p a, fun i j => ?_, fun a => by simpa using hp0 a,
      fun x => by simp [hs0], fun x => ?_, fun s x hx => by simp [hpS s x hx]⟩
    · simpa [diagonal_apply, Subsingleton.elim i j] using hp
    · ext i j
      simp [Subsingleton.elim i 0, Subsingleton.elim j 0, hs1]
  | k + 2, L, S, p, hL, hS, hp, hp0, hs0, hs1, hpS => by
    have hdet : ∀ x, (L x).det ≠ 0 := fun x => hs1 x ▸ hp0 _
    set e : Fin (k + 2) → 𝕜 := Pi.single 0 1 with he
    set v : E → Fin (k + 2) → 𝕜 := fun x i => L x i 0 with hv
    have hv0 : ∀ x, v x ≠ 0 := fun x h =>
      hdet x (det_eq_zero_of_column_eq_zero 0 fun i => congrFun h i)
    have hvS : ∀ x ∈ S, v x = e := fun x hx => by
      ext i; simp [hv, he, hS x hx, one_apply, Pi.single_apply]
    have hdim' : finrank ℝ E + finrank ℝ 𝕜 < (k + 2) * finrank ℝ 𝕜 := by
      have hpos : 0 < finrank ℝ 𝕜 := finrank_pos
      have : 2 * finrank ℝ 𝕜 ≤ (k + 2) * finrank ℝ 𝕜 := Nat.mul_le_mul_right _ (by omega)
      omega
    obtain ⟨w, hw, hwe⟩ := exists_notMem_lines hdim' (fun i => hL i 0)
    have hφ := fun x => dualRow_apply (hv0 x) (hw x)
    have he0 : e ≠ 0 := by simp [he]
    obtain ⟨hφe, hφw⟩ := dualRow_apply he0 hwe
    set φ := dualRow w e with hφdef
    set ψ : E → Fin (k + 2) → 𝕜 := fun x => dualRow w (v x) with hψ
    have hψu : ∀ x, ∀ s : 𝕜, ψ x ⬝ᵥ (s • (w - v x)) = 0 := fun x s => by
      rw [dotProduct_smul, dotProduct_sub, (hφ x).1, (hφ x).2]; simp
    have hφu : ∀ s : 𝕜, φ ⬝ᵥ (s • (w - e)) = 0 := fun s => by
      rw [dotProduct_smul, dotProduct_sub, hφe, hφw]; simp
    -- the inverse homotopy of the shears, and the family with first column `e`
    set Qi : ℝ × E → Matrix (Fin (k + 2)) (Fin (k + 2)) 𝕜 := fun a =>
      shear (-((a.1 : 𝕜) • (w - v a.2))) (ψ a.2) * shear ((a.1 : 𝕜) • (w - e)) φ with hQi
    set L' : E → Matrix (Fin (k + 2)) (Fin (k + 2)) 𝕜 := fun x =>
      shear (-((1 : 𝕜) • (w - e))) φ * shear ((1 : 𝕜) • (w - v x)) (ψ x) * L x with hL'
    have hQidet : ∀ a, (Qi a).det = 1 := fun a => by
      rw [hQi, det_mul, shear_det (by rw [dotProduct_neg, hψu, neg_zero]), shear_det (hφu _),
        one_mul]
    have hL'det : ∀ x, (L' x).det = (L x).det := fun x => by
      rw [hL', det_mul, det_mul, shear_det (by rw [dotProduct_neg, hφu, neg_zero]),
        shear_det (hψu x _), one_mul, one_mul]
    have hcancel : ∀ x, Qi (1, x) * L' x = L x := fun x => by
      have h1 : shear ((1 : 𝕜) • (w - e)) φ * shear (-((1 : 𝕜) • (w - e))) φ = 1 := by
        have h := shear_mul_neg (u := -((1 : 𝕜) • (w - e))) (φ := φ)
          (by rw [dotProduct_neg, hφu, neg_zero])
        rwa [neg_neg] at h
      simp only [hQi, hL', RCLike.ofReal_one, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (shear ((1 : 𝕜) • (w - e)) φ), h1, Matrix.one_mul,
        ← Matrix.mul_assoc, shear_mul_neg (hψu x _), Matrix.one_mul]
    have hcol : ∀ x i, L' x i 0 = e i := fun x i => by
      have h : L' x *ᵥ e = e := by
        have hLe : L x *ᵥ e = v x := by ext i; simp [he, hv]
        rw [hL', ← mulVec_mulVec, hLe, ← mulVec_mulVec, shear_mulVec _ (ψ x), (hφ x).1]
        simp [shear_mulVec, hφw]
      simpa [he] using congrFun h i
    have hψS : ∀ x ∈ S, ψ x = φ := fun x hx => by rw [hψ, hφdef]; simp only [hvS x hx]
    have hQiS : ∀ s, ∀ x ∈ S, Qi (s, x) = 1 := fun s x hx => by
      simp only [hQi, hψS x hx, hvS x hx]
      exact shear_mul_neg (hφu _)
    have hL'S : ∀ x ∈ S, L' x = 1 := fun x hx => by
      simp only [hL', hψS x hx, hvS x hx, hS x hx, Matrix.mul_one]
      exact shear_mul_neg (hφu _)
    -- smoothness
    have hψs : ∀ i, ContDiff ℝ ∞ fun x => ψ x i :=
      contDiff_dualRow w (fun i => hL i 0) hv0 hw
    have hshear : ∀ {F : Type _} [NormedAddCommGroup F] [NormedSpace ℝ F]
        {u η : F → Fin (k + 2) → 𝕜}, (∀ i, ContDiff ℝ ∞ fun a => u a i) →
        (∀ i, ContDiff ℝ ∞ fun a => η a i) →
        ∀ i j, ContDiff ℝ ∞ fun a => shear (u a) (η a) i j := fun hu hη i j => by
      simp only [shear, Matrix.add_apply, vecMulVec_apply]
      exact contDiff_const.add ((hu i).mul (hη j))
    have hofReal : ContDiff ℝ ∞ fun a : ℝ × E => (a.1 : 𝕜) :=
      (RCLike.ofRealCLM (K := 𝕜)).contDiff.comp contDiff_fst
    have hQis : ∀ i j, ContDiff ℝ ∞ fun a => Qi a i j :=
      contDiff_matrix_mul_entry
        (hshear (fun i => (hofReal.mul (contDiff_const.sub ((hL i 0).comp contDiff_snd))).neg)
          fun i => (hψs i).comp contDiff_snd)
        (hshear (fun _ => hofReal.mul contDiff_const) fun _ => contDiff_const)
    have hL's : ∀ i j, ContDiff ℝ ∞ fun x => L' x i j :=
      contDiff_matrix_mul_entry (contDiff_matrix_mul_entry (fun _ _ => contDiff_const)
        (hshear (fun i => contDiff_const.mul (contDiff_const.sub (hL i 0))) hψs)) hL
    -- the lower block, and the first row
    set M : E → Matrix (Fin (k + 1)) (Fin (k + 1)) 𝕜 := fun x =>
      (L' x).submatrix Fin.succ Fin.succ with hM
    have hMdet : ∀ x, (M x).det = (L x).det := fun x => by
      rw [← hL'det x, det_succ_column_zero (L' x), Fin.sum_univ_succ]
      simp [hM, hcol, he, Fin.succ_ne_zero]
    have hMS : ∀ x ∈ S, M x = 1 := fun x hx => by
      rw [hM]; simp only [hL'S x hx]; exact submatrix_one _ (Fin.succ_injective _)
    obtain ⟨P, hPs, hPd, hP0, hP1, hPS⟩ := exists_nullhomotopy_of_det hdim (k + 1) M S p
      (fun i j => hL's i.succ j.succ) hMS hp hp0 hs0 (fun x => by rw [hMdet, hs1]) hpS
    set r : E → Fin (k + 2) → 𝕜 := fun x => Fin.cases 0 (fun j => L' x 0 j.succ) with hr
    have hre : ∀ x, ∀ s : 𝕜, r x ⬝ᵥ (s • e) = 0 := fun x s => by simp [he, hr]
    have hrow : ∀ x, extend (M x) * shear ((1 : 𝕜) • e) (r x) = L' x := fun x => by
      have hXe : extend (M x) *ᵥ e = e := by
        ext i
        refine Fin.cases ?_ (fun i' => ?_) i <;> simp [he, extend, Fin.succ_ne_zero]
      simp only [shear, mul_add, mul_one, one_smul, mul_vecMulVec, hXe]
      ext i j
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;>
        simp [extend, hr, he, hM, hcol, Fin.succ_ne_zero, vecMulVec_apply]
    have hrS : ∀ x ∈ S, r x = 0 := fun x hx => by
      ext i
      refine Fin.cases ?_ (fun i' => ?_) i <;>
        simp [hr, hL'S x hx, one_apply, (Fin.succ_ne_zero _).symm]
    refine ⟨fun a => Qi a * (extend (P a) * shear ((a.1 : 𝕜) • e) (r a.2)), ?_, ?_, ?_, ?_, ?_⟩
    · refine contDiff_matrix_mul_entry hQis (contDiff_matrix_mul_entry (fun i j => ?_)
        (hshear (fun _ => hofReal.mul contDiff_const) fun i => ?_))
      · refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;>
          simp only [extend, of_apply, Fin.cases_zero, Fin.cases_succ]
        all_goals first | exact contDiff_const | exact hPs _ _
      · refine Fin.cases ?_ (fun i' => ?_) i <;> simp only [hr, Fin.cases_zero, Fin.cases_succ]
        · exact contDiff_const
        · exact (hL's 0 i'.succ).comp contDiff_snd
    · intro a
      simp only [det_mul (Qi a), hQidet]
      rw [det_mul, extend_det, shear_det (hre _ _)]
      simpa using hPd a
    · intro x
      simp [hQi, hP0, extend_one, shear]
    · intro x
      simp only [RCLike.ofReal_one]
      rw [hP1, hrow, hcancel]
    · intro s x hx
      simp [hQiS s x hx, hPS s x hx, extend_one, shear, hrS x hx]

end Family

/-- A smooth loop in `GL_d(ℂ)`, equal to one for `T ≤ |t|`, whose determinant has a continuous
argument with the same value at both ends, is the end of a smooth homotopy from the constant loop
through such loops. -/
theorem exists_smooth_nullhomotopy {d : ℕ} {L : ℝ → Matrix (Fin d) (Fin d) ℂ} {T : ℝ}
    (hL : ∀ i j, ContDiff ℝ ∞ fun t => L t i j) (hdet : ∀ t, (L t).det ≠ 0)
    (hT : ∀ t, T ≤ |t| → L t = 1) {θ : ℝ → ℝ} (hθ : Continuous θ)
    (hθdet : ∀ t, (L t).det = ‖(L t).det‖ * Complex.exp (θ t * Complex.I))
    (hends : θ (-T) = θ T) :
    ∃ P : ℝ × ℝ → Matrix (Fin d) (Fin d) ℂ, (∀ i j, ContDiff ℝ ∞ fun a => P a i j) ∧
      (∀ a, (P a).det ≠ 0) ∧ (∀ t, P (0, t) = 1) ∧ (∀ t, P (1, t) = L t) ∧
      ∀ s t, T ≤ |t| → P (s, t) = 1 := by
  rcases lt_or_ge T 0 with hT0 | hT0
  · exact ⟨fun _ => 1, fun _ _ => contDiff_const, fun _ => by simp, fun _ => rfl,
      fun t => (hT t (hT0.le.trans (abs_nonneg t))).symm, fun _ _ _ => rfl⟩
  set z := fun t => (L t).det with hz
  have hzs : ContDiff ℝ ∞ z := by
    simp only [hz, det_apply']
    exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => hL _ _)
  have hexpT : Complex.exp (θ T * Complex.I) = 1 := by
    have h := hθdet T
    rw [hT T (by rw [abs_of_nonneg hT0])] at h
    simpa using h.symm
  set q : ℝ → ℂ := fun t => (Real.log ‖z t‖ : ℂ) + ((θ t - θ T : ℝ) : ℂ) * Complex.I with hq
  have hexpq : ∀ t, Complex.exp (q t) = z t := fun t => by
    rw [hq, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.2 (hdet t)),
      Complex.ofReal_sub, sub_mul, Complex.exp_sub, hexpT, div_one]
    exact (hθdet t).symm
  have hqs : ContDiff ℝ ∞ q := by
    refine contDiff_iff_contDiffAt.2 fun t₀ => ?_
    have hev : ∀ᶠ t in nhds t₀, q t = Complex.log (z t / z t₀) + q t₀ := by
      have hc : Continuous fun t => θ t - θ t₀ := by fun_prop
      filter_upwards [hc.continuousAt.eventually_mem
        (Ioo_mem_nhds (by linarith [Real.pi_pos, sub_self (θ t₀)] : -Real.pi < θ t₀ - θ t₀)
          (by linarith [Real.pi_pos, sub_self (θ t₀)] : θ t₀ - θ t₀ < Real.pi))] with t ht
      rw [← hexpq t, ← hexpq t₀, ← Complex.exp_sub, Complex.log_exp, sub_add_cancel]
      · simpa [hq] using ht.1
      · simpa [hq] using ht.2.le
    refine ContDiffAt.congr_of_eventuallyEq ?_ hev
    have h1 : z t₀ / z t₀ ∈ Complex.slitPlane := by
      rw [div_self (hdet t₀)]
      exact Complex.one_mem_slitPlane
    exact (ContDiffAt.comp t₀ ((Complex.contDiffAt_log (n := ∞) h1).restrict_scalars ℝ)
      (hzs.contDiffAt.div_const (z t₀))).add contDiffAt_const
  have hray : ∀ t, T ≤ |t| → θ t = θ T := fun t ht => by
    have hsub : ∀ I : Set ℝ, IsPreconnected I → (∀ u ∈ I, T ≤ |u|) →
        (θ '' I).Subsingleton := fun I hI hIT => by
      refine (Set.countable_range fun n : ℤ => (n : ℝ) * (2 * Real.pi)).isTotallyDisconnected _
        ?_ (hI.image _ hθ.continuousOn)
      rintro _ ⟨u, hu, rfl⟩
      have h : Complex.exp (θ u * Complex.I) = 1 := by
        have h' := hθdet u
        rw [hT u (hIT u hu)] at h'
        simpa using h'.symm
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h
      exact ⟨n, by simpa using (congrArg Complex.im hn).symm⟩
    rcases le_abs.1 ht with h | h
    · exact hsub (Ici T) isPreconnected_Ici (fun u hu => (mem_Ici.1 hu).trans (le_abs_self u))
        (mem_image_of_mem θ (mem_Ici.2 h)) (mem_image_of_mem θ (mem_Ici.2 le_rfl))
    · rw [← hends]
      exact hsub (Iic (-T)) isPreconnected_Iic
        (fun u hu => (le_neg.2 (mem_Iic.1 hu)).trans (neg_le_abs u))
        (mem_image_of_mem θ (mem_Iic.2 (by linarith)))
        (mem_image_of_mem θ (mem_Iic.2 le_rfl))
  obtain ⟨P, h1, h2, h3, h4, h5⟩ := exists_nullhomotopy_of_det (𝕜 := ℂ) (E := ℝ)
    (by rw [Complex.finrank_real_complex, Module.finrank_self]; norm_num) d L {t | T ≤ |t|}
    (fun a => Complex.exp ((a.1 : ℂ) * q a.2)) hL (fun t ht => hT t ht)
    (((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul (hqs.comp contDiff_snd)).cexp)
    (fun _ => Complex.exp_ne_zero _) (fun t => by simp) (fun t => by simp [hexpq, hz])
    (fun s t ht => by
      have : q t = 0 := by simp [hq, hz, hT t ht, hray t ht]
      simp [this])
  exact ⟨P, h1, h2, h3, h4, h5⟩

/-- A real matrix of positive determinant is joined to the identity by a smooth path of matrices
of positive determinant that is constant outside `[0, 1]`. -/
theorem exists_smooth_path_of_det_pos {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : 0 < A.det) :
    ∃ γ : ℝ → Matrix (Fin d) (Fin d) ℝ, (∀ i j, ContDiff ℝ ∞ fun t => γ t i j) ∧
      (∀ t, 0 < (γ t).det) ∧ (∀ t ≤ 0, γ t = 1) ∧ ∀ t, 1 ≤ t → γ t = A := by
  obtain ⟨P, h1, h2, h3, h4, -⟩ := exists_nullhomotopy_of_det (𝕜 := ℝ) (E := Fin 0 → ℝ)
    (by simp) d (fun _ => A) ∅ (fun a => Real.exp (a.1 * Real.log A.det))
    (fun _ _ => contDiff_const) (by simp) (contDiff_fst.mul contDiff_const).exp
    (fun _ => Real.exp_ne_zero _) (by simp) (fun _ => by simp [Real.exp_log hA]) (by simp)
  set γ := fun t => P (Real.smoothTransition t, 0) with hγ
  have hγs : ∀ i j, ContDiff ℝ ∞ fun t => γ t i j := fun i j =>
    (h1 i j).comp (Real.smoothTransition.contDiff.prodMk contDiff_const)
  have hγ0 : ∀ t ≤ 0, γ t = 1 := fun t ht => by
    simp [hγ, Real.smoothTransition.zero_of_nonpos ht, h3]
  have hγ1 : ∀ t, 1 ≤ t → γ t = A := fun t ht => by
    simp [hγ, Real.smoothTransition.one_of_one_le ht, h4]
  refine ⟨γ, hγs, fun t => ?_, hγ0, hγ1⟩
  by_contra h
  have hc : Continuous fun t => (γ t).det :=
    (continuous_matrix fun i j => (hγs i j).continuous).matrix_det
  have hmem : (0 : ℝ) ∈ Icc (γ t).det (γ 0).det :=
    ⟨not_lt.1 h, by simp [hγ0 0 le_rfl]⟩
  obtain ⟨u, hu⟩ := intermediate_value_univ t 0 hc hmem
  exact h2 _ hu

end FloerAnalysis
