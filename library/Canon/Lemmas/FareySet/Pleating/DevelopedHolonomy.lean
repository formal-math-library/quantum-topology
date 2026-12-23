/-
The homomorphism to `PSL(2, ℂ)` developed by given shear parameters.
-/
import Canon.Lemmas.FareySet.Pleating.Development
import Canon.Lemmas.Hyperbolic.MatrixClass

/-!
# The holonomy of given shear parameters

Let `x` give a non-zero complex number to every edge of a triangulation on a Farey set.  The
developing vectors of `x` and their translates under an element `g` of the group develop the same
parameters, so an invertible matrix carries one family to the other, up to scalars.  It is given
by polynomials in `x`, and its class in `PSL(2, ℂ)` is a homomorphism in `g`.

## Main results

* `FareySet.Developing.exists_matAct_frameMatrix_eq`: the matrix that carries the developing
  vectors to another developing family.
* `FareySet.Developing.holonomy`: the homomorphism.
* `FareySet.Developing.exists_conj_holonomy_eq`: a homomorphism with an equivariant developing
  family is conjugate to it.
-/

open Matrix
open scoped MatrixGroups

namespace FareySet

namespace Developing

section Linear

variable {R : Type*} [CommRing R] {K : Type*} [Field K]

/-- The image of a pair under a two by two matrix. -/
def matAct (M : Matrix (Fin 2) (Fin 2) R) (u : R × R) : R × R :=
  (M 0 0 * u.1 + M 0 1 * u.2, M 1 0 * u.1 + M 1 1 * u.2)

/-- The image of a multiple. -/
theorem matAct_smul (M : Matrix (Fin 2) (Fin 2) R) (l : R) (u : R × R) :
    matAct M (l • u) = l • matAct M u := by
  simp only [matAct, Prod.smul_fst, Prod.smul_snd, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
  constructor <;> ring

/-- The image under a product. -/
theorem matAct_mul (M N : Matrix (Fin 2) (Fin 2) R) (u : R × R) :
    matAct (M * N) u = matAct M (matAct N u) := by
  simp only [matAct, Matrix.mul_apply, Fin.sum_univ_two, Prod.mk.injEq]
  constructor <;> ring

/-- A matrix multiplies the determinant of two vectors by its own. -/
theorem hdet_matAct (M : Matrix (Fin 2) (Fin 2) R) (u v : R × R) :
    hdet (matAct M u) (matAct M v) = M.det * hdet u v := by
  simp only [matAct, hdet, Matrix.det_fin_two]
  ring

/-- The matrix that carries the vectors `(1, 0)`, `(0, 1)` and `(1, 1)` to multiples of three
given ones. -/
def frameMatrix (a b o : R × R) : Matrix (Fin 2) (Fin 2) R :=
  !![hdet o b * a.1, hdet a o * b.1; hdet o b * a.2, hdet a o * b.2]

/-- The determinant of the matrix of three vectors. -/
theorem det_frameMatrix (a b o : R × R) : (frameMatrix a b o).det = orient a b o := by
  simp only [frameMatrix, det_fin_two_of, orient, hdet]
  ring

/-- Two matrices that agree up to scalars on `(1, 0)`, `(0, 1)` and `(1, 1)` are proportional. -/
theorem exists_eq_smul_of_matAct {M N : Matrix (Fin 2) (Fin 2) K} (hN : N.det ≠ 0)
    (h : ∀ u ∈ ({(1, 0), (0, 1), (1, 1)} : Set (K × K)), ∃ s : K, matAct M u = s • matAct N u) :
    ∃ s : K, M = s • N := by
  obtain ⟨s, hs⟩ := h (1, 0) (by simp)
  obtain ⟨t, ht⟩ := h (0, 1) (by simp)
  obtain ⟨w, hw⟩ := h (1, 1) (by simp)
  simp only [matAct, mul_one, mul_zero, add_zero, zero_add, Prod.smul_mk, smul_eq_mul,
    Prod.mk.injEq] at hs ht hw
  rw [Matrix.det_fin_two] at hN
  obtain ⟨s0, s1⟩ := hs
  obtain ⟨t0, t1⟩ := ht
  obtain ⟨w0, w1⟩ := hw
  rw [s0, t0] at w0
  rw [s1, t1] at w1
  have e1 : s = w := by
    refine mul_right_cancel₀ hN ?_
    linear_combination N 1 1 * w0 - N 0 1 * w1
  have e2 : t = w := by
    refine mul_right_cancel₀ hN ?_
    linear_combination N 0 0 * w1 - N 1 0 * w0
  refine ⟨w, Matrix.ext fun i j => ?_⟩
  fin_cases i <;> fin_cases j
  · simpa [e1] using s0
  · simpa [e2] using t0
  · simpa [e1] using s1
  · simpa [e2] using t1

end Linear

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} {T : IdealTriangulation G p cusp ι}
  (B : BaseFace T)

/-- The developing vectors on the first face. -/
theorem vec_base {R : Type*} [CommRing R] (x : ι → R) :
    vec B x B.1.1 = (1, 0) ∧ vec B x B.1.2.1 = (0, 1) ∧ vec B x B.1.2.2 = (1, 1) := by
  obtain ⟨hab, hbc, hac⟩ : B.1.1 ≠ B.1.2.1 ∧ B.1.2.1 ≠ B.1.2.2 ∧ B.1.1 ≠ B.1.2.2 :=
    ⟨fun e => sbtw_irrefl_left (e ▸ B.2.1), fun e => sbtw_irrefl_right (e ▸ B.2.1),
      fun e => sbtw_irrefl_left_right (e ▸ B.2.1)⟩
  refine ⟨?_, ?_, ?_⟩ <;> rw [vec] <;> simp [IsBase, hab.symm, hbc.symm, hac.symm]

/-- **The matrix of a developing family** carries the developing vectors to multiples of the
vectors of the family. -/
theorem exists_matAct_frameMatrix_eq {K : Type*} [Field K] {x : ι → K} (hx : ∀ i, x i ≠ 0)
    {Z : C → K × K} (hZ : IsDeveloping T x Z) (c : C) :
    ∃ l : K, l ≠ 0 ∧
      matAct (frameMatrix (Z B.1.1) (Z B.1.2.1) (Z B.1.2.2)) (vec B x c) = l • Z c := by
  obtain ⟨m₁, m₂, -, h⟩ := exists_linear_eq (B := B) hx hZ
  obtain ⟨e1, e2, e3⟩ := vec_base B x
  obtain ⟨l₁, -, h₁⟩ := h B.1.1
  obtain ⟨l₂, -, h₂⟩ := h B.1.2.1
  obtain ⟨l₃, hl₃, h₃⟩ := h B.1.2.2
  obtain ⟨l, hl, hc⟩ := h c
  simp only [e1, e2, e3, one_smul, zero_smul, add_zero, zero_add] at h₁ h₂ h₃
  have hd : hdet (Z B.1.1) (Z B.1.2.1) ≠ 0 := hZ.1 _ _ B.2.2.1
  rw [h₁, h₂] at h₃ hc
  generalize Z B.1.1 = a at *
  generalize Z B.1.2.1 = b at *
  generalize Z B.1.2.2 = o at *
  generalize vec B x c = v at *
  generalize Z c = z at *
  simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] at h₃ hc
  refine ⟨hdet a b * l / l₃, div_ne_zero (mul_ne_zero hd hl) hl₃, Prod.ext ?_ ?_⟩ <;>
    simp only [matAct, frameMatrix, hdet, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val', Matrix.cons_val_fin_one, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] <;> field_simp
  · linear_combination (a.2 * b.1 * v.2 - a.1 * b.2 * v.1) * h₃.1 +
      (a.1 * b.1 * v.1 - a.1 * b.1 * v.2) * h₃.2 + (a.1 * b.2 - a.2 * b.1) * hc.1
  · linear_combination (a.2 * b.2 * v.2 - a.2 * b.2 * v.1) * h₃.1 +
      (a.2 * b.1 * v.1 - a.1 * b.2 * v.2) * h₃.2 + (a.1 * b.2 - a.2 * b.1) * hc.2

/-- Two matrices that carry the developing vectors to multiples of the same vectors are
proportional. -/
theorem exists_eq_smul_of_vec {K : Type*} [Field K] {x : ι → K} {M N : Matrix (Fin 2) (Fin 2) K}
    (hN : N.det ≠ 0) {W : C → K × K} (h : ∀ c, ∃ l : K, matAct M (vec B x c) = l • W c)
    (h' : ∀ c, ∃ l : K, l ≠ 0 ∧ matAct N (vec B x c) = l • W c) : ∃ s : K, M = s • N := by
  have key : ∀ c, ∃ s : K, matAct M (vec B x c) = s • matAct N (vec B x c) := fun c => by
    obtain ⟨l, hl⟩ := h c
    obtain ⟨k, hk, hk'⟩ := h' c
    exact ⟨l * k⁻¹, by rw [hl, hk', smul_smul, inv_mul_cancel_right₀ hk]⟩
  obtain ⟨e1, e2, e3⟩ := vec_base B x
  refine exists_eq_smul_of_matAct hN ?_
  rintro u (rfl | rfl | rfl)
  · simpa only [e1] using key B.1.1
  · simpa only [e2] using key B.1.2.1
  · simpa only [e3] using key B.1.2.2

/-- The matrix that carries the developing vectors to multiples of their translates under `g`. -/
noncomputable def holonomyMatrix {R : Type*} [CommRing R] (x : ι → R) (g : G) :
    Matrix (Fin 2) (Fin 2) R :=
  frameMatrix (vec B x (g • B.1.1)) (vec B x (g • B.1.2.1)) (vec B x (g • B.1.2.2))

/-- The matrix of an element is given by polynomials in the parameters. -/
theorem map_holonomyMatrix {R R' : Type*} [CommRing R] [CommRing R'] (f : R →+* R') (x : ι → R)
    (g : G) : (holonomyMatrix B x g).map f = holonomyMatrix B (fun i => f (x i)) g := by
  rw [holonomyMatrix, holonomyMatrix, ← map_vec B f, ← map_vec B f, ← map_vec B f]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [frameMatrix, hdet]

variable {K : Type*} [Field K] {x : ι → K} (hx : ∀ i, x i ≠ 0)

include hx in
/-- The matrix carries developing vectors to multiples of their translates. -/
theorem exists_matAct_holonomyMatrix_eq (g : G) (c : C) : ∃ l : K, l ≠ 0 ∧
    matAct (holonomyMatrix B x g) (vec B x c) = l • vec B x (g • c) :=
  exists_matAct_frameMatrix_eq B hx (isDeveloping_comp_smul (isDeveloping_vec hx) g) c

/-- The matrix of a developing family is invertible. -/
theorem det_frameMatrix_ne_zero {Z : C → K × K} (hZ : IsDeveloping T x Z) :
    (frameMatrix (Z B.1.1) (Z B.1.2.1) (Z B.1.2.2)).det ≠ 0 := by
  rw [det_frameMatrix]
  exact mul_ne_zero (mul_ne_zero (hZ.1 _ _ B.2.2.1) (hZ.1 _ _ B.2.2.2.1)) (hZ.1 _ _ B.2.2.2.2)

include hx in
/-- The matrix of an element is invertible. -/
theorem det_holonomyMatrix_ne_zero (g : G) : (holonomyMatrix B x g).det ≠ 0 :=
  det_frameMatrix_ne_zero B (Z := fun c => vec B x (g • c))
    (isDeveloping_comp_smul (isDeveloping_vec hx) g)

include hx in
/-- The matrix of a product is a multiple of the product of the matrices. -/
theorem exists_holonomyMatrix_mul_eq (g h : G) : ∃ s : K,
    holonomyMatrix B x (g * h) = s • (holonomyMatrix B x g * holonomyMatrix B x h) := by
  refine exists_eq_smul_of_vec B (x := x) (W := fun c => vec B x ((g * h) • c)) ?_ (fun c => ?_)
    fun c => ?_
  · rw [det_mul]
    exact mul_ne_zero (det_holonomyMatrix_ne_zero B hx g) (det_holonomyMatrix_ne_zero B hx h)
  · obtain ⟨l, -, hl⟩ := exists_matAct_holonomyMatrix_eq B hx (g * h) c
    exact ⟨l, hl⟩
  · obtain ⟨l, hl, e⟩ := exists_matAct_holonomyMatrix_eq B hx h c
    obtain ⟨k, hk, e'⟩ := exists_matAct_holonomyMatrix_eq B hx g (h • c)
    exact ⟨l * k, mul_ne_zero hl hk, by
      rw [matAct_mul, e, matAct_smul, e', smul_smul, ← mul_smul g]⟩

/-- **The holonomy of the parameters `x`**: the homomorphism whose value at `g` is the class of
the matrix that carries the developing vectors to multiples of their translates under `g`. -/
noncomputable def holonomy {x : ι → ℂ} (hx : ∀ i, x i ≠ 0) :
    G →* ProjectiveSpecialLinearGroup (Fin 2) ℂ :=
  MonoidHom.mk' (fun g => Hyperbolic.matrixClass (holonomyMatrix B x g)) fun g h => by
    have hg := det_holonomyMatrix_ne_zero B hx g
    have hh := det_holonomyMatrix_ne_zero B hx h
    obtain ⟨s, hs⟩ := exists_holonomyMatrix_mul_eq B hx g h
    have hs0 : s ≠ 0 := fun h0 => det_holonomyMatrix_ne_zero B hx (g * h) (by
      rw [hs, h0, zero_smul, det_zero])
    rw [hs, Hyperbolic.matrixClass_smul (by rw [det_mul]; exact mul_ne_zero hg hh) hs0,
      Hyperbolic.matrixClass_mul hg hh]

/-- The value of the holonomy at an element. -/
theorem holonomy_apply {x : ι → ℂ} (hx : ∀ i, x i ≠ 0) (g : G) :
    holonomy B hx g = Hyperbolic.matrixClass (holonomyMatrix B x g) :=
  rfl

/-- **A homomorphism with an equivariant developing family is conjugate to the holonomy** of the
parameters. -/
theorem exists_conj_holonomy_eq {x : ι → ℂ} (hx : ∀ i, x i ≠ 0)
    {r : G →* ProjectiveSpecialLinearGroup (Fin 2) ℂ} {Z : C → ℂ × ℂ} (hZ : IsDeveloping T x Z)
    (h : ∀ g, ∃ A : SL(2, ℂ), (A : ProjectiveSpecialLinearGroup (Fin 2) ℂ) = r g ∧
      ∀ c, ∃ l : ℂ, matAct (A : Matrix (Fin 2) (Fin 2) ℂ) (Z c) = l • Z (g • c)) :
    ∃ P : SL(2, ℂ), ∀ g, r g = P * holonomy B hx g *
      (P : ProjectiveSpecialLinearGroup (Fin 2) ℂ)⁻¹ := by
  set F := frameMatrix (Z B.1.1) (Z B.1.2.1) (Z B.1.2.2)
  have hF : F.det ≠ 0 := det_frameMatrix_ne_zero B hZ
  obtain ⟨P, -, -, -, hP⟩ := Hyperbolic.exists_mk_eq_matrixClass hF
  refine ⟨P, fun g => ?_⟩
  have hM := det_holonomyMatrix_ne_zero B hx g
  obtain ⟨A, hA, hAZ⟩ := h g
  obtain ⟨s, hs⟩ := exists_eq_smul_of_vec B (x := x) (M := A.1 * F) (N := F * holonomyMatrix B x g)
    (by rw [det_mul]; exact mul_ne_zero hF hM) (W := fun c => Z (g • c)) (fun c => by
      obtain ⟨l, -, hl⟩ := exists_matAct_frameMatrix_eq B hx hZ c
      obtain ⟨k, hk⟩ := hAZ c
      exact ⟨l * k, by rw [matAct_mul, hl, matAct_smul, hk, smul_smul]⟩) fun c => by
      obtain ⟨l, hl, e⟩ := exists_matAct_holonomyMatrix_eq B hx g c
      obtain ⟨k, hk, e'⟩ := exists_matAct_frameMatrix_eq B hx hZ (g • c)
      exact ⟨l * k, mul_ne_zero hl hk, by rw [matAct_mul, e, matAct_smul, e', smul_smul]⟩
  have hs0 : s ≠ 0 := fun h0 => mul_ne_zero (A.2.symm ▸ one_ne_zero) hF (by
    rw [← det_mul, hs, h0, zero_smul, det_zero])
  have e := congrArg Hyperbolic.matrixClass hs
  rw [Hyperbolic.matrixClass_smul (by rw [det_mul]; exact mul_ne_zero hF hM) hs0,
    Hyperbolic.matrixClass_mul (A.2.symm ▸ one_ne_zero) hF, Hyperbolic.matrixClass_mul hF hM,
    Hyperbolic.matrixClass_eq_mk (A := A) (c := 1) (one_smul _ _).symm, hP, hA] at e
  rw [holonomy_apply, ← e, mul_inv_cancel_right]

end Developing

end FareySet
