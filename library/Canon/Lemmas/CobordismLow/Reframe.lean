import Canon.CobordismLow.Framed.Surface
import Canon.Lemmas.CobordismLow.Submanifold
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Changes of frame of framed surfaces

A function with values in invertible two by two matrices changes the framing of a framed surface,
and any two framings of one surface differ by a unique such function, which is smooth.

## Main definitions

* `CobordismLow.recombine`: the combinations of two vectors by the rows of a matrix.
* `CobordismLow.FramedSurface.reframe`: a framed surface with changed framing.
* `CobordismLow.FramedSurface.changeMatrix`: the change of frame between two framings.
-/

open Set Topology Filter
open scoped ContDiff

noncomputable section

namespace CobordismLow

/-- The determinant of a two by two array. -/
def det2 (A : Fin 2 → Fin 2 → ℝ) : ℝ := A 0 0 * A 1 1 - A 0 1 * A 1 0

/-- The combinations of two vectors by the rows of a two by two array. -/
def recombine {V : Type*} [AddCommGroup V] [Module ℝ V] (A : Fin 2 → Fin 2 → ℝ) (v : Fin 2 → V) :
    Fin 2 → V :=
  fun i ↦ ∑ j, A i j • v j

/-- The two by two identity array. -/
def one2 : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![0, 1]]

/-- The product of two by two arrays. -/
def mul2 (A B : Fin 2 → Fin 2 → ℝ) : Fin 2 → Fin 2 → ℝ := fun i j ↦ ∑ k, A i k * B k j

/-- The inverse of a two by two array, by the adjugate. -/
def inv2 (A : Fin 2 → Fin 2 → ℝ) : Fin 2 → Fin 2 → ℝ :=
  ![![A 1 1 / det2 A, -A 0 1 / det2 A], ![-A 1 0 / det2 A, A 0 0 / det2 A]]

/-- The determinant of an array is the determinant of the matrix. -/
theorem det2_eq_det (A : Fin 2 → Fin 2 → ℝ) : det2 A = (Matrix.of A).det :=
  (Matrix.det_fin_two _).symm

/-- The identity array is the identity matrix. -/
theorem of_one2 : Matrix.of one2 = 1 :=
  Matrix.one_fin_two.symm

/-- The product of arrays is the product of matrices. -/
theorem of_mul2 (A B : Fin 2 → Fin 2 → ℝ) :
    Matrix.of (mul2 A B) = Matrix.of A * Matrix.of B :=
  rfl

/-- The inverse of an array is the inverse of the matrix. -/
theorem of_inv2 (A : Fin 2 → Fin 2 → ℝ) : Matrix.of (inv2 A) = (Matrix.of A)⁻¹ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [inv2, Matrix.inv_def, Matrix.adjugate_fin_two, ← det2_eq_det] <;> ring

section Algebra

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {A B : Fin 2 → Fin 2 → ℝ} {v : Fin 2 → V}

/-- The identity array leaves a pair of vectors unchanged. -/
@[simp] theorem recombine_one2 (v : Fin 2 → V) : recombine one2 v = v := by
  funext i
  fin_cases i <;> simp [recombine, one2, Fin.sum_univ_two]

/-- Combining by a product is combining twice. -/
theorem recombine_mul2 (A B : Fin 2 → Fin 2 → ℝ) (v : Fin 2 → V) :
    recombine (mul2 A B) v = recombine A (recombine B v) := by
  funext i
  simp only [recombine, mul2, Fin.sum_univ_two, add_smul, smul_add, mul_smul]
  abel

/-- Every pair recombines to zero from zero. -/
@[simp] theorem recombine_zero (A : Fin 2 → Fin 2 → ℝ) :
    recombine A (0 : Fin 2 → V) = 0 := by
  funext i
  simp [recombine]

/-- The determinant of the identity array is one. -/
@[simp] theorem det2_one2 : det2 one2 = 1 := by
  simp [det2, one2]

/-- The determinant is multiplicative. -/
theorem det2_mul2 (A B : Fin 2 → Fin 2 → ℝ) : det2 (mul2 A B) = det2 A * det2 B := by
  rw [det2_eq_det, of_mul2, Matrix.det_mul, ← det2_eq_det, ← det2_eq_det]

/-- The inverse times the array is the identity. -/
theorem inv2_mul2 (hA : det2 A ≠ 0) : mul2 (inv2 A) A = one2 :=
  Matrix.of.injective <| by
    rw [of_mul2, of_inv2, of_one2, Matrix.nonsing_inv_mul _ (det2_eq_det A ▸ hA.isUnit)]

/-- The product of an invertible array with its inverse is the identity. -/
theorem mul2_inv2 (hA : det2 A ≠ 0) : mul2 A (inv2 A) = one2 :=
  Matrix.of.injective <| by
    rw [of_mul2, of_inv2, of_one2, Matrix.mul_nonsing_inv _ (det2_eq_det A ▸ hA.isUnit)]

/-- The determinant of the inverse is the inverse of the determinant. -/
theorem det2_inv2 (hA : det2 A ≠ 0) : det2 (inv2 A) = (det2 A)⁻¹ := by
  have h := det2_mul2 (inv2 A) A
  rw [inv2_mul2 hA, det2_one2] at h
  exact eq_inv_of_mul_eq_one_left h.symm

/-- An invertible array keeps independent vectors independent. -/
theorem linearIndependent_recombine (hv : LinearIndependent ℝ v) (hA : det2 A ≠ 0) :
    LinearIndependent ℝ (recombine A v) := by
  rw [Fintype.linearIndependent_iff] at hv ⊢
  intro g hg
  have h := hv (fun j ↦ g 0 * A 0 j + g 1 * A 1 j) (by
    rw [← hg]
    simp only [recombine, Fin.sum_univ_two, add_smul, smul_add, mul_smul]
    abel)
  have h0 := h 0
  have h1 := h 1
  have hd : A 0 0 * A 1 1 - A 0 1 * A 1 0 ≠ 0 := hA
  have e0 : g 0 * (A 0 0 * A 1 1 - A 0 1 * A 1 0) = 0 := by
    linear_combination A 1 1 * h0 - A 1 0 * h1
  have e1 : g 1 * (A 0 0 * A 1 1 - A 0 1 * A 1 0) = 0 := by
    linear_combination A 0 0 * h1 - A 0 1 * h0
  intro i
  fin_cases i
  · exact (mul_eq_zero.1 e0).resolve_right hd
  · exact (mul_eq_zero.1 e1).resolve_right hd

/-- Independent vectors are recombined in one way only. -/
theorem recombine_injective (hv : LinearIndependent ℝ v) (h : recombine A v = recombine B v) :
    A = B := by
  funext i j
  refine sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hv (fun k ↦ A i k - B i k) ?_ j)
  simpa [recombine, sub_smul, Finset.sum_sub_distrib, sub_eq_zero] using congrFun h i

/-- A recombination is independent only if the array is invertible. -/
theorem det2_ne_zero_of_linearIndependent (hA : LinearIndependent ℝ (recombine A v)) :
    det2 A ≠ 0 := by
  intro hd
  have hd' : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 0 := hd
  have h := Fintype.linearIndependent_iff.1 hA
  have h1 := h ![A 1 1, -A 0 1] (by
    simp only [recombine, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      smul_add, smul_smul]
    have e : (A 1 1 * A 0 1 + -A 0 1 * A 1 1) = 0 := by ring
    have e' : (A 1 1 * A 0 0 + -A 0 1 * A 1 0) = 0 := by linear_combination hd'
    rw [show (A 1 1 * A 0 0) • v 0 + (A 1 1 * A 0 1) • v 1 +
      ((-A 0 1 * A 1 0) • v 0 + (-A 0 1 * A 1 1) • v 1) =
      (A 1 1 * A 0 0 + -A 0 1 * A 1 0) • v 0 + (A 1 1 * A 0 1 + -A 0 1 * A 1 1) • v 1 by
        simp only [add_smul]; abel, e, e', zero_smul, zero_smul, add_zero])
  have h2 := h ![A 1 0, -A 0 0] (by
    simp only [recombine, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      smul_add, smul_smul]
    have e : (A 1 0 * A 0 0 + -A 0 0 * A 1 0) = 0 := by ring
    have e' : (A 1 0 * A 0 1 + -A 0 0 * A 1 1) = 0 := by linear_combination -hd'
    rw [show (A 1 0 * A 0 0) • v 0 + (A 1 0 * A 0 1) • v 1 +
      ((-A 0 0 * A 1 0) • v 0 + (-A 0 0 * A 1 1) • v 1) =
      (A 1 0 * A 0 0 + -A 0 0 * A 1 0) • v 0 + (A 1 0 * A 0 1 + -A 0 0 * A 1 1) • v 1 by
        simp only [add_smul]; abel, e, e', zero_smul, zero_smul, add_zero])
  have a01 : A 0 1 = 0 := by simpa using h1 1
  have a00 : A 0 0 = 0 := by simpa using h2 1
  exact hA.ne_zero 0 (by simp [recombine, Fin.sum_univ_two, a00, a01])

end Algebra

/-- Invertible combinations of a tangent frame form a tangent frame. -/
theorem IsTangentFrame.recombine {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {S : Set V} {p : V} {v : Fin 2 → V} (hv : IsTangentFrame S p v) {A : Fin 2 → Fin 2 → ℝ}
    (hA : det2 A ≠ 0) : IsTangentFrame S p (CobordismLow.recombine A v) :=
  ⟨hv.1, linearIndependent_recombine hv.2.1 hA, fun _ ↦
    Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hv.2.2 j)⟩

/-- Combining is smooth in the array and the vectors together. -/
theorem contDiffOn_recombine {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {s : Set E} {A : E → Fin 2 → Fin 2 → ℝ}
    {v : E → Fin 2 → V} (hA : ContDiffOn ℝ ∞ A s) (hv : ContDiffOn ℝ ∞ v s) :
    ContDiffOn ℝ ∞ (fun x ↦ recombine (A x) (v x)) s :=
  contDiffOn_pi.2 fun i ↦ ContDiffOn.sum fun j _ ↦
    (contDiffOn_pi.1 (contDiffOn_pi.1 hA i) j).smul (contDiffOn_pi.1 hv j)

/-- The product of smooth arrays is smooth. -/
theorem contDiffOn_mul2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E}
    {A B : E → Fin 2 → Fin 2 → ℝ} (hA : ContDiffOn ℝ ∞ A s) (hB : ContDiffOn ℝ ∞ B s) :
    ContDiffOn ℝ ∞ (fun x ↦ mul2 (A x) (B x)) s :=
  contDiffOn_pi.2 fun i ↦ contDiffOn_pi.2 fun j ↦ ContDiffOn.sum fun k _ ↦
    (contDiffOn_pi.1 (contDiffOn_pi.1 hA i) k).mul (contDiffOn_pi.1 (contDiffOn_pi.1 hB k) j)

/-- The inverse of a smooth invertible array is smooth. -/
theorem contDiffOn_inv2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E}
    {A : E → Fin 2 → Fin 2 → ℝ} (hA : ContDiffOn ℝ ∞ A s) (hne : ∀ x ∈ s, det2 (A x) ≠ 0) :
    ContDiffOn ℝ ∞ (fun x ↦ inv2 (A x)) s := by
  have h : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ A x i j) s := fun i j ↦
    contDiffOn_pi.1 (contDiffOn_pi.1 hA i) j
  have hd : ContDiffOn ℝ ∞ (fun x ↦ det2 (A x)) s :=
    ((h 0 0).mul (h 1 1)).sub ((h 0 1).mul (h 1 0))
  refine contDiffOn_pi.2 fun i ↦ contDiffOn_pi.2 fun j ↦ ?_
  fin_cases i <;> fin_cases j
  · exact (h 1 1).div hd hne
  · exact (h 0 1).neg.div hd hne
  · exact (h 1 0).neg.div hd hne
  · exact (h 0 0).div hd hne

namespace SubmanifoldChart

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {S : Set V}
  (c : SubmanifoldChart 2 S) {p : V}

/-- The derivatives of the coordinates of a chart on a pair of vectors. -/
def coordArray (p : V) (w : Fin 2 → V) : Fin 2 → Fin 2 → ℝ :=
  fun i ↦ fderiv ℝ c.coord p (w i)

/-- The coordinate vectors of a chart. -/
def basisPair (p : V) : Fin 2 → V :=
  fun j ↦ fderiv ℝ c.param (c.coord p) (Pi.single j 1)

/-- Tangent vectors are the combinations of the coordinate vectors by their coordinates. -/
theorem recombine_coordArray (hp : p ∈ S ∩ c.source) {w : Fin 2 → V}
    (hw : ∀ i, w i ∈ Submodule.span ℝ (tangentConeAt ℝ S p)) :
    recombine (c.coordArray p w) (c.basisPair p) = w := by
  funext i
  conv_rhs => rw [← c.fderiv_param_coord hp (hw i), pi_eq_sum_univ' (fderiv ℝ c.coord p (w i))]
  simp [recombine, coordArray, basisPair]

/-- The coordinates of a tangent frame form an invertible array. -/
theorem det2_coordArray_ne_zero (hp : p ∈ S ∩ c.source) {w : Fin 2 → V}
    (hw : IsTangentFrame S p w) : det2 (c.coordArray p w) ≠ 0 := by
  apply det2_ne_zero_of_linearIndependent (v := c.basisPair p)
  rw [c.recombine_coordArray hp hw.2.2]
  exact hw.2.1

/-- The change of frame between two tangent frames, in coordinates. -/
theorem recombine_mul_inv_coordArray (hp : p ∈ S ∩ c.source) {v w : Fin 2 → V}
    (hv : IsTangentFrame S p v) (hw : ∀ i, w i ∈ Submodule.span ℝ (tangentConeAt ℝ S p)) :
    recombine (mul2 (c.coordArray p w) (inv2 (c.coordArray p v))) v = w := by
  have hd := c.det2_coordArray_ne_zero hp hv
  have e : recombine (inv2 (c.coordArray p v)) v = c.basisPair p :=
    calc recombine (inv2 (c.coordArray p v)) v
        = recombine (inv2 (c.coordArray p v)) (recombine (c.coordArray p v) (c.basisPair p)) := by
          rw [c.recombine_coordArray hp hv.2.2]
      _ = c.basisPair p := by rw [← recombine_mul2, inv2_mul2 hd, recombine_one2]
  rw [recombine_mul2, e, c.recombine_coordArray hp hw]

/-- The coordinates of smooth vector fields along `S` are smooth. -/
theorem contDiffOn_coordArray {v : V → Fin 2 → V} (hv : ContDiffOn ℝ ∞ v S) :
    ContDiffOn ℝ ∞ (fun q ↦ c.coordArray q (v q)) (S ∩ c.source) :=
  contDiffOn_pi.2 fun i ↦
    ((c.contDiffOn_coord.fderiv_of_isOpen c.isOpen_source (m := ∞) (by simp)).mono
      inter_subset_right).clm_apply ((contDiffOn_pi.1 hv i).mono inter_subset_left)

end SubmanifoldChart

namespace FramedSurface

/-- The framed surface `S` with the framing changed by the arrays `A`. -/
def reframe (S : FramedSurface) (A : SurfaceSpace → Fin 2 → Fin 2 → ℝ)
    (hA : ContDiffOn ℝ ∞ A S.carrier) (hdet : ∀ p ∈ S.carrier, det2 (A p) ≠ 0) :
    FramedSurface where
  carrier := S.carrier
  frame p := recombine (A p) (S.frame p)
  isSubmanifold := S.isSubmanifold
  contDiffOn_frame := contDiffOn_recombine hA S.contDiffOn_frame
  isTangentFrame p hp := (S.isTangentFrame p hp).recombine (hdet p hp)
  frame_eq_zero p hp := by rw [S.frame_eq_zero p hp, recombine_zero]

open scoped Classical in
/-- The array carrying the framing of `S` to that of `T` at a point, the identity where there is
none. On a common carrier it exists and is unique. -/
def changeMatrix (S T : FramedSurface) (p : SurfaceSpace) : Fin 2 → Fin 2 → ℝ :=
  if h : p ∈ S.carrier ∧ ∃ A, recombine A (S.frame p) = T.frame p then Classical.choose h.2
  else one2

variable {S T U : FramedSurface} {p : SurfaceSpace}

/-- The change of frame is the only array carrying one framing to the other. -/
theorem changeMatrix_eq (hp : p ∈ S.carrier) {A : Fin 2 → Fin 2 → ℝ}
    (h : recombine A (S.frame p) = T.frame p) : changeMatrix S T p = A := by
  have hex : p ∈ S.carrier ∧ ∃ A, recombine A (S.frame p) = T.frame p := ⟨hp, A, h⟩
  rw [changeMatrix, dif_pos hex]
  exact recombine_injective (S.isTangentFrame p hp).2.1 ((Classical.choose_spec hex.2).trans h.symm)

/-- Where the framings agree the change of frame is the identity. -/
theorem changeMatrix_eq_one2 (h : S.frame p = T.frame p) : changeMatrix S T p = one2 := by
  by_cases hp : p ∈ S.carrier
  · exact changeMatrix_eq hp (by simp [h])
  · exact dif_neg fun h' ↦ hp h'.1

/-- On a common carrier the change of frame carries one framing to the other. -/
theorem recombine_changeMatrix (hc : S.carrier = T.carrier) (p : SurfaceSpace) :
    recombine (changeMatrix S T p) (S.frame p) = T.frame p := by
  by_cases hp : p ∈ S.carrier
  · obtain ⟨c, hpc⟩ := S.isSubmanifold p hp
    have h := c.recombine_mul_inv_coordArray ⟨hp, hpc⟩ (S.isTangentFrame p hp)
      (w := T.frame p) (hc ▸ (T.isTangentFrame p (hc ▸ hp)).2.2)
    rw [changeMatrix_eq hp h, h]
  · rw [S.frame_eq_zero p hp, T.frame_eq_zero p (hc ▸ hp), recombine_zero]

/-- On a common carrier the change of frame is invertible. -/
theorem det2_changeMatrix_ne_zero (hc : S.carrier = T.carrier) (hp : p ∈ S.carrier) :
    det2 (changeMatrix S T p) ≠ 0 := by
  refine det2_ne_zero_of_linearIndependent (v := S.frame p) ?_
  rw [recombine_changeMatrix hc p]
  exact (T.isTangentFrame p (hc ▸ hp)).2.1

/-- On a common carrier the change of frame is smooth. -/
theorem contDiffOn_changeMatrix (hc : S.carrier = T.carrier) :
    ContDiffOn ℝ ∞ (changeMatrix S T) S.carrier := by
  intro p hp
  obtain ⟨c, hpc⟩ := S.isSubmanifold p hp
  have hT : ContDiffOn ℝ ∞ T.frame S.carrier := hc ▸ T.contDiffOn_frame
  have h := contDiffOn_mul2 (c.contDiffOn_coordArray hT)
    (contDiffOn_inv2 (c.contDiffOn_coordArray S.contDiffOn_frame) fun q hq ↦
      c.det2_coordArray_ne_zero hq (S.isTangentFrame q hq.1))
  have key : ∀ q ∈ S.carrier ∩ c.source, changeMatrix S T q =
      mul2 (c.coordArray q (T.frame q)) (inv2 (c.coordArray q (S.frame q))) := fun q hq ↦
    changeMatrix_eq hq.1 (c.recombine_mul_inv_coordArray hq (S.isTangentFrame q hq.1)
      (hc ▸ (T.isTangentFrame q (hc ▸ hq.1)).2.2))
  exact ((h p ⟨hp, hpc⟩).congr key (key p ⟨hp, hpc⟩)).mono_of_mem_nhdsWithin
    (inter_mem_nhdsWithin _ (c.isOpen_source.mem_nhds hpc))

/-- A height-invariant framed surface is unchanged by moving a point in height. -/
theorem IsHeightInvariant.mem_frame (hS : S.IsHeightInvariant) (q : SurfaceSpace) (a : ℝ) :
    ((q.1 + a, q.2) ∈ S.carrier ↔ q ∈ S.carrier) ∧ S.frame (q.1 + a, q.2) = S.frame q := by
  have h := hS a
  have he : ((q.1 + a, q.2) : SurfaceSpace) - (a, ((0, 0) : ℝ × Ambient)) = q := by
    ext <;> simp
  refine ⟨?_, ?_⟩
  · conv_lhs => rw [← h]
    show ((q.1 + a, q.2) : SurfaceSpace) - (a, ((0, 0) : ℝ × Ambient)) ∈ S.carrier ↔ _
    rw [he]
  · conv_lhs => rw [← h]
    show S.frame (((q.1 + a, q.2) : SurfaceSpace) - (a, ((0, 0) : ℝ × Ambient))) = _
    rw [he]

/-- The change of frame between height-invariant framings does not depend on the height. -/
theorem changeMatrix_heightInvariant (hS : S.IsHeightInvariant) (hT : T.IsHeightInvariant)
    (hc : S.carrier = T.carrier) (q : SurfaceSpace) (a : ℝ) :
    changeMatrix S T (q.1 + a, q.2) = changeMatrix S T q := by
  by_cases hq : q ∈ S.carrier
  · refine changeMatrix_eq ((hS.mem_frame q a).1.2 hq) ?_
    rw [(hS.mem_frame q a).2, (hT.mem_frame q a).2, recombine_changeMatrix hc]
  · unfold changeMatrix
    rw [dif_neg fun h ↦ hq ((hS.mem_frame q a).1.1 h.1), dif_neg fun h ↦ hq h.1]

end FramedSurface

end CobordismLow
