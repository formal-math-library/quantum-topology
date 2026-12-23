import Canon.FockGoncharov.CanonicalA
import Canon.Lemmas.Checks.FockGoncharov.LeafTransport
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Framed local systems on a ribbon graph and the canonical functions of laminations

The `X`-coordinates of Fock and Goncharov belong to framed `PGL₂`-local systems on the surface of a
trivalent ribbon graph. A framing puts a line of the plane at every corner of a triangle of the dual
triangulation, and the coordinate of an edge is the cross-ratio of the four lines at the
quadrilateral around its side. The canonical map `FockGoncharov.canonicalA` sends a lamination to a
product of one factor for each of its curves, computed with matrices in these coordinates. Here the
factors are compared with the monodromies of the local systems along the curves.

## Main definitions

* `Checks.LocalSystems.FramedSystem Γ K`: the framed `PGL₂`-local systems on the surface of `Γ`
  whose lines at the corners of each triangle are different.
* `Checks.LocalSystems.FramedSystem.coordinate`: the coordinate of an edge.

## Main results

* `Checks.LocalSystems.exists_framed_coordinate_eq`: the coordinates may be prescribed.
* `Checks.LocalSystems.trace_loopMatrix_route_pow`: the factor of a curve of weight `k` is the trace
  of the `k`-th power of the monodromy along the curve.
* `Checks.LocalSystems.FramedSystem.exists_hole_eigenvalue`: the factor of a loop around a hole is
  the eigenvalue of the monodromy on the line of the hole.
-/

namespace Checks.LocalSystems

open FockGoncharov FockGoncharov.TrivalentRibbonGraph
open scoped MatrixGroups

variable {E K : Type*} [Field K]

/-- A framed `PGL₂`-local system on the surface of the trivalent ribbon graph `Γ`, read on the dual
triangulation. A vertex of `Γ` is a triangle, and an edge end `d` at this vertex is a side of the
triangle; the corner before `d` is the one between `Γ.rot⁻¹ d` and `d`. The transport and the lines
of the framing are given by representatives: invertible matrices and vectors. -/
structure FramedSystem (Γ : TrivalentRibbonGraph E) (K : Type*) [Field K] where
  /-- The transport across the edge of `d`, into the triangle of `d`. -/
  glue : E × Bool → GL (Fin 2) K
  /-- A vector on the line of the framing at the corner before `d`, in the triangle of `d`. -/
  vec : E × Bool → Fin 2 → K
  /-- Crossing an edge and coming back is trivial in `PGL₂`. -/
  glue_mul_glue : ∀ d, ∃ c : K, glue d * glue (otherEnd d) = c • (1 : Matrix (Fin 2) (Fin 2) K)
  /-- The line of a hole is carried to itself along the hole. -/
  glue_smul_vec : ∀ d, ∃ c : K, glue d • vec (otherEnd d) = c • vec (Γ.rot d)
  /-- The lines at the corners of a triangle are different. -/
  area_ne_zero : ∀ d, area (vec d) (vec (Γ.rot d)) ≠ 0

/-- The entries of an invertible matrix times a vector. -/
theorem general_smul_apply (g : GL (Fin 2) K) (v : Fin 2 → K) (i : Fin 2) :
    (g • v) i = g i 0 * v 0 + g i 1 * v 1 := by
  simp [Units.smul_def, Matrix.smul_eq_mulVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- An invertible matrix multiplies the area by its determinant. -/
theorem area_general_smul (g : GL (Fin 2) K) (v w : Fin 2 → K) :
    area (g • v) (g • w) = (g : Matrix (Fin 2) (Fin 2) K).det * area v w := by
  rw [Matrix.det_fin_two]
  simp only [area, general_smul_apply]
  ring

/-- A multiple of a matrix has the multiples of the columns. -/
theorem smul_cols (c : K) (v w : Fin 2 → K) : c • cols v w = cols (c • v) (c • w) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cols]

/-- An invertible matrix acts on the columns. -/
theorem general_mul_cols (g : GL (Fin 2) K) (v w : Fin 2 → K) :
    g * cols v w = cols (g • v) (g • w) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cols, general_smul_apply, Matrix.mul_apply]

/-- The cross-ratio of the four lines spanned by `a`, `b`, `c` and `d`, for which the lines with the
slopes `∞, -1, 0, x` have the cross-ratio `x`. -/
def crossRatio (a b c d : Fin 2 → K) : K := area a b * area c d / (area a d * area b c)

/-- The cross-ratio does not change under an invertible matrix. -/
theorem crossRatio_smul (g : GL (Fin 2) K) (a b c d : Fin 2 → K) :
    crossRatio (g • a) (g • b) (g • c) (g • d) = crossRatio a b c d := by
  have h := g.det_ne_zero
  simp only [crossRatio, area_general_smul]
  generalize (g : Matrix (Fin 2) (Fin 2) K).det = δ at h
  rw [mul_mul_mul_comm, mul_mul_mul_comm δ (area a d), mul_div_mul_left _ _ (mul_ne_zero h h)]

/-- The cross-ratio depends only on the lines. -/
theorem crossRatio_smul_smul {r s t u : K} (hr : r ≠ 0) (hs : s ≠ 0) (ht : t ≠ 0) (hu : u ≠ 0)
    (a b c d : Fin 2 → K) :
    crossRatio (r • a) (s • b) (t • c) (u • d) = crossRatio a b c d := by
  have h (x y : K) (v w : Fin 2 → K) : area (x • v) (y • w) = x * y * area v w := by
    simp only [area, Pi.smul_apply, smul_eq_mul]
    ring
  simp only [crossRatio, h]
  rw [mul_mul_mul_comm, mul_mul_mul_comm (r * u),
    show r * u * (s * t) = r * s * (t * u) by ring,
    mul_div_mul_left _ _ (mul_ne_zero (mul_ne_zero hr hs) (mul_ne_zero ht hu))]

/-- The cross-ratio may be counted from the first or from the third line. -/
theorem crossRatio_comm (a b c d : Fin 2 → K) : crossRatio c d a b = crossRatio a b c d := by
  have h (v w : Fin 2 → K) : area v w = -area w v := by
    simp only [area]
    ring
  rw [crossRatio, crossRatio, h c b, h d a, neg_mul_neg, mul_comm (area c d),
    mul_comm (area b c)]

namespace FramedSystem

variable {Γ : TrivalentRibbonGraph E} (G : FramedSystem Γ K)

/-- A vector on the line of the framing at the corner opposite to the edge of `d` in the triangle on
the other side of the edge, carried to the triangle of `d`. -/
def farVec (d : E × Bool) : Fin 2 → K := G.glue d • G.vec (Γ.rot (Γ.rot (otherEnd d)))

/-- The coordinate of an edge: the cross-ratio of the lines at the four corners of the quadrilateral
around its side, taken in the order of the orientation from an end of the side. -/
def coordinate (e : E) : K :=
  crossRatio (G.vec (Γ.rot (e, false))) (G.vec (Γ.rot (Γ.rot (e, false)))) (G.vec (e, false))
    (G.farVec (e, false))

/-- The transport across an edge exchanges the two corners at the side of the edge. -/
theorem exists_glue_smul_vec (d : E × Bool) : ∃ c₁ c₂ : K, c₁ ≠ 0 ∧ c₂ ≠ 0 ∧
    G.glue d • G.vec (otherEnd d) = c₁ • G.vec (Γ.rot d) ∧
    G.glue d • G.vec (Γ.rot (otherEnd d)) = c₂ • G.vec d := by
  obtain ⟨c₁, h₁⟩ := G.glue_smul_vec d
  obtain ⟨c₃, h₃⟩ := G.glue_smul_vec (otherEnd d)
  obtain ⟨c, hc⟩ := G.glue_mul_glue d
  rw [otherEnd_otherEnd_eq] at h₃
  have h0 (g : GL (Fin 2) K) (x : E × Bool) :
      area (g • G.vec x) (g • G.vec (Γ.rot x)) ≠ 0 := by
    rw [area_general_smul]
    exact mul_ne_zero g.det_ne_zero (G.area_ne_zero x)
  have h₃' : c₃ ≠ 0 := by
    rintro rfl
    apply h0 (G.glue (otherEnd d)) d
    simp [h₃, area]
  have h₂ : G.glue d • G.vec (Γ.rot (otherEnd d)) = (c₃⁻¹ * c) • G.vec d := by
    rw [← inv_smul_smul₀ h₃' (G.vec (Γ.rot (otherEnd d))), ← h₃, smul_comm, ← mul_smul,
      Units.smul_def, Units.val_mul, hc, smul_assoc, one_smul, mul_smul]
  refine ⟨c₁, c₃⁻¹ * c, ?_, ?_, h₁, h₂⟩
  · rintro rfl
    apply h0 (G.glue d) (otherEnd d)
    simp [h₁, area]
  · intro h
    apply h0 (G.glue d) (otherEnd d)
    simp [h₂, h, area]

/-- The coordinate of an edge may be read in the triangles at both its ends. -/
theorem crossRatio_eq (d : E × Bool) :
    crossRatio (G.vec (Γ.rot d)) (G.vec (Γ.rot (Γ.rot d))) (G.vec d) (G.farVec d) =
      G.coordinate d.1 := by
  obtain ⟨e, b⟩ := d
  cases b
  · rfl
  · obtain ⟨c₁, c₂, h₁, h₂, e₁, e₂⟩ := G.exists_glue_smul_vec (e, false)
    obtain ⟨c, hc⟩ := G.glue_mul_glue (e, false)
    have e₃ : G.glue (e, false) • G.farVec (e, true) = c • G.vec (Γ.rot (Γ.rot (e, false))) := by
      change G.glue (e, false) • G.glue (otherEnd (e, false)) • G.vec _ = _
      rw [← mul_smul, Units.smul_def, Units.val_mul, hc, smul_assoc, one_smul]
      rfl
    have hc' : c ≠ 0 := by
      rintro rfl
      have := (G.glue (e, false) * G.glue (otherEnd (e, false))).ne_zero
      simp_all
    rw [← crossRatio_smul (G.glue (e, false))]
    change crossRatio (_ • G.vec (Γ.rot (otherEnd (e, false)))) (G.farVec (e, false))
      (_ • G.vec (otherEnd (e, false))) _ = _
    rw [e₁, e₂, e₃, ← one_smul K (G.farVec (e, false)), crossRatio_smul_smul h₂ one_ne_zero h₁ hc',
      ← crossRatio_comm]
    rfl

/-- The frame of the plane at the oriented edge `d` whose vectors lie on the lines of the holes on
the left and on the right of `d`, their difference being on the line of the third corner of the
triangle of `d`. -/
def frame (d : E × Bool) : Matrix (Fin 2) (Fin 2) K :=
  cols (area (G.vec (Γ.rot (Γ.rot d))) (G.vec d) • G.vec (Γ.rot d))
    (-area (G.vec (Γ.rot d)) (G.vec (Γ.rot (Γ.rot d))) • G.vec d)

/-- The transport along an edge followed by a turn is `xLeftStep` or `xRightStep` in these frames,
up to a factor. -/
theorem exists_glue_mul_frame (d : E × Bool) : ∃ c : K, c ≠ 0 ∧
    G.glue d * G.frame (Γ.left d) = c • (G.frame d * xLeftStep G.coordinate d) ∧
    G.glue d * G.frame (Γ.right d) = -c • (G.frame d * xRightStep G.coordinate d) := by
  obtain ⟨c₁, c₂, h₁, h₂, e₁, e₂⟩ := G.exists_glue_smul_vec d
  have r1 : Γ.rot (Γ.left d) = otherEnd d := by simp [left]
  have r2 : Γ.rot (Γ.right d) = Γ.left d := by
    rw [← Γ.rot.injective.eq_iff, right, Equiv.Perm.mul_apply, Γ.rot_rot_rot, r1]
  have r3 : Γ.rot (otherEnd d) = Γ.right d := rfl
  have hδ := (G.glue d).det_ne_zero
  have a1 := area_general_smul (G.glue d) (G.vec (otherEnd d)) (G.vec (Γ.right d))
  have a2 := area_general_smul (G.glue d) (G.vec (Γ.right d)) (G.vec (Γ.left d))
  have a3 := area_general_smul (G.glue d) (G.vec (Γ.left d)) (G.vec (otherEnd d))
  have n1 := G.area_ne_zero d
  have n2 := G.area_ne_zero (Γ.rot d)
  have n3 := G.area_ne_zero (Γ.rot (Γ.rot d))
  have m1 := G.area_ne_zero (otherEnd d)
  have m2 := G.area_ne_zero (Γ.right d)
  have m3 := G.area_ne_zero (Γ.left d)
  have hx := G.crossRatio_eq d
  rw [farVec, r3, r2] at hx
  rw [r3] at m1 e₂
  rw [r2] at m2
  rw [r1] at m3
  rw [Γ.rot_rot_rot] at n3
  rw [e₁, e₂] at a1
  rw [e₂] at a2
  rw [e₁] at a3
  simp only [frame, general_mul_cols, r1, r2, r3, smul_comm (G.glue d), e₁, e₂]
  generalize G.glue d • G.vec (Γ.left d) = T at *
  generalize (G.glue d : Matrix (Fin 2) (Fin 2) K).det = δ at *
  generalize G.vec (Γ.rot (Γ.rot d)) = C at *
  generalize G.vec (Γ.rot d) = B at *
  generalize G.vec d = A at *
  have hs (x y : K) (v w : Fin 2 → K) : area (x • v) (y • w) = x * y * area v w := by
    simp only [area, Pi.smul_apply, smul_eq_mul]
    ring
  have hT (i : Fin 2) : area A B * T i = area A T * B i - area B T * A i := by
    revert i
    rw [Fin.forall_fin_two]
    constructor <;> simp only [area] <;> ring
  have hp : area (G.vec (otherEnd d)) (G.vec (Γ.right d)) = -(c₁ * c₂ * area A B / δ) := by
    rw [← neg_div, eq_div_iff hδ, mul_comm, ← a1, hs]
    simp only [area]
    ring
  have hq : area (G.vec (Γ.right d)) (G.vec (Γ.left d)) = c₂ * area A T / δ := by
    rw [eq_div_iff hδ, mul_comm, ← a2, ← one_smul K T, hs, one_smul, mul_one]
  have hr : area (G.vec (Γ.left d)) (G.vec (otherEnd d)) = -(c₁ * area B T / δ) := by
    rw [← neg_div, eq_div_iff hδ, mul_comm, ← a3]
    simp only [area, Pi.smul_apply, smul_eq_mul]
    ring
  have hα : area A T ≠ 0 := fun h => m2 (by rw [hq, h, mul_zero, zero_div])
  have hβ : area B T ≠ 0 := fun h => m3 (by rw [hr, h, mul_zero, zero_div, neg_zero])
  refine ⟨c₁ * c₂ * area A T / (δ * area C A),
    div_ne_zero (mul_ne_zero (mul_ne_zero h₁ h₂) hα) (mul_ne_zero hδ n3), ?_, ?_⟩
  · rw [xLeftStep, cols_mul, ← hx, crossRatio, inv_div, hp, hq, smul_cols]
    congr 1 <;> funext i
    · simp only [one_smul, zero_smul, add_zero, Pi.smul_apply, smul_eq_mul]
      field_simp
    · simp only [one_smul, neg_smul, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul]
      field_simp
      linear_combination hT i
  · rw [xRightStep, cols_mul, ← hx, crossRatio, inv_div, hp, hr, smul_cols]
    congr 1 <;> funext i
    · simp only [one_smul, neg_smul, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul]
      field_simp
      linear_combination -hT i
    · simp only [zero_smul, zero_add, neg_smul, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
      field_simp

/-- The transport along a path is `pathMatrix` in these frames, up to a factor. -/
theorem exists_prod_mul_frame [DecidableEq E] (x : E × Bool) (t : List (E × Bool))
    (h : (x :: t).IsChain fun a b => b = Γ.left a ∨ b = Γ.right a) :
    ∃ c : K, c ≠ 0 ∧ ((x :: t).dropLast.map G.glue).prod * G.frame ((x :: t).getLast (by simp)) =
      c • (G.frame x * pathMatrix Γ (xLeftStep G.coordinate) (xRightStep G.coordinate)
        (x :: t)) := by
  induction t generalizing x with
  | nil => exact ⟨1, one_ne_zero, by simp [pathMatrix]⟩
  | cons y t ih =>
    rw [List.isChain_cons_cons] at h
    obtain ⟨c, hc, e⟩ := ih y h.2
    obtain ⟨b, hb, e₁, e₂⟩ := G.exists_glue_mul_frame x
    have e' : ((x :: y :: t).dropLast.map G.glue).prod *
        G.frame ((x :: y :: t).getLast (by simp)) = c • (G.glue x * G.frame y *
          pathMatrix Γ (xLeftStep G.coordinate) (xRightStep G.coordinate) (y :: t)) := by
      rw [List.dropLast_cons_cons, List.map_cons, List.prod_cons, Units.val_mul, mul_assoc,
        List.getLast_cons (by simp), e, mul_smul_comm, mul_assoc]
    rw [e', pathMatrix]
    split_ifs with hy
    · refine ⟨c * b, mul_ne_zero hc hb, ?_⟩
      rw [hy, e₁, smul_mul_assoc, smul_smul, mul_assoc]
    · refine ⟨c * -b, mul_ne_zero hc (neg_ne_zero.2 hb), ?_⟩
      rw [h.1.resolve_left hy, e₂, smul_mul_assoc, smul_smul, mul_assoc]

/-- The determinant of the matrix of a path is the inverse of the product of the coordinates along
the path. -/
theorem det_pathMatrix [DecidableEq E] (a : E → K) (x : E × Bool) (t : List (E × Bool)) :
    (pathMatrix Γ (xLeftStep a) (xRightStep a) (x :: t)).det =
      ((x :: t).dropLast.map fun d => a d.1).prod⁻¹ := by
  induction t generalizing x with
  | nil => simp [pathMatrix]
  | cons y t ih =>
    rw [pathMatrix, Matrix.det_mul, ih, List.dropLast_cons_cons, List.map_cons, List.prod_cons,
      mul_inv]
    split_ifs <;> simp [xLeftStep, xRightStep]

/-- The two vectors of a frame are linearly independent. -/
theorem det_frame_ne_zero (d : E × Bool) : (G.frame d).det ≠ 0 := by
  have n1 := G.area_ne_zero d
  have n2 := G.area_ne_zero (Γ.rot d)
  have n3 := G.area_ne_zero (Γ.rot (Γ.rot d))
  rw [Γ.rot_rot_rot] at n3
  rw [frame, det_cols, show ∀ x y : K, ∀ v w : Fin 2 → K, area (x • v) (-y • w) =
    x * y * area w v by
      intros
      simp only [area, Pi.smul_apply, smul_eq_mul]
      ring]
  exact mul_ne_zero (mul_ne_zero n3 n2) n1

/-- The monodromy along a closed path is conjugate to `loopMatrix`, up to a factor. -/
theorem exists_loopMatrix_eq [DecidableEq E] (d : E × Bool) (t : List (E × Bool))
    (h : (d :: t ++ [d]).IsChain fun a b => b = Γ.left a ∨ b = Γ.right a) :
    ∃ (c : K) (F : GL (Fin 2) K), c ≠ 0 ∧
      loopMatrix Γ (xLeftStep G.coordinate) (xRightStep G.coordinate) (d :: t) =
        c • (F⁻¹.val * ((d :: t).map G.glue).prod.val * F.val) := by
  obtain ⟨c, hc, e⟩ := G.exists_prod_mul_frame d (t ++ [d]) h
  obtain ⟨F, hF⟩ : IsUnit (G.frame d) :=
    (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 (G.det_frame_ne_zero d))
  refine ⟨c⁻¹, F, inv_ne_zero hc, ?_⟩
  have h1 : (d :: (t ++ [d])).dropLast = d :: t := List.dropLast_concat (l₁ := d :: t)
  have h2 : (d :: (t ++ [d])).getLast (by simp) = d := List.getLast_concat (l := d :: t)
  rw [h1, h2, ← hF] at e
  rw [mul_assoc, e, mul_smul_comm, Units.inv_mul_cancel_left, smul_smul, inv_mul_cancel₀ hc,
    one_smul]
  rfl

/-- **A closed path.** The product of the coordinates along a closed path makes the matrices of
`canonicalA` unimodular, and then the traces of their powers are those of the monodromy `M` along
the path, made unimodular by the square root of `det M`. The squares of the traces are compared,
since this root is determined only up to the sign. -/
theorem trace_loopMatrix_pow [DecidableEq E] (d : E × Bool) (t : List (E × Bool))
    (h : (d :: t ++ [d]).IsChain fun a b => b = Γ.left a ∨ b = Γ.right a) (k : ℕ) :
    Matrix.trace
          (loopMatrix Γ (xLeftStep G.coordinate) (xRightStep G.coordinate) (d :: t) ^ k) ^ 2 *
        ((d :: t).map fun d => G.coordinate d.1).prod ^ k =
      Matrix.trace (((d :: t).map G.glue).prod.val ^ k) ^ 2 /
        ((d :: t).map G.glue).prod.val.det ^ k := by
  obtain ⟨c, F, hc, e⟩ := G.exists_loopMatrix_eq d t h
  have h1 := det_pathMatrix (Γ := Γ) G.coordinate d (t ++ [d])
  have h2 : (d :: (t ++ [d])).dropLast = d :: t := List.dropLast_concat (l₁ := d :: t)
  rw [h2] at h1
  change (loopMatrix Γ (xLeftStep G.coordinate) (xRightStep G.coordinate) (d :: t)).det = _ at h1
  generalize ((d :: t).map G.glue).prod = M at *
  generalize ((d :: t).map fun d => G.coordinate d.1).prod = x at *
  have hM := M.det_ne_zero
  have h3 : x = (c ^ 2 * M.val.det)⁻¹ := by
    have h4 : F⁻¹.val.det * F.val.det = 1 := by
      rw [← Matrix.det_mul, Units.inv_mul, Matrix.det_one]
    rw [← inv_eq_iff_eq_inv, ← h1, e, Matrix.det_smul, Matrix.det_mul, Matrix.det_mul,
      Fintype.card_fin]
    linear_combination c ^ 2 * M.val.det * h4
  rw [e, smul_pow, Units.conj_pow', Matrix.trace_smul, Matrix.trace_mul_cycle, Units.mul_inv,
    one_mul, h3, smul_eq_mul, inv_pow, mul_pow (c ^ 2), mul_pow, ← pow_mul, ← pow_mul,
    mul_comm 2 k]
  field_simp

/-- The matrix of a path that always turns left fixes the first vector of the frame. -/
theorem pathMatrix_left_apply [DecidableEq E] (a : E → K) (x : E × Bool) (t : List (E × Bool))
    (h : (x :: t).IsChain fun a b => b = Γ.left a) (v w : Fin 2 → K) :
    ∃ w', cols v w * pathMatrix Γ (xLeftStep a) (xRightStep a) (x :: t) = cols v w' := by
  induction t generalizing x w with
  | nil => exact ⟨w, by simp [pathMatrix]⟩
  | cons y t ih =>
    rw [List.isChain_cons_cons] at h
    rw [pathMatrix, if_pos h.1, ← mul_assoc, xLeftStep, cols_mul, one_smul, zero_smul, add_zero]
    exact ih y h.2 _

/-- **A loop around a hole.** The monodromy around a hole has the eigenvalue `μ` on the line of the
hole, and `μ² / det M` is the product of the coordinates along the face path of the hole. -/
theorem exists_hole_eigenvalue [DecidableEq E] (d : E × Bool) (t : List (E × Bool))
    (h : (d :: t ++ [d]).IsChain fun a b => b = Γ.left a) :
    ∃ μ : K, ((d :: t).map G.glue).prod • G.vec (Γ.rot d) = μ • G.vec (Γ.rot d) ∧
      μ ^ 2 = ((d :: t).map G.glue).prod.val.det *
        ((d :: t).map fun d => G.coordinate d.1).prod := by
  obtain ⟨c, hc, e⟩ := G.exists_prod_mul_frame d (t ++ [d]) (h.imp fun _ _ => Or.inl)
  have h1 : (d :: (t ++ [d])).dropLast = d :: t := List.dropLast_concat (l₁ := d :: t)
  have h2 : (d :: (t ++ [d])).getLast (by simp) = d := List.getLast_concat (l := d :: t)
  have h3 := det_pathMatrix (Γ := Γ) G.coordinate d (t ++ [d])
  rw [h1] at h3
  rw [h1, h2] at e
  obtain ⟨w, hw⟩ := pathMatrix_left_apply (Γ := Γ) G.coordinate d (t ++ [d]) h
    (area (G.vec (Γ.rot (Γ.rot d))) (G.vec d) • G.vec (Γ.rot d))
    (-area (G.vec (Γ.rot d)) (G.vec (Γ.rot (Γ.rot d))) • G.vec d)
  have hF := G.det_frame_ne_zero d
  have hM := ((d :: t).map G.glue).prod.det_ne_zero
  generalize ((d :: t).map G.glue).prod = M at *
  generalize ((d :: t).map fun d => G.coordinate d.1).prod = x at *
  refine ⟨c, ?_, ?_⟩
  · have h4 := e
    have n3 := G.area_ne_zero (Γ.rot (Γ.rot d))
    rw [Γ.rot_rot_rot] at n3
    rw [frame, hw, general_mul_cols, smul_cols] at h4
    refine smul_right_injective _ n3 ?_
    change _ • M • _ = _ • c • _
    rw [smul_comm _ M, smul_comm _ c]
    funext i
    have h5 := congrFun (congrFun h4 i) 0
    fin_cases i <;> simpa [cols] using h5
  · have h4 := congrArg Matrix.det e
    rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_mul, h3, Fintype.card_fin] at h4
    have hx : x ≠ 0 := by
      rintro rfl
      simp [hM, hF] at h4
    field_simp at h4
    linear_combination -h4

end FramedSystem

/-- Two bases of the plane are carried into one another by an invertible matrix. -/
theorem exists_general_smul_eq {v w v' w' : Fin 2 → K} (h : area v w ≠ 0) (h' : area v' w' ≠ 0) :
    ∃ g : GL (Fin 2) K, g • v = v' ∧ g • w = w' := by
  obtain ⟨F, hF⟩ : IsUnit (cols v w) :=
    (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 (by rwa [det_cols]))
  obtain ⟨F', hF'⟩ : IsUnit (cols v' w') :=
    (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 (by rwa [det_cols]))
  have h1 : (F' * F⁻¹ : GL (Fin 2) K) * cols v w = cols v' w' := by
    rw [← hF, Units.val_mul, mul_assoc, Units.inv_mul, mul_one, hF']
  rw [general_mul_cols] at h1
  refine ⟨F' * F⁻¹, funext fun i => ?_, funext fun i => ?_⟩
  · have h2 := congrFun (congrFun h1 i) 0
    fin_cases i <;> simpa [cols] using h2
  · have h2 := congrFun (congrFun h1 i) 1
    fin_cases i <;> simpa [cols] using h2

/-- **The coordinates may be prescribed.** Every family of non-zero numbers on the edges is the
family of coordinates of a framed local system. -/
theorem exists_framed_coordinate_eq (Γ : TrivalentRibbonGraph E) (x : E → K) (hx : ∀ e, x e ≠ 0) :
    ∃ G : FramedSystem Γ K, G.coordinate = x := by
  obtain ⟨vec, hvec⟩ := exists_vec Γ (fun _ => (1 : K)) fun _ => one_ne_zero
  have h0 (d : E × Bool) : area (vec d) (vec (Γ.rot d)) ≠ 0 := (hvec d).symm ▸ one_ne_zero
  have h1 (d : E × Bool) : ∃ g : GL (Fin 2) K,
      g • vec (otherEnd d) = x d.1 • vec (Γ.rot d) ∧ g • vec (Γ.rot (otherEnd d)) = -vec d := by
    refine exists_general_smul_eq (h0 _) ?_
    rw [show area (x d.1 • vec (Γ.rot d)) (-vec d) = x d.1 * area (vec d) (vec (Γ.rot d)) by
      simp only [area, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
      ring]
    exact mul_ne_zero (hx _) (h0 d)
  choose glue hl hr using h1
  refine ⟨⟨glue, vec, fun d => ⟨-x d.1, ?_⟩, fun d => ⟨_, hl d⟩, h0⟩, funext fun e => ?_⟩
  · have hl' := hl (otherEnd d)
    have hr' := hr (otherEnd d)
    rw [otherEnd_otherEnd_eq, show (otherEnd d).1 = d.1 from rfl] at hl'
    rw [otherEnd_otherEnd_eq] at hr'
    have hu : IsUnit (cols (vec d) (vec (Γ.rot d))) :=
      (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 (by rw [det_cols]; exact h0 d))
    refine hu.mul_left_injective ?_
    change _ * _ * cols _ _ = _ • 1 * cols _ _
    rw [mul_assoc, general_mul_cols, general_mul_cols, hl', hr', smul_comm, hr, smul_neg,
      smul_neg, hl, smul_mul_assoc, one_mul, smul_cols, neg_smul, neg_smul]
  · have hC (d : E × Bool) : vec (Γ.rot (Γ.rot d)) = -(vec d + vec (Γ.rot d)) := by
      have a1 := hvec d
      have a2 := hvec (Γ.rot d)
      have a3 := hvec (Γ.rot (Γ.rot d))
      rw [Γ.rot_rot_rot] at a3
      simp only [area] at a1 a2 a3
      funext i
      rw [Pi.neg_apply, Pi.add_apply]
      revert i
      rw [Fin.forall_fin_two]
      constructor
      · linear_combination -vec (Γ.rot (Γ.rot d)) 0 * a1 - vec d 0 * a2 - vec (Γ.rot d) 0 * a3
      · linear_combination -vec (Γ.rot (Γ.rot d)) 1 * a1 - vec d 1 * a2 - vec (Γ.rot d) 1 * a3
    have a1 := hvec (e, false)
    simp only [FramedSystem.coordinate, FramedSystem.farVec, hC, smul_neg, smul_add, hl, hr]
    generalize vec (Γ.rot (e, false)) = B at *
    generalize vec (e, false) = A at *
    have b (p q r s : K) : area (p • A + q • B) (r • A + s • B) = p * s - q * r := by
      rw [← mul_one (p * s - q * r), ← a1]
      simp only [area, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have b1 := b 0 1 (-1) (-1)
    have b2 := b 1 0 1 (-x e)
    have b3 := b 0 1 1 (-x e)
    have b4 := b (-1) (-1) 1 0
    rw [zero_smul, one_smul, zero_add] at b1 b3
    rw [one_smul] at b3
    rw [zero_smul, add_zero, one_smul] at b2 b4
    rw [show -(A + B) = (-1 : K) • A + (-1 : K) • B by module,
      show -(x e • B + -A) = A + (-x e) • B by module, crossRatio, b1, b2, b3, b4]
    ring

/-- The closed path that `closedRoute` finds begins where the search begins, and its successive
oriented edges are related as those of successive points. -/
theorem isChain_closedRoute {S : Type*} [DecidableEq S] {next : S → S} {dart : S → E × Bool}
    {R : E × Bool → E × Bool → Prop} (hR : ∀ s, R (dart s) (dart (next s))) {s₀ : S} {n : ℕ} {s : S}
    {r : List (E × Bool)} (h : r ∈ closedRoute next dart s₀ n s) :
    ∃ t, r = dart s :: t ∧ (r ++ [dart s₀]).IsChain R := by
  induction n generalizing s r with
  | zero => simp [closedRoute] at h
  | succ n ih =>
    rw [closedRoute] at h
    split_ifs at h with hs
    · obtain rfl := Option.mem_some.1 h
      exact ⟨[], rfl, by simpa [hs] using hR s⟩
    · obtain ⟨r', hr', rfl⟩ := Option.mem_map.1 h
      obtain ⟨t, rfl, ht⟩ := ih hr'
      exact ⟨_, rfl, List.isChain_cons_cons.2 ⟨hR s, ht⟩⟩

/-- **The curves of a lamination.** For a curve of a lamination that does not surround a hole, the
matrices of `canonicalA` along the curve have the traces of the powers of the monodromy `M`, made
unimodular by the square root of `det M`, up to the sign. -/
theorem trace_loopMatrix_route_pow [Fintype E] [DecidableEq E] {Γ : TrivalentRibbonGraph E}
    (G : FramedSystem Γ K) (l : ATropicalPoint Γ) (s : (E × Bool) × ℕ) (h : l.route s ≠ [])
    (k : ℕ) :
    Matrix.trace
          (loopMatrix Γ (xLeftStep G.coordinate) (xRightStep G.coordinate) (l.route s) ^ k) ^ 2 *
        ((l.route s).map fun d => G.coordinate d.1).prod ^ k =
      Matrix.trace (((l.route s).map G.glue).prod.val ^ k) ^ 2 /
        ((l.route s).map G.glue).prod.val.det ^ k := by
  obtain ⟨r, hr⟩ : ∃ r, r ∈ closedRoute l.next Prod.fst s l.strands.card s := by
    by_contra hn
    apply h
    rw [ATropicalPoint.route, Option.eq_none_iff_forall_not_mem.2 (not_exists.1 hn)]
    rfl
  have h1 : l.route s = r := by rw [ATropicalPoint.route, Option.mem_def.1 hr]; rfl
  obtain ⟨t, ht, hc⟩ := isChain_closedRoute (R := fun a b => b = Γ.left a ∨ b = Γ.right a)
    (fun s => by rw [ATropicalPoint.next]; split_ifs <;> simp) hr
  rw [h1, ht]
  exact G.trace_loopMatrix_pow _ t (ht ▸ hc) k

end Checks.LocalSystems
