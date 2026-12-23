import Canon.FockGoncharov.CanonicalX
import Canon.Lemmas.Checks.FockGoncharov.HoleMonodromy

/-!
# The canonical functions of laminations and the transport of local systems

The canonical map `FockGoncharov.canonicalX` sends a lamination to a product of one factor for each
of its curves, computed with matrices in the `A`-coordinates. Here these factors are compared with
the transport of a twisted decorated `SL₂`-local system along the curves. A closed curve of weight
`k` gives, up to the sign, the trace of the `k`-th power of the monodromy. A curve that joins two
holes gives, up to the sign, the area of the decorations of the two holes, carried to one place
along the curve.

## Main results

* `Checks.LocalSystems.DecoratedSystem.trace_transport_pow`: the factor of a closed curve.
* `Checks.LocalSystems.DecoratedSystem.transport_apply_zero_one`: the factor of a curve that joins
  two holes.
* `Checks.LocalSystems.exists_canonicalX_eq`: the canonical function is the product of these
  factors for one local system over the field of rational functions.
-/

namespace Checks.LocalSystems

open FockGoncharov FockGoncharov.TrivalentRibbonGraph FockGoncharov.XTropicalPoint
open scoped MatrixGroups

variable {E K : Type*} [Field K]

/-- The matrix with the columns `v` and `w`. -/
def cols (v w : Fin 2 → K) : Matrix (Fin 2) (Fin 2) K := !![v 0, w 0; v 1, w 1]

/-- A matrix acts on the columns. -/
theorem coe_mul_cols (g : SL(2, K)) (v w : Fin 2 → K) : g * cols v w = cols (g • v) (g • w) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cols, smul_vec_apply, Matrix.mul_apply]

/-- The determinant of a matrix is the area of its columns. -/
theorem det_cols (v w : Fin 2 → K) : (cols v w).det = area v w := by
  rw [cols, Matrix.det_fin_two_of, area]
  ring

/-- The columns of a product are combinations of the columns of the first factor. -/
theorem cols_mul (v w : Fin 2 → K) (p q r s : K) :
    cols v w * !![p, q; r, s] = cols (p • v + r • w) (q • v + s • w) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cols, Matrix.mul_apply, mul_comm]

/-- A piece of a leaf is diagonal exactly when it enters and leaves its edge by turns to different
sides. -/
theorem isSwitch_iff [Fintype E] [DecidableEq E] {Γ : TrivalentRibbonGraph E}
    (l : XTropicalPoint Γ) (s : (E × Bool) × ℤ) :
    l.IsSwitch s ↔ decide (s.2 < 0) = !decide (s.2 < l.coord s.1.1) := by
  by_cases h1 : s.2 < 0 <;> by_cases h2 : s.2 < l.coord s.1.1 <;> simp [IsSwitch, h1, h2]
  all_goals omega

namespace DecoratedSystem

variable {Γ : TrivalentRibbonGraph E} (L : DecoratedSystem Γ K)

/-- The frame of the plane at the oriented edge `d` that belongs to the hole on the left of `d`, if
`b` is true, or on its right: the second vector is the negative of the decoration of the hole, the
first is a multiple of the decoration of the other hole. -/
def frame (b : Bool) (d : E × Bool) : Matrix (Fin 2) (Fin 2) K :=
  if b then cols ((L.coordinate d.1)⁻¹ • L.vec d) (-L.vec (Γ.rot d))
  else cols ((L.coordinate d.1)⁻¹ • L.vec (Γ.rot d)) (-L.vec d)

variable {L} (h0 : ∀ e, L.coordinate e ≠ 0)

include h0

/-- The matrix of a diagonal passage exchanges the two frames at an edge, up to the sign. -/
theorem frame_mul_aCross (b : Bool) (d : E × Bool) :
    L.frame b d * aCross L.coordinate d.1 = -L.frame (!b) d := by
  have h := h0 d.1
  cases b
  · simp only [frame, aCross, Bool.not_false, ↓reduceIte, cols_mul, Bool.false_eq_true]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [cols, h]
  · simp only [frame, aCross, Bool.not_true, ↓reduceIte, cols_mul, Bool.false_eq_true]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [cols, h]

/-- The transport along an edge and a left turn, in the frames of the hole on the left. -/
theorem glue_mul_frame_left (d : E × Bool) :
    L.glue d * L.frame true (Γ.left d) = L.frame true d * aCorner
      (L.coordinate (Γ.right d).1 / (L.coordinate d.1 * L.coordinate (Γ.left d).1)) := by
  have h1 := L.faceTransport_smul_vec_rot 1 d
  have h2 := L.faceTransport_smul_vec h0 1 d
  simp only [faceTransport, List.range_one, List.map_cons, List.map_nil, List.prod_singleton,
    Function.iterate_zero_apply, Function.iterate_one, Finset.range_one,
    Finset.sum_singleton] at h1 h2
  simp only [frame, ↓reduceIte, aCorner, coe_mul_cols, cols_mul, h2, smul_neg, h1]
  congr 1
  · module
  · module

/-- The transport along an edge and a right turn, in the frames of the hole on the right. -/
theorem glue_mul_frame_right (d : E × Bool) :
    L.glue d * L.frame false (Γ.right d) = -(L.frame false d * aCorner
      (L.coordinate (Γ.left d).1 / (L.coordinate d.1 * L.coordinate (Γ.right d).1))) := by
  have h1 : Γ.rot (Γ.right d) = Γ.left d := by
    rw [← Γ.rot.injective.eq_iff, right, Equiv.Perm.mul_apply, Γ.rot_rot_rot]
    simp [left]
  have h2 : L.glue d • L.vec (Γ.right d) = -L.vec d := L.glue_smul_vec_rot d
  have h3 := L.glue_smul_vec_left d
  have h4 := h0 d.1
  have h5 := h0 (Γ.right d).1
  have h6 : (L.coordinate (Γ.right d).1)⁻¹ • L.glue d • L.vec (Γ.left d) =
      (L.coordinate (Γ.left d).1 / (L.coordinate d.1 * L.coordinate (Γ.right d).1)) • L.vec d -
        (L.coordinate d.1)⁻¹ • L.vec (Γ.rot d) := by
    refine smul_right_injective _ (mul_ne_zero h5 h4) ?_
    simp only [smul_sub, smul_smul]
    rw [show L.coordinate (Γ.right d).1 * L.coordinate d.1 * (L.coordinate (Γ.right d).1)⁻¹ =
      L.coordinate d.1 by field_simp, h3]
    congr 2 <;> field_simp
  simp only [frame, Bool.false_eq_true, ↓reduceIte, aCorner, coe_mul_cols, cols_mul, h1, smul_neg,
    h2, smul_comm (L.glue d), h6]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cols] <;> ring

/-- The transport along one piece of a leaf is `stepMatrix` in the frames of the holes on the sides
from which the pieces enter their edges, up to the sign. -/
theorem glue_mul_frame_next [Fintype E] [DecidableEq E] (l : XTropicalPoint Γ)
    (s : (E × Bool) × ℤ) :
    ∃ ε : ℤˣ, L.glue s.1 * L.frame (decide ((l.next s).2 < l.coord (l.next s).1.1)) (l.next s).1 =
      (ε : ℤ) • (L.frame (decide (s.2 < l.coord s.1.1)) s.1 * l.stepMatrix L.coordinate s) := by
  obtain ⟨ε, hε⟩ : ∃ ε : ℤˣ, L.glue s.1 *
      L.frame (decide ((l.next s).2 < l.coord (l.next s).1.1)) (l.next s).1 =
      (ε : ℤ) • (L.frame (decide (s.2 < 0)) s.1 * aCorner (cornerTerm Γ L.coordinate s)) := by
    by_cases h : s.2 < 0
    · refine ⟨1, ?_⟩
      simp [next, h, cornerTerm, glue_mul_frame_left h0]
    · refine ⟨-1, ?_⟩
      simp [next, h, cornerTerm, glue_mul_frame_right h0]
  obtain ⟨δ, hδ⟩ : ∃ δ : ℤˣ, L.frame (decide (s.2 < 0)) s.1 =
      (δ : ℤ) • (L.frame (decide (s.2 < l.coord s.1.1)) s.1 *
        if l.IsSwitch s then aCross L.coordinate s.1.1 else 1) := by
    have hs := isSwitch_iff l s
    by_cases h : l.IsSwitch s
    · refine ⟨-1, ?_⟩
      rw [if_pos h, frame_mul_aCross h0, hs.1 h]
      simp
    · refine ⟨1, ?_⟩
      rw [if_neg h, show decide (s.2 < 0) = decide (s.2 < l.coord s.1.1) by
        simpa using mt hs.2 h]
      simp
  refine ⟨ε * δ, ?_⟩
  rw [hε, hδ, stepMatrix, ← mul_assoc, smul_mul_assoc, smul_smul]
  rfl

variable (L) in
omit h0 in
/-- The transport of the local system along the first `n` edges of the leaf through `s`. -/
def leafTransport [Fintype E] [DecidableEq E] (l : XTropicalPoint Γ) (n : ℕ)
    (s : (E × Bool) × ℤ) : SL(2, K) :=
  ((List.range n).map fun i => L.glue (l.next^[i] s).1).prod

/-- The transport along `n` pieces of a leaf is `XTropicalPoint.transport` in these frames, up to
the sign. -/
theorem leafTransport_mul_frame [Fintype E] [DecidableEq E] (l : XTropicalPoint Γ) (n : ℕ)
    (s : (E × Bool) × ℤ) :
    ∃ ε : ℤˣ, L.leafTransport l n s *
        L.frame (decide ((l.next^[n] s).2 < l.coord (l.next^[n] s).1.1)) (l.next^[n] s).1 =
      (ε : ℤ) • (L.frame (decide (s.2 < l.coord s.1.1)) s.1 * l.transport L.coordinate s n) := by
  induction n generalizing s with
  | zero => exact ⟨1, by simp [leafTransport, transport]; rfl⟩
  | succ n ih =>
    obtain ⟨ε, hε⟩ := ih (l.next s)
    obtain ⟨δ, hδ⟩ := glue_mul_frame_next h0 l s
    have h1 : L.leafTransport l (n + 1) s = L.glue s.1 * L.leafTransport l n (l.next s) := by
      simp [leafTransport, List.range_succ_eq_map, Function.comp_def]
    have h2 : l.transport L.coordinate s (n + 1) =
        l.stepMatrix L.coordinate s * l.transport L.coordinate (l.next s) n := by
      simp [transport, List.range_succ_eq_map, Function.comp_def]
    refine ⟨ε * δ, ?_⟩
    rw [h1, h2, Function.iterate_succ_apply, Matrix.SpecialLinearGroup.coe_mul, mul_assoc, hε,
      mul_smul_comm, ← mul_assoc, hδ, smul_mul_assoc, smul_smul, mul_assoc]
    rfl

/-- The frames have determinant `1` or `-1`. -/
theorem det_frame (b : Bool) (d : E × Bool) : (L.frame b d).det = if b then -1 else 1 := by
  have h1 := L.area_vec d
  have h2 := h0 d.1
  cases b
  · simp only [frame, Bool.false_eq_true, ↓reduceIte, det_cols]
    rw [show area ((L.coordinate d.1)⁻¹ • L.vec (Γ.rot d)) (-L.vec d) =
      (L.coordinate d.1)⁻¹ * area (L.vec d) (L.vec (Γ.rot d)) by simp [area]; ring, h1,
      inv_mul_cancel₀ h2]
  · simp only [frame, ↓reduceIte, det_cols]
    rw [show area ((L.coordinate d.1)⁻¹ • L.vec d) (-L.vec (Γ.rot d)) =
      -((L.coordinate d.1)⁻¹ * area (L.vec d) (L.vec (Γ.rot d))) by simp [area]; ring, h1,
      inv_mul_cancel₀ h2]

/-- **A closed leaf.** When the leaf through `s` returns to `s` after `n` pieces, the powers of
`XTropicalPoint.transport` have the traces of the powers of the monodromy along the leaf, up to the
sign. -/
theorem trace_transport_pow [Fintype E] [DecidableEq E] (l : XTropicalPoint Γ) {n : ℕ}
    {s : (E × Bool) × ℤ} (h : l.next^[n] s = s) (k : ℕ) :
    ∃ ε : ℤˣ, Matrix.trace (l.transport L.coordinate s n ^ k) =
      (ε : ℤ) • Matrix.trace ((L.leafTransport l n s : Matrix (Fin 2) (Fin 2) K) ^ k) := by
  obtain ⟨ε, hε⟩ := leafTransport_mul_frame h0 l n s
  rw [h] at hε
  obtain ⟨F, hF⟩ : IsUnit (L.frame (decide (s.2 < l.coord s.1.1)) s.1) := by
    rw [Matrix.isUnit_iff_isUnit_det, det_frame h0]
    split_ifs <;> simp
  rw [← hF] at hε
  generalize (L.leafTransport l n s : Matrix (Fin 2) (Fin 2) K) = M at hε ⊢
  have h1 : l.transport L.coordinate s n = (ε : ℤ) • (F⁻¹.val * M * F.val) := by
    rw [mul_assoc, hε, mul_smul_comm, Units.inv_mul_cancel_left, smul_smul, ← Units.val_mul,
      Int.units_mul_self, Units.val_one, one_smul]
  refine ⟨ε ^ k, ?_⟩
  rw [h1, smul_pow, Units.conj_pow', Matrix.trace_smul, Matrix.trace_mul_cycle, Units.mul_inv,
    one_mul, Units.val_pow_eq_pow_val]

variable (L) in
omit h0 in
/-- The decoration of the hole on the left of `d`, if `b` is true, or on its right. -/
def sideVec (b : Bool) (d : E × Bool) : Fin 2 → K := if b then L.vec (Γ.rot d) else L.vec d

/-- **A leaf that joins two holes.** Let a leaf wind around a hole before the piece `s`, and around
another one after the diagonal piece that comes `n` steps later. The number that `canonicalX`
attaches to the leaf is the area of the decorations of the two holes, the second one carried back
along the leaf, up to the sign. -/
theorem transport_apply_zero_one [Fintype E] [DecidableEq E] (l : XTropicalPoint Γ) (n : ℕ)
    (s : (E × Bool) × ℤ) (h : l.IsSwitch (l.next^[n] s)) :
    ∃ ε : ℤˣ, (l.transport L.coordinate s n * aCross L.coordinate (l.next^[n] s).1.1) 0 1 =
      (ε : ℤ) • area (L.sideVec (decide (s.2 < l.coord s.1.1)) s.1)
        (L.leafTransport l n s • L.sideVec (decide ((l.next^[n] s).2 < 0)) (l.next^[n] s).1) := by
  obtain ⟨ε, hε⟩ := leafTransport_mul_frame h0 l n s
  have hd := det_frame h0 (decide (s.2 < l.coord s.1.1)) s.1
  have hu (b : Bool) (d : E × Bool) (i : Fin 2) : L.frame b d i 1 = -L.sideVec b d i := by
    cases b <;> fin_cases i <;> simp [frame, sideVec, cols]
  have hb := (isSwitch_iff l _).1 h
  have h1 := congrArg (· * aCross L.coordinate (l.next^[n] s).1.1) hε
  simp only [mul_assoc, frame_mul_aCross h0, ← hb, smul_mul_assoc] at h1
  generalize l.transport L.coordinate s n * aCross L.coordinate (l.next^[n] s).1.1 = X at h1 ⊢
  have h2 (i : Fin 2) : (L.leafTransport l n s •
      L.sideVec (decide ((l.next^[n] s).2 < 0)) (l.next^[n] s).1) i =
      (ε : ℤ) • (L.frame (decide (s.2 < l.coord s.1.1)) s.1 * X) i 1 := by
    have h2 := congrFun (congrFun h1 i) 1
    rw [Matrix.smul_apply] at h2
    rw [← h2, smul_vec_apply]
    simp [Matrix.mul_apply, hu]
  have h3 : area (L.sideVec (decide (s.2 < l.coord s.1.1)) s.1) (L.leafTransport l n s •
      L.sideVec (decide ((l.next^[n] s).2 < 0)) (l.next^[n] s).1) =
      (ε : ℤ) • ((L.frame (decide (s.2 < l.coord s.1.1)) s.1).det * X 0 1) := by
    have hu' (i : Fin 2) := neg_eq_iff_eq_neg.2 (hu (decide (s.2 < l.coord s.1.1)) s.1 i)
    rw [area, h2, h2, ← hu', ← hu', Matrix.det_fin_two]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, zsmul_eq_mul]
    ring
  rw [h3, hd]
  split_ifs
  · refine ⟨-ε, ?_⟩
    simp [← mul_assoc, ← Int.cast_mul, ← Units.val_mul]
  · refine ⟨ε, ?_⟩
    simp [← mul_assoc, ← Int.cast_mul, ← Units.val_mul]

end DecoratedSystem

/-- **The canonical function of a lamination.** There is a twisted decorated local system over the
field of rational functions whose coordinates are the variables, such that the canonical function of
every lamination is the product of the numbers of its curves for this local system, after the
involutions of the holes whose orientation is opposite to that of the surface. -/
theorem exists_canonicalX_eq [Fintype E] [DecidableEq E] (Γ : TrivalentRibbonGraph E) :
    ∃ L : DecoratedSystem Γ (FractionRing (MvPolynomial E ℤ)),
      L.coordinate = FockGoncharov.coord ∧ ∀ l : XTropicalPoint Γ, canonicalX Γ l = l.curveValue
        (L.rescale fun p => if p ∈ l.reversedHoles then horocycleLength Γ L.coordinate p
          else 1).coordinate := by
  obtain ⟨L, hL⟩ := exists_coordinate_chart_eq_aAtlas Γ
  have h0 : L.coordinate = FockGoncharov.coord := hL []
  refine ⟨L, h0, fun l => ?_⟩
  rw [L.coordinate_rescale_horocycleLength, h0]
  rfl

end Checks.LocalSystems
