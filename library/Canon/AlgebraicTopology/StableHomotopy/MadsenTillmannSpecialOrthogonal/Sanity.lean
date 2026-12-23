import Canon.AlgebraicTopology.StableHomotopy.MadsenTillmannSpecialOrthogonal
import Canon.AlgebraicTopology.StableHomotopy.MadsenTillmannOrthogonal.Sanity
import Canon.Lemmas.StableHomotopy.ThomSphere

/-!
# Tests for the Madsen–Tillmann spectrum `MTSO_n`

* Points: away from the base point, a point of the `k`-th space is a pair of an oriented
  `n`-plane of `ℝ^k` and a vector of length less than one orthogonal to it: every point is the
  base point or the class of an orthonormal frame with a vector orthogonal to it, the vectors of
  length one give the base point, and two frames with vectors of length less than one give the
  same point exactly when the vectors agree, the frames span the same plane and the change of
  basis between them has determinant one.
* Levels: the spaces below the level `n` are points; for `n > 0` the `n`-th space is a discrete
  space of three points, the base point and the two orientations of `ℝ^n`, while the `0`-th space
  of `MTSO_0` has two points, as there is one oriented plane of dimension zero.
* Forgetting the orientation is a map of spectra from `MTSO_n` to the spectrum `MTO(n)` of the
  Grassmannians of planes; it is onto on every space and, for `n > 0`, two to one away from the
  base point.
* Structure maps: the formula on points; a point goes to the base point only from the two ends
  of the suspension coordinate or from the base point, and away from the base point the
  structure maps are injective.
* The spaces are compact, `MTSO_0` is the sphere spectrum in the homotopy category, with the
  stable homotopy groups of spheres as homotopy groups and `π_0` not trivial, and the spectra
  `MTSO_n` for different `n` are not isomorphic.
-/

namespace MadsenTillmannSOSanity

open Matrix StiefelThom CategoryTheory SequentialSpectrum
open scoped unitInterval

/-! ### Frames, orthogonal matrices and orientations -/

/-- The frame of the coordinate vectors of `ℝ^n`. -/
def fullFrame (n : ℕ) : Matrix (Fin n ⊕ Fin 0) (Fin n) ℝ :=
  levelFrame n 0

theorem transpose_fullFrame_mul_fullFrame (n : ℕ) : (fullFrame n)ᵀ * fullFrame n = 1 :=
  transpose_levelFrame_mul_levelFrame n 0

theorem card_sum_fin_zero (n : ℕ) : Fintype.card (Fin n ⊕ Fin 0) = n := by
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, add_zero]

/-- The determinant of an orthogonal matrix is `1` or `-1`. -/
theorem det_eq_one_or_of_transpose_mul_self {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : Rᵀ * R = 1) : R.det = 1 ∨ R.det = -1 := by
  have h := congrArg Matrix.det hR
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  exact mul_self_eq_one_iff.1 h

/-- The reflection in the first coordinate hyperplane of `ℝ^n`, for `n > 0`. -/
def reflection {n : ℕ} (hn : 0 < n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (Function.update (fun _ => (1 : ℝ)) ⟨0, hn⟩ (-1))

theorem reflection_mul_reflection {n : ℕ} (hn : 0 < n) : reflection hn * reflection hn = 1 := by
  rw [reflection, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  by_cases hi : i = ⟨0, hn⟩
  · simp [hi]
  · simp [Function.update_of_ne hi]

theorem transpose_reflection {n : ℕ} (hn : 0 < n) : (reflection hn)ᵀ = reflection hn :=
  Matrix.diagonal_transpose _

theorem det_reflection {n : ℕ} (hn : 0 < n) : (reflection hn).det = -1 := by
  rw [reflection, Matrix.det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ _)]
  simp

/-! ### Points -/

section Points

variable {n k : ℕ}

/-- The point of the `k`-th space of `MTSO_n` over the plane spanned by an orthonormal frame
`A` of `n` vectors of `ℝ^k`, with the orientation of the frame, at a vector `v` of length at
most one orthogonal to the plane. -/
def pointSO (A : Matrix (Fin k ⊕ Fin 0) (Fin n) ℝ) (v : Fin k ⊕ Fin 0 → ℝ) (hA : Aᵀ * A = 1)
    (hv : Aᵀ *ᵥ v = 0) (hv1 : v ⬝ᵥ v ≤ 1) : (madsenTillmannSpecialOrthogonal n).space k :=
  Space.mk _ ⟨((), A, v), hA, fun _ => hv, hv1⟩

/-- Every point of the `k`-th space of `MTSO_n` is the base point or the point over an oriented
plane at a vector orthogonal to it. -/
theorem eq_base_or_eq_pointSO (z : (madsenTillmannSpecialOrthogonal n).space k) :
    z = (madsenTillmannSpecialOrthogonal n).base k ∨
      ∃ (A : Matrix (Fin k ⊕ Fin 0) (Fin n) ℝ) (v : Fin k ⊕ Fin 0 → ℝ) (hA : Aᵀ * A = 1)
        (hv : Aᵀ *ᵥ v = 0) (hv1 : v ⬝ᵥ v ≤ 1), z = pointSO A v hA hv hv1 := by
  rcases Space.exists_mk_or_eq_base z with ⟨x, rfl⟩ | rfl
  · exact Or.inr ⟨x.1.2.1, x.1.2.2, x.2.1, x.2.2.1 rfl, x.2.2.2, rfl⟩
  · exact Or.inl rfl

/-- The vectors of length one, and no others, give the base point. -/
theorem pointSO_eq_base_iff (A : Matrix (Fin k ⊕ Fin 0) (Fin n) ℝ) (v : Fin k ⊕ Fin 0 → ℝ)
    (hA : Aᵀ * A = 1) (hv : Aᵀ *ᵥ v = 0) (hv1 : v ⬝ᵥ v ≤ 1) :
    pointSO A v hA hv hv1 = (madsenTillmannSpecialOrthogonal n).base k ↔ v ⬝ᵥ v = 1 :=
  Space.mk_eq_base_iff

/-- Two frames with vectors orthogonal to them give the same point exactly when both vectors
have length one, or the vectors agree and the frames differ by a matrix of `SO(n)`. -/
theorem pointSO_eq_pointSO_iff_exists (A B : Matrix (Fin k ⊕ Fin 0) (Fin n) ℝ)
    (v w : Fin k ⊕ Fin 0 → ℝ) (hA : Aᵀ * A = 1) (hv : Aᵀ *ᵥ v = 0) (hv1 : v ⬝ᵥ v ≤ 1)
    (hB : Bᵀ * B = 1) (hw : Bᵀ *ᵥ w = 0) (hw1 : w ⬝ᵥ w ≤ 1) :
    pointSO A v hA hv hv1 = pointSO B w hB hw hw1 ↔
      (v ⬝ᵥ v = 1 ∧ w ⬝ᵥ w = 1) ∨
        (v = w ∧ ∃ R : specialOrthogonalGroup (Fin n) ℝ, B = A * R.1) := by
  refine Space.mk_eq_mk_iff.trans (or_congr Iff.rfl ?_)
  constructor
  · rintro ⟨γ, hγ⟩
    have h1 := congrArg (fun d => d.1.2.1) hγ
    have h2 := congrArg (fun d => d.1.2.2) hγ
    exact ⟨h2, γ⁻¹, h1.symm⟩
  · rintro ⟨rfl, R, rfl⟩
    refine ⟨R⁻¹, Subtype.ext (Prod.ext rfl (Prod.ext ?_ rfl))⟩
    change A * (R⁻¹⁻¹ : specialOrthogonalGroup (Fin n) ℝ).1 = A * R.1
    rw [inv_inv]

/-- Two frames with vectors of length less than one orthogonal to them give the same point
exactly when the vectors agree, the frames span the same plane and the change of basis between
them has determinant one, so that they orient the plane in the same way: away from the base
point, the `k`-th space of `MTSO_n` is the total space of the complement bundle over the
Grassmannian of oriented `n`-planes in `ℝ^k`. -/
theorem pointSO_eq_pointSO_iff_det (A B : Matrix (Fin k ⊕ Fin 0) (Fin n) ℝ)
    (v w : Fin k ⊕ Fin 0 → ℝ) (hA : Aᵀ * A = 1) (hv : Aᵀ *ᵥ v = 0) (hv1 : v ⬝ᵥ v ≤ 1)
    (hB : Bᵀ * B = 1) (hw : Bᵀ *ᵥ w = 0) (hw1 : w ⬝ᵥ w ≤ 1) (h : v ⬝ᵥ v < 1) :
    pointSO A v hA hv hv1 = pointSO B w hB hw hw1 ↔
      v = w ∧ LinearMap.range A.mulVecLin = LinearMap.range B.mulVecLin ∧
        (Aᵀ * B).det = 1 := by
  rw [pointSO_eq_pointSO_iff_exists]
  constructor
  · rintro (h' | ⟨hvw, R, rfl⟩)
    · exact absurd h'.1 h.ne
    · have hR := Matrix.mem_specialOrthogonalGroup_iff.1 R.2
      refine ⟨hvw, (range_mul_orthogonal A ⟨R.1, hR.1⟩).symm, ?_⟩
      rw [← Matrix.mul_assoc, hA, Matrix.one_mul]
      exact hR.2
  · rintro ⟨hvw, hr, hdet⟩
    obtain ⟨g, rfl⟩ := exists_orthogonal_of_range_eq hA hB hr
    rw [← Matrix.mul_assoc, hA, Matrix.one_mul] at hdet
    exact Or.inr ⟨hvw, ⟨(g⁻¹ : orthogonalGroup (Fin n) ℝ).1,
      Matrix.mem_specialOrthogonalGroup_iff.2 ⟨(g⁻¹ : orthogonalGroup (Fin n) ℝ).2, hdet⟩⟩, rfl⟩

end Points

/-! ### Levels -/

section Levels

/-- Below the level `n` the spaces of `MTSO_n` are points. -/
theorem subsingleton_spaceSO_of_lt {n k : ℕ} (h : k < n) :
    Subsingleton ((madsenTillmannSpecialOrthogonal n).space k) := by
  have key : ∀ z : (madsenTillmannSpecialOrthogonal n).space k,
      z = (madsenTillmannSpecialOrthogonal n).base k := fun z => by
    rcases eq_base_or_eq_pointSO z with rfl | ⟨A, v, hA, -, -, -⟩
    · rfl
    · exact absurd ((le_card_of_frame hA).trans_eq (card_sum_fin_zero k)) (not_le.2 h)
  exact ⟨fun a b => (key a).trans (key b).symm⟩

/-- The point of the `n`-th space of `MTSO_n` over the plane `ℝ^n` with its standard
orientation, at the vector zero. -/
def stdPointSO (n : ℕ) : (madsenTillmannSpecialOrthogonal n).space n :=
  pointSO (fullFrame n) 0 (transpose_fullFrame_mul_fullFrame n) (Matrix.mulVec_zero _)
    (by rw [dotProduct_zero]; exact zero_le_one)

theorem transpose_mul_self_fullFrame_mul_reflection {n : ℕ} (hn : 0 < n) :
    (fullFrame n * reflection hn)ᵀ * (fullFrame n * reflection hn) = 1 := by
  rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (fullFrame n)ᵀ,
    transpose_fullFrame_mul_fullFrame, Matrix.one_mul, transpose_reflection,
    reflection_mul_reflection]

/-- The point of the `n`-th space of `MTSO_n` over the plane `ℝ^n` with the other orientation,
that of the standard frame with its first vector reversed, at the vector zero. -/
def reflPointSO {n : ℕ} (hn : 0 < n) : (madsenTillmannSpecialOrthogonal n).space n :=
  pointSO (fullFrame n * reflection hn) 0 (transpose_mul_self_fullFrame_mul_reflection hn)
    (Matrix.mulVec_zero _) (by rw [dotProduct_zero]; exact zero_le_one)

/-- For `n > 0` the `n`-th space of `MTSO_n` has no point besides the base point and the points
of the two orientations of `ℝ^n`: the Grassmannian `Gr_n^+(ℝ^n)` has two points, with the zero
bundle over them. -/
theorem eq_base_or_eq_stdPointSO_or_eq_reflPointSO {n : ℕ} (hn : 0 < n)
    (z : (madsenTillmannSpecialOrthogonal n).space n) :
    z = (madsenTillmannSpecialOrthogonal n).base n ∨ z = stdPointSO n ∨ z = reflPointSO hn := by
  rcases eq_base_or_eq_pointSO z with rfl | ⟨A, v, hA, hv, hv1, rfl⟩
  · exact Or.inl rfl
  · refine Or.inr ?_
    have hv0 := eq_zero_of_frame_of_card_eq hA (card_sum_fin_zero n) hv
    subst hv0
    have hS := mul_transpose_of_card_eq (transpose_fullFrame_mul_fullFrame n) (card_sum_fin_zero n)
    have hSR : fullFrame n * ((fullFrame n)ᵀ * A) = A := by
      rw [← Matrix.mul_assoc, hS, Matrix.one_mul]
    have hR : ((fullFrame n)ᵀ * A)ᵀ * ((fullFrame n)ᵀ * A) = 1 := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc, hSR, hA]
    rcases det_eq_one_or_of_transpose_mul_self hR with hd | hd
    · refine Or.inl ((pointSO_eq_pointSO_iff_exists _ _ _ _ _ _ _ _ _ _).2 (Or.inr ⟨rfl, ?_⟩)).symm
      exact ⟨⟨(fullFrame n)ᵀ * A, Matrix.mem_specialOrthogonalGroup_iff.2
        ⟨(mem_orthogonalGroup_iff' (Fin n) ℝ).2 hR, hd⟩⟩, hSR.symm⟩
    · refine Or.inr ((pointSO_eq_pointSO_iff_exists _ _ _ _ _ _ _ _ _ _).2 (Or.inr ⟨rfl, ?_⟩)).symm
      have hR' : (reflection hn * ((fullFrame n)ᵀ * A))ᵀ * (reflection hn * ((fullFrame n)ᵀ * A)) =
          1 := by
        rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (reflection hn)ᵀ,
          transpose_reflection, reflection_mul_reflection, Matrix.one_mul, hR]
      have hd' : (reflection hn * ((fullFrame n)ᵀ * A)).det = 1 := by
        rw [Matrix.det_mul, det_reflection, hd]
        norm_num
      refine ⟨⟨reflection hn * ((fullFrame n)ᵀ * A), Matrix.mem_specialOrthogonalGroup_iff.2
        ⟨(mem_orthogonalGroup_iff' (Fin n) ℝ).2 hR', hd'⟩⟩, ?_⟩
      change A = fullFrame n * reflection hn * (reflection hn * ((fullFrame n)ᵀ * A))
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (reflection hn), reflection_mul_reflection,
        Matrix.one_mul, hSR]

/-- The points of the two orientations of `ℝ^n` are different. -/
theorem stdPointSO_ne_reflPointSO {n : ℕ} (hn : 0 < n) : stdPointSO n ≠ reflPointSO hn := by
  intro h
  rcases (pointSO_eq_pointSO_iff_exists _ _ _ _ _ _ _ _ _ _).1 h with ⟨h0, -⟩ | ⟨-, R, hR⟩
  · rw [dotProduct_zero] at h0
    exact zero_ne_one h0
  · have h1 : reflection hn = R.1 := by
      have := congrArg (fun M => (fullFrame n)ᵀ * M) hR
      simpa [← Matrix.mul_assoc, transpose_fullFrame_mul_fullFrame] using this
    have h2 := (Matrix.mem_specialOrthogonalGroup_iff.1 R.2).2
    rw [← h1, det_reflection] at h2
    norm_num at h2

theorem stdPointSO_ne_base (n : ℕ) : stdPointSO n ≠ (madsenTillmannSpecialOrthogonal n).base n := by
  rw [stdPointSO, Ne, pointSO_eq_base_iff, dotProduct_zero]
  exact zero_ne_one

theorem reflPointSO_ne_base {n : ℕ} (hn : 0 < n) :
    reflPointSO hn ≠ (madsenTillmannSpecialOrthogonal n).base n := by
  rw [reflPointSO, Ne, pointSO_eq_base_iff, dotProduct_zero]
  exact zero_ne_one

/-- For `n > 0` the `n`-th space of `MTSO_n` has exactly three points. -/
theorem card_spaceSO_self {n : ℕ} (hn : 0 < n) :
    Nat.card ((madsenTillmannSpecialOrthogonal n).space n) = 3 := by
  have h1 := stdPointSO_ne_base n
  have h2 := reflPointSO_ne_base hn
  have h3 := stdPointSO_ne_reflPointSO hn
  have hf : Function.Bijective
      (![(madsenTillmannSpecialOrthogonal n).base n, stdPointSO n, reflPointSO hn] :
        Fin 3 → _) := by
    constructor
    · intro i j h
      fin_cases i <;> fin_cases j <;> first
        | rfl
        | (exfalso; revert h; simp [h1, h2, h3, h1.symm, h2.symm, h3.symm])
    · intro z
      rcases eq_base_or_eq_stdPointSO_or_eq_reflPointSO hn z with h | h | h
      exacts [⟨0, h.symm⟩, ⟨1, h.symm⟩, ⟨2, h.symm⟩]
  rw [← Nat.card_congr (Equiv.ofBijective _ hf), Nat.card_fin]

/-- For `n > 0` the `n`-th space of `MTSO_n` is a discrete space: the Thom space of the zero
bundle over the two points of `Gr_n^+(ℝ^n)`, which are separated from each other and from the
base point by the continuous function `[A, v] ↦ det(Sᵀ A) (1 - |v|²)`, where `S` is the
standard frame; its values at the three points are `1`, `-1` and `0`. -/
theorem discreteTopology_spaceSO_self {n : ℕ} (hn : 0 < n) :
    DiscreteTopology ((madsenTillmannSpecialOrthogonal n).space n) := by
  let g : Disc Unit true n 0 n ⊕ Unit → ℝ := Sum.elim
    (fun x => ((fullFrame n)ᵀ * x.1.2.1).det * (1 - x.1.2.2 ⬝ᵥ x.1.2.2)) fun _ => 0
  have hg : Continuous g := by
    have hA : Continuous fun x : Disc Unit true n 0 n => x.1.2.1 :=
      continuous_fst.comp (continuous_snd.comp continuous_subtype_val)
    have hv : Continuous fun x : Disc Unit true n 0 n => x.1.2.2 :=
      continuous_snd.comp (continuous_snd.comp continuous_subtype_val)
    exact Continuous.sumElim (((continuous_const.matrix_mul hA).matrix_det).mul
      (continuous_const.sub (hv.dotProduct hv))) continuous_const
  have hresp : ∀ a b : Disc Unit true n 0 n ⊕ Unit,
      Rel (Submonoid.inclusion (specialUnitaryGroup_le_unitaryGroup :
        specialOrthogonalGroup (Fin n) ℝ ≤ orthogonalGroup (Fin n) ℝ)) a b → g a = g b := by
    have key : ∀ a : Disc Unit true n 0 n ⊕ Unit, IsCollapsed a → g a = 0 := by
      rintro (x | u) ha
      · have hx : x.1.2.2 ⬝ᵥ x.1.2.2 = 1 := ha
        change ((fullFrame n)ᵀ * x.1.2.1).det * (1 - x.1.2.2 ⬝ᵥ x.1.2.2) = 0
        rw [hx, sub_self, mul_zero]
      · rfl
    rintro a b (h | ⟨γ, rfl⟩)
    · rw [key a h.1, key b h.2]
    · rcases a with x | u
      · have hγ := (Matrix.mem_specialOrthogonalGroup_iff.1 (γ⁻¹).2).2
        change ((fullFrame n)ᵀ * x.1.2.1).det * (1 - x.1.2.2 ⬝ᵥ x.1.2.2) =
          ((fullFrame n)ᵀ * (x.1.2.1 * (γ⁻¹ : specialOrthogonalGroup (Fin n) ℝ).1)).det *
            (1 - x.1.2.2 ⬝ᵥ x.1.2.2)
        rw [← Matrix.mul_assoc, Matrix.det_mul, hγ, mul_one]
      · rfl
  have hf : Continuous (Quotient.lift g hresp :
      (madsenTillmannSpecialOrthogonal n).space n → ℝ) := hg.quotient_lift hresp
  have hS : ((fullFrame n)ᵀ * fullFrame n).det = 1 := by
    rw [transpose_fullFrame_mul_fullFrame, Matrix.det_one]
  have h0 : Quotient.lift g hresp ((madsenTillmannSpecialOrthogonal n).base n) = 0 := rfl
  have h1 : Quotient.lift g hresp (stdPointSO n) = 1 := by
    change ((fullFrame n)ᵀ * fullFrame n).det * (1 - (0 : Fin n ⊕ Fin 0 → ℝ) ⬝ᵥ 0) = 1
    rw [hS, dotProduct_zero, sub_zero, mul_one]
  have h2 : Quotient.lift g hresp (reflPointSO hn) = -1 := by
    change ((fullFrame n)ᵀ * (fullFrame n * reflection hn)).det *
      (1 - (0 : Fin n ⊕ Fin 0 → ℝ) ⬝ᵥ 0) = -1
    rw [← Matrix.mul_assoc, Matrix.det_mul, hS, det_reflection, dotProduct_zero, sub_zero,
      mul_one, one_mul]
  have hinj : Function.Injective (Quotient.lift g hresp :
      (madsenTillmannSpecialOrthogonal n).space n → ℝ) := by
    intro z w h
    rcases eq_base_or_eq_stdPointSO_or_eq_reflPointSO hn z with rfl | rfl | rfl <;>
      rcases eq_base_or_eq_stdPointSO_or_eq_reflPointSO hn w with rfl | rfl | rfl <;>
      first
        | rfl
        | (exfalso; rw [h0, h1] at h; norm_num at h)
        | (exfalso; rw [h0, h2] at h; norm_num at h)
        | (exfalso; rw [h1, h2] at h; norm_num at h)
  have : T2Space ((madsenTillmannSpecialOrthogonal n).space n) :=
    T2Space.of_injective_continuous hinj hf
  have : Finite ((madsenTillmannSpecialOrthogonal n).space n) :=
    Nat.finite_of_card_ne_zero (by rw [card_spaceSO_self hn]; norm_num)
  infer_instance

/-- The `0`-th space of `MTSO_0` has exactly two points, the base point and the point of the one
oriented plane of dimension zero: there is one frame of no vectors, as `BSO_0` is a point. -/
theorem card_spaceSO_zero : Nat.card ((madsenTillmannSpecialOrthogonal 0).space 0) = 2 := by
  have h1 := stdPointSO_ne_base 0
  have hf : Function.Bijective
      (![(madsenTillmannSpecialOrthogonal 0).base 0, stdPointSO 0] : Fin 2 → _) := by
    constructor
    · intro i j h
      fin_cases i <;> fin_cases j <;> first
        | rfl
        | (exfalso; revert h; simp [h1, h1.symm])
    · intro z
      rcases eq_base_or_eq_pointSO z with rfl | ⟨A, v, hA, hv, hv1, rfl⟩
      · exact ⟨0, rfl⟩
      · obtain rfl : A = fullFrame 0 := Subsingleton.elim _ _
        obtain rfl : v = 0 := Subsingleton.elim _ _
        exact ⟨1, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ hf), Nat.card_fin]

end Levels

/-! ### Forgetting the orientation -/

section Forget

variable {n k : ℕ}

/-- The point of the `k`-th space of `MTO(n)` over the plane spanned by an orthonormal frame `A`
of `n` vectors of `ℝ^k`, at a vector `v` of length at most one orthogonal to the plane. -/
def pointO (A : Matrix (Fin k ⊕ Fin 0) (Fin n) ℝ) (v : Fin k ⊕ Fin 0 → ℝ) (hA : Aᵀ * A = 1)
    (hv : Aᵀ *ᵥ v = 0) (hv1 : v ⬝ᵥ v ≤ 1) : (madsenTillmannOrthogonal n).space k :=
  Space.mk _ ⟨((), A, v), hA, fun _ => hv, hv1⟩

theorem eq_base_or_eq_pointO (z : (madsenTillmannOrthogonal n).space k) :
    z = (madsenTillmannOrthogonal n).base k ∨
      ∃ (A : Matrix (Fin k ⊕ Fin 0) (Fin n) ℝ) (v : Fin k ⊕ Fin 0 → ℝ) (hA : Aᵀ * A = 1)
        (hv : Aᵀ *ᵥ v = 0) (hv1 : v ⬝ᵥ v ≤ 1), z = pointO A v hA hv hv1 := by
  rcases madsenTillmannOrthogonal_eq_base_or_eq_mk n k z with rfl | ⟨x, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨x.1.2.1, x.1.2.2, x.2.1, x.2.2.1 rfl, x.2.2.2, rfl⟩

theorem pointO_eq_base_iff (A : Matrix (Fin k ⊕ Fin 0) (Fin n) ℝ) (v : Fin k ⊕ Fin 0 → ℝ)
    (hA : Aᵀ * A = 1) (hv : Aᵀ *ᵥ v = 0) (hv1 : v ⬝ᵥ v ≤ 1) :
    pointO A v hA hv hv1 = (madsenTillmannOrthogonal n).base k ↔ v ⬝ᵥ v = 1 :=
  madsenTillmannOrthogonal_mk_eq_base_iff n k _

theorem pointO_eq_pointO_iff_exists (A B : Matrix (Fin k ⊕ Fin 0) (Fin n) ℝ)
    (v w : Fin k ⊕ Fin 0 → ℝ) (hA : Aᵀ * A = 1) (hv : Aᵀ *ᵥ v = 0) (hv1 : v ⬝ᵥ v ≤ 1)
    (hB : Bᵀ * B = 1) (hw : Bᵀ *ᵥ w = 0) (hw1 : w ⬝ᵥ w ≤ 1) :
    pointO A v hA hv hv1 = pointO B w hB hw hw1 ↔
      (v ⬝ᵥ v = 1 ∧ w ⬝ᵥ w = 1) ∨
        (v = w ∧ ∃ R : orthogonalGroup (Fin n) ℝ, B = A * R.1) := by
  refine (madsenTillmannOrthogonal_mk_eq_mk_iff n k _ _).trans (or_congr Iff.rfl ?_)
  constructor
  · rintro ⟨⟨g, hg⟩, hvw⟩
    exact ⟨hvw.symm, g⁻¹, hg⟩
  · rintro ⟨rfl, R, rfl⟩
    exact ⟨⟨R⁻¹, by rw [inv_inv]⟩, rfl⟩

/-- The map `MTSO_n → MTO(n)` that forgets the orientations of the planes. -/
noncomputable def forgetOrientation (n : ℕ) :
    madsenTillmannSpecialOrthogonal n ⟶ madsenTillmannOrthogonal n :=
  spectrumMap (φ := Submonoid.inclusion (specialUnitaryGroup_le_unitaryGroup :
    specialOrthogonalGroup (Fin n) ℝ ≤ orthogonalGroup (Fin n) ℝ)) (fun _ => rfl) (f := id)
    (fun _ _ => rfl) continuous_id true

/-- The map that forgets the orientation keeps the frame and the vector. -/
theorem forgetOrientation_app_pointSO (A : Matrix (Fin k ⊕ Fin 0) (Fin n) ℝ) (v : Fin k ⊕ Fin 0 → ℝ)
    (hA : Aᵀ * A = 1) (hv : Aᵀ *ᵥ v = 0) (hv1 : v ⬝ᵥ v ≤ 1) :
    Hom.app (forgetOrientation n) k (pointSO A v hA hv hv1) = pointO A v hA hv hv1 :=
  rfl

/-- Only the base point goes to the base point. -/
theorem forgetOrientation_app_eq_base_iff (z : (madsenTillmannSpecialOrthogonal n).space k) :
    Hom.app (forgetOrientation n) k z = (madsenTillmannOrthogonal n).base k ↔
      z = (madsenTillmannSpecialOrthogonal n).base k := by
  rcases eq_base_or_eq_pointSO z with rfl | ⟨A, v, hA, hv, hv1, rfl⟩
  · exact ⟨fun _ => rfl, fun _ => (forgetOrientation n).app_base k⟩
  · rw [forgetOrientation_app_pointSO, pointO_eq_base_iff, pointSO_eq_base_iff]

/-- Every plane has an orientation: the map that forgets the orientation is onto. -/
theorem forgetOrientation_app_surjective (n k : ℕ) :
    Function.Surjective (Hom.app (forgetOrientation n) k) := by
  intro z
  rcases eq_base_or_eq_pointO z with rfl | ⟨A, v, hA, hv, hv1, rfl⟩
  · exact ⟨_, (forgetOrientation n).app_base k⟩
  · exact ⟨pointSO A v hA hv hv1, rfl⟩

theorem transpose_mul_self_mul_reflection (hn : 0 < n) {A : Matrix (Fin k ⊕ Fin 0) (Fin n) ℝ}
    (hA : Aᵀ * A = 1) : (A * reflection hn)ᵀ * (A * reflection hn) = 1 := by
  rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᵀ, hA, Matrix.one_mul,
    transpose_reflection, reflection_mul_reflection]

theorem transpose_mul_reflection_mulVec (hn : 0 < n) {A : Matrix (Fin k ⊕ Fin 0) (Fin n) ℝ}
    {v : Fin k ⊕ Fin 0 → ℝ} (hv : Aᵀ *ᵥ v = 0) : (A * reflection hn)ᵀ *ᵥ v = 0 := by
  rw [Matrix.transpose_mul, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]

/-- For `n > 0`, a point of the `k`-th space of `MTO(n)` other than the base point comes from
exactly two points of the `k`-th space of `MTSO_n`, the two orientations of its plane: the
Grassmannian of oriented planes is a double cover of the Grassmannian. -/
theorem card_fiber_forgetOrientation (hn : 0 < n) (z : (madsenTillmannOrthogonal n).space k)
    (hz : z ≠ (madsenTillmannOrthogonal n).base k) :
    Nat.card {w : (madsenTillmannSpecialOrthogonal n).space k //
      Hom.app (forgetOrientation n) k w = z} = 2 := by
  rcases eq_base_or_eq_pointO z with rfl | ⟨A, v, hA, hv, hv1, rfl⟩
  · exact absurd rfl hz
  have hlt : v ⬝ᵥ v ≠ 1 := fun h =>
    hz ((pointO_eq_base_iff A v hA hv hv1).2 h)
  have hD := transpose_mul_self_mul_reflection hn hA
  have hDv := transpose_mul_reflection_mulVec hn hv
  have e2 : Hom.app (forgetOrientation n) k (pointSO (A * reflection hn) v hD hDv hv1) =
      pointO A v hA hv hv1 := by
    rw [forgetOrientation_app_pointSO]
    refine ((pointO_eq_pointO_iff_exists _ _ _ _ _ _ _ _ _ _).2
      (Or.inr ⟨rfl, ?_⟩)).symm
    exact ⟨⟨reflection hn, (mem_orthogonalGroup_iff' (Fin n) ℝ).2 (by
      rw [transpose_reflection, reflection_mul_reflection])⟩, rfl⟩
  refine Nat.card_eq_two_iff.2 ⟨⟨pointSO A v hA hv hv1, rfl⟩,
    ⟨pointSO (A * reflection hn) v hD hDv hv1, e2⟩, ?_, ?_⟩
  · intro h
    have h' : pointSO A v hA hv hv1 = pointSO (A * reflection hn) v hD hDv hv1 :=
      congrArg Subtype.val h
    rcases (pointSO_eq_pointSO_iff_exists _ _ _ _ _ _ _ _ _ _).1 h' with ⟨h0, -⟩ | ⟨-, R, hR⟩
    · exact hlt h0
    · have h1 : reflection hn = R.1 := by
        have := congrArg (fun M => Aᵀ * M) hR
        simpa [← Matrix.mul_assoc, hA] using this
      have h2 := (Matrix.mem_specialOrthogonalGroup_iff.1 R.2).2
      rw [← h1, det_reflection] at h2
      norm_num at h2
  · refine Set.eq_univ_of_forall fun w => ?_
    obtain ⟨w, hw⟩ := w
    rcases eq_base_or_eq_pointSO w with rfl | ⟨B, u, hB, hu, hu1, rfl⟩
    · exact absurd (((forgetOrientation n).app_base k).symm.trans hw) hz.symm
    · rw [forgetOrientation_app_pointSO] at hw
      rcases (pointO_eq_pointO_iff_exists _ _ _ _ _ _ _ _ _ _).1 hw with
        ⟨-, h0⟩ | ⟨rfl, R, rfl⟩
      · exact absurd h0 hlt
      · have hR : R.1ᵀ * R.1 = 1 := (mem_orthogonalGroup_iff' (Fin n) ℝ).1 R.2
        rcases det_eq_one_or_of_transpose_mul_self hR with hd | hd
        · have e : pointSO B u hB hu hu1 = pointSO (B * R.1) u hA hv hv1 :=
            (pointSO_eq_pointSO_iff_exists _ _ _ _ _ _ _ _ _ _).2 (Or.inr ⟨rfl,
              ⟨R.1, Matrix.mem_specialOrthogonalGroup_iff.2 ⟨R.2, hd⟩⟩, rfl⟩)
          exact Or.inl (Subtype.ext e)
        · have hd' : (R.1 * reflection hn).det = 1 := by
            rw [Matrix.det_mul, hd, det_reflection]
            norm_num
          have hO : (R.1 * reflection hn)ᵀ * (R.1 * reflection hn) = 1 := by
            rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc R.1ᵀ, hR,
              Matrix.one_mul, transpose_reflection, reflection_mul_reflection]
          have e : pointSO B u hB hu hu1 = pointSO (B * R.1 * reflection hn) u hD hDv hv1 :=
            (pointSO_eq_pointSO_iff_exists _ _ _ _ _ _ _ _ _ _).2 (Or.inr ⟨rfl,
              ⟨R.1 * reflection hn, Matrix.mem_specialOrthogonalGroup_iff.2
                ⟨(mem_orthogonalGroup_iff' (Fin n) ℝ).2 hO, hd'⟩⟩, Matrix.mul_assoc _ _ _⟩)
          exact Or.inr (Subtype.ext e)

end Forget

/-! ### Structure maps -/

section StructureMaps

variable {n k : ℕ}

/-- The structure map on points: the plane is kept, in the larger space, and the vector
`v` goes to `(√(1 - s²) v, s)` for the height `s = 2 t - 1` of the suspension coordinate. -/
theorem structMapSO_point (t : I) (A : Matrix (Fin k ⊕ Fin 0) (Fin n) ℝ) (v : Fin k ⊕ Fin 0 → ℝ)
    (hA : Aᵀ * A = 1) (hv : Aᵀ *ᵥ v = 0) (hv1 : v ⬝ᵥ v ≤ 1) :
    ∃ (hA' : (snocRow A)ᵀ * snocRow A = 1)
      (hv' : (snocRow A)ᵀ *ᵥ
        snoc (fun i => √(1 - (2 * (t : ℝ) - 1) ^ 2) * v i) (2 * (t : ℝ) - 1) = 0)
      (hv1' : snoc (fun i => √(1 - (2 * (t : ℝ) - 1) ^ 2) * v i) (2 * (t : ℝ) - 1) ⬝ᵥ
        snoc (fun i => √(1 - (2 * (t : ℝ) - 1) ^ 2) * v i) (2 * (t : ℝ) - 1) ≤ 1),
      (madsenTillmannSpecialOrthogonal n).structMap k (t, pointSO A v hA hv hv1) =
        pointSO (snocRow A) (snoc (fun i => √(1 - (2 * (t : ℝ) - 1) ^ 2) * v i) (2 * (t : ℝ) - 1))
          hA' hv' hv1' :=
  ⟨(Disc.raise t ⟨((), A, v), hA, fun _ => hv, hv1⟩ : Disc Unit true (k + 1) 0 n).2.1,
    (Disc.raise t ⟨((), A, v), hA, fun _ => hv, hv1⟩ : Disc Unit true (k + 1) 0 n).2.2.1
      rfl,
    (Disc.raise t ⟨((), A, v), hA, fun _ => hv, hv1⟩ : Disc Unit true (k + 1) 0 n).2.2.2,
    rfl⟩

/-- The structure map takes a point to the base point exactly at the two ends of the suspension
coordinate and on the base point. -/
theorem structMapSO_eq_base_iff (t : I) (z : (madsenTillmannSpecialOrthogonal n).space k) :
    (madsenTillmannSpecialOrthogonal n).structMap k (t, z) =
        (madsenTillmannSpecialOrthogonal n).base (k + 1) ↔
      t = 0 ∨ t = 1 ∨ z = (madsenTillmannSpecialOrthogonal n).base k := by
  rcases eq_base_or_eq_pointSO z with rfl | ⟨A, v, hA, hv, hv1, rfl⟩
  · exact ⟨fun _ => Or.inr (Or.inr rfl),
      fun _ => (madsenTillmannSpecialOrthogonal n).structMap_base k t⟩
  · obtain ⟨hA', hv', hv1', e⟩ := structMapSO_point t A v hA hv hv1
    rw [e, pointSO_eq_base_iff, pointSO_eq_base_iff]
    have hd := Disc.raise_dotProduct t
      (⟨((), A, v), hA, fun _ => hv, hv1⟩ : Disc Unit true k 0 n)
    have hd' : snoc (fun i => √(1 - (2 * (t : ℝ) - 1) ^ 2) * v i) (2 * (t : ℝ) - 1) ⬝ᵥ
        snoc (fun i => √(1 - (2 * (t : ℝ) - 1) ^ 2) * v i) (2 * (t : ℝ) - 1) =
          (1 - (2 * (t : ℝ) - 1) ^ 2) * (v ⬝ᵥ v) + (2 * (t : ℝ) - 1) ^ 2 := hd
    rw [hd']
    constructor
    · intro h
      have h0 : (1 - (2 * (t : ℝ) - 1) ^ 2) * (v ⬝ᵥ v - 1) = 0 := by linarith
      rcases mul_eq_zero.1 h0 with h' | h'
      · have h1 : (t : ℝ) * ((t : ℝ) - 1) = 0 := by nlinarith
        rcases mul_eq_zero.1 h1 with h'' | h''
        · exact Or.inl (Subtype.ext h'')
        · exact Or.inr (Or.inl (Subtype.ext (sub_eq_zero.1 h'')))
      · exact Or.inr (Or.inr (by linarith))
    · rintro (rfl | rfl | h)
      · norm_num
      · norm_num
      · rw [h]
        ring

/-- A structure map of `MTSO_n` is injective away from the base point: it embeds the reduced
suspension of `Z_N` in `Z_{N+1}`, as the Thom space of the sum of `Q_{N-n}` and a trivial line
over the oriented planes of `ℝ^N`. -/
theorem eq_of_structMapSO_eq {t t' : I} {z z' : (madsenTillmannSpecialOrthogonal n).space k}
    (h : (madsenTillmannSpecialOrthogonal n).structMap k (t, z) =
      (madsenTillmannSpecialOrthogonal n).structMap k (t', z'))
    (hb : (madsenTillmannSpecialOrthogonal n).structMap k (t, z) ≠
      (madsenTillmannSpecialOrthogonal n).base (k + 1)) : t = t' ∧ z = z' :=
  eq_of_structFun_eq _ h hb

/-- Over the interior of the suspension coordinate a structure map of `MTSO_n` is injective on
the points of `Z_N` other than the base point. -/
theorem structMapSO_injOn {t : I} (h0 : t ≠ 0) (h1 : t ≠ 1) :
    Set.InjOn (fun z => (madsenTillmannSpecialOrthogonal n).structMap k (t, z))
      {z | z ≠ (madsenTillmannSpecialOrthogonal n).base k} := fun z hz _ _ h =>
  (eq_of_structMapSO_eq h fun hb =>
    ((structMapSO_eq_base_iff t z).1 hb).elim h0 fun h' => h'.elim h1 hz).2

end StructureMaps

/-! ### Topology and the spectrum -/

section Spectrum

/-- The entries of an orthonormal frame lie between `-1` and `1`. -/
theorem frame_entry_mem_Icc {ι : Type} [Fintype ι] {m : ℕ} (A : Matrix ι (Fin m) ℝ)
    (hA : Aᵀ * A = 1) (i : ι) (j : Fin m) : A i j ∈ Set.Icc (-1 : ℝ) 1 := by
  have h1 : ∑ i', A i' j * A i' j = 1 := by
    have := congrFun (congrFun hA j) j
    simpa [Matrix.mul_apply] using this
  have h2 : A i j * A i j ≤ ∑ i', A i' j * A i' j :=
    Finset.single_le_sum (f := fun i' => A i' j * A i' j) (fun i' _ => mul_self_nonneg _)
      (Finset.mem_univ i)
  exact abs_le.1 (abs_le_one_iff_mul_self_le_one.2 (h2.trans h1.le))

/-- The coordinates of a vector of length at most one lie between `-1` and `1`. -/
theorem vec_entry_mem_Icc {ι : Type} [Fintype ι] (v : ι → ℝ) (hv : v ⬝ᵥ v ≤ 1) (i : ι) :
    v i ∈ Set.Icc (-1 : ℝ) 1 := by
  have h2 : v i * v i ≤ ∑ i', v i' * v i' :=
    Finset.single_le_sum (f := fun i' => v i' * v i') (fun i' _ => mul_self_nonneg _)
      (Finset.mem_univ i)
  exact abs_le.1 (abs_le_one_iff_mul_self_le_one.2 (h2.trans hv))

/-- The unit disc bundle of the complement bundle over the Stiefel manifold of orthonormal frames
of `m` vectors of `ℝ^k` is compact. -/
theorem compactSpace_disc (m k : ℕ) : CompactSpace (Disc Unit true k 0 m) := by
  have hK : IsCompact ((Set.univ : Set Unit) ×ˢ
      ((Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Set.Icc (-1 : ℝ) 1 :
          Set (Matrix (Fin k ⊕ Fin 0) (Fin m) ℝ)) ×ˢ
        (Set.pi Set.univ fun _ => Set.Icc (-1 : ℝ) 1 : Set (Fin k ⊕ Fin 0 → ℝ)))) :=
    isCompact_univ.prod ((isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc).prod
      (isCompact_univ_pi fun _ => isCompact_Icc))
  have hS : IsClosed {x : Unit × Matrix (Fin k ⊕ Fin 0) (Fin m) ℝ × (Fin k ⊕ Fin 0 → ℝ) |
      x.2.1ᵀ * x.2.1 = 1 ∧ (true = true → x.2.1ᵀ *ᵥ x.2.2 = 0) ∧ x.2.2 ⬝ᵥ x.2.2 ≤ 1} := by
    have e : {x : Unit × Matrix (Fin k ⊕ Fin 0) (Fin m) ℝ × (Fin k ⊕ Fin 0 → ℝ) |
        x.2.1ᵀ * x.2.1 = 1 ∧ (true = true → x.2.1ᵀ *ᵥ x.2.2 = 0) ∧ x.2.2 ⬝ᵥ x.2.2 ≤ 1} =
        {x | x.2.1ᵀ * x.2.1 = (1 : Matrix (Fin m) (Fin m) ℝ)} ∩
          ({x | x.2.1ᵀ *ᵥ x.2.2 = 0} ∩ {x | x.2.2 ⬝ᵥ x.2.2 ≤ 1}) := by
      ext x
      simp
    rw [e]
    exact (isClosed_eq ((continuous_snd.fst.matrix_transpose).matrix_mul continuous_snd.fst)
      continuous_const).inter ((isClosed_eq ((continuous_snd.fst.matrix_transpose).matrix_mulVec
        continuous_snd.snd) continuous_const).inter
          (isClosed_le (Continuous.dotProduct continuous_snd.snd continuous_snd.snd)
            continuous_const))
  exact isCompact_iff_compactSpace.1 (hK.of_isClosed_subset hS fun x hx =>
    ⟨Set.mem_univ _, fun i _ j _ => frame_entry_mem_Icc x.2.1 hx.1 i j,
      fun i _ => vec_entry_mem_Icc x.2.2 hx.2.2 i⟩)


/-- The spaces of `MTSO_n` are compact. -/
theorem compactSpace_spaceSO (n k : ℕ) :
    CompactSpace ((madsenTillmannSpecialOrthogonal n).space k) := by
  have := compactSpace_disc n k
  exact Quotient.compactSpace

/-- The spectrum `MTSO_0` is the sphere spectrum in the homotopy category of spectra: there is
one oriented plane of dimension zero in `ℝ^N`, and the quotient bundle over it is `ℝ^N`. -/
theorem nonempty_iso_sphereSpectrumSO :
    Nonempty (toHomotopyCategory.obj (madsenTillmannSpecialOrthogonal 0) ≅
      toHomotopyCategory.obj sphereSpectrum.{0}) :=
  StiefelThom.nonempty_iso_sphereSpectrum _ true

/-- The homotopy groups of `MTSO_0` are the stable homotopy groups of spheres. -/
theorem nonempty_mulEquiv_homotopyGroupSO_zero (k : ℤ) :
    Nonempty ((madsenTillmannSpecialOrthogonal 0).homotopyGroup k ≃*
      sphereSpectrum.{0}.homotopyGroup k) :=
  nonempty_iso_sphereSpectrumSO.map fun e => homotopyGroupMulEquivOfIso e k

/-- The group `π_0` of `MTSO_0` is not trivial: the structure maps carry the fundamental class of
one Thom space to that of the next, and do not collapse it. -/
theorem nontrivial_homotopyGroupSO_zero :
    Nontrivial ((madsenTillmannSpecialOrthogonal 0).homotopyGroup 0) := by
  have : MulAction.IsPretransitive (specialOrthogonalGroup (Fin 0) ℝ) Unit :=
    ⟨fun _ _ => ⟨1, Subsingleton.elim _ _⟩⟩
  exact (thomFundamentalLoops (Submonoid.inclusion (specialUnitaryGroup_le_unitaryGroup :
    specialOrthogonalGroup (Fin 0) ℝ ≤ orthogonalGroup (Fin 0) ℝ)) () true).nontrivial_homotopyGroup

/-- The spectra `MTSO_n` for different `n` are not isomorphic as sequential spectra: the first
space that is not a point is the `n`-th one. -/
theorem not_nonempty_isoSO_of_lt {n n' : ℕ} (h : n < n') :
    ¬ Nonempty (madsenTillmannSpecialOrthogonal n ≅ madsenTillmannSpecialOrthogonal n') := by
  rintro ⟨f⟩
  have hs := subsingleton_spaceSO_of_lt h
  have h1 : Hom.app f.hom n (stdPointSO n) =
      Hom.app f.hom n ((madsenTillmannSpecialOrthogonal n).base n) :=
    Subsingleton.elim _ _
  have h3 : ∀ x, Hom.app f.inv n (Hom.app f.hom n x) = x := fun x =>
    congrArg (fun g : madsenTillmannSpecialOrthogonal n ⟶ madsenTillmannSpecialOrthogonal n =>
      Hom.app g n x) f.hom_inv_id
  have h2 := congrArg (Hom.app f.inv n) h1
  rw [h3, h3] at h2
  exact stdPointSO_ne_base n h2

end Spectrum

end MadsenTillmannSOSanity
