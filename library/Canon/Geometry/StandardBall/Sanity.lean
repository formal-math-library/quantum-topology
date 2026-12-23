/-
Tests for the standard ball `[-1, 1]³` and its orientation.
-/
import Canon.Geometry.StandardBall
import Canon.Skein.TameBalls
import Canon.Topology.Knot.ColoredJones.KauffmanBracket
import Mathlib.Analysis.Convex.Basic
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Tests for `orientedStandardBall`

* The ball: membership by coordinates; it is the order interval from `(-1, -1, -1)` to
  `(1, 1, 1)` and the closed unit ball of the maximum norm; corners and the centre lie in it and
  `(2, 0, 0)` does not; it is compact and convex, its interior is the open cube, its volume is
  `8`.
* The orientation: it is the orientation of the basis `(1, 0, 0)`, `(0, 1, 0)`, `(0, 0, 1)`; a
  basis is positive exactly when the determinant of its vectors is positive; cyclic permutations
  of the three vectors are positive, exchanging two of them is not; the right-hand rule with the
  cross product; the orientation is not its own opposite.
* Symmetries: the quarter turn about the third axis preserves the ball and its orientation; the
  reflection in the plane of the first two axes preserves the ball and reverses the orientation.
* The same cube and orientation in the coordinates `ℝ × ℝ × ℝ`: `SkeinCube` and
  `Canon.Skein.StandardBall.orientation`.
-/

namespace OrientedStandardBallSanity

open Matrix

/-! ### The ball -/

/-- A point lies in the ball exactly when each of its coordinates has absolute value at most
`1`. -/
theorem mem_ball_iff (p : Fin 3 → ℝ) : p ∈ orientedStandardBall.1 ↔ ∀ i, |p i| ≤ 1 := by
  simp [orientedStandardBall, abs_le, Pi.le_def, forall_and]

/-- The ball is the interval from `(-1, -1, -1)` to `(1, 1, 1)` for the coordinatewise order. -/
theorem ball_eq_Icc : orientedStandardBall.1 = Set.Icc (-1) 1 := by
  rw [← Set.pi_univ_Icc]
  rfl

/-- The ball is the closed unit ball of `ℝ³` for the maximum norm. -/
theorem ball_eq_closedBall : orientedStandardBall.1 = Metric.closedBall (0 : Fin 3 → ℝ) 1 := by
  ext p
  rw [mem_ball_iff, mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  simp [Real.norm_eq_abs]

/-- The centre and the corner `(1, -1, 1)` lie in the ball. -/
theorem zero_and_corner_mem :
    (0 : Fin 3 → ℝ) ∈ orientedStandardBall.1 ∧ ![1, -1, 1] ∈ orientedStandardBall.1 := by
  constructor
  · rw [mem_ball_iff]
    intro i
    simp
  · rw [mem_ball_iff]
    intro i
    fin_cases i <;> simp

/-- Non-example. The points `(2, 0, 0)` and `(1, 1, 3 / 2)` do not lie in the ball. -/
theorem notMem_ball :
    ![2, 0, 0] ∉ orientedStandardBall.1 ∧ ![1, 1, 3 / 2] ∉ orientedStandardBall.1 := by
  constructor
  · rw [mem_ball_iff]
    intro h
    have := h 0
    norm_num at this
  · rw [mem_ball_iff]
    intro h
    have := h 2
    rw [show (![1, 1, 3 / 2] : Fin 3 → ℝ) 2 = 3 / 2 from rfl, abs_of_pos (by norm_num)] at this
    norm_num at this

/-- The ball is compact. -/
theorem isCompact_ball : IsCompact orientedStandardBall.1 :=
  isCompact_univ_pi fun _ => isCompact_Icc

/-- The ball is convex. -/
theorem convex_ball : Convex ℝ orientedStandardBall.1 :=
  convex_pi fun _ _ => convex_Icc _ _

/-- The interior of the ball is the open cube. -/
theorem interior_ball :
    interior orientedStandardBall.1 = Set.univ.pi fun _ : Fin 3 => Set.Ioo (-1 : ℝ) 1 := by
  rw [orientedStandardBall, interior_pi_set Set.finite_univ]
  simp [interior_Icc]

/-- The volume of the ball is `8`. -/
theorem volume_ball : MeasureTheory.volume orientedStandardBall.1 = 8 := by
  rw [ball_eq_Icc, Real.volume_Icc_pi]
  simp only [Pi.one_apply, Pi.neg_apply, sub_neg_eq_add, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  norm_num

/-! ### The orientation -/

/-- The orientation is the one of the basis `v₁ = (1, 0, 0)`, `v₂ = (0, 1, 0)`,
`v₃ = (0, 0, 1)`. -/
theorem exists_basis_orientation :
    ∃ b : Module.Basis (Fin 3) ℝ (Fin 3 → ℝ),
      ⇑b = ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] ∧ b.orientation = orientedStandardBall.2 := by
  refine ⟨Pi.basisFun ℝ (Fin 3), ?_, rfl⟩
  funext i j
  fin_cases i <;> fin_cases j <;> simp [Pi.basisFun_apply]

/-- A basis of `ℝ³` is positive for the orientation exactly when the matrix whose rows are its
three vectors has positive determinant. -/
theorem orientation_eq_iff_det_pos (b : Module.Basis (Fin 3) ℝ (Fin 3 → ℝ)) :
    b.orientation = orientedStandardBall.2 ↔ 0 < (Matrix.of fun i j => b i j).det := by
  rw [orientedStandardBall, eq_comm, Module.Basis.orientation_eq_iff_det_pos,
    Pi.basisFun_det_apply]

/-- A basis of `ℝ³` is negative for the orientation exactly when the matrix whose rows are its
three vectors has negative determinant. -/
theorem orientation_eq_neg_iff_det_neg (b : Module.Basis (Fin 3) ℝ (Fin 3 → ℝ)) :
    b.orientation = -orientedStandardBall.2 ↔ (Matrix.of fun i j => b i j).det < 0 := by
  have h0 : (Matrix.of fun i j => b i j).det ≠ 0 := by
    have := (Pi.basisFun ℝ (Fin 3)).isUnit_det b
    rw [Pi.basisFun_det_apply] at this
    exact this.ne_zero
  have h1 := orientation_eq_iff_det_pos b
  have h2 : b.orientation ≠ orientedStandardBall.2 ↔ b.orientation = -orientedStandardBall.2 :=
    (Pi.basisFun ℝ (Fin 3)).orientation_ne_iff_eq_neg b.orientation
  rw [← h2, Ne, h1, not_lt]
  exact ⟨fun h => lt_of_le_of_ne h h0, le_of_lt⟩

/-- The orientation is not its own opposite. -/
theorem orientation_ne_neg : orientedStandardBall.2 ≠ -orientedStandardBall.2 :=
  Module.Ray.ne_neg_self _

/-- Value. The cyclic permutation `(v₂, v₃, v₁)` of the three vectors is a positive basis. -/
theorem orientation_of_cyclic (b : Module.Basis (Fin 3) ℝ (Fin 3 → ℝ))
    (hb : ⇑b = ![![0, 1, 0], ![0, 0, 1], ![1, 0, 0]]) :
    b.orientation = orientedStandardBall.2 := by
  rw [orientation_eq_iff_det_pos, hb]
  simp [Matrix.det_fin_three]

/-- Non-example. The basis `(v₂, v₁, v₃)`, with the first two vectors exchanged, is negative. -/
theorem orientation_of_swap (b : Module.Basis (Fin 3) ℝ (Fin 3 → ℝ))
    (hb : ⇑b = ![![0, 1, 0], ![1, 0, 0], ![0, 0, 1]]) :
    b.orientation = -orientedStandardBall.2 := by
  rw [orientation_eq_neg_iff_det_neg, hb]
  simp [Matrix.det_fin_three]

/-- Value. The third vector is the cross product of the first two: `v₁ × v₂ = v₃`. -/
theorem cross_v₁_v₂ : (![1, 0, 0] : Fin 3 → ℝ) ⨯₃ ![0, 1, 0] = ![0, 0, 1] := by
  simp [cross_apply]

/-- The right-hand rule: a basis of the form `(u, w, u × w)` is positive. -/
theorem orientation_of_cross (u w : Fin 3 → ℝ) (b : Module.Basis (Fin 3) ℝ (Fin 3 → ℝ))
    (hb : ⇑b = ![u, w, u ⨯₃ w]) : b.orientation = orientedStandardBall.2 := by
  rw [orientation_eq_iff_det_pos, hb]
  have hne : u ⨯₃ w ≠ 0 := by
    have := b.ne_zero 2
    rwa [hb] at this
  have hdet : (Matrix.of fun i j => (![u, w, u ⨯₃ w] : Fin 3 → Fin 3 → ℝ) i j).det =
      (u ⨯₃ w) ⬝ᵥ (u ⨯₃ w) := by
    rw [← triple_product_permutation, ← triple_product_permutation, triple_product_eq_det]
    rfl
  rw [hdet]
  have hnn : 0 ≤ (u ⨯₃ w) ⬝ᵥ (u ⨯₃ w) := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  exact lt_of_le_of_ne hnn fun h => hne (dotProduct_self_eq_zero.mp h.symm)

/-! ### Symmetries -/

/-- The quarter turn about the third axis, `(x, y, z) ↦ (-y, x, z)`. -/
def quarterTurn : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun p := ![-p 1, p 0, p 2]
  invFun p := ![p 1, -p 0, p 2]
  map_add' p q := by
    ext i
    fin_cases i <;> simp [add_comm]
  map_smul' c p := by
    ext i
    fin_cases i <;> simp
  left_inv p := by
    ext i
    fin_cases i <;> simp
  right_inv p := by
    ext i
    fin_cases i <;> simp

/-- The reflection in the plane of the first two axes, `(x, y, z) ↦ (x, y, -z)`. -/
def mirror : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun p := ![p 0, p 1, -p 2]
  invFun p := ![p 0, p 1, -p 2]
  map_add' p q := by
    ext i
    fin_cases i <;> simp [add_comm]
  map_smul' c p := by
    ext i
    fin_cases i <;> simp
  left_inv p := by
    ext i
    fin_cases i <;> simp
  right_inv p := by
    ext i
    fin_cases i <;> simp

/-- The quarter turn about the third axis carries the ball onto itself. -/
theorem quarterTurn_image_ball :
    quarterTurn '' orientedStandardBall.1 = orientedStandardBall.1 := by
  rw [LinearEquiv.image_eq_preimage_symm]
  ext p
  simp only [Set.mem_preimage, mem_ball_iff]
  constructor
  · intro h i
    fin_cases i
    · simpa [quarterTurn] using h 1
    · simpa [quarterTurn] using h 0
    · simpa [quarterTurn] using h 2
  · intro h i
    fin_cases i
    · simpa [quarterTurn] using h 1
    · simpa [quarterTurn] using h 0
    · simpa [quarterTurn] using h 2

/-- The quarter turn about the third axis preserves the orientation. -/
theorem map_quarterTurn_orientation :
    Orientation.map (Fin 3) quarterTurn orientedStandardBall.2 = orientedStandardBall.2 := by
  have h : Orientation.map (Fin 3) quarterTurn orientedStandardBall.2 =
      ((Pi.basisFun ℝ (Fin 3)).map quarterTurn).orientation :=
    (Module.Basis.orientation_map _ _).symm
  rw [h, orientation_eq_iff_det_pos]
  simp [Matrix.det_fin_three, quarterTurn, Pi.single_apply]

/-- The reflection in the plane of the first two axes carries the ball onto itself. -/
theorem mirror_image_ball : mirror '' orientedStandardBall.1 = orientedStandardBall.1 := by
  rw [LinearEquiv.image_eq_preimage_symm]
  ext p
  simp only [Set.mem_preimage, mem_ball_iff]
  constructor
  · intro h i
    fin_cases i
    · simpa [mirror] using h 0
    · simpa [mirror] using h 1
    · simpa [mirror] using h 2
  · intro h i
    fin_cases i
    · simpa [mirror] using h 0
    · simpa [mirror] using h 1
    · simpa [mirror] using h 2

/-- Non-example. The reflection in the plane of the first two axes reverses the orientation:
the mirror image of the standard ball carries the opposite orientation. -/
theorem map_mirror_orientation :
    Orientation.map (Fin 3) mirror orientedStandardBall.2 = -orientedStandardBall.2 := by
  have h : Orientation.map (Fin 3) mirror orientedStandardBall.2 =
      ((Pi.basisFun ℝ (Fin 3)).map mirror).orientation :=
    (Module.Basis.orientation_map _ _).symm
  rw [h, orientation_eq_neg_iff_det_neg]
  simp [Matrix.det_fin_three, mirror, Pi.single_apply]

/-! ### The cube and the orientation in the coordinates `ℝ × ℝ × ℝ` -/

/-- The three coordinates of a point of `ℝ³`. -/
def toProd : (Fin 3 → ℝ) ≃ₗ[ℝ] ℝ × ℝ × ℝ where
  toFun p := (p 0, p 1, p 2)
  invFun q := ![q.1, q.2.1, q.2.2]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv p := by
    ext i
    fin_cases i <;> rfl
  right_inv _ := rfl

/-- In the coordinates `ℝ × ℝ × ℝ` the ball is the cube underlying `SkeinCube`. -/
theorem toProd_image_ball :
    toProd '' orientedStandardBall.1 = Subtype.val '' (Set.univ : Set SkeinCube) := by
  rw [LinearEquiv.image_eq_preimage_symm, Set.image_univ, Subtype.range_coe]
  ext q
  simp only [Set.mem_preimage, mem_ball_iff, Set.mem_Icc, Prod.le_def]
  constructor
  · intro h
    have h0 := abs_le.mp (h 0)
    have h1 := abs_le.mp (h 1)
    have h2 := abs_le.mp (h 2)
    exact ⟨⟨h0.1, h1.1, h2.1⟩, h0.2, h1.2, h2.2⟩
  · rintro ⟨⟨a0, a1, a2⟩, b0, b1, b2⟩ i
    fin_cases i
    · exact abs_le.mpr ⟨a0, b0⟩
    · exact abs_le.mpr ⟨a1, b1⟩
    · exact abs_le.mpr ⟨a2, b2⟩

/-- In the coordinates `ℝ × ℝ × ℝ` the orientation is `Canon.Skein.StandardBall.orientation`. -/
theorem map_toProd_orientation :
    Orientation.map (Fin 3) toProd orientedStandardBall.2 =
      Canon.Skein.StandardBall.orientation := by
  have h : Orientation.map (Fin 3) toProd orientedStandardBall.2 =
      ((Pi.basisFun ℝ (Fin 3)).map toProd).orientation :=
    (Module.Basis.orientation_map _ _).symm
  rw [h, Canon.Skein.StandardBall.orientation]
  congr 1

end OrientedStandardBallSanity
