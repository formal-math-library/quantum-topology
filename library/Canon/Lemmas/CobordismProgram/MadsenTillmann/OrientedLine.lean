import Canon.Topology.UniversalOrientedBundle
import Mathlib.Topology.Separation.Hausdorff

/-!
# The positive unit vector of an oriented line of `ℝ^∞`

An oriented line of `ℝ^∞` contains exactly one vector of length one that is a positive basis of
it. Reading off this vector identifies the space of oriented lines with a set of sequences and is
continuous coordinate by coordinate, so that the space of oriented lines is Hausdorff.

## Main results

* `CobordismProgram.OrientedLine.unitVector`: the positive unit vector.
* `CobordismProgram.OrientedLine.unitVector_span`: for the line of a unit vector of `ℝ^q`, with
  that vector as positive basis, it is that vector.
* `CobordismProgram.OrientedLine.continuous_unitVector_apply`,
  `CobordismProgram.OrientedLine.unitVector_injective`: continuity and injectivity.
-/

open Module

namespace CobordismProgram.OrientedLine

/-- The sum of the squares of the coordinates of a sequence. -/
noncomputable def sqLength (w : ℕ →₀ ℝ) : ℝ :=
  w.sum fun _ x => x ^ 2

/-- The square length of a vector of `ℝ^q` read in `ℝ^∞`. -/
theorem sqLength_finiteCoordinates {q : ℕ} (u : EuclideanSpace ℝ (Fin q)) :
    sqLength (TopCat.finiteCoordinates q u) = ‖u‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, sqLength]
  refine (Finsupp.sum_mapDomain_index_inj Fin.val_injective
    (h := fun (_ : ℕ) (x : ℝ) => x ^ 2)).trans ?_
  rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
  rfl

/-- Scaling a sequence scales its square length by the square. -/
theorem sqLength_smul (c : ℝ) (w : ℕ →₀ ℝ) : sqLength (c • w) = c ^ 2 * sqLength w := by
  rw [sqLength, Finsupp.sum_smul_index (fun _ => by simp), sqLength, Finsupp.sum, Finsupp.sum,
    Finset.mul_sum]
  simp [mul_pow]

/-- A sequence that is not zero has positive square length. -/
theorem sqLength_pos {w : ℕ →₀ ℝ} (hw : w ≠ 0) : 0 < sqLength w :=
  Finset.sum_pos (fun _ hi => sq_pos_of_ne_zero (Finsupp.mem_support_iff.1 hi))
    (Finsupp.support_nonempty_iff.2 hw)

/-- A positive basis of an oriented line that has length one. -/
def IsPositiveUnit (ℓ : TopCat.infiniteOrientedGrassmannian 1) (w : ℕ →₀ ℝ) : Prop :=
  ∃ b : Basis (Fin 1) ℝ ℓ.1.1,
    b.orientation (M := ℓ.1.1) = ℓ.2.1 ∧ (b 0 : ℕ →₀ ℝ) = w ∧ sqLength w = 1

/-- Every oriented line has a positive basis of length one. -/
theorem exists_isPositiveUnit (ℓ : TopCat.infiniteOrientedGrassmannian 1) :
    ∃ w, IsPositiveUnit ℓ w := by
  obtain ⟨b, hb⟩ := ℓ.2.2
  have hne : (b 0 : ℕ →₀ ℝ) ≠ 0 := fun e => b.ne_zero 0 (Subtype.ext e)
  let c : ℝ := (√(sqLength (b 0 : ℕ →₀ ℝ)))⁻¹
  have hc : 0 < c := inv_pos.2 (Real.sqrt_pos.2 (sqLength_pos hne))
  refine ⟨c • (b 0 : ℕ →₀ ℝ), b.unitsSMul fun _ => Units.mk0 c hc.ne', ?_, ?_, ?_⟩
  · rw [← hb]
    refine ((Basis.orientation_eq_iff_det_pos _ _).2 ?_).symm
    rw [Basis.det_apply, Matrix.det_fin_one, Basis.toMatrix_apply, Basis.unitsSMul_apply,
      Units.smul_def, map_smul, Units.val_mk0]
    simpa using hc
  · rw [Basis.unitsSMul_apply]
    rfl
  · rw [sqLength_smul, inv_pow, Real.sq_sqrt (sqLength_pos hne).le,
      inv_mul_cancel₀ (sqLength_pos hne).ne']

/-- Two bases of a line with one orientation differ by a positive factor. -/
theorem repr_pos_of_orientation_eq {V : Type*} [AddCommGroup V] [Module ℝ V] (W : Submodule ℝ V)
    (b b' : Basis (Fin 1) ℝ W) (h : b.orientation (M := W) = b'.orientation (M := W)) :
    0 < b.repr (b' 0) 0 := by
  rw [Basis.orientation_eq_iff_det_pos] at h
  rwa [Basis.det_apply, Matrix.det_fin_one, Basis.toMatrix_apply] at h

/-- Two bases of length one of a line with one orientation are equal. -/
theorem eq_of_orientation_eq (W : Submodule ℝ (ℕ →₀ ℝ)) (b b' : Basis (Fin 1) ℝ W)
    (h : b.orientation (M := W) = b'.orientation (M := W)) (h1 : sqLength (b 0 : ℕ →₀ ℝ) = 1)
    (h1' : sqLength (b' 0 : ℕ →₀ ℝ) = 1) : (b 0 : ℕ →₀ ℝ) = b' 0 := by
  have hpos := repr_pos_of_orientation_eq W b b' h
  have hw : b' 0 = b.repr (b' 0) 0 • b 0 := by
    conv_lhs => rw [← b.sum_repr (b' 0)]
    simp
  have hw' : (b' 0 : ℕ →₀ ℝ) = b.repr (b' 0) 0 • (b 0 : ℕ →₀ ℝ) := congrArg Subtype.val hw
  rw [hw', sqLength_smul, h1, mul_one] at h1'
  rw [hw', (pow_eq_one_iff_of_nonneg hpos.le two_ne_zero).1 h1', one_smul]

/-- An oriented line has only one positive basis of length one. -/
theorem IsPositiveUnit.eq {ℓ : TopCat.infiniteOrientedGrassmannian 1} {w w' : ℕ →₀ ℝ}
    (h : IsPositiveUnit ℓ w) (h' : IsPositiveUnit ℓ w') : w = w' :=
  match ℓ, h, h' with
  | ⟨W, _⟩, ⟨b, hb, h0, h1⟩, ⟨b', hb', h0', h1'⟩ =>
    h0.symm.trans ((eq_of_orientation_eq W.1 b b' (hb.trans hb'.symm)
      ((congrArg sqLength h0).trans h1) ((congrArg sqLength h0').trans h1')).trans h0')

/-- The positive unit vector of an oriented line. -/
noncomputable def unitVector (ℓ : TopCat.infiniteOrientedGrassmannian 1) : ℕ →₀ ℝ :=
  (exists_isPositiveUnit ℓ).choose

/-- The positive unit vector is a positive basis of length one. -/
theorem isPositiveUnit_unitVector (ℓ : TopCat.infiniteOrientedGrassmannian 1) :
    IsPositiveUnit ℓ (unitVector ℓ) :=
  (exists_isPositiveUnit ℓ).choose_spec

/-- The positive unit vector of the line of a unit vector of `ℝ^q` oriented by it is that
vector. -/
theorem unitVector_span {q : ℕ}
    (v : {v : Fin 1 → EuclideanSpace ℝ (Fin q) // Orthonormal ℝ v}) :
    unitVector (TopCat.infiniteOrientedGrassmannianSpan v) =
      TopCat.finiteCoordinates q (v.1 0) := by
  refine (isPositiveUnit_unitVector _).eq ⟨_, rfl, congrArg Subtype.val (Basis.span_apply _ 0), ?_⟩
  rw [sqLength_finiteCoordinates, v.2.1 0, one_pow]

/-- The positive unit vector spans the line. -/
theorem span_unitVector (ℓ : TopCat.infiniteOrientedGrassmannian 1) :
    Submodule.span ℝ {unitVector ℓ} = ℓ.1.1 := by
  obtain ⟨b, -, hb, -⟩ := isPositiveUnit_unitVector ℓ
  have h := congrArg (Submodule.map ℓ.1.1.subtype) b.span_eq
  rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp,
    Set.range_unique] at h
  rw [← hb]
  exact h

/-- An oriented line is determined by its positive unit vector. -/
theorem unitVector_injective : Function.Injective unitVector := by
  intro ℓ ℓ' h
  have hW : ℓ.1 = ℓ'.1 :=
    Subtype.ext ((span_unitVector ℓ).symm.trans ((congrArg (fun w => Submodule.span ℝ {w}) h).trans
      (span_unitVector ℓ')))
  have hu := isPositiveUnit_unitVector ℓ
  have hu' := isPositiveUnit_unitVector ℓ'
  rw [← h] at hu'
  obtain ⟨W, o⟩ := ℓ
  obtain ⟨W', o'⟩ := ℓ'
  dsimp only at hW
  subst hW
  obtain ⟨b, hb, h0, -⟩ := hu
  obtain ⟨b', hb', h0', -⟩ := hu'
  have e : b = b' := Basis.eq_of_apply_eq fun i => by
    rw [Subsingleton.elim i 0]
    exact Subtype.ext (h0.trans h0'.symm)
  exact congrArg (Sigma.mk W) (Subtype.ext (hb.symm.trans ((congrArg _ e).trans hb')))

/-- Each coordinate of the positive unit vector is continuous in the oriented line. -/
theorem continuous_unitVector_apply (i : ℕ) :
    Continuous fun ℓ : TopCat.infiniteOrientedGrassmannian 1 => unitVector ℓ i := by
  refine continuous_iSup_dom.2 fun q => continuous_coinduced_dom.2 ?_
  have e : (fun ℓ : TopCat.infiniteOrientedGrassmannian 1 => unitVector ℓ i) ∘
      TopCat.infiniteOrientedGrassmannianSpan (n := 1) (q := q) =
        fun v => if h : i < q then v.1 0 ⟨i, h⟩ else 0 := by
    funext v
    exact (congrArg (fun w : ℕ →₀ ℝ => w i) (unitVector_span v)).trans
      (TopCat.finiteCoordinates_apply q (v.1 0) i)
  rw [e]
  split_ifs with h
  · exact (PiLp.continuous_apply 2 _ _).comp ((continuous_apply 0).comp continuous_subtype_val)
  · exact continuous_const

/-- The space of oriented lines is Hausdorff. -/
theorem t2Space : T2Space (TopCat.infiniteOrientedGrassmannian 1) :=
  T2Space.of_injective_continuous
    (f := fun ℓ i => unitVector ℓ i)
    (fun _ _ h => unitVector_injective (DFunLike.coe_injective h))
    (continuous_pi continuous_unitVector_apply)

end CobordismProgram.OrientedLine
