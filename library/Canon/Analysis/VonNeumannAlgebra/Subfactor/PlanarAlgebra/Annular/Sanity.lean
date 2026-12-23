import Canon.Analysis.VonNeumannAlgebra.Subfactor.PimsnerPopa.Widening.FurtherChecks
import Canon.Analysis.VonNeumannAlgebra.Subfactor.PlanarAlgebra.Annular
import Canon.Analysis.VonNeumannAlgebra.Subfactor.TowerLimit.Widening.ExampleIndexTwoTower
import Canon.Lemmas.Planar.MarkOrder

/-!
# Tests for intermediate towers and for the rotation

The projections of an intermediate tower dominate the Jones projections, and the tower is determined
by its first algebra. Every Jones tower of `N ≤ M` has the intermediate towers of `P = N` and
`P = M`; in the tower of index two these are different.

Jones's rotation joins the first inner point to the third outer one and, with six or more points on
each disc, not the first outer point to the third inner one.
-/

noncomputable section

namespace VonNeumannAlgebra.JonesTower

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} (T : JonesTower N M)

/-- The algebras of a Jones tower increase. -/
theorem alg_le_alg_succ (k : ℕ) : T.alg k ≤ T.alg (k + 1) := by
  cases k with
  | zero => rw [T.alg_zero, T.alg_one]; exact T.le
  | succ k =>
    intro x hx
    rw [← SetLike.mem_coe, T.coe_alg_add_two]
    exact Set.subset_centralizer_centralizer (Set.mem_insert_of_mem _ hx)

/-- The Jones tower from its `k`-th step on. -/
def drop (k : ℕ) : JonesTower (T.alg k) (T.alg (k + 1)) where
  alg j := T.alg (k + j)
  jonesProj j := T.jonesProj (k + j)
  traceVec := T.traceVec
  alg_zero := rfl
  alg_one := rfl
  le := T.alg_le_alg_succ k
  isTypeIIOne_alg _ := T.isTypeIIOne_alg _
  isTraceVector _ := T.isTraceVector _
  isStarProjection_jonesProj _ := T.isStarProjection_jonesProj _
  jonesProj_ne_zero _ := T.jonesProj_ne_zero _
  jonesProj_comm _ := T.jonesProj_comm _
  jonesProj_mul_jonesProj _ := T.jonesProj_mul_jonesProj _
  coe_alg_add_two _ := T.coe_alg_add_two _

namespace IntermediateTower

variable {T} (S S' : IntermediateTower T)

/-- The projections dominate the Jones projections: `p e = e`. -/
theorem proj_mul_jonesProj (j : ℕ) : S.proj j * T.jonesProj j = T.jonesProj j := by
  have h := congrArg star (S.jonesProj_mul_proj j)
  rwa [star_mul, (S.isStarProjection_proj j).isSelfAdjoint.star_eq,
    (T.isStarProjection_jonesProj j).isSelfAdjoint.star_eq] at h

/-- The projections are not zero. -/
theorem proj_ne_zero (j : ℕ) : S.proj j ≠ 0 := fun h =>
  T.jonesProj_ne_zero j <| by rw [← S.proj_mul_jonesProj j, h, zero_mul]

/-- The projection is determined by the algebra. -/
theorem proj_eq_of_alg_eq {j : ℕ} (h : S.alg j = S'.alg j) : S.proj j = S'.proj j := by
  rw [← sub_eq_zero]
  refine FurtherChecks.eq_zero_of_mul_mul_jonesProj_eq_zero (T.drop j) fun x hx => ?_
  obtain ⟨y, hy, hyv, hyp⟩ := S.proj_mul_proj j x hx
  obtain ⟨y', hy', hyv', hyp'⟩ := S'.proj_mul_proj j x hx
  have hyy : y = y' := by
    rw [← sub_eq_zero]
    refine (T.isTraceVector (j + 1)).eq_zero_of_apply_eq_zero _
      (sub_mem (S.alg_le j hy) (S'.alg_le j hy')) ?_
    rw [sub_apply, hyv, hyv', sub_eq_zero, h]
  have e : S.proj j * x * T.jonesProj j = y * T.jonesProj j := by
    rw [← S.proj_mul_jonesProj j, ← mul_assoc, hyp, mul_assoc]
  have e' : S'.proj j * x * T.jonesProj j = y' * T.jonesProj j := by
    rw [← S'.proj_mul_jonesProj j, ← mul_assoc, hyp', mul_assoc]
  show (S.proj j - S'.proj j) * x * T.jonesProj (j + 0) = 0
  rw [add_zero, sub_mul, sub_mul, e, e', hyy, sub_self]

/-- **An intermediate tower is determined by its first algebra.** -/
theorem eq_of_alg_zero_eq (h : S.alg 0 = S'.alg 0) : S = S' := by
  have ha : ∀ j, S.alg j = S'.alg j := by
    intro j
    induction j with
    | zero => exact h
    | succ j ih =>
      refine SetLike.coe_injective ?_
      rw [S.coe_alg_succ, S'.coe_alg_succ, S.proj_eq_of_alg_eq S' ih]
  have hp := fun j => S.proj_eq_of_alg_eq S' (ha j)
  cases S
  cases S'
  congr
  · exact funext ha
  · exact funext hp

end IntermediateTower

/-- The intermediate towers of the two trivial subfactors: of `P = N` for even `r` and of `P = M`
for odd `r`. The projections alternate between the Jones projections and `1`. -/
def trivialIntermediateTower (r : ℕ) : IntermediateTower T where
  alg j := if Even (j + r) then T.alg j else T.alg (j + 1)
  proj j := if Even (j + r) then T.jonesProj j else 1
  le_alg j := by
    split_ifs
    exacts [le_rfl, T.alg_le_alg_succ j]
  alg_le j := by
    split_ifs
    exacts [T.alg_le_alg_succ j, le_rfl]
  isStarProjection_proj j := by
    split_ifs
    exacts [T.isStarProjection_jonesProj j, .one _]
  proj_mem j := by
    split_ifs
    · rw [← SetLike.mem_coe, T.coe_alg_add_two]
      exact Set.subset_centralizer_centralizer (Set.mem_insert _ _)
    · exact one_mem _
  jonesProj_mul_proj j := by
    split_ifs
    exacts [(T.isStarProjection_jonesProj j).isIdempotentElem.eq, mul_one _]
  isTypeIIOne_alg j := by
    split_ifs <;> exact T.isTypeIIOne_alg _
  proj_comm j x hx := by
    split_ifs at hx ⊢
    exacts [T.jonesProj_comm j x hx, by rw [mul_one, one_mul]]
  proj_mul_proj j x hx := by
    split_ifs
    · exact T.jonesProj_mul_jonesProj j x hx
    · refine ⟨x, hx, ?_, by rw [mul_one, mul_one, one_mul]⟩
      rw [eq_comm, Submodule.starProjection_eq_self_iff]
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨x, hx, rfl⟩)
  coe_alg_succ j := by
    by_cases h : Even (j + r)
    · rw [if_pos h, if_neg (by rw [add_right_comm, Nat.even_add_one]; exact not_not.2 h)]
      exact T.coe_alg_add_two j
    · rw [if_neg h, if_pos (by rw [add_right_comm, Nat.even_add_one]; exact h),
        Set.insert_eq_of_mem (one_mem (T.alg (j + 1)))]
      exact (T.alg (j + 1)).centralizer_centralizer.symm

/-- The tower of index two has two different intermediate towers. -/
theorem trivialIntermediateTower_ne :
    IndexTwoExample.indexTwoTower.trivialIntermediateTower 0 ≠
      IndexTwoExample.indexTwoTower.trivialIntermediateTower 1 := fun h =>
  IndexTwoExample.alg_zero_ne_alg_one (congrArg (fun S => S.alg 0) h)

end VonNeumannAlgebra.JonesTower

namespace PlanarAlgebra.PlanarTangle

open StarTensor

variable {A : PlanarTangle}

/-- A boundary point is joined to one boundary point of a disc only. -/
theorem Joins.unique {i j : Fin (A.diagram.n + 1)} {a b c : ℕ} (h : A.Joins i a j b)
    (h' : A.Joins i a j c) : b = c := by
  obtain ⟨s, e, h₁, h₂⟩ := h
  obtain ⟨s', e', h₁', h₂'⟩ := h'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj
    (A.diagram.ends.injOn (Set.mem_univ _) (Set.mem_univ _) (isMark_unique h₁ h₁'))
  obtain ⟨w, hw, -⟩ := h₂.2
  exact ((isMark_iff_rank hw).1 h₂).2.symm.trans ((isMark_iff_rank hw).1 h₂').2

/-- Jones's rotation joins the first inner point to the third outer one. -/
theorem IsRotation.joins_first (hA : A.IsRotation) (hk : 2 ≤ A.diagram.colour 0) :
    A.Joins 1 0 0 2 := by
  have h := hA.2.2.2.2 0 (by omega)
  rwa [zero_add, Nat.mod_eq_of_lt (by omega)] at h

/-- With six or more points on each disc Jones's rotation does not join the first outer point to the
third inner one, as its inverse does. -/
theorem IsRotation.not_joins_first_outer (hA : A.IsRotation) (hk : 3 ≤ A.diagram.colour 0) :
    ¬A.Joins 0 0 1 2 := by
  rintro ⟨s, e, h₁, h₂⟩
  have h := hA.2.2.2.2 2 (by omega)
  rw [Nat.mod_eq_of_lt (by omega)] at h
  exact absurd (Joins.unique ⟨s, !e, h₂, by rwa [Bool.not_not]⟩ h) (by norm_num)

end PlanarAlgebra.PlanarTangle

end
