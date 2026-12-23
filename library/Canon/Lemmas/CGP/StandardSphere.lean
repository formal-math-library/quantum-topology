/-
The decorated spheres `Ŝ_k` are standard spheres.
-/
import Canon.CGP.StandardSphere
import Canon.Lemmas.CGP.MarkedSphere
import Canon.Lemmas.QuantumGroup.TypicalDegree

/-!
# The spheres `Ŝ_k` as standard spheres

The decorated sphere `Ŝ_k` is the standard sphere `S²_U` of the sequence
`U = ((V_0, +), (σ^k, +), (V_0, -))`, and of the sequence `((V_0, +), (V_0, -))` for `k = 0`.  The
modules of these sequences have one degree only, so the sequence has no other standard sphere.

## Main results

* `CGP.DecoratedSurface.isStandardSphere_iff_eq_sphere`: the standard sphere of this sequence.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB QuantumGroup.UnrolledSl2

namespace CGP.DecoratedSurface

variable {r : ℕ}

/-- A marked point of the great circle with a given place and degree. -/
theorem sphereMark_eq {x x' : (ClosedOrientedManifold.sphere 2).carrier} (h : x = x')
    (hx : x.1 1 = 0) (hx' : x'.1 1 = 0) (ε : Bool) (V : WeightModuleB r)
    {d d' : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)} (hd : d = d') (hV : WeightModuleB.hasDegree r d V)
    (hV' : WeightModuleB.hasDegree r d' V) : sphereMark r x hx ε V d hV =
      sphereMark r x' hx' ε V d' hV' := by
  subst hd h
  rfl

/-- The places of two points are the ends of the upper half circle. -/
theorem point_two : (fun k : Fin 2 => IsStandardSphere.point 2 k) = ![leftPole, rightPole] := by
  funext k
  refine Subtype.ext ((IsStandardSphere.planeVector_eq _ _).trans ?_)
  fin_cases k
  · exact .trans (by norm_num) stereoVector_neg_one_zero
  · exact .trans (by norm_num [IsStandardSphere.scale]) stereoVector_one_zero

/-- The places of three points are the ends and the middle of the upper half circle. -/
theorem point_three :
    (fun k : Fin 3 => IsStandardSphere.point 3 k) = ![leftPole, topPole, rightPole] := by
  funext k
  refine Subtype.ext ((IsStandardSphere.planeVector_eq _ _).trans ?_)
  fin_cases k
  · exact .trans (by norm_num) stereoVector_neg_one_zero
  · exact .trans (by norm_num [IsStandardSphere.scale]) stereoVector_zero_zero
  · exact .trans (by norm_num [IsStandardSphere.scale]) stereoVector_one_zero

variable [NeZero r]

/-- The module `V_0` has one degree only. -/
theorem degree_typicalModule_zero {g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (h : WeightModuleB.hasDegree r g (typicalModule r 0)) : g = (sphereRightMark r).degree :=
  ((hasDegree_typicalModule_iff r 0 g).1 h).trans
    ((hasDegree_typicalModule_iff r 0 _).1 (sphereRightMark r).hasDegree).symm

/-- The module `σ^k` has one degree only. -/
theorem degree_sigmaModule {k : ℤ} {g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (h : WeightModuleB.hasDegree r g (sigmaModule r k)) : g = (sphereTopMark r k).degree := by
  have h1 := (hasEigenvalue_highestWeightRep_H_iff
    (hwCoeff_intCast_mul_one (NeZero.ne r) (if Even r then k else 2 * k)) _).2 ⟨0, rfl⟩
  exact (h _ h1).symm.trans ((sphereTopMark r k).hasDegree _ h1)

/-- The standard sphere of `((V_0, +), (V_0, -))` is `Ŝ_0`. -/
theorem standardSphere_eq_sphere_zero
    (d : Fin [(typicalModule r 0, true), (typicalModule r 0, false)].length →
      ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (hd h0) : standardSphere _ d hd h0 = sphere r 0 := by
  have h (k : Fin 2) : d k = (sphereRightMark r).degree := by
    fin_cases k <;> exact degree_typicalModule_zero (hd _)
  have hM : Set.range (IsStandardSphere.mark _ d hd) = sphereMarks r 0 := by
    ext p
    refine (Fin.exists_fin_two (p := fun k => IsStandardSphere.mark _ d hd k = p)).trans ?_
    simp only [sphereMarks, ne_eq, not_true_eq_false, false_and, Set.ofPred_false, Set.union_empty,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    refine or_congr (eq_comm.trans ?_) (eq_comm.trans ?_)
    · exact iff_of_eq (congrArg _ (sphereMark_eq (congrFun point_two 0) _ _ _ _ (h 0) _ _))
    · exact iff_of_eq (congrArg _ (sphereMark_eq (congrFun point_two 1) _ _ _ _ (h 1) _ _))
  exact markedSphere_congr (c := IsStandardSphere.sphereClass _ d hd)
    (hbase := (standardSphere _ d hd h0).base_notMem (0 : Fin 1))
    (hbase' := (sphere r 0).base_notMem (0 : Fin 1)) hM (heq_polarClass_anchoredClass_two _ _
      (congrArg (Set.image MarkedPoint.pt) hM.symm) _ _ _ point_two _
      (fun _ _ h => Fin.ext (IsStandardSphere.point_injective _ h)) _ _ _ (by exact h 1)).symm

/-- The standard sphere of `((V_0, +), (σ^k, +), (V_0, -))` is `Ŝ_k`, for `k ≠ 0`. -/
theorem standardSphere_eq_sphere {k : ℤ} (hk : k ≠ 0)
    (d : Fin [(typicalModule r 0, true), (sigmaModule r k, true),
      (typicalModule r 0, false)].length → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (hd h0) :
    standardSphere _ d hd h0 = sphere r k := by
  have h1 : d (1 : Fin 3) = (sphereTopMark r k).degree := degree_sigmaModule (hd (1 : Fin 3))
  have h2 : d (2 : Fin 3) = (sphereRightMark r).degree := degree_typicalModule_zero (hd (2 : Fin 3))
  have hM : Set.range (IsStandardSphere.mark _ d hd) = sphereMarks r k := by
    ext p
    refine (Fin.exists_fin_succ (P := fun i : Fin 3 => IsStandardSphere.mark _ d hd i = p)).trans
      ((or_congr_right Fin.exists_fin_two).trans ?_)
    rw [or_left_comm, or_comm, sphereMarks]
    refine or_congr (or_congr (eq_comm.trans ?_) (eq_comm.trans ?_))
      (eq_comm.trans (.trans ?_ (and_iff_right hk).symm))
    · exact iff_of_eq (congrArg _ (sphereMark_eq (congrFun point_three 0) _ _ _ _
        (degree_typicalModule_zero (hd (0 : Fin 3))) _ _))
    · exact iff_of_eq (congrArg _ (sphereMark_eq (congrFun point_three 2) _ _ _ _ h2 _ _))
    · exact iff_of_eq (congrArg _ (sphereMark_eq (congrFun point_three 1) _ _ _ _ h1 _ _))
  exact markedSphere_congr (c := IsStandardSphere.sphereClass _ d hd)
    (hbase := (standardSphere _ d hd h0).base_notMem (0 : Fin 1))
    (hbase' := (sphere r k).base_notMem (0 : Fin 1)) hM (heq_polarClass_anchoredClass_three _ _
      (congrArg (Set.image MarkedPoint.pt) hM.symm) _ _ _ point_three _
      (fun _ _ h => Fin.ext (IsStandardSphere.point_injective _ h)) _ _
      (by exact (congrArg Neg.neg (h1.trans (sphereTopMark_degree r k))).trans neg_zero) _
      (by exact h2)).symm

/-- **The spheres `Ŝ_k` are standard spheres.**  The decorated sphere `Ŝ_k` is the standard sphere
of the sequence `((V_0, +), (σ^k, +), (V_0, -))`, and of `((V_0, +), (V_0, -))` for `k = 0`. -/
theorem isStandardSphere_iff_eq_sphere (k : ℤ) (S : DecoratedSurface r) :
    IsStandardSphere (if k = 0 then [(typicalModule r 0, true), (typicalModule r 0, false)]
      else [(typicalModule r 0, true), (sigmaModule r k, true), (typicalModule r 0, false)]) S ↔
      S = sphere r k := by
  split_ifs with hk
  · subst hk
    refine ⟨fun ⟨d, hd, h0, h⟩ => h.trans (standardSphere_eq_sphere_zero d hd h0), ?_⟩
    rintro rfl
    refine ⟨fun _ => (sphereRightMark r).degree, fun j => ?_, ?_,
      (standardSphere_eq_sphere_zero _ _ _).symm⟩
    · change Fin 2 at j
      fin_cases j <;> exact (sphereRightMark r).hasDegree
    · exact (Fin.sum_univ_two _).trans (add_neg_cancel _)
  · refine ⟨fun ⟨d, hd, h0, h⟩ => h.trans (standardSphere_eq_sphere hk d hd h0), ?_⟩
    rintro rfl
    refine ⟨![(sphereRightMark r).degree, 0, (sphereRightMark r).degree], fun j => ?_, ?_,
      (standardSphere_eq_sphere hk _ _ _).symm⟩
    · change Fin 3 at j
      fin_cases j
      exacts [(sphereRightMark r).hasDegree,
        sphereTopMark_degree r k ▸ (sphereTopMark r k).hasDegree, (sphereRightMark r).hasDegree]
    · exact (Fin.sum_univ_three _).trans (by simp)

end CGP.DecoratedSurface
