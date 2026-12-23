/-
The cohomology of the configurations of points of the plane, one point at a time.
-/
import Canon.Lemmas.ConfigurationSpace.ArnoldRelation
import Canon.Lemmas.ConfigurationSpace.Asphericity
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.RingTheory.Finiteness.Prod

/-!
# The cohomology of the ordered configurations of points of the plane

Adding a point to `n` distinct points of the plane means choosing a point off `n` disjoint
sections, so the cohomology of `n + 1` points is free over that of `n` points on `1` and the
classes of the differences with the last point.  By induction each group is free of finite rank,
with generating polynomial `∏ (1 + i X)`, `i < n`.

## Main results

* `ConfigurationSpace.bijective_addPoint`: the step, for cohomology rings.
* `ConfigurationSpace.finrank_cohomology`: the ranks.
-/

universe w

open CategoryTheory Simplicial Opposite DirectSum AlgebraicTopology

noncomputable section

namespace ConfigurationSpace

variable (R : Type w) [CommRing R] (n : ℕ)

/-- The `j`-th point of a configuration. -/
def point (j : Fin n) : C(Tuples n, ℂ) :=
  ⟨fun q => q.1 j, (continuous_apply j).comp continuous_subtype_val⟩

/-- The points of a configuration are disjoint sections. -/
theorem point_ne : ∀ i j, i ≠ j → ∀ q, point n i q ≠ point n j q :=
  fun _ _ hij q h => hij (q.2 h)

/-- The difference of two distinct points of a configuration has no zero. -/
theorem point_sub_ne {i j : Fin n} (h : i ≠ j) (q : Tuples n) :
    (point n i - point n j) q ≠ 0 :=
  sub_ne_zero.2 (point_ne n i j h q)

/-- The class of the direction of the difference of two points; zero for a point and itself. -/
def pairClass (i j : Fin n) : singularCohomologyB R (Tuples n) R 1 :=
  if h : i = j then 0 else directionClass R (point n i - point n j) (point_sub_ne n h)

/-- The class of two distinct points. -/
theorem pairClass_of_ne {i j : Fin n} (h : i ≠ j) :
    pairClass R n i j = directionClass R (point n i - point n j) (point_sub_ne n h) :=
  dif_neg h

/-- The class of a point and itself is zero. -/
theorem pairClass_self (i : Fin n) : pairClass R n i i = 0 :=
  dif_pos rfl

/-- The class of two points does not depend on their order. -/
theorem pairClass_comm (i j : Fin n) : pairClass R n i j = pairClass R n j i := by
  rcases eq_or_ne i j with rfl | h
  · rfl
  rw [pairClass_of_ne R n h, pairClass_of_ne R n h.symm]
  exact directionClass_neg R fun q => (neg_sub _ _).symm

/-- The class of two points squares to zero. -/
theorem pairClass_mul_self (i j : Fin n) :
    ofDegreeOne R (pairClass R n i j) * ofDegreeOne R (pairClass R n i j) = 0 := by
  rcases eq_or_ne i j with rfl | h
  · rw [pairClass_self, ofDegreeOne, map_zero, zero_mul]
  · rw [pairClass_of_ne R n h]
    exact ofDegreeOne_directionClass_mul_self R _ _

/-- The three-term relation for three distinct points. -/
theorem pairClass_three_term {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) :
    ofDegreeOne R (pairClass R n i j) * ofDegreeOne R (pairClass R n j k) +
        ofDegreeOne R (pairClass R n j k) * ofDegreeOne R (pairClass R n k i) +
        ofDegreeOne R (pairClass R n k i) * ofDegreeOne R (pairClass R n i j) = 0 := by
  rw [pairClass_comm R n i j, pairClass_comm R n j k, pairClass_of_ne R n hij.symm,
    pairClass_of_ne R n hjk.symm, pairClass_of_ne R n hki]
  exact directionClass_three_term R _ _ _ fun q => by simp

/-- A configuration as its first points and a point off them. -/
def splitLast : C(Tuples (n + 1), AvoidSections (point n)) :=
  ⟨fun q => ⟨(init q, q.1 (Fin.last n)), last_ne q⟩, by
    exact (continuous_init.prodMk ((continuous_apply _).comp continuous_subtype_val)).subtype_mk _⟩

/-- A configuration from first points and a point off them. -/
def joinLast : C(AvoidSections (point n), Tuples (n + 1)) :=
  ⟨fun z => snoc z.1.1 z.1.2 z.2,
    continuous_snoc (by fun_prop) (by fun_prop) _⟩

/-- Pulling back along the splitting is bijective. -/
theorem bijective_splitLast (k : ℕ) :
    Function.Bijective (singularCohomologyB.map R R k (splitLast n)) := by
  refine Function.bijective_iff_has_inverse.2
    ⟨singularCohomologyB.map R R k (joinLast n), fun a => ?_, fun a => ?_⟩
  · have e : (splitLast n).comp (joinLast n) = ContinuousMap.id _ := by
      refine ContinuousMap.ext fun z => Subtype.ext (Prod.ext ?_ ?_)
      · refine Subtype.ext ?_
        simp [splitLast, joinLast, snoc, init]
      · simp [splitLast, joinLast, snoc]
    rw [singularCohomologyB.map_map, e, singularCohomologyB.map_id, LinearMap.id_apply]
  · have e : (joinLast n).comp (splitLast n) = ContinuousMap.id _ :=
      ContinuousMap.ext fun q => snoc_init q (last_ne q)
    rw [singularCohomologyB.map_map, e, singularCohomologyB.map_id, LinearMap.id_apply]

/-- The step in degree `k + 1`, as a linear map. -/
def addPointDegree (k : ℕ) :
    (singularCohomologyB R (Tuples n) R (k + 1) ×
        (Fin n → singularCohomologyB R (Tuples n) R k)) →ₗ[R]
      singularCohomologyB R (Tuples (n + 1)) R (k + 1) :=
  (singularCohomologyB.map R R (k + 1) (initMap n)).coprod
    (∑ j, ((cupProductB (LinearMap.mul R R)).flip
        (pairClass R (n + 1) (Fin.last n) j.castSucc)).comp
      ((singularCohomologyB.map R R k (initMap n)).comp (LinearMap.proj j)))

/-- The value of the step. -/
theorem addPointDegree_apply (k : ℕ)
    (ab : singularCohomologyB R (Tuples n) R (k + 1) ×
      (Fin n → singularCohomologyB R (Tuples n) R k)) :
    addPointDegree R n k ab = singularCohomologyB.map R R (k + 1) (initMap n) ab.1 +
      ∑ j, cupProductB (LinearMap.mul R R) (singularCohomologyB.map R R k (initMap n) (ab.2 j))
        (pairClass R (n + 1) (Fin.last n) j.castSucc) := by
  simp [addPointDegree, LinearMap.sum_apply]

/-- **The step in positive degrees is bijective.** -/
theorem bijective_addPointDegree (k : ℕ) : Function.Bijective (addPointDegree R n k) := by
  have e : ∀ ab, addPointDegree R n k ab = singularCohomologyB.map R R (k + 1) (splitLast n)
      (AvoidSections.avoidSum R (point n) k ab) := by
    intro ab
    rw [addPointDegree_apply, AvoidSections.avoidSum]
    simp only [map_add, map_sum, singularCohomologyB.map_cupProductB,
      singularCohomologyB.map_map, AvoidSections.cls, map_directionClass,
      pairClass_of_ne R (n + 1) (Fin.castSucc_lt_last _).ne']
    rfl
  rw [funext e]
  exact (bijective_splitLast R n _).comp
    (AvoidSections.bijective_avoidSum R _ (point_ne n) k)

/-- **The step in degree zero is bijective.** -/
theorem bijective_initMap_zero :
    Function.Bijective (singularCohomologyB.map R R 0 (initMap n)) := by
  have e : (AvoidSections.proj (point n)).comp (splitLast n) = initMap n := rfl
  rw [← e, singularCohomologyB.map_comp, LinearMap.coe_comp]
  exact (bijective_splitLast R n 0).comp (AvoidSections.bijective_zero R _ (point_ne n))

/-- The component of degree `k` of a pullback. -/
theorem singularCohomologyRingMap_apply {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (x : ⨁ m, singularCohomologyB R Y R m) (k : ℕ) :
    singularCohomologyRingMap R f x k = singularCohomologyB.map R R k f (x k) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of m a =>
    rw [singularCohomologyRingMap_of]
    rcases eq_or_ne m k with rfl | hm
    · rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
    · rw [DirectSum.of_eq_of_ne _ _ _ hm.symm, DirectSum.of_eq_of_ne _ _ _ hm.symm, map_zero]
  | add x y hx hy => rw [map_add, DirectSum.add_apply, DirectSum.add_apply, hx, hy, map_add]

/-- The component of degree `k + 1` of a product with a class of degree one. -/
theorem mul_ofDegreeOne_apply_succ {X : Type} [TopologicalSpace X]
    (x : ⨁ m, singularCohomologyB R X R m) (v : singularCohomologyB R X R 1) (k : ℕ) :
    (x * ofDegreeOne R v) (k + 1) = cupProductB (LinearMap.mul R R) (x k) v := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of m a =>
    refine (congrArg (fun z : ⨁ l, singularCohomologyB R X R l => z (k + 1))
      (DirectSum.of_mul_of a v)).trans ?_
    rcases eq_or_ne m k with rfl | hm
    · rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
      rfl
    · rw [DirectSum.of_eq_of_ne _ _ _ (by omega), DirectSum.of_eq_of_ne _ _ _ hm.symm, map_zero,
        LinearMap.zero_apply]
  | add x y hx hy =>
    rw [add_mul, DirectSum.add_apply, DirectSum.add_apply, hx, hy, map_add, LinearMap.add_apply]

/-- A product with a class of degree one has no component of degree zero. -/
theorem mul_ofDegreeOne_apply_zero {X : Type} [TopologicalSpace X]
    (x : ⨁ m, singularCohomologyB R X R m) (v : singularCohomologyB R X R 1) :
    (x * ofDegreeOne R v) 0 = 0 := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of m a =>
    refine (congrArg (fun z : ⨁ l, singularCohomologyB R X R l => z 0)
      (DirectSum.of_mul_of a v)).trans ?_
    exact DirectSum.of_eq_of_ne _ _ _ (by omega)
  | add x y hx hy => rw [add_mul, DirectSum.add_apply, hx, hy, add_zero]

/-- The step for cohomology rings. -/
def addPoint (ab : (⨁ m, singularCohomologyB R (Tuples n) R m) ×
    (Fin n → ⨁ m, singularCohomologyB R (Tuples n) R m)) :
    ⨁ m, singularCohomologyB R (Tuples (n + 1)) R m :=
  singularCohomologyRingMap R (initMap n) ab.1 +
    ∑ j, singularCohomologyRingMap R (initMap n) (ab.2 j) *
      ofDegreeOne R (pairClass R (n + 1) (Fin.last n) j.castSucc)

/-- The degree zero component of the step. -/
theorem addPoint_apply_zero (ab : (⨁ m, singularCohomologyB R (Tuples n) R m) ×
    (Fin n → ⨁ m, singularCohomologyB R (Tuples n) R m)) :
    addPoint R n ab 0 = singularCohomologyB.map R R 0 (initMap n) (ab.1 0) := by
  simp [addPoint, singularCohomologyRingMap_apply,
    mul_ofDegreeOne_apply_zero]

/-- The component of degree `k + 1` of the step. -/
theorem addPoint_apply_succ (ab : (⨁ m, singularCohomologyB R (Tuples n) R m) ×
    (Fin n → ⨁ m, singularCohomologyB R (Tuples n) R m)) (k : ℕ) :
    addPoint R n ab (k + 1) = addPointDegree R n k (ab.1 (k + 1), fun j => ab.2 j k) := by
  simp [addPoint, addPointDegree_apply,
    singularCohomologyRingMap_apply, mul_ofDegreeOne_apply_succ]

/-- The step is additive. -/
theorem addPoint_add (u v : (⨁ m, singularCohomologyB R (Tuples n) R m) ×
    (Fin n → ⨁ m, singularCohomologyB R (Tuples n) R m)) :
    addPoint R n (u + v) = addPoint R n u + addPoint R n v := by
  simp only [addPoint, Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, add_mul,
    Finset.sum_add_distrib]
  abel

/-- **The step for cohomology rings is bijective.** -/
theorem bijective_addPoint : Function.Bijective (addPoint R n) := by
  constructor
  · intro u v h
    have h0 : ∀ k, u.1 k = v.1 k := by
      intro k
      have hk := congrArg (fun z : ⨁ m, singularCohomologyB R (Tuples (n + 1)) R m => z k) h
      cases k with
      | zero =>
        simp only [addPoint_apply_zero] at hk
        exact (bijective_initMap_zero R n).1 hk
      | succ k =>
        simp only [addPoint_apply_succ] at hk
        exact congrArg Prod.fst ((bijective_addPointDegree R n k).1 hk)
    refine Prod.ext (DFinsupp.ext h0) (funext fun j => DFinsupp.ext fun k => ?_)
    have hk := congrArg (fun z : ⨁ m, singularCohomologyB R (Tuples (n + 1)) R m => z (k + 1)) h
    simp only [addPoint_apply_succ] at hk
    exact congrFun (congrArg Prod.snd ((bijective_addPointDegree R n k).1 hk)) j
  · intro γ
    induction γ using DirectSum.induction_on with
    | zero => exact ⟨0, by simp [addPoint]⟩
    | add x y hx hy =>
      obtain ⟨u, hu⟩ := hx
      obtain ⟨v, hv⟩ := hy
      exact ⟨u + v, by rw [addPoint_add, hu, hv]⟩
    | of m c =>
      cases m with
      | zero =>
        obtain ⟨a, rfl⟩ := (bijective_initMap_zero R n).2 c
        exact ⟨(DirectSum.of (fun m => singularCohomologyB R (Tuples n) R m) 0 a, 0),
          by simp [addPoint, singularCohomologyRingMap_of]⟩
      | succ k =>
        obtain ⟨⟨a, b⟩, rfl⟩ := (bijective_addPointDegree R n k).2 c
        refine ⟨(DirectSum.of (fun m => singularCohomologyB R (Tuples n) R m) (k + 1) a,
          fun j => DirectSum.of (fun m => singularCohomologyB R (Tuples n) R m) k (b j)), ?_⟩
        rw [addPointDegree_apply, map_add, map_sum]
        simp only [addPoint, singularCohomologyRingMap_of]
        exact congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun j _ => DirectSum.of_mul_of _ _)

end ConfigurationSpace
