/-
The gauge fixing of abelian BF theory on the closed disc.
-/
import Canon.FieldTheory.BVBFV.Models.Disc.Cohomology
import Canon.FieldTheory.BVBFV.Models.Disc.SmallSpheres
import Canon.FieldTheory.BVBFV.Models.Disc.TwoPoints
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.CrossForm

/-!
# A gauge fixing on the disc

On the closed disc whose circle carries the `A`-representation the constants and the multiples of
the area form represent the residual fields, and the kernel of the disc is a propagator.

* `BVBFV.ClosedDisc.gauge`: the gauge fixing.
-/

open Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV.ClosedDisc

open Manifold

/-- Multiples of the area form represent the classes relative to the circle. -/
def repA : ∀ p, disc.cohomologyA p →ₗ[ℝ] disc.closedA p
  | 2 => integralClass.smulRight areaForm
  | _ => 0

/-- Constants represent the classes of the disc. -/
def repB : ∀ q, disc.cohomologyB q →ₗ[ℝ] disc.closedB q
  | 0 => valueClass.smulRight constantOne
  | _ + 1 => 0

theorem classA_repA : ∀ p x, disc.classA p (repA p x) = x := by
  intro p x
  by_cases hp : p = 2
  · subst hp
    refine integralClass_bijective.1 ?_
    show integralClass (disc.classA 2 (integralClass x • areaForm)) = integralClass x
    rw [map_smul, map_smul, integralClass_classA]
    exact (congrArg (integralClass x * ·) integral_area).trans (mul_one _)
  · exact (subsingleton_cohomologyA hp).elim _ _

theorem classB_repB : ∀ q x, disc.classB q (repB q x) = x
  | 0, x => valueClass_bijective.1 <| by
      show valueClass (disc.classB 0 (valueClass x • constantOne)) = valueClass x
      rw [map_smul, map_smul, valueClass_classB]
      exact mul_one _
  | q + 1, x => (subsingleton_cohomologyB q).elim _ _

/-- The rank of the cohomology relative to the circle. -/
def rank : Fin (1 + 2) → ℕ := ![0, 0, 1]

/-- The class of the area form as a basis. -/
def basisA : ∀ p : Fin (1 + 2), Basis (Fin (rank p)) ℝ (disc.cohomologyA p)
  | 0 => haveI : Subsingleton (disc.cohomologyA ((0 : Fin (1 + 2)) : ℕ)) :=
      subsingleton_cohomologyA (by decide)
    Basis.empty (ι := Fin 0) _
  | 1 => haveI : Subsingleton (disc.cohomologyA ((1 : Fin (1 + 2)) : ℕ)) :=
      subsingleton_cohomologyA (by decide)
    Basis.empty (ι := Fin 0) _
  | 2 => (Basis.singleton (Fin 1) ℝ).map
      (LinearEquiv.ofBijective integralClass integralClass_bijective).symm

/-- The class of the constant one as a basis. -/
def basisB : ∀ p : Fin (1 + 2), Basis (Fin (rank p)) ℝ (disc.cohomologyB (1 + 1 - p))
  | 0 => haveI : Subsingleton (disc.cohomologyB (1 + 1 - ((0 : Fin (1 + 2)) : ℕ))) :=
      subsingleton_cohomologyB 1
    Basis.empty (ι := Fin 0) _
  | 1 => haveI : Subsingleton (disc.cohomologyB (1 + 1 - ((1 : Fin (1 + 2)) : ℕ))) :=
      subsingleton_cohomologyB 0
    Basis.empty (ι := Fin 0) _
  | 2 => (Basis.singleton (Fin 1) ℝ).map
      (LinearEquiv.ofBijective valueClass valueClass_bijective).symm

theorem repA_basisA (i : Fin (rank 2)) : repA 2 (basisA 2 i) = areaForm := by
  have h : integralClass (basisA 2 i) = 1 :=
    (LinearEquiv.apply_symm_apply (LinearEquiv.ofBijective integralClass integralClass_bijective)
      _).trans (Basis.singleton_apply (Fin 1) ℝ i)
  exact (congrArg (· • areaForm) h).trans (one_smul ℝ areaForm)

theorem repB_basisB (i : Fin (rank 2)) : repB 0 (basisB 2 i) = constantOne := by
  have h : valueClass (basisB 2 i) = 1 :=
    (LinearEquiv.apply_symm_apply (LinearEquiv.ofBijective valueClass valueClass_bijective)
      _).trans (Basis.singleton_apply (Fin 1) ℝ i)
  exact (congrArg (· • constantOne) h).trans (one_smul ℝ constantOne)

/-- The bases are dual for the integral of the product. -/
theorem duality_basis (p : Fin (1 + 2)) (i j : Fin (rank p)) :
    disc.wedgeIntegral (repB _ (basisB p i)).1.1 (repA _ (basisA p j)).1.1 =
      if i = j then 1 else 0 := by
  fin_cases p
  · exact Fin.elim0 i
  · exact Fin.elim0 i
  · refine Eq.trans ?_ (if_pos (@Subsingleton.elim (Fin 1) inferInstance i j)).symm
    show disc.wedgeIntegral (repB 0 (basisB 2 i)).1.1 (repA 2 (basisA 2 j)).1.1 = 1
    rw [repA_basisA, repB_basisB, wedgeIntegral_eq_value_mul]
    exact (one_mul _).trans integral_area

theorem crossValue_two_zero (a : EuclideanSpace ℝ (Fin (1 + 1)) [⋀^Fin 2]→L[ℝ] ℝ)
    (b : EuclideanSpace ℝ (Fin (1 + 1)) [⋀^Fin 0]→L[ℝ] ℝ)
    (w : Fin 2 → EuclideanSpace ℝ (Fin (1 + 1)) × EuclideanSpace ℝ (Fin (1 + 1))) :
    crossValue a b w = b ![] * a fun i => (w i).1 := by
  refine (wedgeValue_pair _ _ (Nat.add_zero 2) w).trans ?_
  set a' := a.compContinuousLinearMap (ContinuousLinearMap.fst ℝ
    (EuclideanSpace ℝ (Fin (1 + 1))) (EuclideanSpace ℝ (Fin (1 + 1))))
  have h : (fun u : Fin (2 + 0) → EuclideanSpace ℝ (Fin (1 + 1)) × EuclideanSpace ℝ (Fin (1 + 1)) =>
      a' (u ∘ Fin.castAdd 0) * b.compContinuousLinearMap (ContinuousLinearMap.snd ℝ
        (EuclideanSpace ℝ (Fin (1 + 1))) (EuclideanSpace ℝ (Fin (1 + 1)))) (u ∘ Fin.natAdd 2)) =
      ⇑(b ![] • a') := by
    funext u
    exact (mul_comm _ _).trans (congrArg (b · * a' u) (Subsingleton.elim _ _))
  rw [WedgeAlgebra.wedgeAt_apply, h]
  refine (congrArg _ (WedgeAlgebra.altSum_map _ _)).trans ?_
  rw [Nat.factorial_zero, Nat.cast_one, mul_one, smul_eq_mul,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero 2))]
  rfl

/-- The kernel of the projection onto the residual fields, degree by degree. -/
theorem sum_crossValue (x : disc.M × disc.M)
    (w : Fin 2 → EuclideanSpace ℝ (Fin (1 + 1)) × EuclideanSpace ℝ (Fin (1 + 1)))
    (p : Fin (1 + 2)) :
    ∑ i, crossValue ((repA _ (basisA p i)).1.1 x.1) ((repB _ (basisB p i)).1.1 x.2) w =
      if p = 2 then area x.1 fun i => (w i).1 else 0 := by
  fin_cases p
  · exact Fin.sum_univ_zero _
  · exact Fin.sum_univ_zero _
  · refine (Fin.sum_univ_one _).trans ?_
    refine (congrArg₂ (fun (α : disc.closedA 2) (β : disc.closedB 0) =>
      crossValue (α.1.1 x.1) (β.1.1 x.2) w) (repA_basisA (0 : Fin 1))
        (repB_basisB (0 : Fin 1))).trans ?_
    exact (crossValue_two_zero _ _ w).trans (one_mul _)

/-- The gauge fixing of the disc. -/
def gauge : GaugeFixing disc where
  repA := repA
  classA_repA := classA_repA
  repB := repB
  classB_repB := classB_repB
  propagator := kernel
  isPropagator := by
    refine ⟨isSmoothOnTwoPoints_kernel _, fun z _ y hy u w => kernel_eq_zero z hy u w,
      fun z hz => absurd (Set.mem_univ z) hz, ⟨rank, basisA, basisB, duality_basis, ?_⟩,
      fun y hy => tendsto_integral_kernel _ hy⟩
    intro x hx w
    refine (extDeriv_kernel hx w).trans ?_
    refine Eq.trans ?_ (Finset.sum_congr rfl fun p _ => congrArg _ (sum_crossValue x w p)).symm
    rw [Finset.sum_eq_single_of_mem (2 : Fin (1 + 2)) (Finset.mem_univ _) fun p _ hp => by
      rw [if_neg hp, mul_zero], if_pos rfl, Fin.val_two, Odd.neg_one_pow (by decide), neg_one_mul]

end BVBFV.ClosedDisc
