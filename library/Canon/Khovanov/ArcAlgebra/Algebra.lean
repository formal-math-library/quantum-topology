/-
Khovanov's arc algebra as a graded ring.
-/
import Canon.Khovanov.ArcAlgebra.Contraction
import Canon.Lemmas.Khovanov.ArcAlgebra.ContractionLaws
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.DirectSum.Decomposition
import Mathlib.RingTheory.GradedAlgebra.Basic

/-!
# Khovanov's arc algebra

The arc algebra `Hⁿ` is the direct sum over the pairs of crossingless matchings `a`, `b` of
`F(W(b) a){n}`.  It is a graded ring: the product is the map of the minimal cobordism that
contracts the middle matching and the unit is the sum over the matchings `a` of `1 ⊗ ⋯ ⊗ 1` in the
summand `F(W(a) a)`.

## Main definitions

* `KhovanovArc.ArcAlgebra n`: the ring `Hⁿ`.
* `KhovanovArc.ArcAlgebra.grading n`: its grading.
* `KhovanovArc.gradedArcRing n`: the two together.

## Main results

* `KhovanovArc.isInternal_supportedIn`: coordinate functions split by the degree of their support.
* the instance `GradedRing (KhovanovArc.ArcAlgebra.grading n)`.
-/

open TangleB

namespace KhovanovArc

/-- The functions that vanish outside the elements of one degree. -/
def supportedIn {P : Type} (deg : P → ℤ) (d : ℤ) : Submodule ℤ (P → ℤ) where
  carrier := {x | ∀ v, x v ≠ 0 → deg v = d}
  zero_mem' := fun v hv => absurd rfl hv
  add_mem' := fun {x y} hx hy v hv => by
    by_cases h : x v = 0
    · exact hy v (by simpa [h] using hv)
    · exact hx v h
  smul_mem' := fun t x hx v hv => hx v fun h => hv (by simp [h])

/-- A coordinate vector lies in the piece of its degree. -/
theorem single_mem_supportedIn {P : Type} [DecidableEq P] (deg : P → ℤ) (v : P) (t : ℤ) :
    Pi.single v t ∈ supportedIn deg (deg v) := fun w hw => by
  rcases eq_or_ne w v with rfl | h
  · rfl
  · simp [Pi.single_eq_of_ne h] at hw

/-- The functions on a finite type are the internal direct sum of their pieces by degree. -/
theorem isInternal_supportedIn {P : Type} [Fintype P] [DecidableEq P] (deg : P → ℤ) :
    DirectSum.IsInternal (supportedIn deg) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨fun d => disjoint_iff_inf_le.2 ?_, eq_top_iff.2 fun x _ => ?_⟩
  · rintro x ⟨hx, hx'⟩
    let N : Submodule ℤ (P → ℤ) :=
      { carrier := {y | ∀ v, deg v = d → y v = 0}
        zero_mem' := fun _ _ => rfl
        add_mem' := fun {y z} hy hz v hv => by simp [hy v hv, hz v hv]
        smul_mem' := fun t y hy v hv => by simp [hy v hv] }
    have hle : (⨆ (e : ℤ) (_ : e ≠ d), supportedIn deg e) ≤ N :=
      iSup₂_le fun e he y hy v hv => by_contra fun h => he ((hy v h).symm.trans hv)
    exact funext fun v => by_contra fun h => h (hle hx' v (hx v h))
  · rw [show x = ∑ v, Pi.single v (x v) from (Finset.univ_sum_single x).symm]
    exact Submodule.sum_mem _ fun v _ =>
      le_iSup (supportedIn deg) _ (single_mem_supportedIn deg v (x v))

/-- A bilinear map of matrix form adds degrees when each nonzero entry does. -/
theorem bilinearOfCoeff_mem {P Q R : Type} [Fintype P] [Fintype Q] {κ : P → Q → R → ℤ}
    {degP : P → ℤ} {degQ : Q → ℤ} {degR : R → ℤ}
    (hκ : ∀ p q r, κ p q r ≠ 0 → degR r = degP p + degQ q) {i j : ℤ} {x : P → ℤ} {y : Q → ℤ}
    (hx : x ∈ supportedIn degP i) (hy : y ∈ supportedIn degQ j) :
    bilinearOfCoeff κ x y ∈ supportedIn degR (i + j) := by
  intro r hr
  obtain ⟨p, -, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hr
  obtain ⟨q, -, hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
  rw [hκ p q r (right_ne_zero_of_mul hq), hx p (left_ne_zero_of_mul (left_ne_zero_of_mul hq)),
    hy q (right_ne_zero_of_mul (left_ne_zero_of_mul hq))]

/-- The coordinate vectors on the standard basis of the sum of all `F(W(b) a)`; a type of its
own, so that the product of the arc algebra is not confused with the pointwise one. -/
def CoordinateVector (n : ℕ) : Type :=
  Generator (vertical n) (verticalState n) → ℤ
deriving AddCommGroup

/-- The ring on the coordinate vectors of the standard basis: the product contracts the middle
matching, the unit is the sum of the `1` of the summands of a matching with itself. -/
abbrev coordinateRing (n : ℕ) : Ring (CoordinateVector n) where
  __ := (inferInstance : AddCommGroup (CoordinateVector n))
  mul x y := leftMul (vertical n) (verticalState n) x y
  one := unitVector n
  left_distrib x y z := map_add (leftMul (vertical n) (verticalState n) x) y z
  right_distrib x y z := LinearMap.map_add₂ (leftMul (vertical n) (verticalState n)) x y z
  zero_mul x := LinearMap.map_zero₂ (leftMul (vertical n) (verticalState n)) x
  mul_zero x := map_zero (leftMul (vertical n) (verticalState n) x)
  mul_assoc x y z := (leftMul_leftMul (vertical n) (verticalState n) x y z).symm
  one_mul x := leftMul_unitVector (vertical n) (verticalState n) x
  mul_one x := leftMul_vertical_unitVector x

/-- The graded ring `Hⁿ` on its standard basis: the coordinate vectors with that product and
unit, and their pieces by degree, a basis vector having the degree of its labelling. -/
def gradedArcRing (n : ℕ) :
    Σ R : RingCat.{0},
      {piece : ℤ → Submodule ℤ R // DirectSum.IsInternal piece ∧ SetLike.GradedMonoid piece} :=
  letI := coordinateRing n
  ⟨RingCat.of (CoordinateVector n),
    fun d =>
      { carrier := {x | ∀ v, x v ≠ 0 → v.degree = d}
        zero_mem' := (supportedIn Generator.degree d).zero_mem
        add_mem' := (supportedIn Generator.degree d).add_mem
        smul_mem' := fun t _ hx => (supportedIn Generator.degree d).toAddSubgroup.zsmul_mem hx t },
    isInternal_supportedIn _,
    { one_mem := fun _ hv => degree_eq_zero_of_unitVector_ne_zero hv
      mul_mem := fun _ _ _ _ hx hy => bilinearOfCoeff_mem
          (κ := leftCoeff (vertical n) (verticalState n))
          (fun _ _ _ h => degree_of_leftCoeff_ne_zero _ _ h) hx hy }⟩

/-- Khovanov's arc algebra `Hⁿ`: the sum over all pairs `a`, `b` in `Bⁿ` of `F(W(b) a){n}`, as the
integer functions on its standard basis.  The product of `F(W(d) c)` and `F(W(b) a)` is zero for
`c ≠ b` and is otherwise the map of the minimal cobordism contracting `b W(b)`; the unit is the sum
over `a` of `1 ⊗ ⋯ ⊗ 1` in `F(W(a) a)`.

See more: khovanov-functor-valued-tangles p.14
See more: khovanov-functor-valued-tangles p.16
Convention: the basis vector with matchings `(a, b)` spans into `F(W(b) a)`, which Khovanov writes as the summand with `b` on the left and `a` on the right. -/
def ArcAlgebra (n : ℕ) : Type :=
  (gradedArcRing n).1

namespace ArcAlgebra

variable {n : ℕ}

instance : Ring (ArcAlgebra n) :=
  (gradedArcRing n).1.ring

/-- The grading of `Hⁿ`: the summand `F(W(b) a){n}` has a labelling of its circles in degree
`#X - #1 + n`, the product has degree zero and so has the unit.

See more: khovanov-functor-valued-tangles p.16
Convention: `1` has degree `-1` and `X` degree `1` before the shift; every integer is a degree, those outside `0, …, 2 n` having the zero piece. -/
def grading (n : ℕ) (d : ℤ) : Submodule ℤ (ArcAlgebra n) :=
  (gradedArcRing n).2.1 d

instance : SetLike.GradedMonoid (grading n) :=
  (gradedArcRing n).2.2.2

/-- The arc algebra is the internal direct sum of its homogeneous pieces. -/
theorem isInternal_grading (n : ℕ) : DirectSum.IsInternal (grading n) :=
  (gradedArcRing n).2.2.1

noncomputable instance : GradedRing (grading n) where
  __ := (isInternal_grading n).chooseDecomposition

end ArcAlgebra

end KhovanovArc
