/-
A-infinity algebras with all their operations, and A-infinity modules over them.
-/
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Module.Opposite

/-!
# A∞ algebras with all their operations

In the source A∞ modules are defined over an A∞ algebra, which has an operation with `i` inputs for
every `i ≥ 1`.  This file states these two notions over any ground ring, without a chosen basis.
There are no signs, as the ground ring has characteristic two.

## Main definitions

* `BorderedFloer.AInfinityModuleTest.IsSourceAlgebra`: A∞ algebras.
* `BorderedFloer.AInfinityModuleTest.IsSourceModule`: A∞ modules over them.

## Main results

* `BorderedFloer.AInfinityModuleTest.IsSourceAlgebra.isSourceModule`: an A∞ algebra is an A∞ module
  over itself.
-/

open MulOpposite

namespace BorderedFloer.AInfinityModuleTest

variable {A W : Type*}

/-- The sum over the intervals of `j ≥ 1` neighbouring inputs, the first after `l` others: `μ` is
applied to the interval, and `f` to the inputs with the result in its place. -/
def insertSum [AddCommMonoid W] (μ : List A → A) (f : List A → W) (as : List A) : W :=
  ∑ j ∈ Finset.Icc 1 as.length, ∑ l ∈ Finset.range (as.length + 1 - j),
    f (as.take l ++ μ ((as.drop l).take j) :: as.drop (l + j))

/-- Without inputs there is no interval. -/
theorem insertSum_nil [AddCommMonoid W] (μ : List A → A) (f : List A → W) : insertSum μ f [] = 0 :=
  rfl

/-- The intervals that begin with the first input, and the others. -/
theorem insertSum_cons [AddCommMonoid W] (μ : List A → A) (f : List A → W) (a : A) (as : List A) :
    insertSum μ f (a :: as) =
      ∑ j ∈ Finset.range (as.length + 1), f (μ (a :: as.take j) :: as.drop j) +
        insertSum μ (fun l => f (a :: l)) as := by
  have h : ∀ j ∈ Finset.Icc 1 (as.length + 1), ∑ l ∈ Finset.range (as.length + 1 + 1 - j),
      f ((a :: as).take l ++ μ (((a :: as).drop l).take j) :: (a :: as).drop (l + j)) =
        f (μ ((a :: as).take j) :: (a :: as).drop j) + ∑ l ∈ Finset.range (as.length + 1 - j),
          f (a :: (as.take l ++ μ ((as.drop l).take j) :: as.drop (l + j))) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    rw [Nat.sub_add_comm hj.2, Finset.sum_range_succ', add_comm]
    simp [Nat.add_right_comm _ 1 j]
  rw [insertSum, List.length_cons, Finset.sum_congr rfl h, Finset.sum_add_distrib,
    Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega), Nat.sub_self,
    Finset.sum_range_zero, add_zero, insertSum]
  congr 1
  rw [← Finset.sum_Icc_succ_top (by omega), ← Finset.Ico_add_one_right_eq_Icc,
    Finset.sum_Ico_eq_sum_range]
  simp [Nat.add_comm 1]

variable (k : Type*) [Ring k] [AddCommGroup A] [Module k A] [Module kᵐᵒᵖ A] {V : Type*}
  [AddCommGroup V] [Module kᵐᵒᵖ V]

/-- The source's A∞ algebras over the ground ring `k`: a bimodule with operations on all numbers of
inputs. -/
structure IsSourceAlgebra (μ : List A → A) : Prop where
  /-- There is no operation without inputs. -/
  nil : μ [] = 0
  /-- Additivity in each input. -/
  add : ∀ pre a b post, μ (pre ++ (a + b) :: post) = μ (pre ++ a :: post) + μ (pre ++ b :: post)
  /-- The ground ring moves between neighbouring inputs. -/
  middle : ∀ pre a (c : k) b post, μ (pre ++ op c • a :: b :: post) = μ (pre ++ a :: c • b :: post)
  /-- The ground ring moves from the first input to the value. -/
  head : ∀ (c : k) a post, μ (c • a :: post) = c • μ (a :: post)
  /-- The ground ring moves from the last input to the value. -/
  tail : ∀ pre a (c : k), μ (pre ++ [op c • a]) = op c • μ (pre ++ [a])
  /-- The relations. -/
  relation : ∀ as, insertSum μ μ as = 0

omit [AddCommGroup A] [Module k A] [Module kᵐᵒᵖ A] in
/-- The element `e` is a strict unit for the operations `μ`. -/
structure IsStrictUnit [Zero A] (μ : List A → A) (e : A) : Prop where
  /-- It is a unit on the left. -/
  left : ∀ a, μ [e, a] = a
  /-- It is a unit on the right. -/
  right : ∀ a, μ [a, e] = a
  /-- The other operations vanish on it. -/
  other : ∀ as : List A, as.length ≠ 2 → e ∈ as → μ as = 0

/-- The source's A∞ modules over the A∞ algebra with operations `μ`: a right module `V` over the
ground ring, with operations `m` on an element of `V` and any number of inputs. -/
structure IsSourceModule (μ : List A → A) (m : List A → V →+ V) : Prop where
  /-- Additivity in each input. -/
  add : ∀ pre a b post, m (pre ++ (a + b) :: post) = m (pre ++ a :: post) + m (pre ++ b :: post)
  /-- The ground ring moves between neighbouring inputs. -/
  middle : ∀ pre a (c : k) b post, m (pre ++ op c • a :: b :: post) = m (pre ++ a :: c • b :: post)
  /-- The ground ring moves from the first input to the module. -/
  head : ∀ (c : k) a post v, m (c • a :: post) v = m (a :: post) (op c • v)
  /-- The ground ring moves from the last input to the value. -/
  tail : ∀ pre a (c : k) v, m (pre ++ [op c • a]) v = op c • m (pre ++ [a]) v
  /-- The operation without inputs is linear over the ground ring. -/
  nil : ∀ (c : k) v, m [] (op c • v) = op c • m [] v
  /-- The relations. -/
  relation : ∀ (as : List A) v,
    ∑ j ∈ Finset.range (as.length + 1), m (as.drop j) (m (as.take j) v) +
      insertSum μ (fun l => m l v) as = 0

/-- The operations `m` of an A∞ module are strictly unital, for the strict unit `e`. -/
structure IsUnital (e : A) (m : List A → V →+ V) : Prop where
  /-- The unit acts as the identity. -/
  one : ∀ v, m [e] v = v
  /-- The higher operations vanish on the unit. -/
  other : ∀ as : List A, 2 ≤ as.length → e ∈ as → m as = 0

variable {k}

/-- An A∞ algebra is an A∞ module over itself: the first input is the element of the module.  A
strict unit of the algebra is one for this module. -/
theorem IsSourceAlgebra.isSourceModule {μ : List A → A} (h : IsSourceAlgebra k μ) :
    ∃ m : List A → A →+ A, (∀ as a, m as a = μ (a :: as)) ∧ IsSourceModule k μ m ∧
      ∀ e, IsStrictUnit μ e → IsUnital e m := by
  refine ⟨fun as => AddMonoidHom.mk' (fun a => μ (a :: as)) fun a b => h.add [] a b as,
    fun _ _ => rfl, ⟨fun pre a b post => AddMonoidHom.ext fun v => h.add (v :: pre) a b post,
      fun pre a c b post => AddMonoidHom.ext fun v => h.middle (v :: pre) a c b post,
      fun c a post v => (h.middle [] v c a post).symm, fun pre a c v => h.tail (v :: pre) a c,
      fun c v => h.tail [] v c, fun as v => ?_⟩,
    fun e he => ⟨he.right, fun as h₂ hm => AddMonoidHom.ext fun v => ?_⟩⟩
  · exact (insertSum_cons μ μ v as).symm.trans (h.relation _)
  · exact he.other (v :: as) (by simp; omega) (List.mem_cons_of_mem v hm)

end BorderedFloer.AInfinityModuleTest
