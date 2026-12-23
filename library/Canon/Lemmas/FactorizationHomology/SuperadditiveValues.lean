import Canon.InfinityCat.SymmetricMonoidalCategory
import Canon.Lemmas.FactorizationHomology.OpenFamiliesSum
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Set.Semiring

/-!
# Superadditive functions on opens

The families of elements of an ordered commutative monoid as a symmetric monoidal ∞-category,
and some superadditive functions on opens: the value concentrated at a point, the strata met by
an open, the number of points of an open and the value `⊤` on infinite opens.

## Main definitions

* `FactorizationHomology.sumCategory L`: the symmetric monoidal ∞-category of families.
* `FactorizationHomology.pointIndicator`, `FactorizationHomology.strataMet`,
  `FactorizationHomology.pointCount`, `FactorizationHomology.infiniteValue`: the functions.
-/

open CategoryTheory SSet TopologicalSpace InfinityCat

namespace FactorizationHomology

universe u

/-- The families of elements of an ordered commutative monoid, as a symmetric monoidal
∞-category. -/
noncomputable def sumCategory (L : Type u) [AddCommMonoid L] [PartialOrder L]
    [IsOrderedAddMonoid L] : SymmetricMonoidalInfinityCategory.{u} :=
  ⟨nerve (SumFam L), SumFam.proj L, SumFam.isSymmetricMonoidal_proj L⟩

open scoped Classical in
/-- The value of the algebra concentrated at `x`: `1` on the opens containing `x`. -/
noncomputable def pointIndicator {X : Type} [TopologicalSpace X] (x : X) (U : Opens X) : ℕ∞ :=
  if x ∈ U then 1 else 0

/-- The algebra concentrated at a point is superadditive. -/
theorem isSuperadditive_pointIndicator {X : Type} [TopologicalSpace X] (x : X) :
    IsSuperadditive (pointIndicator x) := by
  intro k U V hU hV
  by_cases h : ∃ a, x ∈ U a
  · obtain ⟨a, ha⟩ := h
    rw [Finset.sum_eq_single a (fun b _ hb => ?_) fun h' => absurd (Finset.mem_univ a) h']
    · rw [pointIndicator, pointIndicator, if_pos ha, if_pos (hV a ha)]
    · exact if_neg fun hxb => Set.disjoint_left.1 (hU hb) hxb ha
  · push Not at h
    refine le_of_eq_of_le (Finset.sum_eq_zero fun a _ => if_neg (h a)) ?_
    exact zero_le

/-- Sets under union are an ordered monoid. -/
instance isOrderedAddMonoidSets (α : Type u) : IsOrderedAddMonoid (SetSemiring α) :=
  CanonicallyOrderedAdd.toIsOrderedAddMonoid

/-- The strata met by an open, in sets under union. -/
def strataMet {X : Type} [TopologicalSpace X] {α : Type} (s : X → α) (U : Opens X) :
    SetSemiring α :=
  (s '' U).up

/-- The strata met by disjoint opens in `V` are met by `V`. -/
theorem isSuperadditive_strataMet {X : Type} [TopologicalSpace X] {α : Type} (s : X → α) :
    IsSuperadditive (strataMet s) := fun _ _ V _ hV =>
  Finset.sum_induction _ (fun A => A ≤ strataMet s V) (fun _ _ => Set.union_subset)
    (Set.empty_subset _) fun a _ => Set.image_mono (hV a)

/-- The number of points of an open of a finite space. -/
noncomputable def pointCount {X : Type} [TopologicalSpace X] [Fintype X] (U : Opens X) : ℕ∞ :=
  ∑ x, pointIndicator x U

/-- The number of points is superadditive. -/
theorem isSuperadditive_pointCount {X : Type} [TopologicalSpace X] [Fintype X] :
    IsSuperadditive (pointCount (X := X)) := fun k U V hU hV => by
  simp only [pointCount]
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun x _ => isSuperadditive_pointIndicator x k U V hU hV

/-- The constant value `⊤` is superadditive. -/
theorem isSuperadditive_top {X : Type} [TopologicalSpace X] :
    IsSuperadditive fun _ : Opens X => (⊤ : ℕ∞) := fun _ _ _ _ _ => le_top

/-- The constant value `0`, the unit, is superadditive. -/
theorem isSuperadditive_zero {X : Type} [TopologicalSpace X] :
    IsSuperadditive fun _ : Opens X => (0 : ℕ∞) := fun _ _ _ _ _ => by simp

open scoped Classical in
/-- The value `⊤` on infinite opens and `0` on finite ones. -/
noncomputable def infiniteValue (U : Opens ℕ) : ℕ∞ :=
  if (U : Set ℕ).Infinite then ⊤ else 0

/-- The value on infinite opens is superadditive. -/
theorem isSuperadditive_infiniteValue : IsSuperadditive infiniteValue := fun k U V _ hV => by
  by_cases h : (V : Set ℕ).Infinite
  · exact le_of_le_of_eq le_top (if_pos h).symm
  · refine le_of_eq_of_le (Finset.sum_eq_zero fun a _ => if_neg fun ha => h ?_) zero_le
    exact ha.mono (hV a)

end FactorizationHomology
