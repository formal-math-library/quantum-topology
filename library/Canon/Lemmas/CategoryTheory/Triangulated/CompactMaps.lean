import Canon.Lemmas.CategoryTheory.Triangulated.CompactThick
import Mathlib.CategoryTheory.Triangulated.TStructure.Basic

/-!
# Maps out of compact objects

In a triangulated category let a family of classes of objects get smaller and smaller.  If each
member of a set of compact generators has no maps to the objects of a late class, then so has each
compact object.

## Main results

* `CategoryTheory.Triangulated.CompactThick.exists_forall_eq_zero_of_generators`
* `CategoryTheory.Triangulated.TStructure.exists_forall_le_eq_zero`: objects in low degrees.
-/

universe w v u

namespace CategoryTheory.Triangulated

open Limits Pretriangulated CompactThick
open scoped ZeroObject

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

namespace CompactThick

variable {J : Type*} (K : J → ObjectProperty C)

/-- The objects without maps to those of one of the classes. -/
def orthogonalToSome : ObjectProperty C := fun E => ∃ j, ∀ Z, K j Z → ∀ f : E ⟶ Z, f = 0

instance : (orthogonalToSome K).IsStableUnderRetracts where
  of_retract h := fun ⟨j, hj⟩ => ⟨j, fun Z hZ f => by
    rw [← cancel_epi h.r, hj Z hZ (h.r ≫ f), comp_zero]⟩

variable {K} [Nonempty J] (hK : ∀ i j, ∃ l, K l ≤ K i ⊓ K j)
  (hs : ∀ j (n : ℤ), ∃ l, ∀ Z, K l Z → K j (Z⟦n⟧))
include hK hs

/-- These objects are a triangulated subcategory. -/
theorem isTriangulated_orthogonalToSome : (orthogonalToSome K).IsTriangulated where
  exists_zero := ⟨0, isZero_zero C, Classical.arbitrary J, fun _ _ _ =>
    (isZero_zero C).eq_of_src _ _⟩
  isStableUnderShiftBy n := ⟨fun E ⟨j, hj⟩ => by
    obtain ⟨l, hl⟩ := hs j (-n)
    refine ⟨l, fun Z hZ f => (shiftFunctor C (-n)).map_injective ?_⟩
    rw [Functor.map_zero, ← cancel_epi (shiftShiftNeg E n).inv, comp_zero]
    exact hj _ (hl Z hZ) _⟩
  ext₂' T hT := fun ⟨i, hi⟩ ⟨j, hj⟩ => ObjectProperty.le_isoClosure _ _ <| by
    obtain ⟨l, hl⟩ := hK i j
    refine ⟨l, fun Z hZ f => ?_⟩
    obtain ⟨g, rfl⟩ := Triangle.yoneda_exact₂ T hT f (hi Z (hl Z hZ).1 _)
    rw [hj Z (hl Z hZ).2 g, comp_zero]

/-- **Maps out of compact objects** to the objects of late classes vanish if those out of compact
generators do. -/
theorem exists_forall_eq_zero_of_generators [IsTriangulated C] [HasCoproducts.{w} C]
    [LocallySmall.{w} C] {ι : Type w} (G : ι → C) (hc : ∀ i, factorsFiniteSums.{w} C (G i))
    (hgen : ∀ X : C, (∀ (i : ι) (n : ℤ) (f : (G i)⟦n⟧ ⟶ X), f = 0) → IsZero X)
    (hG : ∀ i, ∃ j, ∀ Z, K j Z → ∀ f : G i ⟶ Z, f = 0) {E : C} (hE : factorsFiniteSums.{w} C E) :
    ∃ j, ∀ Z, K j Z → ∀ f : E ⟶ Z, f = 0 :=
  have := isTriangulated_orthogonalToSome hK hs
  prop_of_factorsFiniteSums G (orthogonalToSome K) hc hG hgen hE

end CompactThick

/-- Compact objects have no maps to objects in low degrees if compact generators have none. -/
theorem TStructure.exists_forall_le_eq_zero [IsTriangulated C] [HasCoproducts.{w} C]
    [LocallySmall.{w} C] (t : TStructure C) {ι : Type w} (G : ι → C)
    (hc : ∀ i, factorsFiniteSums.{w} C (G i))
    (hgen : ∀ X : C, (∀ (i : ι) (n : ℤ) (f : (G i)⟦n⟧ ⟶ X), f = 0) → IsZero X)
    (hG : ∀ i, ∃ n, ∀ Z, t.le n Z → ∀ f : G i ⟶ Z, f = 0) {E : C}
    (hE : factorsFiniteSums.{w} C E) : ∃ n, ∀ Z, t.le n Z → ∀ f : E ⟶ Z, f = 0 :=
  exists_forall_eq_zero_of_generators (K := t.le) (fun i j => ⟨min i j,
    le_inf (t.le_monotone (min_le_left i j)) (t.le_monotone (min_le_right i j))⟩)
    (fun j n => ⟨j + n, fun Z hZ => t.le_shift (j + n) n j (by lia) Z hZ⟩) G hc hgen hG hE

end CategoryTheory.Triangulated
