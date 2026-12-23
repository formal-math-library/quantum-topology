/-
Functors additive in each slot on integer multiples of identities.
-/
import Canon.Lemmas.BarNatan.SlotAdditive

/-!
# Functors additive in each slot and multiples of identities

Two computations with a functor `F : (∀ i, C i) ⥤ C'` that is additive in each slot
(`BarNatan.IsSlotAdditive`), used to evaluate the differentials of the operation of a planar arc
diagram on complexes whose differentials are multiples of identities.

## Main results

* `BarNatan.IsSlotAdditive.map_eq_zsmul_id`: a family that is a multiple of the identity in one
  slot and the identity in the others is sent to that multiple of the identity.
* `BarNatan.IsSlotAdditive.sum_zsmul_map_ite`: in a signed sum over the slots of the values of
  `F` at the families with one moving entry, only one slot contributes when the moving entries
  of the other slots vanish.
-/

open CategoryTheory

namespace BarNatan

namespace IsSlotAdditive

universe v v' u u'

variable {ι : Type} [DecidableEq ι]
variable {C : ι → Type u} [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)]
variable {C' : Type u'} [Category.{v'} C'] [Preadditive C']
variable {F : (∀ i, C i) ⥤ C'}

/-- A functor additive in each slot sends a family that is an integer multiple of the identity
in one slot and the identity in every other slot to that multiple of the identity. -/
theorem map_eq_zsmul_id (hF : IsSlotAdditive F) (X : ∀ i, C i) (i₀ : ι) (m : ℤ)
    (f : ∀ i, X i ⟶ X i) (h₀ : f i₀ = m • 𝟙 (X i₀)) (h : ∀ i, i ≠ i₀ → f i = 𝟙 (X i)) :
    F.map (f : X ⟶ X) = m • 𝟙 (F.obj X) := by
  have hf : f = Function.update (fun i => 𝟙 (X i)) i₀ (m • 𝟙 (X i₀)) := by
    funext i
    by_cases hi : i = i₀
    · subst hi
      rw [Function.update_self]
      exact h₀
    · rw [Function.update_of_ne hi]
      exact h i hi
  rw [hf, hF.map_update_zsmul, Function.update_eq_self]
  exact congrArg _ (F.map_id X)

/-- Take, for every slot `i`, the family of morphisms that has the entry `g i` in the slot `i`
and the entries of `e` in the other slots.  If `g` vanishes in every slot other than `i₀`, then
in a signed sum of the values of a functor additive in each slot at these families only the
slot `i₀` contributes. -/
theorem sum_zsmul_map_ite [Fintype ι] (hF : IsSlotAdditive F) (s : ι → ℤ) {X Y : ∀ i, C i}
    (g e : ∀ i, X i ⟶ Y i) (i₀ : ι) (h : ∀ i, i ≠ i₀ → g i = 0) :
    ∑ i, s i • F.map ((fun l => if l = i then g l else e l : ∀ l, X l ⟶ Y l) : X ⟶ Y) =
      s i₀ • F.map ((fun l => if l = i₀ then g l else e l : ∀ l, X l ⟶ Y l) : X ⟶ Y) := by
  refine Finset.sum_eq_single i₀ (fun i _ hi => ?_) (fun h' => absurd (Finset.mem_univ _) h')
  rw [hF.map_eq_zero _ i ((if_pos rfl).trans (h i hi)), smul_zero]

end IsSlotAdditive

end BarNatan
