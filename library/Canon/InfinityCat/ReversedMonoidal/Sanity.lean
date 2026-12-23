/-
Tests of the reverse of a monoidal infinity-category.
-/
import Canon.InfinityCat.ReversedMonoidal
import Canon.InfinityCat.MonoidalTensor.Sanity
import Canon.Lemmas.InfinityCat.ReversedMonoidal

/-!
# Tests of the reverse of a monoidal infinity-category

Reversing twice gives back the map, the reverse of a monoidal infinity-category is monoidal
with the same underlying infinity-category, and its tensor products take the two variables in
the opposite order: for the monoidal infinity-category of a monoid `M` the product of `x` and
`y` in the reverse is `y * x`.  For a commutative monoid nothing is changed by this, while for
the permutations of three points the reverse differs from the original.
-/

namespace InfinityCat

namespace ReversedMonoidalSanity

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

open MonoidNerve

/-- Reversing twice gives back the map. -/
theorem reversedMonoidal_reversedMonoidal {C : SSet.{u}} (p : C ⟶ NDelta.{u} 1) :
    reversedMonoidal (reversedMonoidal p) = p := by
  rw [reversedMonoidal, reversedMonoidal, Category.assoc, NDelta.reverse_reverse,
    Category.comp_id]

/-- The reverse of a monoidal infinity-category is one. -/
theorem isDeltaMonoidal_reversedMonoidal {C : SSet.{u}} {p : C ⟶ NDelta.{u} 1}
    (hp : IsDeltaMonoidal 1 p) : IsDeltaMonoidal 1 (reversedMonoidal p) :=
  hp.reversedMonoidal

/-- Over every vertex the fibre is unchanged. -/
theorem fibre_reversedMonoidal_le {C : SSet.{u}} (p : C ⟶ NDelta.{u} 1)
    (I : Fin 1 → SimplexCategory) :
    fibre (reversedMonoidal p) (NDelta.pt I) = fibre p (NDelta.pt I) := by
  have h : ∀ q : C ⟶ NDelta.{u} 1,
      fibre q (NDelta.pt I) ≤ fibre (reversedMonoidal q) (NDelta.pt I) := by
    intro q
    have := range_le_fibre (reversedMonoidal q) (NDelta.pt I) (fibre q (NDelta.pt I)).ι (by
      rw [reversedMonoidal, ← Category.assoc, fibre_ι_comp, const_comp, NDelta.reverse_app_pt])
    exact fun Δ x hx => this Δ ⟨⟨x, hx⟩, rfl⟩
  refine le_antisymm ?_ (h p)
  have := h (reversedMonoidal p)
  rwa [reversedMonoidal_reversedMonoidal] at this

/-- For the monoidal infinity-category of a monoid, the reverse has a tensor product that
multiplies in the opposite order. -/
theorem exists_isMonoidalProduct_reversed_proj (M : Type u) [Monoid M] :
    ∃ (e : (deltaUnderlying 1 (reversedMonoidal (proj M)) : SSet.{u}) ≅
        (deltaUnderlying 1 (proj M) : SSet.{u}))
      (T : (deltaUnderlying 1 (reversedMonoidal (proj M)) : SSet.{u}) ⊗
          (deltaUnderlying 1 (reversedMonoidal (proj M)) : SSet.{u}) ⟶
        (deltaUnderlying 1 (reversedMonoidal (proj M)) : SSet.{u})),
      e.hom ≫ (deltaUnderlying 1 (proj M)).ι =
          (deltaUnderlying 1 (reversedMonoidal (proj M))).ι ∧
        IsMonoidalProduct (reversedMonoidal (proj M)) T ∧
        ∀ x y, element M (e.hom.app (op ⦋0⦌) (T.app (op ⦋0⦌) (x, y))) =
          element M (e.hom.app _ y) * element M (e.hom.app _ x) := by
  obtain ⟨e, he, hT⟩ := (MonoidalTensorSanity.isMonoidalProduct_mulMap M).exists_reversedMonoidal
  refine ⟨e, _, he, hT, fun x y => ?_⟩
  have h := congrArg (fun φ : (deltaUnderlying 1 (proj M) : SSet.{u}) ⟶ _ =>
    φ.app (op ⦋0⦌) ((mulMap M).app (op ⦋0⦌) (e.hom.app _ y, e.hom.app _ x))) e.inv_hom_id
  exact (congrArg (element M) h).trans (element_mulMap M _ _)

/-- The reverse is another monoidal structure: for the permutations of three points it differs
from the original. -/
theorem reversedMonoidal_proj_perm_ne :
    reversedMonoidal (proj (Equiv.Perm (Fin 3))) ≠ proj (Equiv.Perm (Fin 3)) := by
  intro heq
  obtain ⟨e, T, he, hT, hval⟩ := exists_isMonoidalProduct_reversed_proj (Equiv.Perm (Fin 3))
  revert e T
  rw [heq]
  intro e T he hT hval
  have he' : e.hom = 𝟙 _ := by
    rw [← cancel_mono (deltaUnderlying 1 (proj (Equiv.Perm (Fin 3)))).ι, he, Category.id_comp]
  let a := object (Equiv.Perm (Fin 3)) (Equiv.swap (0 : Fin 3) 1)
  let b := object (Equiv.Perm (Fin 3)) (Equiv.swap (1 : Fin 3) 2)
  have h₁ := (MonoidalTensorSanity.isMonoidalProduct_proj_iff _ T).1 hT a b
  have h₂ := hval a b
  rw [he'] at h₂
  have h₃ : element (Equiv.Perm (Fin 3)) a * element (Equiv.Perm (Fin 3)) b =
      element (Equiv.Perm (Fin 3)) b * element (Equiv.Perm (Fin 3)) a := h₁.symm.trans h₂
  simp only [a, b, element_object] at h₃
  revert h₃
  decide

end ReversedMonoidalSanity

end InfinityCat
