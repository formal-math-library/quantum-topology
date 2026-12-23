/-
Coproducts of families of objects that are zero outside a finite set of indices.
-/
import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms

/-!
# Coproducts of families with finite support

In a category with zero morphisms and finite coproducts, a family of objects indexed by any type
has a coproduct as soon as all its members outside a finite set of indices are zero objects: the
coproduct of the members inside the finite set, with the zero morphisms as the inclusions of the
other members.
-/

namespace CategoryTheory.Limits

variable {C : Type*} [Category C] [HasZeroMorphisms C]

open Classical in
/-- A family of objects all of whose members outside a finite set of indices are zero objects has
a coproduct, as soon as finite coproducts exist. -/
theorem hasCoproduct_of_isZero_of_finite [HasFiniteCoproducts C] {J : Type*} (f : J → C)
    (s : Set J) (hs : s.Finite) (hf : ∀ j, j ∉ s → IsZero (f j)) : HasCoproduct f := by
  have : Finite s := hs
  let c : Cofan f := Cofan.mk (∐ fun j : s => f j)
    (fun j => if h : j ∈ s then Sigma.ι (fun j : s => f j) ⟨j, h⟩ else 0)
  refine ⟨⟨c, Cofan.IsColimit.mk c (fun t => Sigma.desc fun j : s => t.inj j) ?_ ?_⟩⟩
  · intro t j
    by_cases h : j ∈ s
    · simp [c, h]
    · exact (hf j h).eq_of_src _ _
  · intro t m hm
    refine Sigma.hom_ext (f := fun j : s => f j) _ _ fun j => ?_
    have h1 := hm j.1
    have h2 : c.inj j.1 = Sigma.ι (fun j : s => f j) j := by
      simp only [c, Cofan.inj, Cofan.mk_ι_app, j.2, dif_pos]
    rw [h2] at h1
    rw [h1, Sigma.ι_desc]

end CategoryTheory.Limits
