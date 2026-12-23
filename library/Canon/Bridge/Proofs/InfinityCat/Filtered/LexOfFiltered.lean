import Canon.AlgebraicTopology.Quasicategory.IndCompletion
import Canon.Bridge.Proofs.InfinityCat.Representability.Representable
import Canon.Lemmas.InfinityCat.Filtered.LexOfFiltered

/-!
# Presheaves with filtered elements are left exact

Every space is the colimit of a constant diagram at the point, and the elements of a presheaf are
the objects under the point.  So a presheaf with cofiltered elements preserves finite limits
(Lurie, Higher Topos Theory, 5.3.5.4).

## Main results

* `SSet.presheaves.isLeftExact_of_isCardinalFiltered_elements_op`
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite SSet

namespace SSet

open InfinityCat

/-- A presheaf on a quasicategory whose quasicategory of elements has filtered opposite is left
exact. -/
theorem presheaves.isLeftExact_of_isCardinalFiltered_elements_op {C : SSet.{u + 1}}
    [Quasicategory C] {X : (presheaves.{u} C) _⦋0⦌}
    (hX : IsCardinalFiltered.{w} Cardinal.aleph0 (presheaves.elements X).op) :
    IsLeftExact (homOfVertex X) := by
  have : Quasicategory C.op := JoyalHorn.quasicategory_op
  have : Quasicategory kanComplexNerve.{u} := quasicategory_kanComplexNerve
  obtain ⟨Φ, hΦ⟩ := exists_comma_to_underObjects (homOfVertex X) kanComplexNerve.point.{u}
  refine isLeftExact_of_finite_cones (fun N _ v => ?_) exists_isColimitCocone_const_point
  obtain ⟨v', rfl⟩ := hΦ v
  obtain ⟨y, H, hH₀, hH₁⟩ := exists_cone_of_isCardinalFiltered_op hX N v'
  exact ⟨Φ.app _ y, H ≫ Φ, by rw [reassoc_of% hH₀, const_comp], by rw [reassoc_of% hH₁]⟩

end SSet
