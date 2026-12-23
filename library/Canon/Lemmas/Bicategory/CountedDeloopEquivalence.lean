import Canon.CategoryTheory.Bicategory.Basic
import Canon.Lemmas.Bicategory.CountedDeloop

/-!
# Equivalent homomorphisms of counted deloopings

In the bicategory of homomorphisms between two counted deloopings `CountedDeloop K` and
`CountedDeloop L`, two homomorphisms that agree on 2-cells and whose constraints are `0` are
equivalent objects, whatever they do on 1-cells: every 1-cell of `CountedDeloop L` is
isomorphic to every other by the 2-cell `0`.

* `CountedDeloop.transOfEq P Q _ _ _ _ _ n`: the transformation from `P` to `Q` with component
  the 1-cell `n` and naturality 2-cells `0`.
* `CountedDeloop.equivalent_of_map₂_eq`: `P` and `Q` are equivalent.
-/

universe u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace CategoryTheory.Bicategory.CountedDeloop

variable {K L : Type u} [AddCommGroup K] [AddCommGroup L]

/-- The transformation with component the 1-cell `n` and naturality 2-cells `0` between two
homomorphisms of counted deloopings that agree on 2-cells and whose constraints are `0`. -/
def transOfEq (P Q : CountedDeloop K ⥤ᵖ CountedDeloop L)
    (h₂ : ∀ {x y : CountedDeloop K} {f g : x ⟶ y} (η : f ⟶ g),
      val (P.map₂ η) = val (Q.map₂ η))
    (hP₁ : ∀ a, val (P.mapId a).hom = 0) (hQ₁ : ∀ a, val (Q.mapId a).hom = 0)
    (hP₂ : ∀ {a b c : CountedDeloop K} (f : a ⟶ b) (g : b ⟶ c), val (P.mapComp f g).hom = 0)
    (hQ₂ : ∀ {a b c : CountedDeloop K} (f : a ⟶ b) (g : b ⟶ c), val (Q.mapComp f g).hom = 0)
    (n : ℕ) : P ⟶ Q where
  app _ := ⟨n⟩
  naturality _ := zeroIso₂ _ _
  naturality_naturality η := val_injective (by
    simp only [val_comp, val_whiskerLeft, val_whiskerRight, val_zeroIso₂_hom, h₂ η,
      add_zero, zero_add])
  naturality_id a := val_injective (by
    simp only [val_comp, val_whiskerLeft, val_whiskerRight, val_zeroIso₂_hom, hP₁ a, hQ₁ a,
      val_leftUnitor_hom, val_rightUnitor_inv, add_zero])
  naturality_comp f g := val_injective (by
    simp only [val_comp, val_whiskerLeft, val_whiskerRight, val_zeroIso₂_hom, hP₂ f g,
      hQ₂ f g, val_associator_hom, val_associator_inv, add_zero])

/-- The naturality 2-cells of `transOfEq P Q _ _ _ _ _ n` are `0`. -/
@[simp] theorem val_transOfEq_naturality_hom (P Q : CountedDeloop K ⥤ᵖ CountedDeloop L)
    (h₂ : ∀ {x y : CountedDeloop K} {f g : x ⟶ y} (η : f ⟶ g),
      val (P.map₂ η) = val (Q.map₂ η))
    (hP₁ : ∀ a, val (P.mapId a).hom = 0) (hQ₁ : ∀ a, val (Q.mapId a).hom = 0)
    (hP₂ : ∀ {a b c : CountedDeloop K} (f : a ⟶ b) (g : b ⟶ c), val (P.mapComp f g).hom = 0)
    (hQ₂ : ∀ {a b c : CountedDeloop K} (f : a ⟶ b) (g : b ⟶ c), val (Q.mapComp f g).hom = 0)
    (n : ℕ) {x y : CountedDeloop K} (f : x ⟶ y) :
    val ((transOfEq P Q h₂ hP₁ hQ₁ hP₂ hQ₂ n).naturality f).hom = (0 : L) :=
  rfl

/-- Two homomorphisms of counted deloopings that agree on 2-cells and whose constraints are `0`
are equivalent in the bicategory of homomorphisms, whatever they do on 1-cells. -/
theorem equivalent_of_map₂_eq (P Q : CountedDeloop K ⥤ᵖ CountedDeloop L)
    (h₂ : ∀ {x y : CountedDeloop K} {f g : x ⟶ y} (η : f ⟶ g),
      val (P.map₂ η) = val (Q.map₂ η))
    (hP₁ : ∀ a, val (P.mapId a).hom = 0) (hQ₁ : ∀ a, val (Q.mapId a).hom = 0)
    (hP₂ : ∀ {a b c : CountedDeloop K} (f : a ⟶ b) (g : b ⟶ c), val (P.mapComp f g).hom = 0)
    (hQ₂ : ∀ {a b c : CountedDeloop K} (f : a ⟶ b) (g : b ⟶ c), val (Q.mapComp f g).hom = 0) :
    Bicategory.Equivalent (CountedDeloop K ⥤ᵖ CountedDeloop L) P Q := by
  refine ⟨transOfEq P Q h₂ hP₁ hQ₁ hP₂ hQ₂ 0,
    transOfEq Q P (fun η => (h₂ η).symm) hQ₁ hP₁ hQ₂ hP₂ 0, ⟨?_⟩, ⟨?_⟩⟩
  · exact Pseudofunctor.StrongTrans.isoMk (fun a => zeroIso₂ _ _) (fun f => val_injective
      (show ((0 : L) + (0 + (0 + (0 + (0 + 0))))) = (0 + 0) + 0 by simp only [add_zero]))
  · exact Pseudofunctor.StrongTrans.isoMk (fun a => zeroIso₂ _ _) (fun f => val_injective
      (show ((0 : L) + (0 + 0)) = (0 + (0 + (0 + (0 + 0)))) + 0 by simp only [add_zero]))

end CategoryTheory.Bicategory.CountedDeloop
