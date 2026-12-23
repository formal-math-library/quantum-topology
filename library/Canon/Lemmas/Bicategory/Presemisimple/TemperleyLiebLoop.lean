/-
The loops of the strand in the one-object bicategory of the Temperley–Lieb category.
-/
import Canon.Lemmas.CategoryTheory.Bicategory.LinearLoop
import Canon.Lemmas.CategoryTheory.Bicategory.MonoidalSingleObjAdjoint
import Canon.Lemmas.CategoryTheory.Bicategory.MonoidalSingleObjLinear
import Canon.Lemmas.TemperleyLieb.SimpleObject

/-!
# The strand of the Temperley–Lieb category as a 1-morphism

The Temperley–Lieb category over a field `k` with loop value `δ` is a linear monoidal category,
so it has a one-object bicategory.  The strand is its own adjoint there, through the cup and the
cap, and the two closed loops made from these adjunctions and the identity of the strand are
both the circle, `δ` times the empty diagram.  For any other choice of adjoints and of an
isomorphism, the two loops are `c * δ` and `c⁻¹ * δ` times the empty diagram, for a scalar `c`:
their product is always `δ ^ 2`.

## Main results

* `CategoryTheory.MonoidalSingleObj.strandAdjunction`: the adjunction of the strand with itself.
* `CategoryTheory.MonoidalSingleObj.strand_loop_left`,
  `CategoryTheory.MonoidalSingleObj.strand_loop_right`: the two loops of the standard choice.
* `CategoryTheory.MonoidalSingleObj.exists_smul_strand_loops`: the two loops of any choice.
-/

namespace CategoryTheory.MonoidalSingleObj

open MonoidalCategory TemperleyLiebB

attribute [local instance] preadditiveHom linearHom

universe u

variable (k : Type u) [Field k] (δ : k)

/-- The strand of the Temperley–Lieb category, as a 1-morphism of its one-object bicategory. -/
abbrev strand : MonoidalSingleObj.star (TLCat k δ) ⟶ MonoidalSingleObj.star (TLCat k δ) :=
  TLCat.obj k δ 1

/-- The strand is adjoint to itself: the unit is the cup and the counit is the cap. -/
noncomputable def strandAdjunction : Bicategory.Adjunction (strand k δ) (strand k δ) :=
  @adjunctionOfExactPairing _ _ _ (TLCat.obj k δ 1) (TLCat.obj k δ 1) (TLCat.exactPairing 1)

/-- The loop on the source side of the strand, for the cup, the cap and the identity of the
strand, is the circle: `δ` times the empty diagram. -/
theorem strand_loop_left :
    (strandAdjunction k δ).unit ≫ Bicategory.whiskerRight (Iso.refl (strand k δ)).hom
      (strand k δ) ≫ (strandAdjunction k δ).counit =
      δ • 𝟙 (𝟙 (MonoidalSingleObj.star (TLCat k δ))) := by
  rw [Iso.refl_hom, Bicategory.id_whiskerRight, Category.id_comp]
  exact TLCat.coevaluation_comp_evaluation_one

/-- The loop on the target side of the strand, for the cup, the cap and the identity of the
strand, is the circle: `δ` times the empty diagram. -/
theorem strand_loop_right :
    (strandAdjunction k δ).unit ≫ Bicategory.whiskerLeft (strand k δ)
      (Iso.refl (strand k δ)).inv ≫ (strandAdjunction k δ).counit =
      δ • 𝟙 (𝟙 (MonoidalSingleObj.star (TLCat k δ))) := by
  rw [Iso.refl_inv, Bicategory.whiskerLeft_id, Category.id_comp]
  exact TLCat.coevaluation_comp_evaluation_one

/-- For any right adjoint `g` of the strand, any right adjoint `h` of `g` and any isomorphism
from the strand to `h`, the loop on the source side is `c * δ` times the empty diagram, and `c`
times the loop on the target side is `δ` times the empty diagram, for one scalar `c`. -/
theorem exists_smul_strand_loops
    {g h : MonoidalSingleObj.star (TLCat k δ) ⟶ MonoidalSingleObj.star (TLCat k δ)}
    (adj₁ : Bicategory.Adjunction (strand k δ) g) (adj₂ : Bicategory.Adjunction g h)
    (i : strand k δ ≅ h) :
    ∃ c : k,
      adj₁.unit ≫ Bicategory.whiskerRight i.hom g ≫ adj₂.counit =
          (c * δ) • 𝟙 (𝟙 (MonoidalSingleObj.star (TLCat k δ))) ∧
        c • (adj₂.unit ≫ Bicategory.whiskerLeft g i.inv ≫ adj₁.counit) =
          δ • 𝟙 (𝟙 (MonoidalSingleObj.star (TLCat k δ))) := by
  obtain ⟨c, h₁, h₂⟩ := Bicategory.exists_smul_loops (C := MonoidalSingleObj (TLCat k δ))
    (fun p _ _ t η => MonoidalLinear.whiskerLeft_smul (C := TLCat k δ) p t η)
    (fun t η r => MonoidalLinear.smul_whiskerRight (C := TLCat k δ) t η r)
    (strandAdjunction k δ) (strandAdjunction k δ) (Iso.refl (strand k δ)) adj₁ adj₂ i
    (Iso.refl (strand k δ)) (TLCat.exists_eq_smul_id card_diagram_one)
  refine ⟨c, ?_, ?_⟩
  · rw [h₁, strand_loop_left, smul_smul]
  · rw [← h₂, strand_loop_right]

end CategoryTheory.MonoidalSingleObj
