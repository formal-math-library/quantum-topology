import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.Presentation
import Canon.Lemmas.Bicategory.PointwiseEquivalence

/-!
# Fully dual data with a rigid coevaluation

If the coevaluation has no automorphisms but the identity, then neither has the turned one, as
turning is invertible, and so any two cusps satisfy the swallowtail.

## Main definitions

* `CobordismLow.FullyDualData.ofRigid`: fully dual data from any cusps and two adjunctions.

## Main results

* `CobordismLow.eq_id_comp_of_iso`: rigidity passes to composites with invertible 1-morphisms.
-/

open CategoryTheory Bicategory Canon Canon.SymmetricMonoidalBicategoryData

namespace CobordismLow

universe w v u

variable {B : Type u} [Bicategory.{w, v} B]

/-- A 1-morphism without automorphisms has none after an invertible 1-morphism. -/
theorem eq_id_comp_of_iso {a b b' : B} {c : a ⟶ b} {g : b ⟶ b'} {g' : b' ⟶ b} (η : g ≫ g' ≅ 𝟙 b)
    (ε : g' ≫ g ≅ 𝟙 b') (h : ∀ x : c ⟶ c, IsIso x → x = 𝟙 c) (x : c ≫ g ⟶ c ≫ g) [IsIso x] :
    x = 𝟙 (c ≫ g) := by
  let e : b' ≌ b := Bicategory.Equivalence.mkOfAdjointifyCounit ε.symm η
  refine e.whiskerRight_cancel ?_
  let i : (c ≫ g) ≫ g' ≅ c := α_ c g g' ≪≫ whiskerLeftIso c η ≪≫ ρ_ c
  have := h (i.inv ≫ x ▷ g' ≫ i.hom) inferInstance
  rw [Iso.inv_comp_eq, Category.comp_id] at this
  change x ▷ g' = 𝟙 (c ≫ g) ▷ g'
  rw [id_whiskerRight, ← cancel_mono i.hom, Category.id_comp]
  exact this

variable [SymmetricMonoidalBicategoryData B]

/-- The swallowtail holds where the coevaluation has no automorphisms. -/
theorem swallowtailCell_eq_id {a b : B} {e : tensorObj a b ⟶ unit} {c : unit ⟶ tensorObj b a}
    (p : zigzagFst e c ≅ 𝟙 a) (q : zigzagSnd e c ≅ 𝟙 b) (h : ∀ x : c ⟶ c, IsIso x → x = 𝟙 c) :
    swallowtailCell e c p.inv q.hom = 𝟙 c :=
  have : IsIso (tensorHom₂ (𝟙 (𝟙 b)) p.inv) :=
    @PrelaxFunctor.map₂_isIso _ _ _ _ _ _ _ _ _ _
      ((isIso_prod_iff _ _).2 ⟨inferInstance, inferInstance⟩)
  have : IsIso (tensorHom₂ q.hom (𝟙 (𝟙 a))) :=
    @PrelaxFunctor.map₂_isIso _ _ _ _ _ _ _ _ _ _
      ((isIso_prod_iff _ _).2 ⟨inferInstance, inferInstance⟩)
  h _ inferInstance

/-- Fully dual data from a coevaluation without automorphisms, any two cusps and the two
adjunctions of the evaluation. -/
abbrev FullyDualData.ofRigid {plus minus : B} (ev : tensorObj plus minus ⟶ unit)
    (coev evRight evLeft : unit ⟶ tensorObj plus minus)
    (h : ∀ x : coev ⟶ coev, IsIso x → x = 𝟙 coev)
    (p : zigzagFst ev (coev ≫ braiding plus minus) ≅ 𝟙 plus)
    (q : zigzagSnd ev (coev ≫ braiding plus minus) ≅ 𝟙 minus)
    (adjRight : ev ⊣ evRight) (adjLeft : evLeft ⊣ ev) : FullyDualData B where
  plus := plus
  minus := minus
  ev := ev
  coev := coev
  evRight := evRight
  evLeft := evLeft
  cuspPlus := p
  cuspMinus := q
  adjRight := adjRight
  adjLeft := adjLeft
  swallowtail := swallowtailCell_eq_id p q fun x _ ↦
    eq_id_comp_of_iso (syllepsis plus minus).symm (syllepsis minus plus).symm h x

end CobordismLow
