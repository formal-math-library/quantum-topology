import Canon.CategoryTheory.Enriched.FunctorCategory
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Group.Nat.Defs

universe w u u₁ u₃

open CategoryTheory MonoidalCategory

namespace EnrichedWidening

section Printed

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [SymmetricCategory V]
  {C : Type u₁} [EnrichedCategory V C] {E : Type u₃} [EnrichedCategory V E]

/-- Over a symmetric `V`, the tensor product of `V`-categories is the printed one: the
hom-object from `(c, e)` to `(c', e')` is `C(c, c') ⊗ E(e, e')`, and composition is the middle
interchange, written with the inverse of the symmetry, followed by the compositions of `C` and
`E`; so the side of the symmetry taken does not matter. -/
theorem enrichedTensorProduct_printed (c c' c'' : C) (e e' e'' : E) :
    EnrichedCategory.Hom (V := V) (C := EnrichedTensorProduct V C E) (c, e) (c', e') =
        ((c ⟶[V] c') ⊗ (e ⟶[V] e')) ∧
      eComp V (C := EnrichedTensorProduct V C E) (c, e) (c', e') (c'', e'') =
        ((α_ _ _ _).hom ≫ _ ◁ (α_ _ _ _).inv ≫
            _ ◁ (β_ (c' ⟶[V] c'') (e ⟶[V] e')).inv ▷ _ ≫ _ ◁ (α_ _ _ _).hom ≫
            (α_ _ _ _).inv) ≫
          (eComp V c c' c'' ⊗ₘ eComp V e e' e'') := by
  refine ⟨rfl, ?_⟩
  change tensorμ _ _ _ _ ≫ _ = _
  rw [tensorμ, SymmetricCategory.braiding_swap_eq_inv_braiding]
  rfl

end Printed

section Wider

/-- The base outside the print: the discrete monoidal category of the natural numbers under
addition (written multiplicatively), braided by commutativity. -/
abbrev NatAdd := Discrete (Multiplicative ℕ)

/-- The base `NatAdd` is not closed: an evaluation `1 + [1, 0] → 0` would need `1 + n = 0`. -/
theorem natAdd_not_closed : IsEmpty (MonoidalClosed NatAdd) := by
  refine ⟨fun h => ?_⟩
  let X : NatAdd := Discrete.mk (Multiplicative.ofAdd 1)
  let Z : NatAdd := Discrete.mk (Multiplicative.ofAdd 0)
  have e : (X ⊗ (ihom X).obj Z).as = Z.as := Discrete.eq_of_hom ((ihom.ev X).app Z)
  have e' : Multiplicative.toAdd (Multiplicative.ofAdd 1 * ((ihom X).obj Z).as) = 0 := by
    change Multiplicative.toAdd (X ⊗ (ihom X).obj Z).as = 0
    rw [e]
    rfl
  rw [toAdd_mul, toAdd_ofAdd] at e'
  omega

/-- The `NatAdd`-category on two objects all of whose hom-objects are the unit. -/
@[reducible] def unitHoms :EnrichedCategory NatAdd Bool where
  Hom _ _ := 𝟙_ NatAdd
  id _ := 𝟙 _
  comp _ _ _ := (λ_ _).hom
  id_comp _ _ := Subsingleton.elim _ _
  comp_id _ _ := Subsingleton.elim _ _
  assoc _ _ _ _ := Subsingleton.elim _ _

attribute [local instance] unitHoms

/-- The tensor product of the `NatAdd`-category `unitHoms` with itself, over a base that is not
closed, a case the print does not cover. -/
@[reducible] noncomputable def tensorOverNatAdd :
    EnrichedCategory NatAdd (EnrichedTensorProduct NatAdd Bool Bool) :=
  inferInstance

/-- The tensor product over `NatAdd` exists and has the printed hom-objects, though its base is
not closed. -/
theorem tensorOverNatAdd_hom :
    IsEmpty (MonoidalClosed NatAdd) ∧
      EnrichedCategory.Hom (V := NatAdd) (C := EnrichedTensorProduct NatAdd Bool Bool)
        (true, false) (false, true) =
        ((true ⟶[NatAdd] false) ⊗ (false ⟶[NatAdd] true)) :=
  ⟨natAdd_not_closed, rfl⟩

end Wider

end EnrichedWidening
