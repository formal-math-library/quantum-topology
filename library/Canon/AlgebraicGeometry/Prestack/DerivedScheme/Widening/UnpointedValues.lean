import Canon.AlgebraicGeometry.Prestack.DerivedScheme
import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
import Mathlib.CategoryTheory.Types.Basic

namespace CategoryTheory.Pseudofunctor.PresheafLimit.WideningProbe

open CategoryTheory Limits Opposite

/-- The pseudofunctor on `Type` constant at the discrete category on `Bool`.

See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §0.1.2, unnumbered.
Catalogue: ht-def-sheaves-on-a-prestack-as-a-limit. -/
abbrev constBool : Pseudofunctor (LocallyDiscrete Typeᵒᵖ) Cat.{0, 0} :=
  ((Functor.const Typeᵒᵖ).obj (Cat.of (Discrete Bool))).toPseudofunctor'

/-- The object of `constBool.PresheafLimit (yoneda.obj Bool)` that is `b` at every point, the
comparison maps being identities.

See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §0.1.2, unnumbered.
Catalogue: ht-def-sheaves-on-a-prestack-as-a-limit. -/
def constObj (b : Bool) : constBool.PresheafLimit (yoneda.obj Bool) where
  obj _ _ := (⟨b⟩ : Discrete Bool)
  hom _ _ _ _ _ _ _ _ := (𝟙 (⟨b⟩ : Discrete Bool) :)
  pullHom_hom _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ := rfl
  hom_self _ _ _ _ := rfl
  hom_comp _ _ _ _ _ _ _ _ _ _ _ _ := rfl

/-- The discrete category on `Bool` has no zero object.

See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §0.1.2, unnumbered.
Catalogue: ht-def-sheaves-on-a-prestack-as-a-limit. -/
theorem not_hasZeroObject : ¬ HasZeroObject (Discrete Bool) := by
  rintro ⟨X, hX⟩
  have h₁ := Discrete.eq_of_hom (hX.to_ ⟨true⟩)
  have h₂ := Discrete.eq_of_hom (hX.to_ ⟨false⟩)
  exact Bool.noConfusion (h₁.symm.trans h₂)

/-- The probe: for `F = constBool` and `Y` the representable prestack of `Bool`, the category
`F.PresheafLimit Y` has the objects `constObj true` and `constObj false` with no morphism from
the first to the second; and no value `F(S)` has a zero object, as a DG category would.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §0.1.2, unnumbered.
Catalogue: ht-def-sheaves-on-a-prestack-as-a-limit. -/
theorem over_discrete_bool :
    IsEmpty (constObj true ⟶ constObj false) ∧
      ∀ S : Type, ¬ HasZeroObject (constBool.obj (.mk (op S))) :=
  ⟨⟨fun φ => Bool.noConfusion (Discrete.eq_of_hom (PresheafLimit.Hom.hom φ Bool (𝟙 Bool)))⟩,
    fun _ => not_hasZeroObject⟩

end CategoryTheory.Pseudofunctor.PresheafLimit.WideningProbe
