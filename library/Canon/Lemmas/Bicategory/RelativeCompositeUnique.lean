import Canon.Lemmas.TensorCat.Suspension.SeparableCompletion

/-!
# Composites of bimodules over separable monads do not depend on the choices

In the idempotent completion of a 2-category the composite of two bimodules is a relative composite,
for a chosen section of the multiplication of the monad in the middle and a chosen splitting.  Any
other choice gives an isomorphic bimodule, by exactly one isomorphism under the composite of the
underlying 1-morphisms.

## Main results

* `CategoryTheory.Bicategory.IdempotentCompletion.existsUnique_comp_iso`
-/

universe w v u

namespace CategoryTheory.Bicategory.IdempotentCompletion

open MonadBimod

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, IsIdempotentComplete (a ⟶ b)]
  {P Q R : SeparableMonad B}

/-- The composite of two bimodules is isomorphic to every relative composite of them, over any
section of the monad in the middle, by exactly one isomorphism that carries the one projection to
the other. -/
theorem existsUnique_comp_iso {M : MonadBimod P.p Q.p} {N : MonadBimod Q.p R.p}
    {Δ : SeparabilitySection Q.p} {K : MonadBimod P.p R.p} (C : RelativeComposite Δ M N K) :
    ∃! e : comp M N ≅ K, (rel M N).π ≫ e.hom.hom = C.π :=
  ⟨(rel M N).comparison C, (rel M N).π_comparison_hom C, fun _ h => Iso.ext <| hom_ext <|
    (rel M N).cancel_π <| h.trans ((rel M N).π_comparison_hom C).symm⟩

end CategoryTheory.Bicategory.IdempotentCompletion
