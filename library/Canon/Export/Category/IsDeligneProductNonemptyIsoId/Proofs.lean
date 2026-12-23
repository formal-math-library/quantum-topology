/-
Proof: uniqueness of right exact linear functors out of a Deligne tensor product.
-/
import Canon.Export.Category.IsDeligneProductNonemptyIsoId.Statements
import Canon.Lemmas.Export.Category.DeligneUniversal
import Canon.Lemmas.TensorCat.RightExactLinear

/-!
# Uniqueness in the universal property of the Deligne tensor product: proof

Composition with the universal functor is fully faithful on right exact linear functors, so it
reflects isomorphisms between them.
-/

open CategoryTheory

namespace Export

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  {D : Type u} [Category.{v} D] [Abelian D] [Linear k D]
  {X : Type u} [Category.{v} X] [Abelian X] [Linear k X] {p : C ⥤ D ⥤ X}

/-- Right exact linear functors out of a Deligne tensor product are determined up to isomorphism
by their composites with the universal functor.

Route: full faithfulness in the universal property of `TensorCat.IsDeligneTensorProduct`, through
`Export.nonempty_iso_of_deligne_comp_iso`; the endofunctor case takes
`TensorCat.isRightExactLinear_id` for the identity. -/
theorem isDeligneProduct_nonempty_iso_id_proved (hp : TensorCat.IsDeligneTensorProduct k p) :
    (∀ T : X ⥤ X, TensorCat.IsRightExactLinear k T →
        Nonempty (p ⋙ (Functor.whiskeringRight D X X).obj T ≅ p) → Nonempty (T ≅ 𝟭 X)) ∧
      ∀ (L : Type u) [Category.{v} L] [Abelian L] [Linear k L] (G G' : X ⥤ L),
        TensorCat.IsRightExactLinear k G → TensorCat.IsRightExactLinear k G' →
        Nonempty (p ⋙ (Functor.whiskeringRight D X L).obj G ≅
          p ⋙ (Functor.whiskeringRight D X L).obj G') →
        Nonempty (G ≅ G') :=
  ⟨fun _ hT ⟨e⟩ =>
      nonempty_iso_of_deligne_comp_iso hp hT TensorCat.isRightExactLinear_id
        (e ≪≫ NatIso.ofComponents (fun _ => Iso.refl _)),
    fun _ _ _ _ _ _ hG hG' ⟨e⟩ => nonempty_iso_of_deligne_comp_iso hp hG hG' e⟩

end Export
