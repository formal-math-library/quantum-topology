import Canon.AlgebraicTopology.ModelCategory.Diagram

universe u

open CategoryTheory Limits

namespace CategoryTheory.Limits.WideningProbe

/-- The copower diagram `W · A` over the large index category `Type`, with the identity weight
`W = 𝟭 Type` and `A = Bool`: `S ↦ S · Bool = S × Bool`. `Type` is not a small category, so
Riehl's statement does not cover this diagram.
Original citation: Riehl, Categorical Homotopy Theory, §11.5.
See more: Riehl, Algebraic model structures, arXiv:0910.2733, Theorem 4.3, footnote 8 and proof.
Catalogue: ht-con-copower-bifunctor-extended-to-a-diagram-category. -/
noncomputable def copowerOverType : Type ⥤ Type :=
  copowerDiagram (𝟭 Type) Bool

/-- The probe is not the empty diagram: at the object `Unit` of the large category `Type` it has
the point `((), true)`.
Original citation: Riehl, Categorical Homotopy Theory, §11.5.
See more: Riehl, Algebraic model structures, arXiv:0910.2733, Theorem 4.3, footnote 8 and proof.
Catalogue: ht-con-copower-bifunctor-extended-to-a-diagram-category. -/
theorem nonempty_copowerOverType_obj_unit : Nonempty (copowerOverType.obj Unit) :=
  ⟨Sigma.ι (fun _ : Unit => Bool) () true⟩

end CategoryTheory.Limits.WideningProbe
