import Canon.CategoryTheory.Monoidal.Cartesian.Grp

universe v u

namespace CategoryTheory

open MonoidalCategory Opposite

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory Cᵒᵖ]

/-- A cogroup object structure on an object `X` of a category `C` with chosen finite sums (a
Cartesian monoidal structure on `Cᵒᵖ`): a comultiplication `X ⟶ X ⊔ X`, a counit from `X` to the
initial object and a coinverse `X ⟶ X`, subject to coassociativity, the counit laws and the
coinverse laws. It is defined as a group object structure on `op X` in `Cᵒᵖ`; the structure maps are
`μ[op X].unop`, `η[op X].unop` and `ι[op X].unop`.
See more: Hazewinkel, Formal groups and applications, (36.1.1)–(36.1.3), Intermezzo on cogroup and
group objects in a category.
See more: Hazewinkel, Formal groups and applications, I.1.1.
See more: Lurie, Higher Algebra, §1.4.1, unnumbered prose.
See more: Lurie, Higher Algebra, §1.4.1, unnumbered, p. 134, prose.
Catalogue: ht-def-cogroup-object. -/
abbrev CogrpObj (X : C) := GrpObj (op X)

/-- A cogroup object `X` is cocommutative if its comultiplication is invariant under the switch of
the two summands of `X ⊔ X`, i.e. `τ ∘ μ = μ`; equivalently `op X` is a commutative group object of
`Cᵒᵖ`. As in Mathlib the braiding is an instance argument; it is necessarily the switch
`lift (snd _ _) (fst _ _)`, since `BraidedCategory Cᵒᵖ` is a subsingleton for a Cartesian `Cᵒᵖ`.
See more: Hazewinkel, Formal groups and applications, (36.1.1)–(36.1.3), Intermezzo on cogroup and
group objects in a category.
See more: Hazewinkel, Formal groups and applications, I.1.1.
See more: Lurie, Higher Algebra, §1.4.1, unnumbered prose.
See more: Lurie, Higher Algebra, §1.4.1, unnumbered, p. 134, prose.
Catalogue: ht-def-cogroup-object. -/
abbrev IsCocommCogrpObj [BraidedCategory Cᵒᵖ] (X : C) [CogrpObj X] : Prop := IsCommMonObj (op X)

/-- A morphism `f : X ⟶ Y` between cogroup objects of `C` that is compatible with the
comultiplications and counits, `μ_Y ∘ f = (f ⊔ f) ∘ μ_X` and `ε_Y ∘ f = ε_X`;
equivalently `f.op` is a morphism of monoid objects of `Cᵒᵖ`. Compatibility with the coinverses,
`ι_Y ∘ f = f ∘ ι_X`, follows (`GrpObj.inv_hom`).
See more: Hazewinkel, Formal groups and applications, (36.1.1)–(36.1.3), Intermezzo on cogroup and
group objects in a category.
See more: Hazewinkel, Formal groups and applications, I.1.1.
See more: Lurie, Higher Algebra, §1.4.1, unnumbered prose.
See more: Lurie, Higher Algebra, §1.4.1, unnumbered, p. 134, prose.
Catalogue: ht-def-cogroup-object. -/
abbrev IsCogrpHom {X Y : C} [CogrpObj X] [CogrpObj Y] (f : X ⟶ Y) : Prop := IsMonHom f.op

variable (C) in
/-- The category of cogroup objects of `C` and their morphisms (Hazewinkel's `CC`): the opposite of
the category of group objects of `Cᵒᵖ`. An object `A` has underlying object `A.unop.X.unop` of `C`,
and a morphism `A ⟶ B` is a morphism `A.unop.X.unop ⟶ B.unop.X.unop` of `C` compatible with the
cogroup structures.
See more: Hazewinkel, Formal groups and applications, (36.1.1)–(36.1.3), Intermezzo on cogroup and
group objects in a category.
See more: Hazewinkel, Formal groups and applications, I.1.1.
See more: Lurie, Higher Algebra, §1.4.1, unnumbered prose.
See more: Lurie, Higher Algebra, §1.4.1, unnumbered, p. 134, prose.
Catalogue: ht-def-cogroup-object. -/
abbrev Cogrp := (Grp Cᵒᵖ)ᵒᵖ

end CategoryTheory
