import Canon.AlgebraicTopology.Quasicategory.JoinSlice
import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat
import Mathlib.CategoryTheory.Functor.KanExtension.Pointwise
import Mathlib.CategoryTheory.Groupoid.FreeGroupoidOfCategory
/-!
# Yoneda extensions

Discrete simplicial sets, the fundamental groupoid of a simplicial set, and the adjoint pair of a
singular functor and a Yoneda extension.
-/

universe w u v u₁ u₂ v₁ v₂

open CategoryTheory Limits Opposite Simplicial

namespace SSet

/-- The discrete simplicial set functor `δ : Set → sSet`: `δ S` is the constant (discrete)
simplicial set with value `S`, whose `n`-simplices are the elements of `S` for every `n` and on
which every simplicial operator acts by the identity. This is Mathlib's constant simplicial
object functor `CategoryTheory.SimplicialObject.const` at `C = Type u` (`SSet` is by abbrev
`SimplicialObject (Type u)`), of which `SSet.discrete` is an alias.
See more: Groth, A short course on ∞-categories, Example 3.6, p. 38.
Catalogue: ht-con-discrete-simplicial-set-functor. -/
abbrev discrete : Type u ⥤ SSet.{u} :=
  SimplicialObject.const (Type u)

/-- The fundamental groupoid functor `π₁ : sSet → Grpd`: the fundamental category `τ₁ X`
(Mathlib's `SSet.hoFunctor`, the homotopy category of the `2`-truncation of `X`) followed by
groupoidification `Grpd.free : Cat → Grpd`, the left adjoint of the forgetful functor
`Grpd → Cat`. Its objects are the vertices of `X`; every edge becomes invertible.
See more: Groth, A short course on ∞-categories, Example 1.10, p. 8.
Catalogue: ht-con-fundamental-groupoid-functor. -/
noncomputable def fundamentalGroupoidFunctor : SSet.{u} ⥤ Grpd.{u, u} :=
  hoFunctor ⋙ Grpd.free

end SSet

namespace CategoryTheory.Presheaf

variable {A : Type u₁} [Category.{v₁} A] {ℰ : Type u₂} [Category.{v₂} ℰ]

/-- The singular functor `Sing_Q : ℰ → Fun(A^op, Set)` of a functor `Q : A → ℰ`, the right half
of the Yoneda extension of `Q`: `Sing_Q(c)` is the presheaf `a ↦ hom_ℰ(Q a, c)`, i.e. the
representable presheaf `hom_ℰ(−, c)` restricted along `Q`, with values lifted to the universe
`max w v₁ v₂` of the presheaves. This is Mathlib's `Presheaf.restrictedULiftYoneda Q`, of which
`Presheaf.singular` is an alias.
See more: Groth, A short course on ∞-categories, Digression 1.8, p. 7.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Remark 1.1.11.
See more: Ramero, ∞-Categories and Homotopical Algebra (notes, April 2024), Theorem 1.7.5 (i)-(ii);
Loregian, This is the (co)end, my only (co)friend, arXiv:1501.02503v4, 3.2.
Original citation: Riehl, Categorical Homotopy Theory.
See more: Loregian, This is the (co)end, my only (co)friend (arXiv v4), arXiv:1501.02503, Definition
3.1, Proposition 3.2.
Catalogue: ht-def-yoneda-extension. -/
abbrev singular (Q : A ⥤ ℰ) : ℰ ⥤ Aᵒᵖ ⥤ Type (max w v₁ v₂) :=
  restrictedULiftYoneda.{max w v₁} Q

variable [HasColimitsOfSize.{v₁, max u₁ v₁ v₂ w} ℰ]

/-- The Yoneda extension `|−|_Q : Fun(A^op, Set) → ℰ` of a functor `Q : A → ℰ` from a small
category to a cocomplete category: the left Kan extension of `Q` along
`y = uliftYoneda : A → Fun(A^op, Set)` into presheaves valued in `Type (max w v₁ v₂)` (extension of
`Q` by colimits: `|P|_Q` is the colimit of `Q` over the category of elements of `P`); its unit
`Q → |y(−)|_Q` is `uliftYoneda.leftKanExtensionUnit Q`. It is left adjoint to `Sing_Q`
(`Presheaf.singular`), by Mathlib's `Presheaf.uliftYonedaAdjunction`.
See more: Groth, A short course on ∞-categories, Digression 1.8, p. 7.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Remark 1.1.11.
See more: Ramero, ∞-Categories and Homotopical Algebra (notes, April 2024), Theorem 1.7.5 (i)-(ii);
Loregian, This is the (co)end, my only (co)friend, arXiv:1501.02503v4, 3.2.
Original citation: Riehl, Categorical Homotopy Theory.
See more: Loregian, This is the (co)end, my only (co)friend (arXiv v4), arXiv:1501.02503, Definition
3.1, Proposition 3.2.
Catalogue: ht-def-yoneda-extension. -/
noncomputable def yonedaExtension (Q : A ⥤ ℰ) : (Aᵒᵖ ⥤ Type (max w v₁ v₂)) ⥤ ℰ :=
  uliftYoneda.{max w v₂}.leftKanExtension Q

end CategoryTheory.Presheaf
