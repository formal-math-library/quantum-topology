import Canon.AlgebraicGeometry.RationalMap.Basic
import Canon.AlgebraicGeometry.IndScheme.IndPro
import Canon.AlgebraicGeometry.Prestack.Descent

universe u

open CategoryTheory Limits Opposite MonoidalCategory

namespace AlgebraicGeometry.Scheme

variable {B : Scheme.{u}}

/-- The *mapping functor* `Maps(U, Y)` of schemes `U, Y` over a base `B`: the functor on test
schemes over `B` sending `S` to the set of `B`-morphisms `S ×_B U ⟶ Y`, contravariant in `S`
through `f ×_B id_U`. For `Y` affine of finite type it is representable by an ind-scheme of
ind-finite type; for `Y = 𝔸¹` it is `S ↦ Γ(S ×_B U, O)`.
See more: Gaitsgory, The contractibility of the space of rational maps, §1.7.1, unnumbered (p. 18).
Catalogue: rt-con-maps-representable-indscheme. -/
noncomputable def maps (U Y : Over B) : (Over B)ᵒᵖ ⥤ Type u :=
  (tensorRight U).op ⋙ yoneda.obj Y

/-- The *scheme-level mapping prestack* `Maps^Sch(Y₁, Y₂)`: the prestack on affine test schemes
`S` over `B` given by `S ↦ Hom_B(S ×_B Y₁, Y₂)`, i.e. the mapping functor `Maps(Y₁, Y₂)` restricted
to affine test schemes. AGKRRV take `Y₁, Y₂` affine of finite type over `k`.
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, The stack of local systems with
restricted variation and geometric Langlands theory with nilpotent singular support, §2.6.5,
unnumbered.
Catalogue: rt-con-mapssch-scheme-level-mapping-prestack. -/
noncomputable def mapsSch (Y₁ Y₂ : Over B) :
    (ObjectProperty.FullSubcategory fun S : Over B => IsAffine S.left)ᵒᵖ ⥤ Type u :=
  (ObjectProperty.ι fun S : Over B => IsAffine S.left).op ⋙ maps Y₁ Y₂

end AlgebraicGeometry.Scheme
