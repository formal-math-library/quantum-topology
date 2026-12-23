import Canon.CategoryTheory.Monoidal.Rigid.Tensor
import Canon.CategoryTheory.Monoidal.Fusion.SphericalStructure

universe w v u

namespace CategoryTheory

open MonoidalCategory

namespace MonoidalCategory

/-- A pivotal structure `P : X ≅ X**` on a right rigid monoidal category is *spherical* in the
classical sense if its two dimensions agree on every object: `d₊(X) = d₋(X)` for all `X`, where
`d₊(X) = ev_{X*} ∘ (P_X ⊗ id_{X*}) ∘ coev_X` and `d₋(X) = ev_X ∘ (id_{X*} ⊗ P_X⁻¹) ∘ coev_{X*}`
(`DoubleDualIso.dimPlus`, `DoubleDualIso.dimMinus` of `P`). The source states it for a fusion
category; fusion is not assumed here, so the predicate is wider. Not claimed: the source's
equivalent forms through `K₀(C)`, nor agreement with DSPS's sphericality (`P² = R_C`) for
semisimple `C` (DSPS Proposition 3.5.4).
See more: Drinfeld–Gelaki–Nikshych–Ostrik, On braided fusion categories I, §2.4.3, unnumbered,
prose before Eq. (6), pdf p. 10.
Catalogue: qt-def-spherical-structure. -/
def PivotalStructure.IsTraceSpherical {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] (P : PivotalStructure C) : Prop :=
  ∀ X : C, P.toDoubleDualIso.dimPlus X = P.toDoubleDualIso.dimMinus X

end MonoidalCategory

end CategoryTheory
