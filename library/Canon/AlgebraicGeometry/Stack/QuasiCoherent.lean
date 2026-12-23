import Canon.AlgebraicGeometry.Stack.Fpqc
import Mathlib.Algebra.Module.FinitePresentation

universe u u'

open CategoryTheory Bicategory Opposite AlgebraicGeometry

namespace CategoryTheory.Pseudofunctor

variable {Y : Scheme.{u}} {F : LocallyDiscrete (Over Y)ᵒᵖ ⥤ᵖ Cat.{u, u'}}

/-- A quasi-coherent sheaf `F` on a stack `M` is of finite presentation if there is an
fpqc-presentation `q : X → M` such that `q^* F` is finitely presented. Concretely, for every
affine scheme `T` and every `g : T → X`, the `Γ(T, O_T)`-module `F(T → X → M)` is finitely
presented.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Definition 3.26.
Catalogue: ht-def-finitely-presented-quasi-coherent-sheaf-on-an-fpqc-algebraic. -/
def QuasiCoherentSheaf.IsFinitePresentation (Q : F.QuasiCoherentSheaf) : Prop :=
  ∃ P : F.Presentation, ∀ (T : Over Y) (hT : IsAffine T.left) (g : T ⟶ P.X),
    letI U : F.AffineOver := ⟨⟨T, (F.map g.op.toLoc).toFunctor.obj P.x⟩, hT⟩
    Module.FinitePresentation
      ((F.affineStructurePresheaf ⋙ forget₂ CommRingCat RingCat).obj (op U))
      (Q.toPresheafOfModules.obj (op U))

end CategoryTheory.Pseudofunctor
