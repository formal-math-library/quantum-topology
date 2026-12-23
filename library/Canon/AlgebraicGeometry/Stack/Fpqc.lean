import Canon.AlgebraicGeometry.Stack.Basic
import Mathlib.CategoryTheory.Sites.Descent.IsPrestack
import Mathlib.CategoryTheory.Bicategory.Grothendieck
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.Algebra.Category.ModuleCat.Presheaf
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.RingTheory.PicardGroup

universe u v u'

open CategoryTheory Bicategory Opposite AlgebraicGeometry

namespace AlgebraicGeometry.AffineScheme

/-- The fpqc topology on the category `Aff` of affine schemes. A family of morphisms of affine
schemes covers when the underlying family of schemes is an fpqc covering: jointly surjective,
flat and quasi-compact.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, §2.2, prose (recalled
from [32], Definition 3.1).
Catalogue: ht-def-prestack-3. -/
noncomputable def fpqcTopology : GrothendieckTopology AffineScheme.{u} :=
  (Precoverage.comap forgetToScheme Scheme.fpqcPrecoverage).toGrothendieck

end AlgebraicGeometry.AffineScheme

namespace CategoryTheory.Pseudofunctor

/-- A prestack over `Aff_Z`: a category fibred in groupoids over affine schemes (a pseudofunctor
with groupoid fibres) in which, for objects `x, y` over `S`, the presheaf of isomorphisms
`(T → S) ↦ Iso(x|_T, y|_T)` is a sheaf for the fpqc topology.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, §2.2, prose (recalled
from [32], Definition 3.1).
Catalogue: ht-def-prestack-3. -/
class IsFpqcPrestack (F : LocallyDiscrete AffineScheme.{u}ᵒᵖ ⥤ᵖ Cat.{v, u'}) : Prop
    extends F.IsPrestack AffineScheme.fpqcTopology where
  /-- The fibre over each affine scheme is a groupoid. -/
  isGroupoid (T : AffineScheme.{u}) : IsGroupoid (F.obj (.mk (op T)))

variable {Y : Scheme.{u}} (F : LocallyDiscrete (Over Y)ᵒᵖ ⥤ᵖ Cat.{u, u'})

/-- The fpqc site on a stack `M` over `Y`. Its objects are the schemes `T → M` and its morphisms
the 2-commuting triangles over `M` (the category `∫ᶜ F`). A family of morphisms covers when its
family of underlying schemes is an fpqc covering.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Definition 2.35.
Catalogue: ht-def-the-fpqc-site-on-an-algebraic-stack-and-its-structure-sheaf. -/
def fpqcTopology : GrothendieckTopology (CoGrothendieck F) :=
  (Precoverage.comap (CoGrothendieck.forget F ⋙ Over.forget Y)
    Scheme.fpqcPrecoverage).toGrothendieck

/-- The structure presheaf `O_M` on the fpqc site of `M`, `(T → M) ↦ Γ(T, O_T)`. In particular
`O_M(Spec A → M) = A`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Definition 2.35.
Catalogue: ht-def-the-fpqc-site-on-an-algebraic-stack-and-its-structure-sheaf. -/
def structurePresheaf : (CoGrothendieck F)ᵒᵖ ⥤ CommRingCat.{u} :=
  (CoGrothendieck.forget F ⋙ Over.forget Y).op ⋙ Scheme.Γ

/-- The category of affines over `M`: the full subcategory of the fpqc site on the morphisms
`T → M` with `T` affine, i.e. `Spec A → M`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Definition 2.36.
Catalogue: ht-def-quasi-coherent-sheaf. -/
abbrev AffineOver : Type _ :=
  ObjectProperty.FullSubcategory fun U : CoGrothendieck F ↦ IsAffine U.base.left

/-- The structure presheaf `O_M` restricted to the affines over `M`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Definition 2.36.
Catalogue: ht-def-quasi-coherent-sheaf. -/
abbrev affineStructurePresheaf : F.AffineOverᵒᵖ ⥤ CommRingCat.{u} :=
  (ObjectProperty.ι _).op ⋙ F.structurePresheaf

/-- A quasi-coherent sheaf on `M`, i.e. a cartesian `O_M`-module on the affines over `M`. It gives
an `A`-module `F(u)` for each `u : Spec A → M` and an `A`-linear map `F(u) → F(v)` for each
2-commuting triangle `Spec B → Spec A → M`, functorially. The induced map `B ⊗_A F(u) → F(v)`
(adjoint to `F(u) → F(v)` under extension and restriction of scalars) is an isomorphism.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Definition 2.36.
Catalogue: ht-def-quasi-coherent-sheaf. -/
structure QuasiCoherentSheaf where
  /-- The modules `F(u)` and the maps `F(u) → F(v)`. -/
  toPresheafOfModules :
    PresheafOfModules.{u} (F.affineStructurePresheaf ⋙ forget₂ CommRingCat RingCat)
  /-- The cartesian condition: `B ⊗_A F(u) → F(v)` is an isomorphism. -/
  isIso_baseChange {U V : F.AffineOverᵒᵖ} (f : U ⟶ V) :
    IsIso ((ModuleCat.ExtendRestrictScalarsAdj.homEquiv (F.affineStructurePresheaf.map f).hom).symm
      (toPresheafOfModules.map f))

variable {F} in
/-- An effective Cartier divisor `D ⊆ M`: a closed substack whose ideal sheaf `I(D) ⊆ O_M` is
locally free of rank 1. For every flat `t : Spec R → M` the ideal `J_t ⊆ R` cutting out
`D ×_M Spec R` is an invertible `R`-module.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, p. 78, prose.
Catalogue: ht-def-effective-cartier-divisor. -/
def ClosedSubstack.IsEffectiveCartier (D : F.ClosedSubstack) : Prop :=
  ∀ ⦃R : CommRingCat.{u}⦄ ⦃s : Spec R ⟶ Y⦄ (t : F.obj (.mk (op (Over.mk s)))),
    F.IsRepresentableWith @Flat t → Module.Invertible R (D.ideal t)

end CategoryTheory.Pseudofunctor
