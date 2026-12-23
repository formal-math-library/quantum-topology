import Canon.CategoryTheory.Monoidal.SquareRoot
import Canon.ClassicalLanglands.Picard.LineBundle
import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.CategoryTheory.Shift.Basic
import Mathlib.RingTheory.Kaehler.Basic


universe v u u'

open CategoryTheory MonoidalCategory TopologicalSpace

namespace CategoryTheory

def curveDualizingObject {C : Type u} [Category.{v} C] [HasShift C ℤ] (ω : C) : C :=
  ω⟦(1 : ℤ)⟧

@[simp]
lemma curveDualizingObject_def {C : Type u} [Category.{v} C] [HasShift C ℤ] (ω : C) :
    curveDualizingObject ω = ω⟦(1 : ℤ)⟧ := rfl

end CategoryTheory

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}}

noncomputable def Hom.constToPresheaf {R : CommRingCat.{u}} (f : X ⟶ Spec R) :
    (Functor.const _).obj R ⟶ X.presheaf where
  app U := (Scheme.ΓSpecIso R).inv ≫ f.appTop ≫ X.presheaf.map (homOfLE le_top).op
  naturality U V i := by
    simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp, Category.assoc,
      ← Functor.map_comp]
    rfl

noncomputable def relativeDifferentials {R : CommRingCat.{u}} (f : X ⟶ Spec R) : X.Modules :=
  (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj
    (PresheafOfModules.DifferentialsConstruction.relativeDifferentials' f.constToPresheaf)

/-- A theta characteristic, or spin structure, of `f : X ⟶ Spec R`: a line bundle `L` on `X`
with an isomorphism `L ⊗ L ≅ Ω_{X/R}`.  For a smooth projective curve over an algebraically closed
field `Ω_{X/R}` is the canonical line bundle.

See more: glc-i-construction-functor p.11
Convention: any scheme over any ring, with its relative differentials in place of the canonical line bundle; the isomorphism is part of the datum, as a choice of square root. -/
structure ThetaCharacteristic {R : CommRingCat.{u}} (f : X ⟶ Spec R) where
  /-- The line bundle `L`. -/
  root : X.Modules
  /-- The isomorphism `L ⊗ L ≅ Ω_{X/R}`. -/
  iso : Modules.tensorObj root root ≅ relativeDifferentials f
  /-- `L` is invertible. -/
  isInvertible : Modules.IsInvertible root

/-- The module `Ω^{3/2}` of a chosen square root `Ω^{1/2}` of a module `Ω` over a commutative ring
`O`: the third tensor power `Ω^{1/2} ⊗ (Ω^{1/2} ⊗ Ω^{1/2})` over `O`.

Sheaves of modules on the affine scheme `Spec O` are given by `O`-modules. In the source `Spec O`
is a formal disc, `O ≅ ℂ[[t]]`, and `Ω` is its canonical module.

See more: frenkel-langlands-loop-groups p.111
See more: frenkel-langlands-loop-groups p.110
Convention: the square root is taken in the monoidal category of all `O`-modules, for any commutative ring `O` and any `O`-module `Ω`; a square root of an invertible module is invertible, so over a formal disc these are the square roots among invertible modules. -/
noncomputable def ThetaCharacteristic.threeHalves {O : Type u} [CommRing O] {Ω : ModuleCat.{u} O}
    (θ : SquareRoot Ω) : ModuleCat.{u} O :=
  θ.root ⊗ (θ.root ⊗ θ.root)

end AlgebraicGeometry.Scheme

namespace KaehlerDifferential

abbrev ThetaCharacteristic (R : Type u) (A : Type u') [CommRing R] [CommRing A] [Algebra R A] :=
  SquareRoot (ModuleCat.of A Ω[A⁄R])

end KaehlerDifferential
