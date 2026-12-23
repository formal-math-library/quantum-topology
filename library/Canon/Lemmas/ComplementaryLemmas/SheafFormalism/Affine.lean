import Canon.AlgebraicGeometry.IndCoh.DerivedFiberProduct
import Canon.Lemmas.ComplementaryLemmas.TensorComplexes.DerivedIdMonoidal
import Canon.Lemmas.ComplementaryLemmas.TensorComplexes.DerivedPush
import Mathlib.Algebra.Category.Ring.Basic

/-!
# Quasi-coherent sheaves on affine schemes

The quasi-coherent sheaves on `Spec R` are the `R`-modules.  The derived categories of the rings, with
the derived inverse and direct images along maps of rings, form a sheaf formalism.
-/

universe w u

open CategoryTheory MonoidalCategory AlgebraicGeometry

noncomputable section

namespace ComplementaryLemmas

open TensorComplexes

attribute [local instance] derivedMonoidal derivedSymmetric derivedPullBraided

variable [∀ R : CommRingCat.{u}, HasDerivedCategory.{w} (ModuleCat.{u} R)]

/-- The derived categories of quasi-coherent sheaves on affine schemes. -/
def affineFormalism : SheafFormalism CommRingCat.{u}ᵒᵖ where
  D Z := DerivedCategory (ModuleCat.{u} Z.unop)
  cat Z := inferInstance
  monoidal Z := derivedMonoidal Z.unop
  symmetric Z := derivedSymmetric Z.unop
  pull f := derivedPull f.unop.hom
  braidedPull f := derivedPullBraided f.unop.hom
  push f := derivedPush f.unop.hom
  adj f := derivedAdjunction f.unop.hom
  pullId Z := derivedPullId Z.unop
  pullComp {_ _ _ f g _} w := w ▸ derivedPullComp g.unop.hom f.unop.hom
  isMonoidal_pullId Z := inferInstanceAs ((derivedPullId Z.unop).hom.IsMonoidal)
  isMonoidal_pullComp {_ _ _ f g _} w := by
    subst w
    exact inferInstanceAs ((derivedPullComp g.unop.hom f.unop.hom).hom.IsMonoidal)
  pullComp_id_comp f A := derivedPullComp_id_right f.unop.hom A
  pullComp_comp_id f A := derivedPullComp_id_left f.unop.hom A
  pullComp_assoc {_ _ _ _ f g h _ _ _} w₁ w₂ w₃ w₄ A := by
    subst w₁ w₂ w₃
    exact (derivedPullComp_assoc h.unop.hom g.unop.hom f.unop.hom A).symm

attribute [local instance] kFlatQMonoidal

/-- The structure sheaf of `Spec R` is the module `R`. -/
theorem nonempty_unit_affineFormalism (Z : CommRingCat.{u}ᵒᵖ) :
    Nonempty (affineFormalism.unit Z ≅ (DerivedCategory.singleFunctor (ModuleCat.{u} Z.unop) 0).obj
      (ModuleCat.of Z.unop Z.unop)) :=
  ⟨(Functor.Monoidal.εIso (kFlatQ Z.unop)) ≪≫
    ((DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{u} Z.unop) 0).app _).symm⟩

end ComplementaryLemmas
