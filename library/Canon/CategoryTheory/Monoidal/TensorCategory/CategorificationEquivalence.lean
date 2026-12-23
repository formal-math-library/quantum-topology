import Canon.CategoryTheory.Monoidal.TensorCategory.Grothendieck
import Canon.CategoryTheory.Monoidal.Functor.Strong

universe w v u v' u' v'' u'' uι uA

namespace BasedRing

open CategoryTheory

variable {ι : Type uι} {A : Type uA} [Ring A] {R : BasedRing ι A} {k : Type w} [Field k]
  {C : Type u} [Category.{v} C] [Abelian C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [IsMultifusionCategory k C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [Linear k D] [MonoidalCategory D]
  [MonoidalPreadditive D] [MonoidalLinear k D] [RigidCategory D] [IsMultifusionCategory k D]
  {E : Type u''} [Category.{v''} E] [Abelian E] [Linear k E] [MonoidalCategory E]
  [MonoidalPreadditive E] [MonoidalLinear k E] [RigidCategory E] [IsMultifusionCategory k E]

structure Categorification.Equivalence (κ : R.Categorification k C)
    (κ' : R.Categorification k D) where
  eqv : MonoidalEquivalence C D
  [additive : eqv.toEquivalence.functor.Additive]
  [linear : eqv.toEquivalence.functor.Linear k]
  basis : ∀ i, Nonempty (eqv.toEquivalence.functor.obj (κ.basisEquiv i).1.out ≅
    (κ'.basisEquiv i).1.out)

namespace Categorification.Equivalence

attribute [instance] additive linear

def refl (κ : R.Categorification k C) : κ.Equivalence κ where
  eqv := { toEquivalence := CategoryTheory.Equivalence.refl, isMonoidal := inferInstance }
  additive := inferInstanceAs (𝟭 C).Additive
  linear := inferInstanceAs ((𝟭 C).Linear k)
  basis _ := ⟨Iso.refl _⟩

noncomputable def symm {κ : R.Categorification k C} {κ' : R.Categorification k D}
    (e : κ.Equivalence κ') : κ'.Equivalence κ where
  eqv :=
    { toEquivalence := e.eqv.toEquivalence.symm
      isMonoidal := by have := e.eqv.isMonoidal; infer_instance }
  additive := (inferInstance : e.eqv.toEquivalence.inverse.Additive)
  linear := (inferInstance : e.eqv.toEquivalence.inverse.Linear k)
  basis i := (e.basis i).map fun φ =>
    e.eqv.toEquivalence.inverse.mapIso φ.symm ≪≫ (e.eqv.toEquivalence.unitIso.app _).symm

noncomputable def trans {κ : R.Categorification k C} {κ' : R.Categorification k D}
    {κ'' : R.Categorification k E} (e : κ.Equivalence κ') (e' : κ'.Equivalence κ'') :
    κ.Equivalence κ'' where
  eqv :=
    { toEquivalence := e.eqv.toEquivalence.trans e'.eqv.toEquivalence
      isMonoidal := by have := e.eqv.isMonoidal; have := e'.eqv.isMonoidal; infer_instance }
  additive :=
    (inferInstance : (e.eqv.toEquivalence.functor ⋙ e'.eqv.toEquivalence.functor).Additive)
  linear :=
    (inferInstance : (e.eqv.toEquivalence.functor ⋙ e'.eqv.toEquivalence.functor).Linear k)
  basis i := (e.basis i).elim fun φ => (e'.basis i).map fun ψ =>
    e'.eqv.toEquivalence.functor.mapIso φ ≪≫ ψ

end Categorification.Equivalence

variable (R k) in
structure BundledCategorification where
  C : Type u
  [category : Category.{max v w} C]
  [abelian : Abelian C]
  [linear : Linear k C]
  [monoidal : MonoidalCategory C]
  [monoidalPreadditive : MonoidalPreadditive C]
  [monoidalLinear : MonoidalLinear k C]
  [rigid : RigidCategory C]
  [multifusion : IsMultifusionCategory k C]
  κ : R.Categorification k C

attribute [instance] BundledCategorification.category BundledCategorification.abelian
  BundledCategorification.linear BundledCategorification.monoidal
  BundledCategorification.monoidalPreadditive BundledCategorification.monoidalLinear
  BundledCategorification.rigid BundledCategorification.multifusion

variable (R k) in
def FinitelyManyCategorifications : Prop :=
  ∃ n : ℕ, ∃ L : Fin n → BundledCategorification.{w, v, u, uι, uA} R k,
    ∀ B : BundledCategorification.{w, v, u, uι, uA} R k, ∃ i,
      Nonempty (Categorification.Equivalence B.κ (L i).κ)

end BasedRing
