import Canon.CategoryTheory.Monoidal.Semisimplification


universe w v u v' u'

namespace CategoryTheory

open Limits

open MonoidalCategory

structure DeligneCategory (k : Type w) [Field k] (t : k) where
  D : Type u
  [category : Category.{u} D]
  [preadditive : Preadditive D]
  [linear : Linear k D]
  [monoidal : MonoidalCategory D]
  [monoidalPreadditive : MonoidalPreadditive D]
  [monoidalLinear : MonoidalLinear k D]
  [symmetric : SymmetricCategory D]
  [rigid : RigidCategory D]
  [hasFiniteBiproducts : HasFiniteBiproducts D]
  isIdempotentComplete : IsIdempotentComplete D
  V : D
  basis (n m : ℕ) : Module.Basis (PartitionDiagram n m) k (tensorPow V n ⟶ tensorPow V m)
  basis_comp {n m l : ℕ} (p : PartitionDiagram n m) (q : PartitionDiagram m l) :
    basis n m p ≫ basis m l q = t ^ p.loops q • basis n l (p.comp q)
  whiskerLeft_basis {n m : ℕ} (p : PartitionDiagram n m) :
    (V ◁ basis n m p : tensorPow V (n + 1) ⟶ tensorPow V (m + 1)) =
      basis (n + 1) (m + 1) p.whiskerLeft
  whiskerRight_basis {n m : ℕ} (p : PartitionDiagram n m) :
    (tensorPowSuccIso V n).inv ≫ basis n m p ▷ V ≫ (tensorPowSuccIso V m).hom =
      basis (n + 1) (m + 1) p.whiskerRight
  braiding_basis : (V ◁ (ρ_ V).hom ≫ (β_ V V).hom ≫ V ◁ (ρ_ V).inv :
    tensorPow V 2 ⟶ tensorPow V 2) = basis 2 2 PartitionDiagram.swap
  [selfDual : ExactPairing V V]
  coevaluation_basis : (η_ V V ≫ V ◁ (ρ_ V).inv : tensorPow V 0 ⟶ tensorPow V 2) = basis 0 2 ⊤
  evaluation_basis : (V ◁ (ρ_ V).hom ≫ ε_ V V : tensorPow V 2 ⟶ tensorPow V 0) = basis 2 0 ⊤
  retract (Y : D) : ∃ (r : ℕ) (e : Fin r → ℕ) (i : Y ⟶ ⨁ fun j => tensorPow V (e j))
    (π : (⨁ fun j => tensorPow V (e j)) ⟶ Y), i ≫ π = 𝟙 Y

attribute [instance] DeligneCategory.category DeligneCategory.preadditive DeligneCategory.linear
  DeligneCategory.monoidal DeligneCategory.monoidalPreadditive DeligneCategory.monoidalLinear
  DeligneCategory.symmetric DeligneCategory.rigid DeligneCategory.hasFiniteBiproducts
  DeligneCategory.selfDual

structure DeligneCategory.AbelianEnvelope {k : Type w} [Field k] {t : k}
    (R : DeligneCategory.{w, u} k t) where
  A : Type u'
  [category : Category.{u'} A]
  [abelian : Abelian A]
  [linear : Linear k A]
  [monoidal : MonoidalCategory A]
  [monoidalPreadditive : MonoidalPreadditive A]
  [monoidalLinear : MonoidalLinear k A]
  [rigid : RigidCategory A]
  [symmetric : SymmetricCategory A]
  unit_absolutelySimple : IsAbsolutelySimple k (𝟙_ A)
  finiteDimensional_hom (X Y : A) : FiniteDimensional k (X ⟶ Y)
  isFiniteLengthObject (X : A) : IsFiniteLengthObject X
  F : R.D ⥤ A
  [braided : F.Braided]
  [additive : F.Additive]
  [functorLinear : F.Linear k]
  full : F.Full
  faithful : F.Faithful
  exists_epi (Y : A) : ∃ (X : R.D) (π : F.obj X ⟶ Y), Epi π

namespace DeligneCategory.AbelianEnvelope

attribute [instance] category abelian linear monoidal monoidalPreadditive monoidalLinear rigid
  symmetric braided additive functorLinear

end DeligneCategory.AbelianEnvelope

end CategoryTheory
