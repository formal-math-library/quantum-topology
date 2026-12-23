import Canon.CategoryTheory.Monoidal.Fusion.Bimodule.Basic

/-!
# Bundled fusion categories

`CategoryTheory.FusionCat k`: a fusion category over `k` with simple unit object, bundled with its
structure.
-/

universe w v u

namespace CategoryTheory

/-- A fusion category with simple unit object, bundled: the endomorphisms of the unit are one
copy of `k`. -/
structure FusionCat (k : Type w) [Field k] where
  carrier : Type u
  [str : Category.{v} carrier]
  [abelian : Abelian carrier]
  [linear : Linear k carrier]
  [monoidal : MonoidalCategory carrier]
  [monoidalPreadditive : MonoidalPreadditive carrier]
  [monoidalLinear : MonoidalLinear k carrier]
  [rigid : RigidCategory carrier]
  [isFusion : IsFusionCategory k carrier]

namespace FusionCat

variable {k : Type w} [Field k] (A : FusionCat.{w, v, u} k)

instance category : Category.{v} A.carrier := A.str

instance abelianCarrier : Abelian A.carrier := A.abelian

instance linearCarrier : Linear k A.carrier := A.linear

instance monoidalCarrier : MonoidalCategory A.carrier := A.monoidal

instance monoidalPreadditiveCarrier : MonoidalPreadditive A.carrier := A.monoidalPreadditive

instance monoidalLinearCarrier : MonoidalLinear k A.carrier := A.monoidalLinear

instance rigidCarrier : RigidCategory A.carrier := A.rigid

instance isFusionCarrier : IsFusionCategory k A.carrier := A.isFusion

end FusionCat

end CategoryTheory
