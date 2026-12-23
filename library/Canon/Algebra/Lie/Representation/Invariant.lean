import Canon.Algebra.Lie.Duflo
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Mathlib.RepresentationTheory.Intertwining


open Module
open scoped TensorProduct InnerProductSpace

namespace TensorPower

variable (R M : Type*) [CommRing R] [Algebra ℚ R] [AddCommGroup M] [Module R M]

noncomputable def antisymmetrizer (q : ℕ) : Module.End R (⨂[R]^q M) :=
  algebraMap ℚ R (q.factorial : ℚ)⁻¹ • ∑ σ : Equiv.Perm (Fin q),
    Equiv.Perm.sign σ • (PiTensorProduct.reindex R (fun _ : Fin q => M) σ).toLinearMap

end TensorPower

namespace LieAlgebra

variable {K L ι : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [Fintype ι]
  [DecidableEq ι]

noncomputable def jHalfSeries (b : Basis ι K L) : MvPowerSeries ι K :=
  PowerSeries.subst (jSeries b - 1) (PowerSeries.binomialSeries K (1 / 2 : ℚ))

end LieAlgebra

universe u v

structure UnitaryRep (G : Type u) [Group G] [TopologicalSpace G] where
  V : Type v
  [instNormedAddCommGroup : NormedAddCommGroup V]
  [instInnerProductSpace : InnerProductSpace ℂ V]
  [instFiniteDimensional : FiniteDimensional ℂ V]
  ρ : Representation ℂ G V
  inner_map_map (g : G) (x y : V) : ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ
  continuous_apply (x : V) : Continuous fun g => ρ g x

namespace UnitaryRep

variable {G : Type u} [Group G] [TopologicalSpace G]

attribute [instance] instNormedAddCommGroup instInnerProductSpace instFiniteDimensional

instance : CoeSort (UnitaryRep.{u, v} G) (Type v) := ⟨V⟩

@[ext]
structure Hom (X Y : UnitaryRep.{u, v} G) where
  hom : Representation.IntertwiningMap X.ρ Y.ρ

instance : CategoryTheory.Category.{v} (UnitaryRep.{u, v} G) where
  Hom := Hom
  id X := ⟨Representation.IntertwiningMap.id X.ρ⟩
  comp f g := ⟨g.hom.comp f.hom⟩

variable (G) in
def toModuleCat : CategoryTheory.Functor (UnitaryRep.{u, v} G) (ModuleCat.{v} ℂ) where
  obj X := ModuleCat.of ℂ X
  map f := ModuleCat.ofHom f.hom.toLinearMap

end UnitaryRep
