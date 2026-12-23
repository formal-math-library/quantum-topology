import Canon.AlgebraicGeometry.Group.Torsor.Connection
import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.Data.ZMod.Defs
import Mathlib.LinearAlgebra.FreeModule.Basic

namespace CharacterLineBundlesWidening

open CategoryTheory MonoidalCategory

def idZ2 : CharacterLineBundles (ZMod 2) (Discrete (ZMod 2)) :=
  ⟨Discrete.addMonoidalFunctor (AddMonoidHom.id (ZMod 2))⟩

theorem braiding_one_one :
    (β_ (⟨1⟩ : Discrete (ZMod 2)) ⟨1⟩).hom = 𝟙 (⟨1⟩ ⊗ ⟨1⟩ : Discrete (ZMod 2)) :=
  Subsingleton.elim _ _

theorem idZ2_tensor_one_one :
    idZ2.toFunctor.obj ⟨1⟩ ⊗ idZ2.toFunctor.obj ⟨1⟩ = idZ2.toFunctor.obj ⟨0⟩ ∧
      idZ2.toFunctor.obj ⟨1⟩ ≠ idZ2.toFunctor.obj ⟨0⟩ := by
  refine ⟨Discrete.ext (by decide), fun h => ?_⟩
  have h1 : (1 : ZMod 2) = 0 := congrArg Discrete.as h
  exact absurd h1 (by decide)

theorem id_hom_app (l : ZMod 2) :
    (𝟙 idZ2 : idZ2 ⟶ idZ2).hom.hom.app ⟨l⟩ = 𝟙 (idZ2.toFunctor.obj ⟨l⟩) :=
  rfl

theorem not_free_zmod_two : ¬ Module.Free ℤ (ZMod 2) := by
  intro h
  have h2 : (2 : ℤ) • (1 : ZMod 2) = 0 := by
    rw [two_zsmul]
    rfl
  have h3 : (1 : ZMod 2) = 0 := (smul_eq_zero_iff_right two_ne_zero).1 h2
  exact absurd h3 (by decide)

end CharacterLineBundlesWidening
