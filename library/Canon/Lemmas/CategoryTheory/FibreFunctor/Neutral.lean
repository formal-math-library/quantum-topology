import Canon.Lemmas.CategoryTheory.FibreFunctor.Rigid
import Canon.CategoryTheory.Monoidal.Tannakian
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Category.FGModuleCat.Colimits

/-!
# Recognising neutral Tannakian categories

An abelian symmetric monoidal `k`-linear category, `k` a field of characteristic zero, with an
exact, faithful, `k`-linear braided functor to finite-dimensional vector spaces and with inverses
for the objects with one-dimensional image, is rigid and neutral Tannakian.
-/

universe w v u

open CategoryTheory MonoidalCategory Limits
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace CategoryTheory.FibreFunctor

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C]

/-- A faithful linear monoidal functor to vector spaces forces `End 𝟙 = k`. -/
theorem bijective_smul_id_unit_of_faithful (F : C ⥤ ModuleCat.{w} k) [F.Monoidal] [F.Additive]
    [F.Linear k] [F.Faithful] : Function.Bijective fun c : k => c • 𝟙 (𝟙_ C) := by
  have hmap : ∀ c : k, (F.map (c • 𝟙 (𝟙_ C))).hom (unitVector F) = c • unitVector F := by
    intro c
    rw [Functor.map_smul, F.map_id, ModuleCat.hom_smul]
    rfl
  have hne : ∀ c : k, c • unitVector F = 0 → c = 0 := by
    intro c hc
    have h := congrArg (η F).hom hc
    rw [map_smul, η_unitVector, map_zero] at h
    exact (mul_one c).symm.trans h
  refine ⟨fun c c' h => sub_eq_zero.1 (hne _ ?_), fun f => ?_⟩
  · have h' : c • unitVector F = c' • unitVector F :=
      (hmap c).symm.trans ((congrArg (fun f => (F.map f).hom (unitVector F)) h).trans (hmap c'))
    rw [sub_smul, h', sub_self]
  · refine ⟨(η F).hom ((F.map f).hom (unitVector F)), F.map_injective (ModuleCat.hom_ext
      (LinearMap.ext fun x => ?_))⟩
    conv_lhs => rw [eq_smul_unitVector F x]
    conv_rhs => rw [eq_smul_unitVector F x]
    rw [map_smul, map_smul, hmap, ← eq_smul_unitVector F ((F.map f).hom _)]

variable [MonoidalPreadditive C] [MonoidalLinear k C] [SymmetricCategory C]

/-- Recognition of a neutral Tannakian category by its fibre functor and its invertible lines. -/
theorem exists_neutralTannakianCategory [CharZero k] (F : C ⥤ FGModuleCat.{w} k) [F.Braided]
    [F.Additive] [F.Linear k] [F.Faithful] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (hline : ∀ L : C, Module.finrank k (F.obj L) = 1 → ∃ L' : C, Nonempty (L ⊗ L' ≅ 𝟙_ C)) :
    ∃ _ : RightRigidCategory C, NeutralTannakianCategory k C := by
  let G : C ⥤ ModuleCat.{w} k := F ⋙ (ModuleCat.isFG k).ι
  have : ∀ X, Module.Finite k (G.obj X) := fun X => (F.obj X).property
  have : PreservesFiniteColimits G := by
    have : PreservesFiniteColimits (ModuleCat.isFG k).ι :=
      inferInstanceAs (PreservesFiniteColimits (forget₂ (FGModuleCat k) (ModuleCat.{w} k)))
    exact comp_preservesFiniteColimits F (ModuleCat.isFG k).ι
  obtain ⟨hR⟩ := nonempty_rightRigidCategory G hline
  let F' : FiberFunctorOver k k C :=
    { toFunctor := F
      map_smul := fun c f => by rw [Algebra.algebraMap_self, RingHom.id_apply, F.map_smul] }
  exact ⟨hR,
    { bijective_smul_id_unit := bijective_smul_id_unit_of_faithful G
      exists_fiberFunctorOver := ⟨k, inferInstance, inferInstance, ⟨F'⟩⟩
      nonempty_fiberFunctorOver_self := ⟨F'⟩ }⟩

end CategoryTheory.FibreFunctor
