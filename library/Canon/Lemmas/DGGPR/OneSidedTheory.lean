/-
Two one-sided assignments of lines to surfaces.
-/
import Canon.Lemmas.CGP.UnitBall.Model
import Canon.Lemmas.DGGPR.EmptyCobordism
import Canon.QuantumGroup.UnrolledTensor
import Canon.Bordism.Reverse
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic

/-!
# One-sided lines on surfaces

A line for each surface with a cobordism into the empty surface, with zero maps into surfaces with
points, and a line for each surface with a cobordism out of the empty surface, with zero maps out
of surfaces with points.  In the first the covectors separate and the vectors do not span; in the
second the vectors span and the covectors do not separate.

## Main results

* `DGGPR.OneSided.exists_sphere`: a surface with points and cobordisms from and into the empty
  surface.
-/

noncomputable section

namespace DGGPR.OneSided

open CategoryTheory MonoidalCategory BordismB
open QuantumGroup.UnrolledSl2 (WeightModuleB)

/-- The unit colours: the weight modules of the unrolled quantum group at `r = 2`. -/
abbrev Colours := WeightModuleB 2

/-- The empty surface has a cobordism into itself. -/
theorem nonempty_empty : Nonempty (DecoratedCobordism
    (DecoratedSurface.empty : DecoratedSurface Colours) DecoratedSurface.empty) :=
  ⟨DecoratedCobordism.ofIsEmpty _ _ 0⟩

/-- The line of a surface with a cobordism into the empty surface. -/
def targetObj (S : DecoratedSurface Colours) : ModuleCat.{0} ℂ :=
  ModuleCat.of ℂ (PLift (Nonempty (DecoratedCobordism S DecoratedSurface.empty)) → ℂ)

/-- The line of a surface with a cobordism out of the empty surface. -/
def sourceObj (S : DecoratedSurface Colours) : ModuleCat.{0} ℂ :=
  ModuleCat.of ℂ (PLift (Nonempty (DecoratedCobordism DecoratedSurface.empty S)) → ℂ)

open Classical in
/-- The transport of the value into surfaces without points, zero into the others. -/
def targetMap {S T : DecoratedSurface Colours} (_ : DecoratedCobordism S T) :
    targetObj S ⟶ targetObj T :=
  ModuleCat.ofHom
    { toFun := fun f _ =>
        if h : IsEmpty T.surface.carrier ∧ Nonempty (DecoratedCobordism S DecoratedSurface.empty)
          then f ⟨h.2⟩ else 0
      map_add' := fun f g => by funext _; dsimp; split_ifs <;> simp
      map_smul' := fun c f => by funext _; dsimp; split_ifs <;> simp }

open Classical in
/-- The transport of the value out of surfaces without points, zero out of the others. -/
def sourceMap {S T : DecoratedSurface Colours} (_ : DecoratedCobordism S T) :
    sourceObj S ⟶ sourceObj T :=
  ModuleCat.ofHom
    { toFun := fun f _ =>
        if h : IsEmpty S.surface.carrier then
          f ⟨⟨letI := h; DecoratedCobordism.ofIsEmpty _ _ 0⟩⟩ else 0
      map_add' := fun f g => by funext _; dsimp; split_ifs <;> simp
      map_smul' := fun c f => by funext _; dsimp; split_ifs <;> simp }

/-- The line of the empty surface. -/
def targetUnit : 𝟙_ (ModuleCat.{0} ℂ) ≅ targetObj DecoratedSurface.empty :=
  LinearEquiv.toModuleIso
    { toFun := fun z _ => z
      invFun := fun f => f ⟨nonempty_empty⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- The line of the empty surface. -/
def sourceUnit : 𝟙_ (ModuleCat.{0} ℂ) ≅ sourceObj DecoratedSurface.empty :=
  LinearEquiv.toModuleIso
    { toFun := fun z _ => z
      invFun := fun f => f ⟨nonempty_empty⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- The sphere has points and bounds the ball on either side. -/
theorem exists_sphere : ∃ S : DecoratedSurface Colours, Nonempty S.surface.carrier ∧
    Nonempty (DecoratedCobordism DecoratedSurface.empty S) ∧
    Nonempty (DecoratedCobordism S DecoratedSurface.empty) := by
  obtain ⟨W, -⟩ := CGP.UnitBall.exists_ballBordism
  let S : DecoratedSurface Colours :=
    ⟨CGP.extendedSphere, ∅, Set.finite_empty, Set.injOn_empty _⟩
  exact ⟨S, ⟨(CGP.leftPole : (ClosedOrientedManifold.sphere 2).carrier)⟩,
    ⟨⟨W, CobordismGraph.void rfl rfl _, 0⟩⟩,
    ⟨⟨W.reverse, CobordismGraph.void rfl rfl _, 0⟩⟩⟩

/-- The covectors separate on the target side. -/
theorem target_eq_zero_of_forall (S : DecoratedSurface Colours) (x : targetObj S)
    (h : ∀ N : DecoratedCobordism S DecoratedSurface.empty, (targetMap N).hom x = 0) : x = 0 := by
  funext hS
  obtain ⟨N⟩ := hS.down
  have h1 := congrFun (h N) ⟨nonempty_empty⟩
  exact (dif_pos (⟨inferInstance, hS.down⟩ : IsEmpty _ ∧ _)).symm.trans h1

/-- The vectors span on the source side. -/
theorem source_span_eq_top (S : DecoratedSurface Colours) : Submodule.span ℂ (Set.range fun
    M : DecoratedCobordism DecoratedSurface.empty S =>
      (sourceUnit.hom ≫ sourceMap M).hom (1 : ℂ)) = ⊤ := by
  classical
  refine eq_top_iff.2 fun f _ => ?_
  by_cases hS : Nonempty (DecoratedCobordism DecoratedSurface.empty S)
  · obtain ⟨M⟩ := hS
    have hf : f = f ⟨⟨M⟩⟩ • (sourceUnit.hom ≫ sourceMap M).hom (1 : ℂ) := by
      funext h
      exact ((congrArg (f ⟨⟨M⟩⟩ * ·) (dif_pos (inferInstance :
        IsEmpty (DecoratedSurface.empty : DecoratedSurface Colours).surface.carrier))).trans
          (mul_one _)).symm
    rw [hf]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨M, rfl⟩)
  · rw [show f = 0 from funext fun h => absurd h.down hS]
    exact Submodule.zero_mem _

end DGGPR.OneSided

end
