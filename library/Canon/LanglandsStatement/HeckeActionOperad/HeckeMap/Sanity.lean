import Canon.LanglandsStatement.HeckeActionOperad.HeckeMap
import Canon.LanglandsStatement.HeckeActionOperad.HeckeObject.Sanity
import Canon.LanglandsStatement.HeckeActionOperad.ModuleObject.Sanity

/-!
# Tests for the Hecke map and the projection

The chains of modifications over the Hecke map are the Hecke stack with its two maps to bundles, and
those over the projection are bundles with a tuple of points.  The Hecke map is universal among the
operations by which the colour acts, and the projection is the only one that forgets it.
-/

namespace LanglandsStatement.HeckeActionOperad.HeckeMapSanity

universe u w

open CategoryTheory InfinityCat

section Chains

open AlgebraicGeometry ClassicalLanglands DerivedGeometry LanglandsTheory.Hecke LanglandsSpectral
  SatakeTheory.HeckeKernel SatakeTheory.ModuleFibre HeckeStackChains

/-- The Hecke map as an operation with the module as output. -/
abbrev heckeOperation (n : ℕ) : ModuleOperation.{w} :=
  ⟨heckeObject n, moduleObject (n + 1), heckeMap n⟩

/-- The projection as an operation with the module as output. -/
abbrev projectionOperation (n : ℕ) : ModuleOperation.{w} :=
  ⟨heckeObject n, moduleObject (n + 1), projectionMap n⟩

/-- One Hecke colour acts, at all labels. -/
theorem isStep_heckeOperation (n : ℕ) : IsStep (allLabels (heckeOperation.{u + 1} n)) where
  exists_actingInputs := ⟨(0 : Fin 1),
    Set.eq_singleton_iff_unique_mem.2 ⟨⟨rfl, rfl⟩, fun (a : Fin 1) _ => Subsingleton.elim a 0⟩,
    fun j => iff_of_true ⟨fun i => i, rfl, j, rfl⟩ ⟨⟨j⟩, rfl⟩⟩

/-- **The chains over the Hecke map are the Hecke stack** at `n + 1` points of the curve: the bundle
at the start is the one before the modification and the bundle at the end is the modified one. -/
theorem heckeMap_chains {k : Type u} [Field k] [IsAlgClosed k] (X : Over (Spec (CommRingCat.of k)))
    [IsSmoothProjectiveCurve X.hom] (H : Type u) [CommRing H] [HopfAlgebra k H] (n : ℕ) :
    ∃ F : (curveFibre X (hopfGroup k H) (heckeOperation n)).toBasedCategory ⥤ᵇ
        (heckeStack X (hopfGroup k H) (ULift.{u} (Fin (n + 1)))).toBasedCategory,
      F.toFunctor.IsEquivalence ∧
        F.comp (heckeSource X (hopfGroup k H) _) = cutFunctor (GlobalCut.start _) ∧
        F.comp (heckeModified X (hopfGroup k H) _) = cutFunctor (finish _) ∧
        F.comp (heckePoints X (hopfGroup k H) _) = tupleFunctor X (hopfGroup k H) _ :=
  exists_isEquivalence_heckeStack (isStep_heckeOperation n)

/-- **The chains over the projection are bundles with `n + 1` points of the curve**: there is one
bundle, which is not modified. -/
theorem projectionMap_chains {k : Type u} [CommRing k] (X G : Over (Spec (CommRingCat.of k)))
    [IsProper X.hom] [GrpObj G] (n : ℕ) :
    ∃ F : (curveFibre X G (projectionOperation n)).toBasedCategory ⥤ᵇ
        ((bunStack X G).prod (pointsStack X (ULift.{u} (Fin (n + 1))))).toBasedCategory,
      F.toFunctor.IsEquivalence ∧
        F.comp (ClassicalPrestack.fiberProductFst _ _) = cutFunctor (GlobalCut.start _) ∧
        F.comp (ClassicalPrestack.fiberProductSnd _ _) = tupleFunctor X G _ :=
  exists_isEquivalence_bundles (Set.eq_empty_of_forall_notMem fun _ h => nomatch h.1)

end Chains

open ModuleObjectSanity (pullback)
open HeckeObject.Sanity (hom_ext)

/-- On positions, with the module last, the Hecke map is the action map `a` of an algebra with a
module: the colour and the module go to the module. -/
theorem heckeMap_positions (n : ℕ) :
    toFinPtd.map (heckeMap.{w} n) (0 : Fin 2) = some (0 : Fin 1) ∧
      toFinPtd.map (heckeMap.{w} n) (1 : Fin 2) = some (0 : Fin 1) :=
  ⟨rfl, rfl⟩

/-- The colour is forgotten and the module stays. -/
theorem projectionMap_positions (n : ℕ) :
    toFinPtd.map (projectionMap.{w} n) (0 : Fin 2) = none ∧
      toFinPtd.map (projectionMap.{w} n) (1 : Fin 2) = some (0 : Fin 1) :=
  ⟨rfl, rfl⟩

/-- The Hecke functor lands on tuples with a point for each label, no two labels being joined. -/
theorem heckeMap_labels_bijective (n : ℕ) (a : Fin 1) :
    ∀ l, (heckeMap.{w} n).act a = some l → Function.Bijective l := fun l h => by
  obtain rfl := Option.some_injective _ h
  exact Function.bijective_id

/-- The factorisation part sees neither map: no colour is kept. -/
theorem algebraPart_heckeMap (n : ℕ) (a : Fin 1) :
    (algebraPart.map (heckeMap.{w} n)).index a = none ∧
      (algebraPart.map (projectionMap.{w} n)).index a = none :=
  ⟨rfl, rfl⟩

/-- The Hecke functor modifies the bundle: the colour acts as a Hecke colour. -/
theorem heckeMap_actingHecke :
    ∀ (n : ℕ) (a : Fin 1), IsActingHecke (heckeMap.{w} n).act a :=
  fun _ _ => ⟨rfl, rfl⟩

/-- Followed by an operation on bundles with points, the colour acts at the labels to which this
operation takes those of the colour, in their order. -/
theorem heckeMap_comp_act {n m : ℕ} (g : moduleObject.{w} (n + 1) ⟶ moduleObject m) (a : Fin 1) :
    (heckeMap n ≫ g).act a = some g.label :=
  compAct_of_none (heckeMap n) g rfl

/-- An operation in which the colour does not act is the projection. -/
theorem eq_projectionMap (n : ℕ) (f : heckeObject.{w} n ⟶ moduleObject (n + 1))
    (h : ∀ a, f.act a = none) : f = projectionMap n :=
  hom_ext (h (0 : Fin 1))

/-- The Hecke map is not the projection. -/
theorem heckeMap_ne_projectionMap (n : ℕ) : heckeMap.{w} n ≠ projectionMap n := fun h => by
  have := (heckeMap_positions.{w} n).1
  rw [h, (projectionMap_positions n).1] at this
  exact nomatch this

/-- **The Hecke map is universal among the operations by which the colour acts**: each of them is
the Hecke map followed by a unique operation on bundles with points. -/
theorem heckeMap_universal {n m : ℕ} (f : heckeObject.{w} n ⟶ moduleObject m)
    (h : (f.act (0 : Fin 1)).isSome) :
    ∃! g : moduleObject (n + 1) ⟶ moduleObject m, heckeMap n ≫ g = f := by
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 h
  refine ⟨pullback l, hom_ext ((heckeMap_comp_act (pullback l) 0).trans hl.symm), fun g hg => ?_⟩
  exact ModuleObjectSanity.hom_ext g _ (Option.some_injective _
    ((heckeMap_comp_act g 0).symm.trans ((congrArg (fun e => e.act (0 : Fin 1)) hg).trans hl)))

end LanglandsStatement.HeckeActionOperad.HeckeMapSanity
