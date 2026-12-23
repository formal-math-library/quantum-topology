import Canon.Bridge.Proofs.HigherCat.Completion.Transfer
import Canon.Bridge.Proofs.HigherCat.Duals.Completion
import Canon.HigherCat.KDualizableObject
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Completion.Components

/-!
# Dualizability of completions

A completion meets every path component of every level, and maps of bisimplicial spaces carry
adjunctions to adjunctions. So a completion has adjoints for the cells of a given dimension, and
duals for objects, as soon as the fold Segal space that it completes has them up to paths.

## Main results

* `HigherCat.IsCompletion.surjective_mapπ₀`: completions are surjective on components.
* `HigherCat.Bridge.admitsAdjointCells_cells_of_isCompletion`
* `HigherCat.Bridge.isKDualizable_of_isCompletion`
* `HigherCat.Bridge.isKDualizableObject_of_isKDualizable`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

/-- A completion is surjective on the path components of every level. -/
theorem IsCompletion.surjective_mapπ₀ {n : ℕ} {X B : NUpleSimplicialSpace.{u} (n + 1)} {i : X ⟶ B}
    (hi : IsCompletion i) (v : Fin (n + 1) → SimplexCategory) :
    Function.Surjective (SSet.mapπ₀ (i.app (op v))) := by
  obtain ⟨L, η, hL⟩ := Canon.MultiSimplicialSpace.exists_completion_functor.{u} (n + 1)
  have hη : ∀ Z : NUpleSimplicialSpace.{u} (n + 1), IsNFoldSegal Z →
      Canon.MultiSimplicialSpace.IsCompletion (η.app Z) := fun Z hZ =>
    Canon.MultiSimplicialSpace.isCompletion_of_completionCells
      (Bridge.canon_isNFoldSegalSpace hZ fun K => hZ.1.kanComplex_obj 0 K.unop) (hL Z).1 (hL Z).2
  have ours : ∀ Z : NUpleSimplicialSpace.{u} (n + 1), IsNFoldSegal Z → IsCompletion (η.app Z) :=
    fun Z hZ => ⟨hZ, Bridge.isCompleteNFoldSegal_of_canon (hη Z hZ).isComplete,
      isDwyerKanEquivalence_of_universal (hη Z hZ)⟩
  have hB := ours B hi.2.1.1
  have wB := (hB.2.2.isWeakEquivalence_app_of_isCompleteNFoldSegal hi.2.1 hB.2.1
    (op v)).bijective_mapπ₀
  have wL := (hi.isWeakEquivalence_app_map_completion η (ours X hi.1) hB (op v)).bijective_mapπ₀
  intro c
  obtain ⟨b, hb⟩ := wL.2 (SSet.mapπ₀ ((η.app B).app (op v)) c)
  obtain ⟨a, rfl⟩ := (hη X hi.1).surjective_π₀ v b
  refine ⟨a, wB.1 ?_⟩
  rw [← hb]
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective a
  simp only [SSet.mapπ₀_mk]
  exact congrArg SSet.π₀.mk
    (congrArg (fun φ : X ⟶ L.obj B => (φ.app (op v)).app (op ⦋0⦌) x) (η.naturality i))

namespace Bridge

/-- A map of bisimplicial spaces which meets every component of the 1-morphisms carries adjoints
for all 1-morphisms up to paths to the target. -/
theorem AdmitsAdjointCells.of_surjective {Y Y' : SimplicialObject (SimplicialObject SSet.{u})}
    (φ : Y ⟶ Y')
    (hφ : Function.Surjective (SSet.mapπ₀ ((φ.app (op ⦋1⦌)).app (op ⦋0⦌))))
    (h : AdmitsAdjointCells Y) : AdmitsAdjointCells Y' := fun f => by
  obtain ⟨c, hc⟩ := hφ (SSet.π₀.mk f)
  obtain ⟨g, rfl⟩ := SSet.π₀.mk_surjective c
  rw [SSet.mapπ₀_mk] at hc
  exact ((h g).map φ).congr hc

variable {n k : ℕ}

/-- A completion has adjoints up to paths in the dimensions in which its source has them. -/
theorem admitsAdjointCells_cells_of_isCompletion {X B : NUpleSimplicialSpace.{u} (n + 1)}
    {i : X ⟶ B} (hi : IsCompletion i) {j : ℕ} (h : AdmitsAdjointCells (X.cells j)) :
    AdmitsAdjointCells (B.cells j) :=
  h.of_surjective (cellsMap j i) (hi.surjective_mapπ₀ _)

/-- A completion, value by value, of a functor from `Γ` with duals for objects and adjoints for
the cells of degree below `k`, up to paths, is `k`-dualizable. -/
theorem isKDualizable_of_isCompletion {P B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)}
    (i : P ⟶ B) (hi : ∀ m, IsCompletion (i.app m))
    (h₀ : AdmitsAdjointCells ((deloopingSpace P).cells 1))
    (h : ∀ j, 0 < j → j < k → AdmitsAdjointCells ((P.obj (1 : ℕ)).cells j)) :
    IsKDualizable k B :=
  have kB : ∀ m K, SSet.KanComplex ((B.obj m).obj K) := fun m K => (hi m).2.1.2.1 K.unop
  ⟨(h₀.of_surjective (cellsMap 1 ((deloopingSpaceFunctor (n + 1)).map i))
      ((hi _).surjective_mapπ₀ _)).admitsAdjoints fun _ => kB _ _,
    fun j hj hjk =>
      (admitsAdjointCells_cells_of_isCompletion (hi _) (h j hj hjk)).admitsAdjoints (kB _)⟩

/-- In a `k`-dualizable symmetric monoidal functor from `Γ` every object is `k`-dualizable. -/
theorem isKDualizableObject_of_isKDualizable {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (hA : IsSymmetricMonoidal A) (h : IsKDualizable k A) (x : (A.obj (1 : ℕ)).Obj) :
    IsKDualizableObject k A x :=
  ⟨A, 𝟙 A, x, inferInstance, hA, h, isEquivalentObj_refl _ x⟩

end Bridge

end HigherCat
