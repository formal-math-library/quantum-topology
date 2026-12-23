/-
The ends of a closed 3-cell as cells of the unit part.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.Basic
import Canon.Lemmas.HigherCat.NoAdjointGenerator

/-!
# The ends of a closed cell

Closed cells given by cells of the unit part are determined by these.  A cell of multi-index
`(1, 1, 1)` whose faces in all three directions are those of the unit cell under it is, as an
edge of the closed cells of dimension two, an edge between closed cells of the unit part: the
images of the ends of the unit cell.

## Main results

* `HigherCat.closedCells.ofZero_app_injective`: the injectivity.
* `FusionFieldTheory.edgeFace_loopedCell`: the faces of such an edge.
* `FusionFieldTheory.exists_ends_of_hasUnitFaces`: its two objects.
-/

universe w

open CategoryTheory Simplicial Opposite

namespace HigherCat

open NUpleSimplicialSpace

/-- The cells of multi-index `(1, …, 1, K)` have the structure maps of these multi-indices. -/
theorem onesCells.map_toCell :
    ∀ (k : ℕ) {n : ℕ} (X : NUpleSimplicialSpace.{w} (n + k)) {K K' : Fin n → SimplexCategory}
      (ψ : K ⟶ K'),
      (onesCells k X).map ψ.op ≫ onesCells.toCell k X K =
        onesCells.toCell k X K' ≫ X.map (loopIndexMap k ψ).op
  | 0, _, _, _, _, _ => (Category.comp_id _).trans (Category.id_comp _).symm
  | k + 1, _, X, _, _, ψ => onesCells.map_toCell k (X.curry _⦋1⦌) ψ

variable {n : ℕ}

/-- Closed cells given by cells of the unit part are determined by these cells. -/
theorem closedCells.ofZero_app_injective (k : ℕ)
    (A : SegalGamma ⥤ NUpleSimplicialSpace.{w} (n + k)) (K : Fin n → SimplexCategory) :
    Function.Injective (((closedCells.ofZero k A).app (op K)).app (op ⦋0⦌)) := by
  intro x y h
  have key : ∀ z, (relLooping.toCell k (A.map (SegalGamma.unitHom (1 : ℕ))) K).app (op ⦋0⦌)
      (((closedCells.ofZero k A).app (op K)).app (op ⦋0⦌) z) =
      ((A.map (SegalGamma.unitHom (1 : ℕ))).app (op (loopIndex k K))).app (op ⦋0⦌)
        ((onesCells.toCell k (A.obj (0 : ℕ)) K).app (op ⦋0⦌) z) := fun z =>
    congrArg (fun t => t.app (op ⦋0⦌) z) (closedCells.ofZero_app_toCell k A K)
  have h' := congrArg (closedCells.unitCell A (loopIndex k K))
    ((key x).symm.trans ((congrArg _ h).trans (key y)))
  rw [closedCells.unitCell_unit, closedCells.unitCell_unit] at h'
  have hinv : ∀ z, (onesCells.ofCell k (A.obj (0 : ℕ)) K).app (op ⦋0⦌)
      ((onesCells.toCell k (A.obj (0 : ℕ)) K).app (op ⦋0⦌) z) = z := fun z =>
    congrArg (fun t => t.app (op ⦋0⦌) z) (onesCells.toCell_ofCell k (A.obj (0 : ℕ)) K)
  exact (hinv x).symm.trans ((congrArg _ h').trans (hinv y))

end HigherCat

namespace FusionFieldTheory

open HigherCat HigherCat.NUpleSimplicialSpace HigherCat.NoAdjointGenerator

variable (F : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3)

/-- The map of objects of the closed cells of dimension two given by cells of the unit part. -/
noncomputable abbrev unitObject (d : (onesCells 2 (n := 1) (F.obj (0 : ℕ))).Obj) :
    (closedCells 2 (n := 1) F).Obj :=
  objMap (closedCells.ofZero 2 (n := 1) F) d

/-- The unit cell under a cell of multi-index `(1, 1, 1)`, as an edge. -/
noncomputable def unitEdge (p : ((F.obj (1 : ℕ)).obj (op (loopIndex 3 (zeroIndex 0)))) _⦋0⦌) :
    ((onesCells 2 (n := 1) (F.obj (0 : ℕ))).zeroSlice _⦋1⦌) _⦋0⦌ :=
  (onesCells.ofCell 2 (n := 1) (F.obj (0 : ℕ)) ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))).app
    (op ⦋0⦌) (closedCells.unitCell F _ p)

variable {F}

/-- The faces of the edge of a cell with unit faces in three directions are those of the closed
cell on the unit cell under it. -/
theorem edgeFace_loopedCell
    {p : ((F.obj (1 : ℕ)).obj (op (loopIndex 3 (zeroIndex 0)))) _⦋0⦌}
    (h₃ : closedCells.HasUnitFaces 3 (n := 0) F (zeroIndex 0) p)
    (h₂ : closedCells.HasUnitFaces 2 (n := 1) F ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)) p)
    (i : Fin 2) :
    ((closedCells 2 (n := 1) F).zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app (op ⦋0⦌)
        (loopedCell F ⦋1⦌ p h₂) =
      ((closedCells.ofZero 2 (n := 1) F).app (op ((consFunctor 0).obj (⦋0⦌, zeroIndex 0)))).app
        (op ⦋0⦌) (((onesCells 2 (n := 1) (F.obj (0 : ℕ))).zeroSlice.map
          (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app (op ⦋0⦌) (unitEdge F p)) := by
  refine (loopedCell_map F (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) p h₂).trans ?_
  refine Eq.trans ?_ (closedCells.ofZero_app_app 2 (n := 1) F _ _).symm
  refine closedCells.ofCell_congr 2 (n := 1) F _ _ _ ?_
  set ψ : (consFunctor 0).obj (⦋0⦌, zeroIndex 0) ⟶ (consFunctor 0).obj (⦋1⦌, zeroIndex 0) :=
    (consFunctor 0).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i, 𝟙 (zeroIndex 0)) with hψ
  have hcell : (onesCells.toCell 2 (n := 1) (F.obj (0 : ℕ))
        ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).app (op ⦋0⦌)
      (((onesCells 2 (n := 1) (F.obj (0 : ℕ))).zeroSlice.map
          (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app (op ⦋0⦌) (unitEdge F p)) =
      ((F.obj (0 : ℕ)).map (loopedMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)).op).app (op ⦋0⦌)
        (closedCells.unitCell F _ p) :=
    (congrArg (fun t : (onesCells 2 (n := 1) (F.obj (0 : ℕ))).obj
        (op ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))) ⟶
        (F.obj (0 : ℕ)).obj (op (loopIndex 2 ((consFunctor 0).obj (⦋0⦌, zeroIndex 0)))) =>
        t.app (op ⦋0⦌) (unitEdge F p))
      (onesCells.map_toCell 2 (n := 1) (F.obj (0 : ℕ)) ψ)).trans
      (congrArg (((F.obj (0 : ℕ)).map (loopedMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)).op).app
        (op ⦋0⦌))
        (congrArg (fun t => t.app (op ⦋0⦌) (closedCells.unitCell F _ p))
          (onesCells.ofCell_toCell 2 (n := 1) (F.obj (0 : ℕ)) _)))
  refine Eq.trans ?_ (congrArg (((F.map (SegalGamma.unitHom (1 : ℕ))).app
    (op (loopIndex 2 ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))))).app (op ⦋0⦌)) hcell).symm
  refine (h₃ _ (loopedMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)) (Fin.last 2) (by decide)
    (fun a b => ?_)).trans ?_
  · rfl
  · exact congrArg (fun t => t.app (op ⦋0⦌) (closedCells.unitCell F _ p))
      ((F.map (SegalGamma.unitHom (1 : ℕ))).naturality
        (loopedMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)).op).symm

/-- The edge of a cell with unit faces in three directions joins closed cells of the unit part,
the images of the ends of the unit cell under it. -/
theorem exists_ends_of_hasUnitFaces
    {p : ((F.obj (1 : ℕ)).obj (op (loopIndex 3 (zeroIndex 0)))) _⦋0⦌}
    (h₃ : closedCells.HasUnitFaces 3 (n := 0) F (zeroIndex 0) p)
    (h₂ : closedCells.HasUnitFaces 2 (n := 1) F ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)) p) :
    ∃ d₀ d₁ : (onesCells 2 (n := 1) (F.obj (0 : ℕ))).Obj,
      edgeSource (onesCells 2 (n := 1) (F.obj (0 : ℕ))).zeroSlice (unitEdge F p) =
          (onesCells 2 (n := 1) (F.obj (0 : ℕ))).objZero d₀ ∧
        edgeTarget (onesCells 2 (n := 1) (F.obj (0 : ℕ))).zeroSlice (unitEdge F p) =
          (onesCells 2 (n := 1) (F.obj (0 : ℕ))).objZero d₁ ∧
        edgeSource (closedCells 2 (n := 1) F).zeroSlice (loopedCell F ⦋1⦌ p h₂) =
          (closedCells 2 (n := 1) F).objZero (unitObject F d₀) ∧
        edgeTarget (closedCells 2 (n := 1) F).zeroSlice (loopedCell F ⦋1⦌ p h₂) =
          (closedCells 2 (n := 1) F).objZero (unitObject F d₁) := by
  refine ⟨toObj _ (edgeSource _ (unitEdge F p)), toObj _ (edgeTarget _ (unitEdge F p)),
    (objZero_toObj _ _).symm, (objZero_toObj _ _).symm, ?_, ?_⟩
  all_goals
    refine (edgeFace_loopedCell h₃ h₂ _).trans ?_
    refine Eq.trans ?_ (objZero_objMap (W := onesCells 2 (n := 1) (F.obj (0 : ℕ)))
      (W' := closedCells 2 (n := 1) F) (closedCells.ofZero 2 (n := 1) F) _)
    exact congrArg _ (objZero_toObj _ _).symm

/-- An edge of a cell with unit faces in three directions that joins closed cells of the unit
part is that of a unit cell with these ends. -/
theorem ends_unitEdge_of_ends
    {p : ((F.obj (1 : ℕ)).obj (op (loopIndex 3 (zeroIndex 0)))) _⦋0⦌}
    (h₃ : closedCells.HasUnitFaces 3 (n := 0) F (zeroIndex 0) p)
    (h₂ : closedCells.HasUnitFaces 2 (n := 1) F ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)) p)
    {d₀ d₁ : (onesCells 2 (n := 1) (F.obj (0 : ℕ))).Obj}
    (hs : edgeSource (closedCells 2 (n := 1) F).zeroSlice (loopedCell F ⦋1⦌ p h₂) =
      (closedCells 2 (n := 1) F).objZero (unitObject F d₀))
    (ht : edgeTarget (closedCells 2 (n := 1) F).zeroSlice (loopedCell F ⦋1⦌ p h₂) =
      (closedCells 2 (n := 1) F).objZero (unitObject F d₁)) :
    edgeSource (onesCells 2 (n := 1) (F.obj (0 : ℕ))).zeroSlice (unitEdge F p) =
        (onesCells 2 (n := 1) (F.obj (0 : ℕ))).objZero d₀ ∧
      edgeTarget (onesCells 2 (n := 1) (F.obj (0 : ℕ))).zeroSlice (unitEdge F p) =
        (onesCells 2 (n := 1) (F.obj (0 : ℕ))).objZero d₁ :=
  ⟨closedCells.ofZero_app_injective 2 (n := 1) F _
      ((edgeFace_loopedCell h₃ h₂ 0).symm.trans (hs.trans (objZero_objMap _ _).symm)),
    closedCells.ofZero_app_injective 2 (n := 1) F _
      ((edgeFace_loopedCell h₃ h₂ 1).symm.trans (ht.trans (objZero_objMap _ _).symm))⟩

end FusionFieldTheory
