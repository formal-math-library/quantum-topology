import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.ConfigurationFaces
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.RegularMembers
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.SquareBoundary
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The classes of the cap

The regular boxes of the configurations of the births of indices zero and one have no critical
points, and the directions are connected.  So the maps out of the bordisms with minima all whose
members have unit configurations are those with a universal cap in the corner over one direction.

## Main results

* `CobordismLow.Slices.π₀_mk_directionSimplices_eq`
* `CobordismLow.Local.hasRegularBoxes_birthZeroOneOld`, `hasRegularBoxes_birthOneTwoOld`
* `CobordismLow.Local.classesOver_birthZeroOneOld`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherBord
open Canon (mapSpace)

namespace CobordismLow.Slices

/-- The directions are connected. -/
theorem π₀_mk_directionSimplices_eq (s t : directionSimplices _⦋0⦌) :
    SSet.π₀.mk s = SSet.π₀.mk t := by
  have h : IsPathConnected ({0}ᶜ : Set (Fin 2 → ℝ)) :=
    isPathConnected_compl_singleton_of_one_lt_rank
    (by rw [rank_fun', Fintype.card_fin]; exact_mod_cast Nat.one_lt_two) 0
  have : PathConnectedSpace Directions := isPathConnected_iff_pathConnectedSpace.1 h
  obtain ⟨σ, h₀, h₁⟩ := (extSing.exists_edge_iff_joined (extSing.vertexEquiv Directions s)
    (extSing.vertexEquiv Directions t)).2 (PathConnectedSpace.joined _ _)
  refine SSet.π₀.sound (SSet.Edge.mk σ ?_ ?_) <;>
    refine ContinuousMap.ext fun u ↦ ?_ <;> rw [ExtSimplex.eq_vertex_zero u]
  exacts [(congrArg σ (ExtSimplex.map_vertex _ _)).trans h₀,
    (congrArg σ (ExtSimplex.map_vertex _ _)).trans h₁]

end CobordismLow.Slices

namespace CobordismLow.Local

open DimensionTwo.DualPart
open CobordismLow.DimensionTwo.Generation (noCriticalSub noCriticalSub_le minimumSub_le
  saddleSub_le)
open CobordismLow.Sites (birthZeroOneOld birthOneTwoOld rotatedFrames signFrames stdReading)

/-- The face with given vertices in the two directions is the box with those vertices. -/
theorem pairFace_eq_faceHom_comp {α : ⦋1⦌ ⟶ ⦋3⦌} {β : ⦋1⦌ ⟶ ⦋2⦌}
    {v : ∀ i : Fin 2, Fin ((unitIndex i).len + 1) ↪o Fin ((pairIndex i).len + 1)}
    (h₀ : ∀ q : Fin 2, α.toOrderHom q = v 0 q) (h₁ : ∀ q : Fin 2, β.toOrderHom q = v 1 q) :
    pairFace α β = faceHom v (Function.Embedding.refl (Fin 1)) ≫ squareFace (𝟙 ⦋1⦌) (𝟙 ⦋1⦌) := by
  refine Prod.ext ?_ (Quiver.Hom.unop_inj (funext fun i ↦ ?_))
  · refine InducedCategory.hom_ext (Pointed.Hom.ext (funext fun q ↦ ?_))
    change q = Function.extend (fun i : Fin 1 ↦ i.succ) Fin.succ (fun _ ↦ (0 : Fin 2)) q
    refine Fin.cases ?_ (fun i ↦ ?_) q
    · refine (Function.extend_apply' Fin.succ (fun _ ↦ (0 : Fin 2)) 0 ?_).symm
      rintro ⟨i, e⟩
      exact Fin.succ_ne_zero i e
    · exact ((Fin.succ_injective 1).extend_apply Fin.succ (fun _ ↦ (0 : Fin 2)) i).symm
  · match i with
    | 0 => exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext h₀))
    | 1 => exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext h₁))

/-- The face with given vertices in the two directions factors through that box. -/
theorem pairFace_eq_faceHom {α : ⦋1⦌ ⟶ ⦋3⦌} {β : ⦋1⦌ ⟶ ⦋2⦌}
    {v : ∀ i : Fin 2, Fin ((unitIndex i).len + 1) ↪o Fin ((pairIndex i).len + 1)}
    (h₀ : ∀ q : Fin 2, α.toOrderHom q = v 0 q) (h₁ : ∀ q : Fin 2, β.toOrderHom q = v 1 q) :
    ∃ g : Index.mk 1 unitIndex ⟶ Index.mk 1 (cellIndex 1 1),
      pairFace α β = faceHom v (Function.Embedding.refl (Fin 1)) ≫ g :=
  ⟨_, pairFace_eq_faceHom_comp h₀ h₁⟩

/-- The faces of the two regular boxes factor through those boxes. -/
theorem exists_pairFace_regularBoxes :
    (∃ g : Index.mk 1 unitIndex ⟶ Index.mk 1 (cellIndex 1 1),
      pairFace (SimplexCategory.mkOfLe (n := 3) 0 1 (by decide)) (SimplexCategory.δ (2 : Fin 3)) =
        faceHom (boxVertices 0 1 (by decide) 0 1 (by decide)) (Function.Embedding.refl (Fin 1)) ≫
          g) ∧
    ∃ g : Index.mk 1 unitIndex ⟶ Index.mk 1 (cellIndex 1 1),
      pairFace (SimplexCategory.mkOfLe (n := 3) 2 3 (by decide)) (SimplexCategory.δ (0 : Fin 3)) =
        faceHom (boxVertices 2 3 (by decide) 1 2 (by decide)) (Function.Embedding.refl (Fin 1)) ≫
          g :=
  ⟨pairFace_eq_faceHom (fun q ↦ by fin_cases q <;> rfl) (fun q ↦ by fin_cases q <;> rfl),
    pairFace_eq_faceHom (fun q ↦ by fin_cases q <;> rfl) (fun q ↦ by fin_cases q <;> rfl)⟩

/-- The regular boxes of the births of indices zero and one have no critical points. -/
theorem hasRegularBoxes_birthZeroOneOld :
    HasRegularBoxes birthZeroOneOld (Sub.homOfLE noCriticalSub_le) := by
  obtain ⟨⟨gl, hl⟩, gr, hr⟩ := exists_pairFace_regularBoxes
  exact fun t ↦
    ⟨⟨⟨_, rotatedFrames.pairMap_mem_noCriticalSub_lowerLeft (stdReading _) gl _ hl⟩, rfl⟩,
      ⟨_, rotatedFrames.pairMap_mem_noCriticalSub_upperRight (stdReading _) gr _ hr⟩, rfl⟩

/-- The regular boxes of the births of indices one and two have no critical points. -/
theorem hasRegularBoxes_birthOneTwoOld :
    HasRegularBoxes birthOneTwoOld
      (Sub.homOfLE (noCriticalSub_le.trans (minimumSub_le.trans saddleSub_le))) := by
  obtain ⟨⟨gl, hl⟩, gr, hr⟩ := exists_pairFace_regularBoxes
  exact fun t ↦
    ⟨⟨⟨_, signFrames.pairMap_mem_noCriticalSub_lowerLeft (stdReading _) gl _ hl⟩, rfl⟩,
      ⟨_, signFrames.pairMap_mem_noCriticalSub_upperRight (stdReading _) gr _ hr⟩, rfl⟩

/-- **The maps with unit configurations at every direction are those with a universal cap at
one.** -/
theorem classesOver_birthZeroOneOld {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
    (hC : IsSymmetricMonoidalComplete C) (s : Slices.directionSimplices _⦋0⦌) :
    classesOver birthZeroOneOld (pointClasses (adjunctionClasses hC) Slices.directionSimplices) =
      classesOver (Sub.homOfLE (part_mono pairCorner_le_old) ≫
        insertParam (part pairOld).toDiagram s ≫ birthZeroOneOld) (capClasses hC) :=
  classesOver_pointClasses_adjunctionClasses hC hasRegularBoxes_birthZeroOneOld
    Slices.π₀_mk_directionSimplices_eq s

end CobordismLow.Local
