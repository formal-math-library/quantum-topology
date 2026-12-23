import Canon.CobordismLow.DimensionTwo.Proofs.Slices.CircleSides
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.CornerUnit
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.IdleBottom

/-!
# The bottom of the left sides of the cap is idle

The circle has no label on the bottom of the corner, so a theory on the lower half of the colours
read on the left sides has a degenerate edge there, up to a path.

## Main results

* `CobordismLow.Slices.exists_π₀_mk_lowerSides_bottom`: the bottom is idle.
-/

open CategoryTheory Simplicial Opposite Set HigherCat Canon.Bordism
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Local (Index pairIndex cornerLeft)
open Canon (mapSpace)

noncomputable section

namespace CobordismLow.Slices

/-- The bottom, as a face of the left sides. -/
theorem bottom_mem_cornerLeft :
    Local.face (d := Index.mk 1 (DimensionTwo.DualPart.cellIndex 1 0)) (pairFace
      (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide)) (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0)) ∈
        cornerLeft := by
  refine ⟨⟨⟨pairFace_mem_corner (by decide) (by decide) (Or.inl (by decide)),
    fun ⟨_, hs, ht⟩ ↦ ?_⟩, fun ⟨_, hs, ht⟩ ↦ ?_⟩, fun ⟨_, hs, ht⟩ ↦ ?_⟩
  · obtain ⟨q, -, hq⟩ := Finset.mem_image.1
      (ht (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    exact (by decide : ∀ q, (SimplexCategory.const ⦋0⦌ ⦋2⦌ (0 : Fin 3)).toOrderHom q ≠ 1) q hq
  all_goals
    obtain ⟨q, -, hq⟩ := Finset.mem_image.1 (ht (Finset.mem_singleton_self _))
    exact (by decide : ∀ q, (SimplexCategory.const ⦋0⦌ ⦋2⦌ (0 : Fin 3)).toOrderHom q ≠ 1) q hq

/-- **The bottom is idle.** -/
theorem exists_π₀_mk_lowerSides_bottom {Z : Local.Diagram 2}
    (hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z))
    (x : (mapSpace (colouredFields lowerDirections) Z) _⦋0⦌) :
    ∃ p : Bridge.levelPoint (diagramCells Z) 0,
      SSet.π₀.mk (cellValue ((mapSpace.precomp lowerSides Z).app (op ⦋0⦌) x)
        (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide)) (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0)
          bottom_mem_cornerLeft) =
        SSet.π₀.mk (Bridge.levelMap (SimplexCategory.σ (0 : Fin 1)) p) := by
  let z := pairFace (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide))
    (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0)
  let out : @Quiver.Hom SegalGamma _ (1 : ℕ) (0 : ℕ) := SegalGamma.ofFun (m' := 0) ![0]
  let into : @Quiver.Hom SegalGamma _ (0 : ℕ) (1 : ℕ) := SegalGamma.ofFun (m' := 1) ![]
  let h : Index.mk 1 cutEdgeIndex ⟶ Index.mk 0 (DimensionTwo.DualPart.cellIndex 1 0) :=
    (out, (clipTop ≫ z).2)
  let g : Index.mk 0 (DimensionTwo.DualPart.cellIndex 1 0) ⟶
      Index.mk 1 (DimensionTwo.DualPart.cellIndex 1 0) := (into, 𝟙 _)
  let σ := ((colouredFields Directions).map h).app (op ⦋0⦌) circleEdge
  have hσ : ∀ q, (Opens.value (D := colouredFrameType Directions) σ q).2 ∈ lowerDirections :=
    fun q ↦ (mem_iUnion.1 q.2).choose.elim0
  let w : ((colouredFields lowerDirections).obj
      (Index.mk 0 (DimensionTwo.DualPart.cellIndex 1 0))) _⦋0⦌ :=
    restrictColour σ hσ
  refine π₀_mk_cellValue_eq_degenerate hZ lowerSides x into ⟨w, ?_⟩
  refine recolour_partColours_injective _ _ ?_
  refine (recolour_restrictColour _ _).trans ?_
  have hnat := ConcreteCategory.congr_hom (NatTrans.congr_app
    ((Functor.whiskerLeft forgetLast (recolour (partColours lowerDirections))).naturality g)
      (op ⦋0⦌)) w
  refine Eq.trans ?_ hnat.symm
  refine (sidesAt_app circleEdge (plainExtension circleEdge)
      (map_topTriangle_plainExtension circleEdge) map_constEnd_circleEdge
      (⟨z, Local.cornerSides_le (Local.cornerLeft_le bottom_mem_cornerLeft)⟩ :
        ((Local.part Local.cornerBoundary).toDiagram.obj
          (Index.mk 1 (DimensionTwo.DualPart.cellIndex 1 0))) _⦋0⦌)).trans ?_
  have hn : ¬ OnTop z := fun h ↦ absurd (h 0) (by decide)
  rw [sidesValue, if_neg hn]
  have e : (clipTop ≫ dropLabel pairIndex) ≫ dropLabel pairIndex ≫ z = h ≫ g := by
    refine index_hom_ext ?_ fun _ _ ↦ rfl
    refine (Semiadditive.valuesEquiv _ _).injective (funext fun β ↦ ?_)
    obtain rfl : β = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rfl
  rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply]
  refine Eq.trans ?_ (congrArg _ (recolour_restrictColour σ hσ)).symm
  rw [HigherCat.const_app_vertex, plainExtension, ← NatTrans.comp_app_apply,
    ← Functor.map_comp, e, Functor.map_comp, NatTrans.comp_app_apply]

end CobordismLow.Slices
