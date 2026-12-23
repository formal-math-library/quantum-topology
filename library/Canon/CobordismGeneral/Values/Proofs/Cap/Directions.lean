import Canon.CobordismGeneral.Values.Proofs.Cap.Transport
import Canon.CobordismGeneral.Values.Proofs.Classes.Families
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.IdleBottom

/-!
# Universal caps in any number of directions

In `j + 2` directions a cap lives on the cube of the first `j` directions times the corner of the
last two, and it is universal when it carries a unit after reading the target in the last two
directions. For a target with adjoints it is then determined by its left sides up to contractible
choice (Lurie's step from a side to a side with its adjoint and unit), and it exists over left
sides whose bottom is idle.

## Main results

* `CobordismGeneral.Values.isWeakEquivalence_capClasses_leftSides`: uniqueness.
* `CobordismGeneral.Values.mem_image_capClasses_of_bottom`: existence.
* `CobordismGeneral.Values.mem_image_capClasses_of_idle`: existence for sides with no label on the
  bottom.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat HigherCat.Bridge
  CobordismLow
open CobordismLow.DimensionTwo.DualPart
open Canon (mapSpace componentsSubcomplex)

noncomputable section

namespace CobordismGeneral.Values

variable {j : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (j + 2)}

/-- Restriction from the cube times the corner to the cube times its left sides. -/
abbrev cubeLeftSides (j : ℕ) (Z : Local.Diagram (j + 2)) :
    mapSpace (cubePart j Local.pairCorner) Z ⟶ mapSpace (cubePart j Local.cornerLeft) Z :=
  mapSpace.precomp (cubePartMap j
    (Local.cornerLeft_le.trans (Local.cornerSides_le.trans Local.cornerBoundary_le))) Z

/-- **Universal caps are determined by their left sides.** -/
theorem isWeakEquivalence_capClasses_leftSides (hC : IsSymmetricMonoidalComplete C)
    (hA : HasAdjoints (C.obj (1 : ℕ))) :
    Canon.IsWeakEquivalence
      (componentsImage (cubeLeftSides j (Local.model C)) (capClasses hC)) := by
  have hF := Local.isInjectivelyFibrant_model (Local.isTarget_of_isSymmetricMonoidalComplete hC)
  have hF₂ := isInjectivelyFibrant_lastTwo j hF
  have hK := fun W : Local.Diagram (j + 2) ↦ Canon.mapSpace.kanComplex hF (X := W)
  have hK₂ := fun W : Local.Diagram 2 ↦ Canon.mapSpace.kanComplex hF₂ (X := W)
  exact isWeakEquivalence_componentsLift_image_of_square
    (cubeTwoMaps_precomp j _ (Local.model C)).symm (.of_isIso _) (.of_isIso _) _
    (isWeakEquivalence_unitCorners_leftSides hF₂ _ (isAdjointable_lastTwo hC hA))

/-- **Universal caps exist over left sides with an idle bottom.** -/
theorem mem_image_capClasses_of_bottom (hC : IsSymmetricMonoidalComplete C)
    (hA : HasAdjoints (C.obj (1 : ℕ)))
    (o : (mapSpace (cubePart j Local.cornerLeft) (Local.model C)) _⦋0⦌)
    {x : levelPoint (diagramCells (lastTwo j ⋙ Local.model C)) 0}
    (hbottom : SSet.π₀.mk
        (leftBottom ((cubeTwoMaps j _ (Local.model C)).hom.app (op ⦋0⦌) o)) =
      SSet.π₀.mk (Bridge.levelMap (SimplexCategory.σ (0 : Fin 1)) x)) :
    SSet.π₀.mk o ∈ SSet.mapπ₀ (cubeLeftSides j (Local.model C)) '' capClasses hC := by
  obtain ⟨c, hc, e⟩ := mem_image_unitCorners_of_bottom
    (isInjectivelyFibrant_lastTwo j
      (Local.isInjectivelyFibrant_model (Local.isTarget_of_isSymmetricMonoidalComplete hC)))
    (isSymmetricMonoidalComplete_curry_lastTwo
      (Local.isSymmetricMonoidalComplete_curry_model hC))
    _ hbottom (isAdjointable_lastTwo hC hA _)
  obtain ⟨c, rfl⟩ := SSet.π₀.mk_surjective c
  let y := (cubeTwoMaps j _ (Local.model C)).inv.app (op ⦋0⦌) c
  have hy : (cubeTwoMaps j _ (Local.model C)).hom.app (op ⦋0⦌) y = c :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (cubeTwoMaps j _ (Local.model C)).inv_hom_id _) c
  refine ⟨SSet.π₀.mk y, ?_, ?_⟩
  · rw [capClasses, Set.mem_preimage, SSet.mapπ₀_mk, hy]
    exact hc
  · refine (Canon.IsWeakEquivalence.of_isIso
      (cubeTwoMaps j _ (Local.model C)).hom).bijective_mapπ₀.1 ?_
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, SSet.mapπ₀_mk, ← e, SSet.mapπ₀_mk]
    refine congrArg SSet.π₀.mk ?_
    rw [← hy]
    exact (ConcreteCategory.congr_hom
      (NatTrans.congr_app (cubeTwoMaps_precomp j _ (Local.model C)) _) y).symm

/-- **Universal caps exist over left sides without a label on the bottom.** -/
theorem mem_image_capClasses_of_idle (hC : IsSymmetricMonoidalComplete C)
    (hA : HasAdjoints (C.obj (1 : ℕ))) {G : Local.Diagram (j + 2)}
    (a : cubePart j Local.cornerLeft ⟶ G)
    (x : (mapSpace G (Local.model C)) _⦋0⦌) (g₀ : @Quiver.Hom SegalGamma _ (0 : ℕ) (1 : ℕ))
    {h : Local.face (d := Local.Index.mk 1 (DimensionTwo.DualPart.cellIndex 1 0)) (pairFace
      (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide)) (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0)) ∈
        Local.cornerLeft}
    (hw : ∃ w, ((toLastTwo j a).app
        (Local.Index.mk 1 (DimensionTwo.DualPart.cellIndex 1 0))).app (op ⦋0⦌)
        ⟨pairFace (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide))
          (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0), h⟩ =
      ((lastTwo j ⋙ G).map ((g₀, 𝟙 _) : Local.Index.mk 0 (DimensionTwo.DualPart.cellIndex 1 0) ⟶
        Local.Index.mk 1 (DimensionTwo.DualPart.cellIndex 1 0))).app (op ⦋0⦌) w) :
    SSet.π₀.mk ((mapSpace.precomp a (Local.model C)).app (op ⦋0⦌) x) ∈
      SSet.mapπ₀ (cubeLeftSides j (Local.model C)) '' capClasses hC := by
  obtain ⟨f, rfl⟩ := mapSpace.ofHom_surjective x
  obtain ⟨p, hp⟩ := π₀_mk_cellValue_eq_degenerate
    (isSymmetricMonoidalComplete_curry_lastTwo
      (Local.isSymmetricMonoidalComplete_curry_model hC)) (toLastTwo j a)
    (mapSpace.ofHom (Functor.whiskerLeft (lastTwo j) f)) (h := h) g₀ hw
  refine mem_image_capClasses_of_bottom hC hA _ (x := p) (Eq.trans ?_ hp)
  rw [readPart_precomp_ofHom a f]
  rfl

end CobordismGeneral.Values
