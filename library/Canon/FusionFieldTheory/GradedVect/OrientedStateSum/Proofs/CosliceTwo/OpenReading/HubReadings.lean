/-
The readings of the replaced closed edges in the hub.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.FamilyRestrict
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.LevelsTarget
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.BaseReadings
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.HubPins

/-!
# The corners in the hub

The closed edges of the base family, replaced, are read in the hub so that the rows keep their
cells.  Such a reading carries the projection of the closed edges of the levels to their squares
at the units at the first chain: **a value of arrows which agrees there with the squares is the
reading of the base after the projection.**

## Main definitions and results

* `FusionFieldTheory.CosliceTwo.baseClosedHub`: the closed rows in the hub.
* `FusionFieldTheory.CosliceTwo.exists_hubBaseReading`: **readings exist.**
* `FusionFieldTheory.CosliceTwo.sameClass_baseReading_of_corners`: **the corners in the hub.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open CartesianMonoidalCategory (lift fst snd toUnit)
open FusionFieldTheory.Codiagonal (lastEntry)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

variable (Z : Canon.GammaSpace.{0} 3)

/-- **The closed rows in the hub**, degenerate in the top direction. -/
def baseClosedHub : baseClosedRows Z ⟶ hubCells Z 1 :=
  hoPullbackFunctor.map (f' := stepEnds Z 1) (g' := stepsUnit Z 1 ⦋0⦌ ⊗ₘ stepsUnit Z 1 ⦋0⦌)
      (baseRowsValue Z 1 ⦋1⦌) (baseRowsValue Z 0 ⦋0⦌ ⊗ₘ baseRowsValue Z 0 ⦋0⦌)
      (baseRowsValue Z 1 ⦋0⦌ ⊗ₘ baseRowsValue Z 1 ⦋0⦌)
      (by rw [CartesianMonoidalCategory.lift_map, baseRowsValue_ends])
      (by rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, baseRowsValue_label]) ≫
    (hubPinsIso Z 1).hom

variable {Z} {K : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} {k : K ⟶ stepCells Z 1 ⦋0⦌}
  {j₀ : stepCells Z 0 ⦋0⦌ ⟶ K} (hj : j₀ ≫ k = stepsUnit Z 1 ⦋0⦌)

/-- Among the pinned steps the closed rows in the hub are their cells. -/
theorem baseClosedHub_hubPins : baseClosedHub Z ≫ hubPins hj = baseClosedPins hj := by
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Iso.hom_inv_id_assoc _ _)).trans ?_)
  refine (hoPullbackFunctor.map_comp _ _ _ _ _ _ _ _ _ _).trans ?_
  exact hoPullbackFunctor.map_congr _ _ rfl (tensorHom_comp_tensorHom _ _ _ _) (Category.comp_id _)

variable (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
  (hZ' : Canon.IsInjectivelyFibrant Z)

/-- The closed edges of a family of Kan complexes are weakly equivalent to those of its
replacement. -/
theorem isWeakEquivalence_familyEdgesUnit
    {T : SimplexCategoryᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)}
    (kan : ∀ n (x : CobordismLow.Local.Index 2),
      SSet.KanComplex ((Functor.uncurry.obj (T.obj n)).obj x))
    (q : (Fin 2 → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((familyEdgesMap (modelFamilyUnit T)).app q) := by
  have k : ∀ n (m : ℕ), SSet.KanComplex (((T.obj n).obj (m : SegalGamma)).obj q) :=
    fun n m ↦ kan n ((m : SegalGamma), q)
  have k' : ∀ n (m : ℕ), SSet.KanComplex ((((modelFamily T).obj n).obj (m : SegalGamma)).obj q) :=
    fun n m ↦ (Canon.InjectiveReplacement.isInjectivelyFibrant (kan n)).kanComplex_obj _
  have := k (op ⦋1⦌) 1; have := k (op ⦋0⦌) 1; have := k (op ⦋0⦌) 0
  have := k' (op ⦋1⦌) 1; have := k' (op ⦋0⦌) 1; have := k' (op ⦋0⦌) 0
  exact isWeakEquivalence_closedPointsMap _ _ _
    (NatTrans.congr_app ((modelFamilyUnit T).naturality _) _)
    (NatTrans.congr_app ((modelFamilyUnit T).naturality _) _)
    (((modelFamilyUnit T).app _).naturality _) q
    (Extension.isWeakEquivalence_modelUnit _ _ q) (Extension.isWeakEquivalence_modelUnit _ _ q)
    (Extension.isWeakEquivalence_modelUnit _ _ q)

include hZ in
/-- The rows of the base family are Kan complexes. -/
theorem kanComplex_baseFamily (n : SimplexCategoryᵒᵖ) (x : CobordismLow.Local.Index 2) :
    SSet.KanComplex ((Functor.uncurry.obj ((baseFamily (firstTwo.obj Z)).obj n)).obj x) :=
  Codiagonal.kanComplex_obj (Codiagonal.isTarget_constantColumns (isSymmetricMonoidal_rowsAt
    (CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete
      (CobordismGeneral.Slices.isSymmetricMonoidalComplete_truncation
        (HigherCat.Bridge.isSymmetricMonoidalComplete_ofGammaSpace hZ))) (lastEntry.op.obj x.2))) _

include hZ hZ' in
/-- **Readings of the replaced closed edges of the base family in the hub exist.** -/
theorem exists_hubBaseReading :
    ∃ g : familyEdges (modelFamily (baseFamily (firstTwo.obj Z))) ⟶ hubCells Z 1,
      SameClass (baseClosedUnit Z ≫ familyEdgesMap (modelFamilyUnit (baseFamily (firstTwo.obj Z))) ≫ g)
        (baseClosedHub Z) := by
  let u := baseClosedUnit Z ≫ familyEdgesMap (modelFamilyUnit (baseFamily (firstTwo.obj Z)))
  have hu : Canon.IsLevelwiseWeakEquivalence u := fun q ↦
    (Bridge.isWeakEquivalence_iff _).2 ((isWeakEquivalence_baseClosedUnit hZ q).comp
      (isWeakEquivalence_familyEdgesUnit (kanComplex_baseFamily hZ) q))
  have hw := Canon.mapSpace.isWeakEquivalence_precomp_of_levelwise hu
    (isInjectivelyFibrant_hubCells (Z := Z) (m := 1) hZ')
  obtain ⟨c, hc⟩ := hw.bijective_mapπ₀.2
    (SSet.π₀.mk (Canon.mapSpace.ofHom (baseClosedHub Z)))
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
  obtain ⟨g, rfl⟩ := Canon.mapSpace.ofHom_surjective x
  rw [SSet.mapπ₀_mk, Canon.mapSpace.precomp_ofHom, Category.assoc] at hc
  exact ⟨g, hc⟩

variable {ρ₀ : rowsValue Z 0 ⦋0⦌ ⦋0⦌ ⟶ stepCells Z 0 ⦋0⦌}
  {ρ : rowsValue Z 1 ⦋0⦌ ⦋0⦌ ⟶ stepCells Z 1 ⦋0⦌}
  {Q : rowsValue Z 1 ⦋0⦌ ⦋1⦌ ⟶ Canon.pathDiagram (stepCells Z 1 ⦋0⦌)}
  (hQ : ∀ e, Q ≫ Canon.pathDiagram.eval _ e = verEndRows Z 1 e ≫ ρ)
  {σ : rowsValue Z 1 ⦋1⦌ ⦋0⦌ ⟶ resolved (stepEnds Z 1)}
  (hσ' : σ ≫ resolvedImage _ = lift (horEndRows Z 1 0 ≫ ρ) (horEndRows Z 1 1 ≫ ρ))
  {τ₀ : resolved (resolvedImage (stepEnds Z 1)) ⟶ resolved (stepEnds Z 1)}
  (hτ₀' : τ₀ ≫ resolvedImage (stepEnds Z 1) = resolvedImage _)
  (hlabel : familyLabel (baseLevels Z) ⦋0⦌ ≫ baseTail ρ = baseTail ρ₀ ≫ stepsUnit Z 1 ⦋0⦌)
  (hρ : toRowsValue Z 1 ⦋0⦌ ⦋0⦌ ≫ ρ = pointTail Z 1)
  (hρ₀ : toRowsValue Z 0 ⦋0⦌ ⦋0⦌ ≫ ρ₀ = pointTail Z 0)
  (hQ' : toRowsValue Z 1 ⦋0⦌ ⦋1⦌ ≫ Q =
    rowsVertex Z 1 (p := sidePlace ⦋1⦌) (Codiagonal.rowCollapse.app (sidePlace ⦋0⦌)) ≫
      constPaths _)
  (hσ : toRowsValue Z 1 ⦋1⦌ ⦋0⦌ ≫ σ = edgeRowValue Z 1 ≫ resolve (stepEnds Z 1))
  (hτ₀ : resolve (resolvedImage (stepEnds Z 1)) ≫ τ₀ = 𝟙 _)
  (hK : Canon.IsInjectivelyFibrant K) (hj₀ : ∀ q, IsWeakEquivalence (j₀.app q))

include hZ hZ' hρ hρ₀ hQ' hσ hτ₀ hK hj₀ in
/-- **The corners in the hub.** A value in the hub of arrows lying over the replaced closed edges
of the levels which agrees, among the pinned steps, with a map extending the rows of the edges is
the reading of the base after the projection. -/
theorem sameClass_baseReading_of_corners {A : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
    (e : A ⟶ familyEdges (modelFamily (levels Z))) {x : A ⟶ hubCells Z 1}
    {G : familyEdges (modelFamily (levels Z)) ⟶ closedPins k}
    (hG : SameClass (familyEdgesMap (modelFamilyUnit (levels Z)) ≫ G)
      (closedEdgePins (levelsEnd Z 1 0) (levelsEnd Z 1 1) (levelsPins_spec hj hlabel) ≫
        overPins (resolvedImage (stepEnds Z 1)) (k ⊗ₘ k) (levelsRowValue hQ hσ' τ₀)
          (levelsRowValue_image hQ hσ' hτ₀')))
    (hx : SameClass (x ≫ hubPins hj) (e ≫ G))
    {g : familyEdges (modelFamily (baseFamily (firstTwo.obj Z))) ⟶ hubCells Z 1}
    (hg : SameClass
      (baseClosedUnit Z ≫ familyEdgesMap (modelFamilyUnit (baseFamily (firstTwo.obj Z))) ≫ g)
      (baseClosedHub Z)) :
    SameClass x (e ≫ familyEdgesMap (modelFamilyMap (levelsBase Z)) ≫ g) := by
  have hg' : SameClass (baseClosedUnit Z ≫
      familyEdgesMap (modelFamilyUnit (baseFamily (firstTwo.obj Z))) ≫ g ≫ hubPins hj)
      (baseClosedPins hj) := by
    simpa only [Category.assoc, baseClosedHub_hubPins] using
      Canon.mapSpace.π₀_mk_ofHom_comp_right hg (hubPins hj)
  have hmodel : SameClass G (familyEdgesMap (modelFamilyMap (levelsBase Z)) ≫ g ≫ hubPins hj) := by
    refine sameClass_of_precomp (isInjectivelyFibrant_closedPins k hZ' hK)
      (fun q ↦ (Bridge.isWeakEquivalence_iff _).2 (isWeakEquivalence_familyEdgesUnit (fun n ↦ (isTarget_levels hZ hZ' n).kan) q))
      (hG.trans ((sameClass_closedEdgePins_baseReading hj hZ hZ' hK hQ hσ' hτ₀' hlabel hρ hρ₀ hQ'
        hσ hτ₀ hg').trans ?_))
    rw [← Category.assoc (familyEdgesMap (levelsBase Z)),
      ← Category.assoc (familyEdgesMap (modelFamilyUnit (levels Z))), ← familyEdgesMap_trans,
      ← familyEdgesMap_trans, modelFamilyUnit_naturality]
  refine sameClass_of_hubPins hj hZ' hK hj₀ ?_
  rw [Category.assoc, Category.assoc]
  exact hx.trans (Canon.mapSpace.π₀_mk_ofHom_comp_left e hmodel)

end FusionFieldTheory.CosliceTwo
