import Canon.CobordismGeneral.Values.Proofs.Targets.ExtrudeMaps
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.DualizablePart
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.RightAdjoints

/-!
# A target read in its last two or three directions

Fixing all but the last two indices of a symmetric monoidal complete `(j + 2)`-fold Segal space at
`⦋1⦌` gives one of dimension two, with adjoints for its 1-morphisms when the target has adjoints.
Diagrams on two directions are extruded along the cube of the others, and maps out of the results
are maps into the fixed diagram.  The last three directions are read in the same way.

## Main definitions

* `CobordismGeneral.Values.lastTwo j`, `lastTwoTarget j`, `cubeTwo j`, `cubeTwoMaps j`;
  `lastThree j`, `lastThreeTarget j`.

## Main results

* `CobordismGeneral.Values.isSymmetricMonoidalComplete_curry_lastTwo`
* `CobordismGeneral.Values.isAdjointable_lastTwo`
-/

open CategoryTheory MonoidalCategory Opposite HigherCat HigherCat.Bridge CobordismLow
open CobordismLow.DimensionTwo.DualPart
open Canon (mapSpace)

noncomputable section

namespace CobordismGeneral.Values

/-- After the first entry, the cells of one dimension higher. -/
theorem cellIndexFunctor_comp_consIndex {m i : ℕ} (hi : 0 < i) :
    cellIndexFunctor i m ⋙ consIndex (.mk 1) m = cellIndexFunctor (i + 1) (m + 1) := by
  refine Functor.pi_ext _ _ fun l ↦ ?_
  induction l using Fin.cases with
  | zero =>
    change (Functor.const (SimplexCategory × SimplexCategory)).obj (SimplexCategory.mk 1) =
      if ((0 : Fin (m + 1)) : ℕ) + 1 < i + 1 then (Functor.const _).obj (SimplexCategory.mk 1)
      else if ((0 : Fin (m + 1)) : ℕ) + 1 = i + 1 then CategoryTheory.Prod.fst _ _
      else if ((0 : Fin (m + 1)) : ℕ) = i + 1 then CategoryTheory.Prod.snd _ _
      else (Functor.const _).obj (SimplexCategory.mk 0)
    rw [if_pos (by simpa using hi)]
  | succ l =>
    change (if (l : ℕ) + 1 < i then (Functor.const (SimplexCategory × SimplexCategory)).obj
        (SimplexCategory.mk 1)
      else if (l : ℕ) + 1 = i then CategoryTheory.Prod.fst _ _
      else if (l : ℕ) = i then CategoryTheory.Prod.snd _ _
      else (Functor.const _).obj (SimplexCategory.mk 0)) =
      if (l.succ : ℕ) + 1 < i + 1 then (Functor.const _).obj (SimplexCategory.mk 1)
      else if (l.succ : ℕ) + 1 = i + 1 then CategoryTheory.Prod.fst _ _
      else if (l.succ : ℕ) = i + 1 then CategoryTheory.Prod.snd _ _
      else (Functor.const _).obj (SimplexCategory.mk 0)
    simp only [Fin.val_succ, Nat.add_lt_add_iff_right, Nat.add_right_cancel_iff]

/-- Fixing the first index at `(.mk 1)` shifts the cells by one. -/
theorem cells_fixFirst {m i : ℕ} (hi : 0 < i)
    (X : NUpleSimplicialSpace.{0} (m + 1)) :
    NUpleSimplicialSpace.cells i ((consIndex (.mk 1) m).op ⋙ X) = X.cells (i + 1) :=
  congrArg (fun F : SimplexCategory × SimplexCategory ⥤ (Fin (m + 1) → SimplexCategory) ↦
    Functor.curry.obj ((prodOpEquiv SimplexCategory).inverse ⋙ F.op ⋙ X))
      (cellIndexFunctor_comp_consIndex hi)

/-- Fixing the first index at `(.mk 1)` keeps adjoints. -/
theorem hasAdjoints_fixFirst {m : ℕ} {X : NUpleSimplicialSpace.{0} (m + 1)} (hX : HasAdjoints X) :
    HasAdjoints ((consIndex (.mk 1) m).op ⋙ X) := fun i hi him ↦ by
  have h := hX (i + 1) i.succ_pos (by omega)
  unfold AdmitsAdjoints at h ⊢
  rw [cells_fixFirst hi]
  exact h

/-- Fixing the first index of a diagram is fixing that of its curried target. -/
theorem curry_fixIndex {m : ℕ} (q : SimplexCategory) (Z : Local.Diagram (m + 1)) :
    Functor.curry.obj (fixIndex q m ⋙ Z) = (fixFirst q).obj (Functor.curry.obj Z) :=
  _root_.CategoryTheory.Functor.ext (fun _ ↦ rfl) fun a b f ↦ by
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    ext k : 2
    change Z.map ((fixIndex q m).map ((f, 𝟙 k) : (a, k) ⟶ (b, k))) =
      Z.map (f, 𝟙 ((consIndex q m).op.obj k))
    exact congrArg Z.map (Prod.ext rfl ((consIndex q m).op.map_id k))

/-- Indices in two directions, as indices with all earlier entries `(.mk 1)`. -/
abbrev lastTwo : (j : ℕ) → Local.Index 2 ⥤ Local.Index (j + 2)
  | 0 => 𝟭 _
  | j + 1 => lastTwo j ⋙ fixIndex (.mk 1) (j + 2)

/-- Indices in three directions, as indices with all earlier entries `(.mk 1)`. -/
abbrev lastThree : (j : ℕ) → Local.Index 3 ⥤ Local.Index (j + 3)
  | 0 => 𝟭 _
  | j + 1 => lastThree j ⋙ fixIndex (.mk 1) (j + 3)

/-- The last two of the last three directions are the last two. -/
theorem fixIndex_comp_lastThree :
    (j : ℕ) → fixIndex (.mk 1) 2 ⋙ lastThree j = lastTwo (j + 1)
  | 0 => rfl
  | j + 1 => congrArg (· ⋙ fixIndex (.mk 1) (j + 3)) (fixIndex_comp_lastThree j)

/-- A target read in its last two directions. -/
abbrev lastTwoTarget : (j : ℕ) → (SegalGamma ⥤ NUpleSimplicialSpace.{0} (j + 2)) ⥤
    (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)
  | 0 => 𝟭 _
  | j + 1 => fixFirst (.mk 1) ⋙ lastTwoTarget j

/-- A target read in its last three directions. -/
abbrev lastThreeTarget : (j : ℕ) → (SegalGamma ⥤ NUpleSimplicialSpace.{0} (j + 3)) ⥤
    (SegalGamma ⥤ NUpleSimplicialSpace.{0} 3)
  | 0 => 𝟭 _
  | j + 1 => fixFirst (.mk 1) ⋙ lastThreeTarget j

/-- Reading a diagram in its last two directions is reading its curried target so. -/
theorem curry_lastTwo : ∀ (j : ℕ) (Z : Local.Diagram (j + 2)),
    Functor.curry.obj (lastTwo j ⋙ Z) = (lastTwoTarget j).obj (Functor.curry.obj Z)
  | 0, _ => rfl
  | j + 1, Z => (curry_lastTwo j (fixIndex (.mk 1) (j + 2) ⋙ Z)).trans
    (congrArg (lastTwoTarget j).obj (curry_fixIndex _ _))

/-- Reading a diagram in its last three directions is reading its curried target so. -/
theorem curry_lastThree : ∀ (j : ℕ) (Z : Local.Diagram (j + 3)),
    Functor.curry.obj (lastThree j ⋙ Z) = (lastThreeTarget j).obj (Functor.curry.obj Z)
  | 0, _ => rfl
  | j + 1, Z => (curry_lastThree j (fixIndex (.mk 1) (j + 3) ⋙ Z)).trans
    (congrArg (lastThreeTarget j).obj (curry_fixIndex _ _))

/-- Reading in the last two directions keeps levelwise weak equivalences. -/
theorem isWeakEquivalence_lastTwoTarget_map : ∀ (j : ℕ)
    {C C' : SegalGamma ⥤ NUpleSimplicialSpace.{0} (j + 2)} (F : C ⟶ C'),
    (∀ m k, HigherCat.IsWeakEquivalence ((F.app m).app k)) →
      ∀ m k, HigherCat.IsWeakEquivalence ((((lastTwoTarget j).map F).app m).app k)
  | 0, _, _, _, h => h
  | j + 1, _, _, F, h =>
    isWeakEquivalence_lastTwoTarget_map j ((fixFirst (.mk 1)).map F) fun m _ ↦ h m _

/-- The last two directions of a symmetric monoidal complete target. -/
theorem isSymmetricMonoidalComplete_lastTwoTarget : ∀ (j : ℕ)
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (j + 2)}, IsSymmetricMonoidalComplete C →
      IsSymmetricMonoidalComplete ((lastTwoTarget j).obj C)
  | 0, _, h => h
  | j + 1, _, h =>
    isSymmetricMonoidalComplete_lastTwoTarget j (isSymmetricMonoidalComplete_fixFirst h (.mk 1))

/-- Reading in the last three directions keeps levelwise weak equivalences. -/
theorem isWeakEquivalence_lastThreeTarget_map : ∀ (j : ℕ)
    {C C' : SegalGamma ⥤ NUpleSimplicialSpace.{0} (j + 3)} (F : C ⟶ C'),
    (∀ m k, HigherCat.IsWeakEquivalence ((F.app m).app k)) →
      ∀ m k, HigherCat.IsWeakEquivalence ((((lastThreeTarget j).map F).app m).app k)
  | 0, _, _, _, h => h
  | j + 1, _, _, F, h =>
    isWeakEquivalence_lastThreeTarget_map j ((fixFirst (.mk 1)).map F) fun m _ ↦ h m _

/-- The last three directions of a symmetric monoidal complete target. -/
theorem isSymmetricMonoidalComplete_lastThreeTarget : ∀ (j : ℕ)
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (j + 3)}, IsSymmetricMonoidalComplete C →
      IsSymmetricMonoidalComplete ((lastThreeTarget j).obj C)
  | 0, _, h => h
  | j + 1, _, h =>
    isSymmetricMonoidalComplete_lastThreeTarget j (isSymmetricMonoidalComplete_fixFirst h (.mk 1))

/-- The last two directions of a target with adjoints have adjoints. -/
theorem hasAdjoints_lastTwoTarget : ∀ (j : ℕ) {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (j + 2)},
    HasAdjoints (C.obj (1 : ℕ)) → HasAdjoints (((lastTwoTarget j).obj C).obj (1 : ℕ))
  | 0, _, h => h
  | j + 1, _, h => hasAdjoints_lastTwoTarget j (hasAdjoints_fixFirst h)

/-- The last three directions of a target with adjoints have adjoints. -/
theorem hasAdjoints_lastThreeTarget : ∀ (j : ℕ)
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (j + 3)},
    HasAdjoints (C.obj (1 : ℕ)) → HasAdjoints (((lastThreeTarget j).obj C).obj (1 : ℕ))
  | 0, _, h => h
  | j + 1, _, h => hasAdjoints_lastThreeTarget j (hasAdjoints_fixFirst h)

/-- A diagram read in its last two directions is complete when it is. -/
theorem isSymmetricMonoidalComplete_curry_lastTwo {j : ℕ} {Z : Local.Diagram (j + 2)}
    (hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z)) :
    IsSymmetricMonoidalComplete (Functor.curry.obj (lastTwo j ⋙ Z)) :=
  curry_lastTwo j Z ▸ isSymmetricMonoidalComplete_lastTwoTarget j hZ

/-- A diagram read in its last three directions is complete when it is. -/
theorem isSymmetricMonoidalComplete_curry_lastThree {j : ℕ} {Z : Local.Diagram (j + 3)}
    (hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z)) :
    IsSymmetricMonoidalComplete (Functor.curry.obj (lastThree j ⋙ Z)) :=
  curry_lastThree j Z ▸ isSymmetricMonoidalComplete_lastThreeTarget j hZ

/-- Reading in the last two directions keeps injective fibrancy. -/
theorem isInjectivelyFibrant_lastTwo : ∀ (j : ℕ) {Z : Local.Diagram (j + 2)},
    Canon.IsInjectivelyFibrant Z → Canon.IsInjectivelyFibrant (lastTwo j ⋙ Z)
  | 0, _, h => h
  | j + 1, _, h => isInjectivelyFibrant_lastTwo j (isInjectivelyFibrant_fixIndex h (.mk 1))

/-- Reading in the last three directions keeps injective fibrancy. -/
theorem isInjectivelyFibrant_lastThree : ∀ (j : ℕ) {Z : Local.Diagram (j + 3)},
    Canon.IsInjectivelyFibrant Z → Canon.IsInjectivelyFibrant (lastThree j ⋙ Z)
  | 0, _, h => h
  | j + 1, _, h => isInjectivelyFibrant_lastThree j (isInjectivelyFibrant_fixIndex h (.mk 1))

/-- Diagrams in two directions extruded along the cube of the earlier ones. -/
abbrev cubeTwo : (j : ℕ) → Local.Diagram 2 ⥤ Local.Diagram (j + 2)
  | 0 => 𝟭 _
  | j + 1 => cubeTwo j ⋙ extrude (.mk 1) (j + 2)

/-- **Maps out of a cube are maps into the diagram read in its last two directions.** -/
def cubeTwoMaps : (j : ℕ) → (W : Local.Diagram 2) → (Z : Local.Diagram (j + 2)) →
    (mapSpace ((cubeTwo j).obj W) Z ≅ mapSpace W (lastTwo j ⋙ Z))
  | 0, _, _ => Iso.refl _
  | j + 1, W, Z =>
    extrudeMaps (.mk 1) ((cubeTwo j).obj W) Z ≪≫ cubeTwoMaps j W (fixIndex (.mk 1) (j + 2) ⋙ Z)

/-- The identification of maps out of cubes commutes with restriction. -/
theorem cubeTwoMaps_precomp : ∀ (j : ℕ) {W W' : Local.Diagram 2} (α : W ⟶ W')
    (Z : Local.Diagram (j + 2)),
    (cubeTwoMaps j W' Z).hom ≫ mapSpace.precomp α (lastTwo j ⋙ Z) =
      mapSpace.precomp ((cubeTwo j).map α) Z ≫ (cubeTwoMaps j W Z).hom
  | 0, _, _, _, _ => rfl
  | j + 1, W, W', α, Z => by
    change ((extrudeMaps (.mk 1) _ Z).hom ≫ (cubeTwoMaps j W' _).hom) ≫ _ =
      _ ≫ (extrudeMaps (.mk 1) _ Z).hom ≫ (cubeTwoMaps j W _).hom
    rw [Category.assoc]
    erw [cubeTwoMaps_precomp j α]
    rw [← Category.assoc, extrudeMaps_precomp, Category.assoc]
    rfl

/-- The identification of maps out of cubes commutes with maps of targets. -/
theorem cubeTwoMaps_postcomp : ∀ (j : ℕ) (W : Local.Diagram 2) {Z Z' : Local.Diagram (j + 2)}
    (p : Z ⟶ Z'),
    mapSpace.postcomp ((cubeTwo j).obj W) p ≫ (cubeTwoMaps j W Z').hom =
      (cubeTwoMaps j W Z).hom ≫ mapSpace.postcomp W (Functor.whiskerLeft (lastTwo j) p)
  | 0, _, _, _, _ => rfl
  | j + 1, W, Z, Z', p => by
    change mapSpace.postcomp ((extrude (.mk 1) (j + 2)).obj _) p ≫ (extrudeMaps (.mk 1) _ Z').hom ≫
      (cubeTwoMaps j W _).hom = ((extrudeMaps (.mk 1) _ Z).hom ≫ (cubeTwoMaps j W _).hom) ≫ _
    rw [← Category.assoc, extrudeMaps_postcomp, Category.assoc]
    rw [cubeTwoMaps_postcomp j W]
    exact (Category.assoc _ _ _).symm

/-- In the model of a symmetric monoidal complete 2-fold Segal space with adjoints every morphism
is adjointable. -/
theorem isAdjointable_model_of_hasAdjoints {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
    {Z : Local.Diagram 2} (F : C ⟶ Functor.curry.obj Z)
    (hF : ∀ m k, HigherCat.IsWeakEquivalence ((F.app m).app k))
    (hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z)) (hA : HasAdjoints (C.obj (1 : ℕ)))
    (f : levelPoint (diagramCells Z) 1) : IsAdjointable (diagramCells Z) f := by
  obtain ⟨u, hu⟩ := (hF (1 : ℕ) (op (cellIndex 1 0))).bijective_mapπ₀.2 (SSet.π₀.mk f)
  obtain ⟨t, rfl⟩ := SSet.π₀.mk_surjective u
  rw [SSet.mapπ₀_mk] at hu
  have h := hasAdjointableEdges_map hZ hA F (1 : ℕ) (op (cellIndex 1 0)) t (𝟙 _) (𝟙 _)
  rw [edgeImage_id, op_id, CategoryTheory.Functor.map_id] at h
  exact h.congr hu

/-- **In the last two directions every morphism is adjointable** when the target has adjoints. -/
theorem isAdjointable_lastTwo {j : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (j + 2)}
    (hC : IsSymmetricMonoidalComplete C) (hA : HasAdjoints (C.obj (1 : ℕ)))
    (f : levelPoint (diagramCells (lastTwo j ⋙ Local.model C)) 1) :
    IsAdjointable (diagramCells (lastTwo j ⋙ Local.model C)) f := by
  let F : C ⟶ Functor.curry.obj (Local.model C) :=
    Functor.currying.unitIso.hom.app C ≫
      Functor.curry.map (Canon.InjectiveReplacement.unit (Functor.uncurry.obj C))
  refine isAdjointable_model_of_hasAdjoints (C := (lastTwoTarget j).obj C)
    ((lastTwoTarget j).map F ≫ eqToHom (curry_lastTwo j _).symm) (fun m k ↦ ?_)
    (isSymmetricMonoidalComplete_curry_lastTwo (Local.isSymmetricMonoidalComplete_curry_model hC))
    (hasAdjoints_lastTwoTarget j hA) f
  rw [NatTrans.comp_app, NatTrans.comp_app]
  refine (isWeakEquivalence_lastTwoTarget_map j F (fun m k ↦ ?_) m k).comp
    (isWeakEquivalence_of_isIso _)
  exact (isWeakEquivalence_of_isIso _).comp ((Bridge.isWeakEquivalence_iff _).1
    (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit _ (m, k)))

end CobordismGeneral.Values
