import Canon.Bridge.Proofs.HigherCat.RestrictionTower.SourceStages
import Canon.Bridge.Proofs.Tangle.Higher.Tower.CellCocone
import Canon.Bridge.Proofs.Tangle.Higher.Tower.Comparison

/-!
# Framed tangles approximate the restrictions of framed bordisms

At a level `K` of the monoidal functors the sources are the framed tangles times the walking cell
of `K` and, on framed bordisms, the bordisms times that cell.  Stabilisation and the maps to
bordisms make the former approximations of the restrictions of the latter, and their stages are
the shifted sequences of tangles times the cell.  So, if these sequences have the bordisms as
colimits up to weak equivalence, the homotopy limits of the two towers agree.

## Main definitions and results

* `HigherTangle.Bridge.tangSource`, `tangStep`.
* `HigherTangle.Bridge.isWeakEquivalence_toSourceTower_tangles`
* `HigherTangle.Bridge.isWeakEquivalence_postcomp_tangleComparison`
-/

open CategoryTheory Limits Simplicial MonoidalCategory Opposite

namespace HigherTangle.Bridge

open HigherBord HigherCat HigherCat.Bridge

variable (k : ℕ) (K : (Fin k → SimplexCategory)ᵒᵖ)

/-- The walking cell of a level. -/
abbrev levelCell : (Fin k → SimplexCategory)ᵒᵖ ⥤ SSet.{0} :=
  (NUpleSimplicialSpace.cell.{0} k).obj K.unop

/-- The walking cell of a level read on the last entries. -/
abbrev tailCell (m : ℕ) : PointedIndex m k ⥤ SSet.{0} :=
  (CategoryTheory.Prod.snd (Fin 2) (Fin (m + k) → SimplexCategory)ᵒᵖ ⋙ (tailIndex m k).op) ⋙
    levelCell k K

/-- The source of the level of monoidal functors out of framed tangles. -/
noncomputable abbrev tangSource (m : ℕ) : PointedIndex m k ⥤ SSet.{0} :=
  arrowFunctor (Tang.empty 0 m k) ⊗ tailCell k K m

/-- Putting in one entry `⦋1⦌`, on the pointed indices. -/
abbrev insertShift (m : ℕ) : PointedIndex m k ⥤ PointedIndex (m + 1) k :=
  (𝟭 (Fin 2)).prod (insertIndex m k).op

/-- Stabilisation times the cell. -/
noncomputable abbrev tangStep (m : ℕ) :
    tangSource k K m ⟶ insertShift k m ⋙ tangSource k K (m + 1) :=
  Tang.stabilisationPointed m k ⊗ₘ
    Functor.whiskerRight (eqToHom (prod_insertIndex_comp_snd m k).symm) (levelCell k K)

/-- A composite with an equality can be undone. -/
theorem comp_eqToHom_of_symm {C : Type*} [Category C] {X Y Z : C} {f : X ⟶ Y} {g : X ⟶ Z}
    (e : Z = Y) (h : f ≫ eqToHom e.symm = g) : g ≫ eqToHom e = f := by
  subst e
  simpa using h.symm

/-- Restricting an equality gives an equality. -/
theorem whiskerLeft_whiskerRight_eqToHom {A B E : Type} [SmallCategory A] [SmallCategory B]
    [SmallCategory E] (Ψ : A ⥤ B) {Q Q' : B ⥤ E} (e : Q = Q') (H : E ⥤ SSet.{0}) :
    Functor.whiskerLeft Ψ (Functor.whiskerRight (eqToHom e) H) =
      eqToHom (congrArg (fun R => Ψ ⋙ R ⋙ H) e) := by
  subst e
  simp

/-- Restriction keeps products of maps. -/
theorem whiskerLeft_tensorHom {A B : Type} [SmallCategory A] [SmallCategory B] (Ψ : A ⥤ B)
    {X X' Y Y' : B ⥤ SSet.{0}} (f : X ⟶ Y) (g : X' ⟶ Y') :
    Functor.whiskerLeft Ψ (f ⊗ₘ g) =
      (Functor.whiskerLeft Ψ f ⊗ₘ Functor.whiskerLeft Ψ g :
        (Ψ ⋙ X) ⊗ (Ψ ⋙ X') ⟶ (Ψ ⋙ Y) ⊗ (Ψ ⋙ Y')) :=
  rfl

/-- The maps to bordisms commute with stabilisation. -/
theorem tangStep_tangleToBordCell (m : ℕ) :
    tangStep k K m ≫ Functor.whiskerLeft (insertShift k m) (tangleToBordCell K (m + 1)) ≫
        eqToHom (congrArg (· ⋙ bordSource K)
          (prod_insertIndex_comp_arrowFunctor_deloopIndexUnit m k)) =
      tangleToBordCell K m :=
  (Category.assoc _ _ _).symm.trans (comp_eqToHom_of_symm _
    (tensorHom_comp_eqToHom (prod_insertIndex_comp_arrowFunctor_deloopIndexUnit m k)
      (arrowFunctor_deloopIndexUnit_comp_snd (m + 1) k) (arrowFunctor_deloopIndexUnit_comp_snd m k)
      (prod_insertIndex_comp_snd m k) _ (Tang.stabilisationPointed m k)
      (Tang.toBordPointed (m + 1) k) (Tang.toBordPointed m k)
      (Tang.stabilisationPointed_comp_toBordPointed m k)))

/-- The functor putting in entries, on the pointed indices. -/
abbrev tangIter (m j : ℕ) : PointedIndex m k ⥤ PointedIndex (m + j) k :=
  (𝟭 (Fin 2)).prod (insertIndexIter m k j).op

/-- The end of an iterated restriction. -/
theorem stageEnd_tangIter (m j : ℕ) :
    stageEnd (insertShift k) j m = ⟨m + j, tangIter k m j⟩ :=
  stageEnd_eq_of_append _ (tangIter k) (fun _ => rfl) (fun _ _ => rfl) m j

/-- The cell is not affected by putting in entries. -/
theorem tangIter_tailCell (m : ℕ) : ∀ j, tangIter k m j ⋙ tailCell k K (m + j) = tailCell k K m
  | 0 => rfl
  | j + 1 =>
    (congrArg (fun Q => tangIter k m j ⋙ Q ⋙ levelCell k K)
      (prod_insertIndex_comp_snd (m + j) k)).trans (tangIter_tailCell m j)

/-- A product with an equality is a whiskering. -/
theorem tensorHom_heq_whiskerRight {C : Type*} [Category C] [MonoidalCategory C]
    {X Y P Q P₀ : C} {f : X ⟶ Y} {g : P ⟶ Q} (hP : P = P₀) (hQ : Q = P₀)
    (hg : g = eqToHom (hP.trans hQ.symm)) : f ⊗ₘ g ≍ f ▷ P₀ := by
  subst hP hQ hg
  rw [eqToHom_refl, tensorHom_id]

/-- A composite with an equality, whiskered, is a product with an equality. -/
theorem tensorHom_heq_comp_whiskerRight {C : Type*} [Category C] [MonoidalCategory C]
    {X Y Y' P Q P₀ : C} {f : X ⟶ Y} (e : Y = Y') {g : P ⟶ Q} (hP : P = P₀) (hQ : Q = P₀)
    (hg : g = eqToHom (hP.trans hQ.symm)) : f ⊗ₘ g ≍ (f ≫ eqToHom e) ▷ P₀ := by
  subst hP hQ hg e
  rw [eqToHom_refl, eqToHom_refl, tensorHom_id, Category.comp_id]

/-- An iterated restriction is a stage of the shifted sequence times the cell. -/
theorem stage_eq_tangStage (m j : ℕ) :
    stage (insertShift k) (tangSource k K) j m = tangStage m k j ⊗ tailCell k K m :=
  (stage_eq_of_end _ _ (stageEnd_tangIter k m j)).trans
    (congrArg (tangStage m k j ⊗ ·) (tangIter_tailCell k K m j))

/-- The map between iterated restrictions is stabilisation times the cell. -/
theorem stageStep_heq_tangStageMap (m j : ℕ) :
    stageStep (insertShift k) (tangSource k K) (tangStep k K) j m ≍
      tangStageMap m k j ▷ tailCell k K m := by
  refine (stageStep_heq_of_end _ _ _ (stageEnd_tangIter k m j)).trans ?_
  rw [tangStep]
  erw [whiskerLeft_tensorHom]
  exact tensorHom_heq_whiskerRight (f := tangStageMap m k j) (tangIter_tailCell k K m j)
    (tangIter_tailCell k K m (j + 1)) (whiskerLeft_whiskerRight_eqToHom _ _ _)

/-- The cell over the bordisms is the cell on the last entries. -/
theorem deloopShapes_cell (m : ℕ) :
    deloopShapes k m ⋙ CategoryTheory.Prod.snd SegalGamma (Fin k → SimplexCategory)ᵒᵖ ⋙
        levelCell k K = tailCell k K m :=
  congrArg (· ⋙ levelCell k K) (arrowFunctor_deloopIndexUnit_comp_snd m k)

/-- The map of an iterated restriction to bordisms is the cocone times the cell. -/
theorem stageLeg_heq_tangStageToBord (m j : ℕ) :
    stageLeg (deloopShapes k) (insertShift k)
        (fun m => prod_insertIndex_comp_arrowFunctor_deloopIndexUnit m k)
        (bordSource K) (tangSource k K) (tangleToBordCell K) j m ≍
      tangStageToBord m k j ▷ tailCell k K m := by
  refine (stageLeg_heq_of_end _ _ _ _ _ _ (stageEnd_tangIter k m j)).trans ?_
  rw [tangleToBordCell]
  erw [whiskerLeft_tensorHom]
  exact tensorHom_heq_comp_whiskerRight
    (f := Functor.whiskerLeft (tangIter k m j) (Tang.toBordPointed (m + j) k))
    (prod_insertIndexIter_comp_pointed m k (PBordFrGamma k k) j) (tangIter_tailCell k K m j)
    ((congrArg (tangIter k m j ⋙ ·) (deloopShapes_cell k K (m + j))).trans
      (tangIter_tailCell k K m j))
    (whiskerLeft_whiskerRight_eqToHom _ _ _)

/-- The sequence of iterated restrictions is the shifted sequence of tangles times the cell. -/
noncomputable def stageIso (m : ℕ) :
    stageSequence (insertShift k) (tangSource k K) (tangStep k K) m ≅
      tangSequence m k ⋙ tensorRight (tailCell k K m) :=
  @asIso _ _ _ _ (NatTrans.ofSequence (F := stageSequence (insertShift k)
      (tangSource k K) (tangStep k K) m) (G := tangSequence m k ⋙ tensorRight (tailCell k K m))
    (fun j => eqToHom (stage_eq_tangStage k K m j)) fun j => by
      rw [stageSequence_map_succ]
      refine eq_of_heq ((comp_eqToHom_heq_iff _ _ _).2 ?_)
      refine HEq.trans (stageStep_heq_tangStageMap k K m j) ?_
      refine HEq.trans ?_ ((eqToHom_comp_heq_iff
        ((tangSequence m k ⋙ tensorRight (tailCell k K m)).map (homOfLE (Nat.le_succ j))) _
          (stage_eq_tangStage k K m j)).2 HEq.rfl).symm
      exact heq_of_eq (congrArg (· ▷ tailCell k K m)
        (Functor.ofSequence_map_homOfLE_succ (tangStageMap m k) j).symm))
    (@NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun j =>
      (eqToIso (stage_eq_tangStage k K m j)).isIso_hom)

variable {k}

/-- If framed bordisms are the colimits of the shifted sequences of tangles up to weak
equivalence, precomposition with the maps to them is a weak equivalence of homotopy limits. -/
theorem isWeakEquivalence_toSourceTower_tangles
    (h : ∀ (m : ℕ) (c : Cocone (tangSequence m k)) (hc : IsColimit c) (X : PointedIndex m k),
      IsWeakEquivalence ((hc.desc (tangSequenceCocone m k)).app X))
    (G : SegalGamma × (Fin k → SimplexCategory)ᵒᵖ ⥤ SSet.{0})
    (hG : ∀ e, SSet.KanComplex (G.obj e)) :
    IsWeakEquivalence (coherentNat.postcomp (𝟙_ (ℕᵒᵖ ⥤ SSet.{0}))
      (toSourceTower (deloopShapes k) (insertShift k)
        (fun m => prod_insertIndex_comp_arrowFunctor_deloopIndexUnit m k) (bordSource K) G
        (tangSource k K) (tangStep k K) (tangleToBordCell K)
        (tangStep_tangleToBordCell k K))) := by
  refine isWeakEquivalence_toSourceTower _ _ _ _ _ _ _ hG (fun m => ?_) fun m c hc d => ?_
  · have h0 := stageStep_heq_tangStageMap k K m 0
    have hm : Mono (tangStageMap m k 0 ▷ tailCell k K m) := by
      have := mono_tangStageMap m k 0
      exact HigherCat.Bridge.mono_whiskerRight _ _
    have transfer : ∀ {X Y X' Y' : PointedIndex m k ⥤ SSet.{0}} {f : X ⟶ Y} {g : X' ⟶ Y'},
        X = X' → Y = Y' → f ≍ g → Mono g → Mono f := by
      rintro X Y _ _ f g rfl rfl ⟨⟩ hg
      exact hg
    exact transfer (stage_eq_tangStage k K m 0) (stage_eq_tangStage k K m 1) h0 hm
  · let α := stageIso k K m
    let hc' := (IsColimit.precomposeInvEquiv α c).symm hc
    have e : deloopShapes k m ⋙ bordSource K =
        (tangSequenceCocone m k).pt ⊗ tailCell k K m :=
      congrArg (underlyingEm.pointed m (PBordFrGamma k k) ⊗ ·) (deloopShapes_cell k K m)
    let S := stageCocone (deloopShapes k) (insertShift k)
      (fun m => prod_insertIndex_comp_arrowFunctor_deloopIndexUnit m k) (bordSource K)
      (tangSource k K) (tangStep k K) (tangleToBordCell K) (tangStep_tangleToBordCell k K) m
    let f : c.pt ⟶ (tangSequenceCocone m k).pt ⊗ tailCell k K m :=
      hc'.desc ((tensorRight (tailCell k K m)).mapCocone (tangSequenceCocone m k))
    have hd : hc.desc S = f ≫ eqToHom e.symm := by
      refine (hc.uniq S (f ≫ eqToHom e.symm) fun j => ?_).symm
      have hj : (α.inv.app j ≫ c.ι.app j) ≫ f = tangStageToBord m k j ▷ tailCell k K m :=
        hc'.fac ((tensorRight (tailCell k K m)).mapCocone (tangSequenceCocone m k)) j
      refine (Category.assoc _ _ _).symm.trans (eq_of_heq ((comp_eqToHom_heq_iff _ _ _).2 ?_))
      have hf : c.ι.app j ≫ f = α.hom.app j ≫ tangStageToBord m k j ▷ tailCell k K m := by
        refine Eq.trans ?_ (congrArg (α.hom.app j ≫ ·) hj)
        exact (((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ f) ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ c.ι.app j) (α.hom_inv_id_app j)).trans (Category.id_comp _)))))).symm
      rw [hf]
      exact ((eqToHom_comp_heq_iff _ _ (stage_eq_tangStage k K m j)).2 HEq.rfl).trans
        (stageLeg_heq_tangStageToBord k K m j).symm
    rw [hd, NatTrans.comp_app]
    refine IsWeakEquivalence.comp ?_
      (@isWeakEquivalence_of_isIso _ _ _ ((eqToIso e.symm).app d).isIso_hom)
    exact isWeakEquivalence_desc_tangSequence_tensorRight m k (h m) _ _ hc' d

/-- The tower out of the tangles times the cell is the tower of tangles at the level, and the map
to it is the comparison. -/
noncomputable def sourceTowerToFunctorTower (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} k) :
    sourceTower (deloopShapes k) (insertShift k)
        (fun m => prod_insertIndex_comp_arrowFunctor_deloopIndexUnit m k) (Functor.uncurry.obj C)
        (tangSource k K) (tangStep k K) ⟶
      Tang.functorTower k C ⋙ (evaluation _ _).obj K :=
  NatTrans.ofOpSequence (fun m => 𝟙 (coherentNat (tangSource k K m)
    (deloopShapes k m ⋙ Functor.uncurry.obj C))) fun m => by
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      refine (Functor.ofOpSequence_map_homOfLE_succ _ m).trans ?_
      exact congrArg (fun t : Tang.monoidalFun (m + 1) k (underlyingEm.pointed (m + 1) C) ⟶
          Tang.monoidalFun m k (underlyingEm.pointed m C) => t.app K)
        (Functor.ofOpSequence_map_homOfLE_succ
          (X := fun m => Tang.monoidalFun m k (underlyingEm.pointed m C))
          (fun m => functorTransition m C) m).symm

/-- If framed bordisms are the colimits of the shifted sequences of tangles up to weak
equivalence, restriction along tangles to bordisms is a weak equivalence at a multi-index. -/
theorem isWeakEquivalence_postcomp_tangleComparison
    (h : ∀ (m : ℕ) (c : Cocone (tangSequence m k)) (hc : IsColimit c) (X : PointedIndex m k),
      IsWeakEquivalence ((hc.desc (tangSequenceCocone m k)).app X))
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} k)
    (hG : ∀ e, SSet.KanComplex ((Functor.uncurry.obj C).obj e)) :
    IsWeakEquivalence (coherentNat.postcomp (𝟙_ (ℕᵒᵖ ⥤ SSet.{0})) (tangleComparison C K)) := by
  have e : tangleComparison C K = toSourceTower (deloopShapes k) (insertShift k)
      (fun m => prod_insertIndex_comp_arrowFunctor_deloopIndexUnit m k) (bordSource K)
      (Functor.uncurry.obj C) (tangSource k K) (tangStep k K) (tangleToBordCell K)
      (tangStep_tangleToBordCell k K) ≫ sourceTowerToFunctorTower K C :=
    NatTrans.ext (funext fun j => (Category.comp_id _).symm)
  have : IsIso (sourceTowerToFunctorTower K C) :=
    @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun j => IsIso.id _
  have : IsIso (coherentNat.postcomp (𝟙_ (ℕᵒᵖ ⥤ SSet.{0})) (sourceTowerToFunctorTower K C)) :=
    ⟨coherentNat.postcomp _ (inv (sourceTowerToFunctorTower K C)),
      by rw [← coherentNat.postcomp_comp, IsIso.hom_inv_id, coherentNat.postcomp_id],
      by rw [← coherentNat.postcomp_comp, IsIso.inv_hom_id, coherentNat.postcomp_id]⟩
  exact (congrArg IsWeakEquivalence ((congrArg (coherentNat.postcomp _) e).trans
    (coherentNat.postcomp_comp _ _ _))).mpr
      ((isWeakEquivalence_toSourceTower_tangles K h _ hG).comp (isWeakEquivalence_of_isIso _))

end HigherTangle.Bridge
