import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.ActionTransport
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.CornerEdges

/-!
# The congruence of a family of cells with one more index

Cells with one more index over a map of the cells of the right module give an endomorphism of the
value at every step. When they are degenerate away from the steps into the module, degeneracies of
those at such steps carry them along both composites, so equality after them is a congruence on
the classes.

## Main definitions

* `HigherFusion.CornerCells.family`: the endomorphisms at framed steps.

## Main results

* `HigherFusion.CornerCells.isNatural_family`
* `HigherFusion.CornerCells.isStepCongruence_family`
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace CobordismLow.DualLink BraidedDualizability.Reading
open Canon (MultiSimplex)

noncomputable section

namespace HigherFusion

variable {X : NUpleSimplicialSpace.{0} 3}

/-- Cells over two objects lie in the arrows between them. -/
theorem hasCells_arrowsSpan (x y : X.Obj) : CornerCells.HasCells (arrowsSpan x y) := by
  intro b J ξ hξ
  have key : ∀ v : Fin 2, (SSet.const ξ : (Δ[0] : SSet.{0}) ⟶ _) ≫
      (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op).app
        (op ((consFunctor 1).obj (⦋b⦌, J))) =
      (X.objPoint (![x, y] v)).app (op ((consFunctor 1).obj (⦋b⦌, J))) := fun v => by
    refine (SSet.const_comp _ _).trans (congrArg SSet.const ?_)
    refine Eq.trans ?_ (hξ v)
    exact congrArg (fun t => (X.map (Quiver.Hom.op t)).app (op ⦋0⦌) ξ)
      (congrArg (fun t => (consFunctor 2).map ((SimplexCategory.const ⦋0⦌ ⦋1⦌ v, t) :
        ((⦋0⦌, (consFunctor 1).obj (⦋b⦌, J)) : SimplexCategory × MultiSimplex 2) ⟶
          (⦋1⦌, (consFunctor 1).obj (⦋b⦌, J)))) ((consFunctor 1).map_id (⦋b⦌, J)).symm)
  refine Eq.trans ?_ (Category.id_comp _).symm
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · exact (Category.assoc _ _ _).trans (key 0)
  · exact (Category.assoc _ _ _).trans (key 1)

/-- Cells over three objects lie in the composites between them. -/
theorem hasCells_compsSpan (x y z : X.Obj) : CornerCells.HasCells (compsSpan x y z) := by
  intro b J ξ hξ
  have key : ∀ v : Fin 3, (SSet.const ξ : (Δ[0] : SSet.{0}) ⟶ _) ≫
      (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ v).op).app
        (op ((consFunctor 1).obj (⦋b⦌, J))) =
      (X.objPoint (![x, y, z] v)).app (op ((consFunctor 1).obj (⦋b⦌, J))) := fun v => by
    refine (SSet.const_comp _ _).trans (congrArg SSet.const ?_)
    refine Eq.trans ?_ (hξ v)
    exact congrArg (fun t => (X.map (Quiver.Hom.op t)).app (op ⦋0⦌) ξ)
      (congrArg (fun t => (consFunctor 2).map ((SimplexCategory.const ⦋0⦌ ⦋2⦌ v, t) :
        ((⦋0⦌, (consFunctor 1).obj (⦋b⦌, J)) : SimplexCategory × MultiSimplex 2) ⟶
          (⦋2⦌, (consFunctor 1).obj (⦋b⦌, J)))) ((consFunctor 1).map_id (⦋b⦌, J)).symm)
  refine Eq.trans ?_ (Category.id_comp _).symm
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · exact (Category.assoc _ _ _).trans (key 0)
  · exact ((Category.assoc _ _ _).trans (Category.assoc _ _ _)).trans (key 1)
  · exact ((Category.assoc _ _ _).trans (Category.assoc _ _ _)).trans (key 2)

/-- The composable pairs between the rows of two steps form a complete space. -/
theorem isCompleteNFoldSegal_triplesChart {S : (MultiSimplex 2)ᵒᵖ ⥤ Type}
    (μ μ' : S ⋙ discrete ⟶ (truncation 2 1).obj X)
    (h : ∀ k, k.unop 0 = ⦋0⦌ ∨ k.unop 1 = ⦋0⦌ → μ.app k = μ'.app k) {a : ℕ}
    {o : Fin (a + 1) → X.Obj} (N : ObjectsSpan X o) (hN : IsCompleteNFoldSegal N.space)
    (w : S.obj (op (biIndex a 2))) (hw : IsOver μ o w) (A T U : N.space.Obj)
    (hA : IsRow μ N (S.map (biHom (K := biIndex a 2) (𝟙 ⦋a⦌)
      (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0)).op w) A)
    (hT : IsRow μ N (S.map (biHom (K := biIndex a 2) (𝟙 ⦋a⦌)
      (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1)).op w) T)
    (hU : IsRow μ N (S.map (biHom (K := biIndex a 2) (𝟙 ⦋a⦌)
      (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2)).op w) U) :
    IsCompleteNFoldSegal (triplesChart μ μ' h N w hw A T U hA hT hU).space := by
  have key : IsCompleteNFoldSegal (N.space.compSpace A T U) :=
    isCompleteNFoldSegal_apex (isPairSpan_comp (n := 0) hN A T U)
  exact key

/-- An arrow of composable pairs between the rows of two steps is determined by its two steps. -/
theorem faithful_sides_triplesChart {S : (MultiSimplex 2)ᵒᵖ ⥤ Type}
    (μ μ' : S ⋙ discrete ⟶ (truncation 2 1).obj X)
    (h : ∀ k, k.unop 0 = ⦋0⦌ ∨ k.unop 1 = ⦋0⦌ → μ.app k = μ'.app k) {a : ℕ}
    {o : Fin (a + 1) → X.Obj} (N : ObjectsSpan X o) (hN : IsCompleteNFoldSegal N.space)
    (w : S.obj (op (biIndex a 2))) (hw : IsOver μ o w) (A T U : N.space.Obj)
    (hA : IsRow μ N (S.map (biHom (K := biIndex a 2) (𝟙 ⦋a⦌)
      (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0)).op w) A)
    (hT : IsRow μ N (S.map (biHom (K := biIndex a 2) (𝟙 ⦋a⦌)
      (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1)).op w) T)
    (hU : IsRow μ N (S.map (biHom (K := biIndex a 2) (𝟙 ⦋a⦌)
      (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2)).op w) U) :
    ((hoCat.map (X := (triplesChart μ μ' h N w hw A T U hA hT hU).space)
        (N.space.compFirst A T U)).prod'
      (hoCat.map (X := (triplesChart μ μ' h N w hw A T U hA hT hU).space)
        (N.space.compSecond A T U))).Faithful :=
  have key : ((hoCat.map (N.space.compFirst A T U)).prod'
      (hoCat.map (N.space.compSecond A T U))).Faithful :=
    (isPairSpan_comp (n := 0) hN A T U).isEquivalence.faithful
  key

/-- An arrow of composites between two rows is determined by its two faces. -/
theorem faithful_faces_pairsChart {S : (MultiSimplex 2)ᵒᵖ ⥤ Type}
    (μ μ' : S ⋙ discrete ⟶ (truncation 2 1).obj X)
    (h : ∀ k, k.unop 0 = ⦋0⦌ ∨ k.unop 1 = ⦋0⦌ → μ.app k = μ'.app k)
    (hX : IsCompleteNFoldSegal X) (x y z : X.Obj) (w : S.obj (op (biIndex 2 1)))
    (hw : IsOver μ ![x, y, z] w) (p q : (compsSpan x y z).space.Obj)
    (hp : IsRow μ (compsSpan x y z) (S.map (biHom (K := biIndex 2 1) (𝟙 ⦋2⦌)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op w) p)
    (hq : IsRow μ (compsSpan x y z) (S.map (biHom (K := biIndex 2 1) (𝟙 ⦋2⦌)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).op w) q) :
    ((hoCat.map (X := (pairsChart (a := 2) μ μ' h (compsSpan x y z) w hw p q hp hq).space)
        (homSpaceMapOfEq (compFirstMap x y z).spaceMap (rfl : objMap _ p = _)
          (rfl : objMap _ q = _))).prod'
      (hoCat.map (X := (pairsChart (a := 2) μ μ' h (compsSpan x y z) w hw p q hp hq).space)
        (homSpaceMapOfEq (compSecondMap x y z).spaceMap (rfl : objMap _ p = _)
          (rfl : objMap _ q = _)))).Faithful :=
  have key : ((hoCat.map (homSpaceMapOfEq (compFirstMap x y z).spaceMap (rfl : objMap _ p = _)
        (rfl : objMap _ q = _))).prod'
      (hoCat.map (homSpaceMapOfEq (compSecondMap x y z).spaceMap (rfl : objMap _ p = _)
        (rfl : objMap _ q = _)))).Faithful :=
    (isPairSpan_homSpaceMapOfEq (isPairSpan_faces hX) rfl rfl rfl rfl).isEquivalence.faithful
  key

namespace CornerCells

variable {μ μ' : rightModuleCells₂ ⋙ discrete ⟶ (truncation 2 1).obj X}
  (E : CornerCells μ) (h : ∀ k, k.unop 0 = ⦋0⦌ ∨ k.unop 1 = ⦋0⦌ → μ.app k = μ'.app k)
  (hV : ∀ x y : X.Obj, IsCompleteNFoldSegal (X.homSpace x y))

/-- **The endomorphisms at framed steps.** -/
def family : CornerFamily (rowsMap 1 (arrowFillers μ)) (arrowSelf μ) (arrowLift μ μ' h)
    (arrowSelf_comp_rowsMap μ μ' h) :=
  CornerFamily.ofSteps h hV fun F => E.endo (hasCells_arrowsSpan F.fst F.snd) _ F.over
    F.isRow_source F.isRow_target h (𝟙 _)

variable {o : rightModuleCells₂.obj (op (biIndex 0 0)) → X.Obj}
  (ho : ∀ u, IsOver μ (fun _ => o u) u)

include ho in
/-- A cell with one segment has two objects. -/
theorem exists_isOver_pair {b : ℕ} (v : rightModuleCells₂.obj (op (biIndex 1 b))) :
    ∃ x y, IsOver μ ![x, y] v :=
  ⟨_, _, (congrArg (fun t => IsOver μ t v)
    (funext fun i : Fin 2 => by fin_cases i <;> rfl)).mp (isOver_objects ho v)⟩

include ho in
/-- A cell with two segments has three objects. -/
theorem exists_isOver_triple {b : ℕ} (v : rightModuleCells₂.obj (op (biIndex 2 b))) :
    ∃ x y z, IsOver μ ![x, y, z] v :=
  ⟨_, _, _, (congrArg (fun t => IsOver μ t v)
    (funext fun i : Fin 3 => by fin_cases i <;> rfl)).mp (isOver_objects ho v)⟩

include ho hV in
/-- Over two steps one endomorphism goes to those of the three faces. -/
theorem exists_transfers_vcomp (f : ⦋2⦌ ⟶ ⦋1⦌) (v : rightModuleCells₂.obj (op (biIndex 1 2))) :
    ∃ (w₀ w₁ w₂ : _) (F₀ : StepFrame μ w₀) (F₁ : StepFrame μ w₁) (F₂ : StepFrame μ w₂),
      ClassChart.Transfers (biHom (K := biIndex 1 2) (𝟙 ⦋1⦌) (SimplexCategory.δ 2)).op
        (biHom (K := biIndex 1 2) (𝟙 ⦋1⦌) (SimplexCategory.δ 0)).op
        (biHom (K := biIndex 1 2) (𝟙 ⦋1⦌) (SimplexCategory.δ 1)).op v
        (E.endo (hasCells_arrowsSpan _ _) _ F₀.over F₀.isRow_source F₀.isRow_target h
          (SimplexCategory.δ 2 ≫ f))
        (E.endo (hasCells_arrowsSpan _ _) _ F₁.over F₁.isRow_source F₁.isRow_target h
          (SimplexCategory.δ 0 ≫ f))
        (E.endo (hasCells_arrowsSpan _ _) _ F₂.over F₂.isRow_source F₂.isRow_target h
          (SimplexCategory.δ 1 ≫ f)) := by
  obtain ⟨x, y, hv⟩ := exists_isOver_pair ho v
  let N : ObjectsSpan X (a := 1) ![x, y] := arrowsSpan x y
  have hr : ∀ (φ : ⦋1⦌ ⟶ ⦋2⦌) (r : Fin 2),
      rightModuleCells₂.map (biHom (K := biIndex 1 1) (𝟙 ⦋1⦌)
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ r)).op
        (rightModuleCells₂.map (biHom (K := biIndex 1 2) (𝟙 ⦋1⦌) φ).op v) =
      rightModuleCells₂.map (biHom (K := biIndex 1 2) (𝟙 ⦋1⦌)
        (SimplexCategory.const ⦋0⦌ ⦋2⦌ (φ.toOrderHom r))).op v := fun φ r => by
    rw [← Functor.map_comp_apply, ← op_comp]
    exact congrArg (fun t => rightModuleCells₂.map (Quiver.Hom.op t) v)
      (funext fun i => by fin_cases i <;> rfl)
  choose P hP using fun r : Fin 3 =>
    exists_isRow μ N _ (hv.map μ (SimplexCategory.const ⦋0⦌ ⦋2⦌ r))
  obtain ⟨η, hη⟩ := E.exists_carries_vcomp (a := 1) (hasCells_arrowsSpan x y) h v hv
    (hP 0) (hP 1) (hP 2) f
  have row : ∀ (φ : ⦋1⦌ ⟶ ⦋2⦌) (i : Fin 2) (j : Fin 3), φ.toOrderHom i = j →
      IsRow μ N (rightModuleCells₂.map (biHom (K := biIndex 1 1) (𝟙 ⦋1⦌)
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)).op
        (rightModuleCells₂.map (biHom (K := biIndex 1 2) (𝟙 ⦋1⦌) φ).op v)) (P j) := by
    rintro φ i _ rfl
    exact (hr φ i).symm ▸ hP (φ.toOrderHom i)
  have a₀ := row (SimplexCategory.δ 2) 0 0 rfl
  have t₀ := row (SimplexCategory.δ 2) 1 1 rfl
  have a₁ := row (SimplexCategory.δ 0) 0 1 rfl
  have t₁ := row (SimplexCategory.δ 0) 1 2 rfl
  have a₂ := row (SimplexCategory.δ 1) 0 0 rfl
  have t₂ := row (SimplexCategory.δ 1) 1 2 rfl
  have e₀ := triplesChart_face (a := 1) μ μ' h N v hv _ _ _ (hP 0) (hP 1) (hP 2)
    (SimplexCategory.δ 2)
    rfl (hv.map μ _) a₀ t₀ (lift (fst _ _) (snd _ _ ≫ fst _ _))
    (fun r : Fin 2 => by fin_cases r <;> rfl) _ _ (N.space.compFirst _ _ _) rfl
  have e₁ := triplesChart_face (a := 1) μ μ' h N v hv _ _ _ (hP 0) (hP 1) (hP 2)
    (SimplexCategory.δ 0)
    rfl (hv.map μ _) a₁ t₁ (snd _ _)
    (fun r : Fin 2 => by fin_cases r <;> rfl) _ _ (N.space.compSecond _ _ _) rfl
  have e₂ := triplesChart_face (a := 1) μ μ' h N v hv _ _ _ (hP 0) (hP 1) (hP 2)
    (SimplexCategory.δ 1)
    rfl (hv.map μ _) a₂ t₂ (lift (fst _ _) (snd _ _ ≫ snd _ _))
    (fun r : Fin 2 => by fin_cases r <;> rfl) _ _ (N.space.compComposite _ _ _) rfl
  refine ⟨_, _, _, ⟨x, y, hv.map μ _, P 0, P 1, a₀, t₀⟩, ⟨x, y, hv.map μ _, P 1, P 2, a₁, t₁⟩,
    ⟨x, y, hv.map μ _, P 0, P 2, a₂, t₂⟩, rfl, rfl, rfl,
    triplesChart (a := 1) μ μ' h N v hv (P 0) (P 1) (P 2) (hP 0) (hP 1) (hP 2),
    N.space.compFirst (P 0) (P 1) (P 2), N.space.compSecond (P 0) (P 1) (P 2),
    N.space.compComposite (P 0) (P 1) (P 2),
    isCompleteNFoldSegal_triplesChart (a := 1) μ μ' h N (hV x y) v hv (P 0) (P 1) (P 2)
      (hP 0) (hP 1) (hP 2),
    e₀, e₁, e₂, ?_, η,
    hη _ _ rfl (hv.map μ _) _ _ a₀ t₀ _ _ _ _ rfl (ClassChart.objMap_self rfl _ e₀),
    hη _ _ rfl (hv.map μ _) _ _ a₁ t₁ _ _ _ _ rfl (ClassChart.objMap_self rfl _ e₁),
    hη _ _ rfl (hv.map μ _) _ _ a₂ t₂ _ _ _ _ rfl (ClassChart.objMap_self rfl _ e₂)⟩
  exact faithful_sides_triplesChart (a := 1) μ μ' h N (hV x y) v hv (P 0) (P 1) (P 2) (hP 0)
    (hP 1) (hP 2)

include ho in
/-- Over two segments one endomorphism goes to those of the three faces. -/
theorem exists_transfers_hcomp (hX : IsCompleteNFoldSegal X)
    (v : rightModuleCells₂.obj (op (biIndex 2 1))) :
    ∃ (w₀ w₁ w₂ : _) (F₀ : StepFrame μ w₀) (F₁ : StepFrame μ w₁) (F₂ : StepFrame μ w₂),
      ClassChart.Transfers (biHom (K := biIndex 2 1) (SimplexCategory.δ 2) (𝟙 ⦋1⦌)).op
        (biHom (K := biIndex 2 1) (SimplexCategory.δ 0) (𝟙 ⦋1⦌)).op
        (biHom (K := biIndex 2 1) (SimplexCategory.δ 1) (𝟙 ⦋1⦌)).op v
        (E.endo (hasCells_arrowsSpan _ _) _ F₀.over F₀.isRow_source F₀.isRow_target h (𝟙 _))
        (E.endo (hasCells_arrowsSpan _ _) _ F₁.over F₁.isRow_source F₁.isRow_target h (𝟙 _))
        (E.endo (hasCells_arrowsSpan _ _) _ F₂.over F₂.isRow_source F₂.isRow_target h (𝟙 _)) := by
  obtain ⟨x, y, z, hv⟩ := exists_isOver_triple ho v
  obtain ⟨p, hp⟩ := exists_isRow μ (compsSpan x y z) _
    (hv.map μ (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0))
  obtain ⟨q, hq⟩ := exists_isRow μ (compsSpan x y z) _
    (hv.map μ (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1))
  obtain ⟨o₂, o₀, o₁⟩ := hv.faces
  have hr : ∀ (θ : ⦋1⦌ ⟶ ⦋2⦌) (r : Fin 2),
      rightModuleCells₂.map (biHom (K := biIndex 2 0) θ (𝟙 ⦋0⦌)).op
        (rightModuleCells₂.map (biHom (K := biIndex 2 1) (𝟙 ⦋2⦌)
          (SimplexCategory.const ⦋0⦌ ⦋1⦌ r)).op v) =
      rightModuleCells₂.map (biHom (K := biIndex 1 1) (𝟙 ⦋1⦌)
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ r)).op
        (rightModuleCells₂.map (biHom (K := biIndex 2 1) θ (𝟙 ⦋1⦌)).op v) := fun θ r => by
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp]
    exact congrArg (fun t => rightModuleCells₂.map (Quiver.Hom.op t) v)
      (funext fun i => by fin_cases i <;> rfl)
  let frame : ∀ {s t : X.Obj} {θ : ⦋1⦌ ⟶ ⦋2⦌}
      (_ : ObjectsSpan.Map (compsSpan x y z) (arrowsSpan s t) θ)
      (_ : IsOver μ ![s, t] (rightModuleCells₂.map (biHom (K := biIndex 2 1) θ (𝟙 ⦋1⦌)).op v)),
      StepFrame μ (rightModuleCells₂.map (biHom (K := biIndex 2 1) θ (𝟙 ⦋1⦌)).op v) :=
    fun {s t θ} F ho' =>
      { fst := s, snd := t, over := ho'
        source := objMap F.spaceMap p, target := objMap F.spaceMap q
        isRow_source := hr θ 0 ▸ hp.comap F
          ((hr θ 0).symm ▸ ho'.map μ (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0))
        isRow_target := hr θ 1 ▸ hq.comap F
          ((hr θ 1).symm ▸ ho'.map μ (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)) }
  let F₀ := frame (compFirstMap x y z) o₂
  let F₁ := frame (compSecondMap x y z) o₀
  let F₂ := frame (compCompositeMap x y z) o₁
  have hN := hasCells_compsSpan x y z
  have hC : IsCompleteNFoldSegal (compsSpan x y z).space :=
    isCompleteNFoldSegal_apex (isPairSpan_faces hX)
  refine ⟨_, _, _, F₀, F₁, F₂, rfl, rfl, rfl,
    pairsChart (a := 2) μ μ' h (compsSpan x y z) v hv p q hp hq,
    homSpaceMapOfEq (compFirstMap x y z).spaceMap rfl rfl,
    homSpaceMapOfEq (compSecondMap x y z).spaceMap rfl rfl,
    homSpaceMapOfEq (compCompositeMap x y z).spaceMap rfl rfl,
    isCompleteNFoldSegal_homSpace hC p q,
    pairsChart_comap (a := 2) (a' := 1) μ μ' h _ v hv p q hp hq (compFirstMap x y z) rfl F₀.over
      F₀.isRow_source
      F₀.isRow_target rfl rfl,
    pairsChart_comap (a := 2) (a' := 1) μ μ' h _ v hv p q hp hq (compSecondMap x y z) rfl F₁.over
      F₁.isRow_source
      F₁.isRow_target rfl rfl,
    pairsChart_comap (a := 2) (a' := 1) μ μ' h _ v hv p q hp hq (compCompositeMap x y z) rfl F₂.over
      F₂.isRow_source
      F₂.isRow_target rfl rfl, ?_, E.endo (a := 2) hN v hv hp hq h (𝟙 _),
    E.carries_comap (a := 2) (a' := 1) hN v hv hp hq h (compFirstMap x y z)
        (hasCells_arrowsSpan x y)
      F₀.over
      F₀.isRow_source F₀.isRow_target rfl rfl rfl (𝟙 _),
    E.carries_comap (a := 2) (a' := 1) hN v hv hp hq h (compSecondMap x y z)
        (hasCells_arrowsSpan y z)
      F₁.over
      F₁.isRow_source F₁.isRow_target rfl rfl rfl (𝟙 _),
    E.carries_comap (a := 2) (a' := 1) hN v hv hp hq h (compCompositeMap x y z)
      (hasCells_arrowsSpan x z)
      F₂.over
      F₂.isRow_source F₂.isRow_target rfl rfl rfl (𝟙 _)⟩
  exact faithful_faces_pairsChart μ μ' h hX x y z v hv p q hp hq

variable (hX : IsCompleteNFoldSegal X)
  (hfix : ∀ w : rightModuleCells₂.obj (op (biIndex 1 1)),
    (gridOf w).obj 0 = (gridOf w).obj 1 → E.IsFixed w (𝟙 _))

include ho hX hfix in
/-- **The endomorphisms transfer over both composites.** -/
theorem isNatural_family : (E.family h hV).IsNatural where
  vcomp_left v _ _ := by
    obtain ⟨w₀, w₁, w₂, F₀, F₁, F₂, T⟩ :=
      E.exists_transfers_vcomp h hV ho (SimplexCategory.σ 1) v
    have e₁ : E.endo (hasCells_arrowsSpan _ _) _ F₁.over F₁.isRow_source F₁.isRow_target h
        (SimplexCategory.δ 0 ≫ SimplexCategory.σ 1) = 𝟙 _ :=
      E.endo_of_isFixed _ _ _ _ _ _ _ (E.cell_vertex _ _ _ (.inr ⟨1, by decide⟩))
    rw [e₁, show SimplexCategory.δ 2 ≫ SimplexCategory.σ 1 = 𝟙 ⦋1⦌ by decide,
      show SimplexCategory.δ 1 ≫ SimplexCategory.σ 1 = 𝟙 ⦋1⦌ by decide] at T
    exact ⟨w₀, w₁, w₂, F₀, F₁, F₂, T⟩
  vcomp_right v _ _ := by
    obtain ⟨w₀, w₁, w₂, F₀, F₁, F₂, T⟩ :=
      E.exists_transfers_vcomp h hV ho (SimplexCategory.σ 0) v
    have e₀ : E.endo (hasCells_arrowsSpan _ _) _ F₀.over F₀.isRow_source F₀.isRow_target h
        (SimplexCategory.δ 2 ≫ SimplexCategory.σ 0) = 𝟙 _ :=
      E.endo_of_isFixed _ _ _ _ _ _ _ (E.cell_vertex _ _ _ (.inr ⟨0, by decide⟩))
    rw [e₀, show SimplexCategory.δ 0 ≫ SimplexCategory.σ 0 = 𝟙 ⦋1⦌ by decide,
      show SimplexCategory.δ 1 ≫ SimplexCategory.σ 0 = 𝟙 ⦋1⦌ by decide] at T
    exact ⟨w₀, w₁, w₂, F₀, F₁, F₂, T⟩
  hcomp_monad v h₀ h₁ _ := by
    obtain ⟨w₀, w₁, w₂, F₀, F₁, F₂, T⟩ := E.exists_transfers_hcomp h ho hX v
    have e₀ : E.endo (hasCells_arrowsSpan _ _) _ F₀.over F₀.isRow_source F₀.isRow_target h
        (𝟙 _) = 𝟙 _ :=
      E.endo_of_isFixed _ _ _ _ _ _ _ (hfix _ (by rw [← T.1]; exact h₀.trans h₁.symm))
    rw [e₀] at T
    exact ⟨w₀, w₁, w₂, F₀, F₁, F₂, T⟩
  hcomp_idle v _ h₁ := by
    obtain ⟨w₀, w₁, w₂, F₀, F₁, F₂, T⟩ := E.exists_transfers_hcomp h ho hX v
    have top : (gridOf v).obj 2 = 2 :=
      le_antisymm (Fin.le_last _) (h₁.symm.le.trans ((gridOf v).obj_monotone
        (by decide : (1 : Fin 3) ≤ 2)))
    have e₁ : E.endo (hasCells_arrowsSpan _ _) _ F₁.over F₁.isRow_source F₁.isRow_target h
        (𝟙 _) = 𝟙 _ :=
      E.endo_of_isFixed _ _ _ _ _ _ _ (hfix _ (by rw [← T.2.1]; exact h₁.trans top.symm))
    rw [e₁] at T
    exact ⟨w₀, w₁, w₂, F₀, F₁, F₂, T⟩

include ho hX hfix in
/-- **Equality after the endomorphisms is a congruence on the classes.** -/
theorem isStepCongruence_family (hK : ∀ k, SSet.KanComplex (X.obj k))
    (hp : IsProductOverSteps (cellClassesπ μ μ' h)) :
    CellElements.IsStepCongruence (cellClassesπ μ μ' h) (E.family h hV).Rel :=
  CornerFamily.isStepCongruence_rel (kanComplex_rowFillers μ hK) hp
    (E.isNatural_family h hV ho hX hfix)

end CornerCells

end HigherFusion
