import Canon.HigherFusion.Ribbon.Proofs.ReadingValues
import Canon.Lemmas.HigherFusion.Ribbon.ColourLevels
import Canon.Lemmas.HigherFusion.Ribbon.Delooping.GridGaps

/-!
# Every short diagram of grids is read from a vertex

Let the truncation of a triple Segal space be read in itself.  Then every diagram of grids with
at most one step is, up to an isomorphism, the value of the map to the grid delooping at a vertex:
a level is the family of its unit squares, and there the objects and morphisms of the truncation
are objects and classes of arrows.

## Main definitions

* `HigherFusion.toLevelIndex k`: the operator of the identities from a multi-index to its level.
* `HigherFusion.readingValue`: the diagram of grids of a vertex.

## Main results

* `HigherFusion.exists_readingValue_iso`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat SSet
open Limits

noncomputable section

namespace HigherFusion

/-- The operator of the identities from a multi-index to that of its level. -/
def toLevelIndex (k : Fin 3 → SimplexCategory) : k ⟶ levelIndex (k 0) (k 1) (k 2) := fun i =>
  Fin.cases (motive := fun i => k i ⟶ levelIndex (k 0) (k 1) (k 2) i) (𝟙 _)
    (Fin.cases (motive := fun i => k i.succ ⟶ levelIndex (k 0) (k 1) (k 2) i.succ) (𝟙 _)
      (Fin.cases (motive := fun i => k i.succ.succ ⟶ levelIndex (k 0) (k 1) (k 2) i.succ.succ) (𝟙 _)
        fun i => i.elim0)) i

/-- It is inverse to the operator of the level. -/
theorem levelOperator_id_comp_toLevelIndex (k : Fin 3 → SimplexCategory) :
    levelOperator k (𝟙 (k 2)) ≫ toLevelIndex k = 𝟙 _ :=
  funext (Fin.cases (Category.id_comp (𝟙 (k 0)))
    (Fin.cases (Category.id_comp (𝟙 (k 1)))
      (Fin.cases (Category.id_comp (𝟙 (k 2))) fun i => i.elim0)))

variable {Y : NUpleSimplicialSpace.{0} (2 + 1)} [MonoidalCategory (BraidedTruncation Y)]
  [BraidedCategory (BraidedTruncation Y)] (A : AlongComparisons (𝟭 (BraidedTruncation Y)))
  (hY : IsNFoldSegal Y) (hc : IsJConnected 1 Y)

/-- The diagram of grids of a vertex. -/
abbrev readingValue (k : Fin 3 → SimplexCategory) (y : (Y.obj (op k)) _⦋0⦌) :
    ((gridDiagram (BraidedTruncation Y)).obj (op k) : Cat) :=
  ComposableArrows.left (C := ((gridDiagram (BraidedTruncation Y)).obj (op k) : Cat))
    (((readingMap A hY hc).app (op k)).app (op ⦋0⦌) y)

/-- Diagrams of grids with one colour are isomorphic when their unit squares and steps are. -/
theorem nonempty_iso_of_colour {c : SimplexCategory}
    {x z : ((gridDiagram (BraidedTruncation Y)).obj (op (colourIndex c)) : Cat)}
    (e : ∀ t, (gridDiagram.value (k := op (colourIndex c)) t (Fin.zero_le (1 : Fin 2))
        (Fin.zero_le (1 : Fin 2))).obj x ≅
      (gridDiagram.value (k := op (colourIndex c)) t (Fin.zero_le (1 : Fin 2))
        (Fin.zero_le (1 : Fin 2))).obj z)
    (w : ∀ t, gridDiagram.step x t (Fin.zero_le (1 : Fin 2)) (Fin.zero_le (1 : Fin 2)) ≫
        (e t.succ).hom =
      (e t.castSucc).hom ≫ gridDiagram.step z t (Fin.zero_le (1 : Fin 2))
        (Fin.zero_le (1 : Fin 2))) : Nonempty (x ≅ z) := by
  obtain ⟨f, -⟩ := (gridDiagram.existsUnique_hom_gap
    (fun r s t => match r, s with
      | ⟨0, _⟩, ⟨0, _⟩ => e t)
    fun r s t => match r, s with
      | ⟨0, _⟩, ⟨0, _⟩ => w t).exists
  exact ⟨@asIso _ _ _ _ f (IsGroupoid.all_isIso f)⟩

/-- The value of a grid of one square is that read. -/
theorem value_levelReading_obj (t : hoCat ((firstDirection Y ⦋1⦌).obj (op ⦋1⦌))) :
    (Grid.value (Fin.zero_le (1 : Fin 2)) (Fin.zero_le (1 : Fin 2))).obj
      ((levelReading ⦋1⦌ ⦋1⦌ A (A.isAssociator_stackIso hY hc)).obj t) = t :=
  Functor.congr_obj (levelReading_value A (A.isAssociator_stackIso hY hc)) t

omit [MonoidalCategory (BraidedTruncation Y)] [BraidedCategory (BraidedTruncation Y)] in
/-- A vertex of the level read back. -/
theorem map_toLevelIndex_apply (k : Fin 3 → SimplexCategory) {n : SimplexCategoryᵒᵖ}
    (b : (Y.obj (op (levelIndex (k 0) (k 1) (k 2)))).obj n) :
    (Y.map (levelOperator k (𝟙 (k 2))).op).app n ((Y.map (toLevelIndex k).op).app n b) = b := by
  refine (congrArg (fun u => u.app n b) (Y.map_comp (toLevelIndex k).op
    (levelOperator k (𝟙 (k 2))).op)).symm.trans ?_
  exact congrArg (fun u : Y.obj _ ⟶ Y.obj _ => u.app n b)
    ((congrArg (fun u => Y.map (Quiver.Hom.op u)) (levelOperator_id_comp_toLevelIndex k)).trans
      (Y.map_id _))

/-- Every object is read at one square without a step. -/
theorem exists_readingValue_iso_zero
    (z : ((gridDiagram (BraidedTruncation Y)).obj (op (colourIndex ⦋0⦌)) : Cat)) :
    ∃ w, Nonempty (readingValue A hY hc (colourIndex ⦋0⦌) w ≅ z) := by
  let k := colourIndex ⦋0⦌
  let x : BraidedTruncation Y :=
    (gridDiagram.value (k := op k) 0 (Fin.zero_le (1 : Fin 2)) (Fin.zero_le (1 : Fin 2))).obj z
  let w := (Y.map (toLevelIndex k).op).app (op ⦋0⦌)
    (((firstDirection Y ⦋1⦌).obj (op ⦋1⦌)).objZero x.as)
  refine ⟨w, nonempty_iso_of_colour (fun t => ?_) fun t => t.elim0⟩
  obtain rfl : t = 0 := Subsingleton.elim (α := Fin 1) _ _
  refine eqToIso ((congrArg (Grid.value _ _).obj (readingMap_obj A hY hc k w 0)).trans
    ((value_levelReading_obj A hY hc _).trans ?_))
  refine Eq.trans (congrArg hoCat.mk (congrArg Ribbon.objAt ?_))
    (congrArg hoCat.mk (Ribbon.objAt_objZero x.as))
  rw [show SimplexCategory.const ⦋0⦌ (k 2) 0 = 𝟙 _ from SimplexCategory.Hom.ext_zero_left _ _]
  exact map_toLevelIndex_apply k _

/-- The diagram of grids of a functor of the level and its step. -/
theorem readingValue_of_arrow (b : (((firstDirection Y ⦋1⦌).obj (op ⦋1⦌)).zeroSlice _⦋1⦌) _⦋0⦌) :
    readingValue A hY hc (colourIndex ⦋1⦌)
        ((Y.map (toLevelIndex (colourIndex ⦋1⦌)).op).app (op ⦋0⦌) b) =
      Core.mk (ComposableArrows.mk₁ (Ribbon.arrowAt b rfl rfl) ⋙
        levelReading ⦋1⦌ ⦋1⦌ A (A.isAssociator_stackIso hY hc)) := by
  let := kanComplex_levelObjects hY hc ⦋1⦌ ⦋1⦌
  refine congrArg ComposableArrows.left ((congrArg ((levelUnit A hY hc ⦋1⦌ ⦋1⦌).app (op ⦋1⦌) |>.app
    (op ⦋0⦌)) (map_toLevelIndex_apply (colourIndex ⦋1⦌) b)).trans (congrArg
      ((isoNerveMap (levelReading ⦋1⦌ ⦋1⦌ A (A.isAssociator_stackIso hY hc))).app (op ⦋1⦌) |>.app
        (op ⦋0⦌)) (Ribbon.LevelData.toIsoNerve_app_edge _ b rfl rfl))) |>.trans ?_
  rfl

/-- Every morphism is read at one square with a step. -/
theorem exists_readingValue_iso_one
    (z : ((gridDiagram (BraidedTruncation Y)).obj (op (colourIndex ⦋1⦌)) : Cat)) :
    ∃ w, Nonempty (readingValue A hY hc (colourIndex ⦋1⦌) w ≅ z) := by
  let k := colourIndex ⦋1⦌
  let := kanComplex_levelObjects hY hc ⦋1⦌ ⦋1⦌
  let Z := (firstDirection Y ⦋1⦌).obj (op ⦋1⦌)
  have key : ∀ (x y : BraidedTruncation Y) (f : x ⟶ y), ∃ (x' y' : BraidedTruncation Y)
      (f' : x' ⟶ y') (e₀ : x' ≅ x) (e₁ : y' ≅ y) (b : (Z.zeroSlice _⦋1⦌) _⦋0⦌),
      f' ≫ e₁.hom = e₀.hom ≫ f ∧ x' = hoCat.mk (Ribbon.objAt (edgeSource Z.zeroSlice b)) ∧
        y' = hoCat.mk (Ribbon.objAt (edgeTarget Z.zeroSlice b)) ∧
          HEq f' (Ribbon.arrowAt b rfl rfl) := by
    rintro ⟨x⟩ ⟨y⟩ f
    obtain ⟨v, rfl⟩ : ∃ v, x = Ribbon.objAt v := ⟨_, (Ribbon.objAt_objZero x).symm⟩
    obtain ⟨v', rfl⟩ : ∃ v, y = Ribbon.objAt v := ⟨_, (Ribbon.objAt_objZero y).symm⟩
    obtain ⟨b, p, q, h⟩ := Ribbon.exists_pathAt_comp_eq
      (((hY.curry_obj ⦋1⦌).curry_obj ⦋1⦌).1.isSegalSpace_curry_comp_evaluation _) f
    exact ⟨_, _, _, Ribbon.pathAtIso p, Ribbon.pathAtIso q, b, h.symm, rfl, rfl, HEq.rfl⟩
  obtain ⟨x', y', f', e₀, e₁, b, h, rfl, rfl, hf⟩ := key _ _
    (gridDiagram.step z (0 : Fin 1) (Fin.zero_le (1 : Fin 2)) (Fin.zero_le (1 : Fin 2)))
  obtain rfl := eq_of_heq hf
  refine ⟨(Y.map (toLevelIndex (colourIndex ⦋1⦌)).op).app (op ⦋0⦌) b, ?_⟩
  rw [readingValue_of_arrow A hY hc b]
  let L := levelReading ⦋1⦌ ⦋1⦌ A (A.isAssociator_stackIso hY hc)
  refine nonempty_iso_of_colour (Fin.cases
    (eqToIso (value_levelReading_obj A hY hc _) ≪≫ e₀)
    (Fin.cases (eqToIso (value_levelReading_obj A hY hc _) ≪≫ e₁) fun i => i.elim0))
    (Fin.cases ?_ fun i => i.elim0)
  have hstep : ∀ {u v : BraidedTruncation Y} (g : u ⟶ v),
      HEq ((Grid.value (Fin.zero_le (1 : Fin 2)) (Fin.zero_le (1 : Fin 2))).map (L.map g)) g :=
    fun g => Functor.hcongr_hom (levelReading_value A (A.isAssociator_stackIso hY hc)) g
  have conj : ∀ {u v u' v' a a' : BraidedTruncation Y} (p : u = u') (q : v = v') {g : u ⟶ v}
      {g' : u' ⟶ v'}, HEq g g' → ∀ {i : u' ≅ a} {j : v' ≅ a'} {t : a ⟶ a'},
      g' ≫ j.hom = i.hom ≫ t → g ≫ (eqToIso q ≪≫ j).hom = (eqToIso p ≪≫ i).hom ≫ t := by
    intro u v u' v' a a' p q g g' hg i j t ht
    subst p q hg
    simpa using ht
  exact conj _ _ (hstep (Ribbon.arrowAt b rfl rfl)) h

/-- Elements of one component of the nerve of a groupoid are isomorphic. -/
theorem nonempty_iso_left_of_π₀_eq {X : SSet.{0}} {G : Type} [SmallCategory G] [IsGroupoid G]
    (ψ : X ⟶ nerve G) {x y : X _⦋0⦌} (h : SSet.π₀.mk x = SSet.π₀.mk y) :
    Nonempty (ComposableArrows.left (ψ.app (op ⦋0⦌) x) ≅
      ComposableArrows.left (ψ.app (op ⦋0⦌) y)) := by
  let P : X _⦋0⦌ → Prop := fun u => Nonempty (ComposableArrows.left (ψ.app (op ⦋0⦌) x) ≅
    ComposableArrows.left (ψ.app (op ⦋0⦌) u))
  have step : ∀ u v : X _⦋0⦌, SSet.Edge u v → (P u ↔ P v) := fun u v e => by
    let f := nerve.homEquiv (e.map ψ)
    let i := @asIso _ _ _ _ f (IsGroupoid.all_isIso f)
    exact ⟨fun ⟨j⟩ => ⟨j ≪≫ i⟩, fun ⟨j⟩ => ⟨j ≪≫ i.symm⟩⟩
  exact cast (congrArg (SSet.π₀.lift P fun u v e => propext (step u v e)) h)
    (⟨Iso.refl _⟩ : P x)

/-- Diagrams of grids are isomorphic when their restrictions to the colours are. -/
theorem nonempty_iso_of_colourEdges {E : Type} [SmallCategory E] [MonoidalCategory E]
    [BraidedCategory E] {k : Fin 3 → SimplexCategory}
    {x z : ((gridDiagram E).obj (op k) : Cat)}
    (j : ∀ s, ((gridDiagram E).map (colourEdge k s).op).toFunctor.obj x ≅
      ((gridDiagram E).map (colourEdge k s).op).toFunctor.obj z) : Nonempty (x ≅ z) := by
  let v := fun t : Fin ((k 2).len + 1) => gridDiagram.value (E := E)
    (k := op (colourIndex (k 2))) t (Fin.zero_le (1 : Fin 2)) (Fin.zero_le (1 : Fin 2))
  obtain ⟨f, -⟩ := (gridDiagram.existsUnique_hom_gap (x := x) (y := z)
    (fun r q t => (v t).mapIso (j (r, q)))
    fun r q t => gridDiagram.step_naturality (j (r, q)).hom t (Fin.zero_le (1 : Fin 2))
      (Fin.zero_le (1 : Fin 2))).exists
  exact ⟨@asIso _ _ _ _ f (IsGroupoid.all_isIso f)⟩

/-- **Every diagram of grids is read from a vertex** once it is so at one square. -/
theorem exists_readingValue_iso (k : Fin 3 → SimplexCategory)
    (hk : ∀ z : ((gridDiagram (BraidedTruncation Y)).obj (op (colourIndex (k 2))) : Cat),
      ∃ w, Nonempty (readingValue A hY hc (colourIndex (k 2)) w ≅ z))
    (z : ((gridDiagram (BraidedTruncation Y)).obj (op k) : Cat)) :
    ∃ y, Nonempty (readingValue A hY hc k y ≅ z) := by
  choose w hw using fun s => hk (((gridDiagram (BraidedTruncation Y)).map
    (colourEdge k s).op).toFunctor.obj z)
  let P := fun _ : Fin (k 0).len × Fin (k 1).len => Y.obj (op (colourIndex (k 2)))
  let p : (∏ᶜ P : SSet.{0}) _⦋0⦌ :=
    SSet.yonedaEquiv (Pi.lift fun s => SSet.yonedaEquiv.symm (w s))
  obtain ⟨c, hc'⟩ := (isWeakEquivalence_toColourLevels hY hc k).bijective_mapπ₀.2 (SSet.π₀.mk p)
  obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective c
  refine ⟨y, ?_⟩
  have hs : ∀ s, Nonempty (readingValue A hY hc (colourIndex (k 2))
      ((Y.map (colourEdge k s).op).app (op ⦋0⦌) y) ≅ ((gridDiagram (BraidedTruncation Y)).map
        (colourEdge k s).op).toFunctor.obj z) := fun s => by
    have e : SSet.π₀.mk ((Y.map (colourEdge k s).op).app (op ⦋0⦌) y) = SSet.π₀.mk (w s) := by
      have := congrArg (SSet.mapπ₀ (Pi.π P s)) hc'
      rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, SSet.mapπ₀_mk, ← NatTrans.comp_app_apply] at this
      rw [toColourLevels, Pi.lift_π] at this
      refine this.trans (congrArg SSet.π₀.mk ?_)
      rw [← SSet.yonedaEquiv_comp, Pi.lift_π, Equiv.apply_symm_apply]
    obtain ⟨i⟩ := nonempty_iso_left_of_π₀_eq
      (G := ((gridDiagram (BraidedTruncation Y)).obj (op (colourIndex (k 2))) : Cat))
      ((readingMap A hY hc).app (op (colourIndex (k 2)))) e
    exact ⟨i ≪≫ (hw s).some⟩
  have hnat : ∀ s, readingValue A hY hc (colourIndex (k 2))
      ((Y.map (colourEdge k s).op).app (op ⦋0⦌) y) =
        ((gridDiagram (BraidedTruncation Y)).map (colourEdge k s).op).toFunctor.obj
          (readingValue A hY hc k y) := fun s =>
    congrArg ComposableArrows.left (congrArg (fun u => u.app (op ⦋0⦌) y)
      ((readingMap A hY hc).naturality (colourEdge k s).op))
  exact nonempty_iso_of_colourEdges fun s => eqToIso (hnat s).symm ≪≫ (hs s).some

end HigherFusion

end
