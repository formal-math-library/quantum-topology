/-
Composites of 2-morphisms of a truncation as composites of classes of arrows.
-/
import Canon.FusionFieldTheory.Proofs.Extension.CyclicLabels
import Canon.FusionFieldTheory.Proofs.Extension.CyclicRelation
import Canon.FusionFieldTheory.Proofs.Extension.CellRelation

/-!
# Composites of cells between labels

For two objects of a complete 3-fold Segal space, the homotopy category of their space of
1-morphisms maps fully to the category of 1-morphisms between them in the truncation to two
directions, the class of a 2-morphism to its cell. So two different arrows between cells are kept
by cyclic permutation of a composite when the morphisms between the 2-morphisms are.

## Main definitions and results

* `FusionFieldTheory.Extension.lastLevels`: the levels at zero of the last index.
* `FusionFieldTheory.Extension.exists_labelFunctor`: the functor.
* `FusionFieldTheory.Extension.hasTwoCells_swap_id_iff`, `hasTwoCells_comp_id_iff_of_cyclic`: the
  symmetry at an endomorphism and the cyclic permutation.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
  CobordismLow.DimensionTwo.DualPart CobordismLow.DualLink HigherCat.NUpleSimplicialSpace
  MonoidalCategory CartesianMonoidalCategory FusionFieldTheory.Dualizable

noncomputable section

namespace FusionFieldTheory.Extension

universe w

/-- The levels with all but the first index zero, read with the last index fixed at zero. -/
def lastLevels (Y : NUpleSimplicialSpace.{w} 2) :
    Y.zeroSlice ⟶ NUpleSimplicialSpace.zeroSlice
      ((appendIndex (n := 1) ⦋0⦌).op ⋙ Y : NUpleSimplicialSpace.{w} 1) where
  app a := (Y.curry.obj a).map (toZero ((appendIndex (n := 0) ⦋0⦌).obj (zeroIndex 0))).op ≫
    (appendCurry (n := 0) ⦋0⦌ Y a).app (op (zeroIndex 0))
  naturality a a' θ := by
    have h₁ := (Y.curry.map θ).naturality (toZero ((appendIndex (n := 0) ⦋0⦌).obj (zeroIndex 0))).op
    have h₂ := congrArg (fun t ↦ t.app (op (zeroIndex 0))) (appendCurry_naturality (n := 0) ⦋0⦌ Y θ)
    change (Y.curry.map θ).app _ ≫ _ = (_ ≫ _) ≫
      ((NUpleSimplicialSpace.curry ((appendIndex (n := 1) ⦋0⦌).op ⋙ Y :
        NUpleSimplicialSpace.{w} 1)).map θ).app _
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁.symm).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans (Category.assoc _ _ _).symm)))

variable {Y : NUpleSimplicialSpace.{w} 2} {a b : Y.Obj}

/-- The point of an object goes to that of the object. -/
theorem lastLevels_objZero (a : Y.Obj) :
    ((lastLevels Y).app (op ⦋0⦌)).app (op ⦋0⦌) (Y.objZero a) =
      NUpleSimplicialSpace.objZero (n := 0)
        ((appendIndex (n := 1) ⦋0⦌).op ⋙ Y : NUpleSimplicialSpace.{w} 1) (appendObj ⦋0⦌ Y a) := by
  show (Y.map _).app (op ⦋0⦌) ((Y.map _).app (op ⦋0⦌) ((Y.map _).app (op ⦋0⦌) a)) =
    (Y.map _).app (op ⦋0⦌) ((Y.map _).app (op ⦋0⦌) a)
  simp only [← NatTrans.comp_app_apply, ← Y.map_comp]
  exact congrArg (fun t => (Y.map t).app (op ⦋0⦌) a) (Quiver.Hom.unop_inj (hom_zeroIndex_ext _ _))

/-- The arrow of the point of an object at the last index zero is the arrow of the object. -/
theorem zeroArrow_homSpaceAppend {u v : Y.Obj} (P : (Y.homSpace u v).Obj) :
    zeroArrow (objMap (homSpaceAppend (n := 0) ⦋0⦌ Y u v) (appendObj ⦋0⦌ (Y.homSpace u v) P)) =
      (zeroArrow P).map (lastLevels Y) := by
  let Y' : NUpleSimplicialSpace.{w} 1 := (appendIndex (n := 1) ⦋0⦌).op ⋙ Y
  let L₀ := (lastLevels Y).app (op ⦋0⦌)
  let L₁ := (lastLevels Y).app (op ⦋1⦌)
  have key : ∀ {p q p' q' : (Y'.zeroSlice _⦋0⦌) _⦋0⦌} (hp : p = p') (hq : q = q')
      (h₁ : lift (Y.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
          (Y.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) ≫ (L₀ ⊗ₘ L₀) =
        L₁ ≫ lift (Y'.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
          (Y'.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op))
      (h₂ : lift (SSet.const (Y.objZero u)) (SSet.const (Y.objZero v)) ≫ (L₀ ⊗ₘ L₀) =
        𝟙 (Δ[0] : SSet.{w}) ≫ lift (SSet.const p) (SSet.const q))
      (h₂' : lift (SSet.const (Y.objZero u)) (SSet.const (Y.objZero v)) ≫ (L₀ ⊗ₘ L₀) =
        𝟙 (Δ[0] : SSet.{w}) ≫ lift (SSet.const p') (SSet.const q')),
      (⟨p, q, SSet.π₀.mk ((hoPullback.map L₁ (𝟙 _) (L₀ ⊗ₘ L₀) h₁ h₂).app (op ⦋0⦌) P)⟩ :
        HoArrow Y'.zeroSlice) =
      ⟨p', q', SSet.π₀.mk ((hoPullback.map L₁ (𝟙 _) (L₀ ⊗ₘ L₀) h₁ h₂').app (op ⦋0⦌) P)⟩ := by
    rintro p q p' q' rfl rfl h₁ h₂ h₂'
    rfl
  have hend : ∀ i : Fin 2, L₁ ≫ Y'.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op =
      Y.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op ≫ L₀ :=
    fun i ↦ ((lastLevels Y).naturality _).symm
  have h₁ : lift (Y.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        (Y.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) ≫ (L₀ ⊗ₘ L₀) =
      L₁ ≫ lift (Y'.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        (Y'.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) := by
    rw [lift_map, comp_lift, hend, hend]
  have h₂ : ∀ p q, L₀.app (op ⦋0⦌) (Y.objZero u) = p → L₀.app (op ⦋0⦌) (Y.objZero v) = q →
      lift (SSet.const (Y.objZero u)) (SSet.const (Y.objZero v)) ≫ (L₀ ⊗ₘ L₀) =
        𝟙 (Δ[0] : SSet.{w}) ≫ lift (SSet.const p) (SSet.const q) := by
    rintro p q rfl rfl
    rw [lift_map, SSet.const_comp, SSet.const_comp, Category.id_comp]
  refine Eq.trans ?_ (key (lastLevels_objZero u).symm (lastLevels_objZero v).symm h₁
    (h₂ _ _ (lastLevels_objZero u) (lastLevels_objZero v)) (h₂ _ _ rfl rfl))
  refine congrArg (fun c ↦ (⟨_, _, SSet.π₀.mk c⟩ : HoArrow Y'.zeroSlice))
    (congrArg (fun t ↦ t.app (op ⦋0⦌) P) (?_ :
      (Y.homSpace u v).map (toZero ((appendIndex (n := 0) ⦋0⦌).obj (zeroIndex 0))).op ≫
        (homSpaceAppend (n := 0) ⦋0⦌ Y u v).app (op (zeroIndex 0)) = _))
  dsimp only [homSpaceAppend, homSpace, hoPullbackFunctor, hoPullbackFunctor.map]
  erw [hoPullback.map_comp]
  refine hoPullback.map_congr _ _ rfl (Category.comp_id _) ?_
  exact MonoidalCategory.tensorHom_comp_tensorHom ..

/-- The arrow of the point of a 2-morphism at the last index zero is that of the 2-morphism. -/
theorem zeroArrow_cellLift {X : NUpleSimplicialSpace.{w} 3} {x y : X.Obj}
    {u v : (X.homSpace x y).Obj} (P : ((X.homSpace x y).homSpace u v).Obj) :
    zeroArrow (objMap (cellLift ⦋0⦌ u v) (appendObj ⦋0⦌ ((X.homSpace x y).homSpace u v) P)) =
      (zeroArrow P).map (lastLevels (X.homSpace x y)) :=
  zeroArrow_homSpaceAppend P

/-- The marks of the edge of a 1-morphism are those of its objects. -/
theorem marksOf_cellEnd {X : NUpleSimplicialSpace.{w} 3} {x y : X.Obj} (q : SimplexCategory)
    (u : (X.homSpace x y).Obj) (i : Fin 2) :
    marksOf (cellEnd q x y u) i = ![objMark (n := 0) (atLast q X) (appendObj q X x),
      objMark (n := 0) (atLast q X) (appendObj q X y)] i :=
  congrFun (marksLeg_pairPins (n := 0) (atLast q X) (appendObj q X x) (appendObj q X y) (op ⦋0⦌)
    (((levelsMap (homSpaceAppend q X x y)).app (op ⦋0⦌)).app (op ⦋0⦌)
      (NUpleSimplicialSpace.objZero (n := 0)
        ((appendIndex (n := 1) q).op ⋙ X.homSpace x y : NUpleSimplicialSpace.{w} 1)
        (appendObj q (X.homSpace x y) u)))) i

section Functor

variable {D : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3} (hD : IsSymmetricMonoidalComplete D)
  {hC : IsSymmetricMonoidalComplete (D ⋙ NUpleSimplicialSpace.truncation 2 1)}
  {a b : LabelBicat hC oneLabel} {x y : (D.obj oneLabel).Obj}

/-- The 1-morphisms between two objects as edges of the truncation, with classes as cells. -/
abbrev labelHoPoint :
    hoCat ((D.obj oneLabel).homSpace x y) ⥤
      HoPoint ((isMarked_label hC oneLabel).isPinned.segal 1) :=
  zeroFunctor (isCompleteNFoldSegal_homSpace (hD.2 oneLabel) x y) ⋙
    HoPoint.map (lastLevels ((D.obj oneLabel).homSpace x y) ≫ cellPins ⦋0⦌ x y ≫
      (pinnedMap (cellsMap 1 (truncMap D))).app (op ⦋1⦌))

/-- The point of a 1-morphism is its edge. -/
theorem labelHoPoint_obj (u : ((D.obj oneLabel).homSpace x y).Obj) :
    ((labelHoPoint hD (hC := hC)).obj (hoCat.mk u)).point = labelEdge D u :=
  congrArg (fun e => ((((pinnedMap (cellsMap 1 (truncMap D))).app (op ⦋1⦌))).app (op ⦋0⦌)).app
    (op ⦋0⦌) (((cellPins ⦋0⦌ x y).app (op ⦋0⦌)).app (op ⦋0⦌) e)) (lastLevels_objZero u)

/-- The cell of the class of a 2-morphism is its arrow. -/
theorem arrow_labelHoPoint {u v : ((D.obj oneLabel).homSpace x y).Obj}
    (P : (((D.obj oneLabel).homSpace x y).homSpace u v).Obj) :
    HoPoint.arrow ((labelHoPoint hD (hC := hC)).map (hoCat.homMk P)) =
      labelArrow D (appendObj ⦋0⦌ _ P) := by
  rw [labelArrow, cellArrow, zeroArrow_cellLift, HoArrow.map_map, HoArrow.map_map]
  exact (HoPoint.arrow_map _ _).trans
    (congrArg (HoArrow.map _) (arrow_zeroFunctor_map_homMk _ P))

/-- The marks of two objects in the truncation. -/
abbrev labelMark (x : (D.obj oneLabel).Obj) :=
  mapPoint (cellsMap 1 (truncMap D))
    (objMark (n := 0) (atLast ⦋0⦌ (D.obj oneLabel)) (appendObj ⦋0⦌ _ x))

include hD in
/-- **The functor.** For objects with the marks of `x` and `y` the homotopy category of the space
of 1-morphisms maps fully to the 1-morphisms between them, classes to cells. -/
theorem exists_labelFunctor (ha : a.mark = labelMark x) (hb : b.mark = labelMark y) :
    ∃ Ψ : hoCat ((D.obj oneLabel).homSpace x y) ⥤ (a ⟶ b), Ψ.Full ∧
      (∀ u, (Ψ.obj (hoCat.mk u)).edge = labelEdge D u) ∧
      ∀ {u v} (P : (((D.obj oneLabel).homSpace x y).homSpace u v).Obj),
        cellArrowOf hC (Ψ.map (hoCat.homMk P)) = labelArrow D (appendObj ⦋0⦌ _ P) := by
  have hm : ∀ u i, marksOf (labelEdge D u) i = ![labelMark x, labelMark y] i := fun u i => by
    refine (marksOf_mapPoint _ i).trans ((congrArg (mapPoint _) (marksOf_cellEnd ⦋0⦌ u i)).trans ?_)
    fin_cases i <;> rfl
  have he : ∀ p, ∀ i, marksOf ((labelHoPoint hD (hC := hC)).obj p).point i =
      ![a.mark, b.mark] i := fun p i => by
    obtain ⟨u, rfl⟩ := hoCat.mk_bijective.2 p
    rw [labelHoPoint_obj, hm, ha, hb]
  let Ψ : hoCat ((D.obj oneLabel).homSpace x y) ⥤ (a ⟶ b) :=
    { obj p :=
        { edge := ((labelHoPoint hD (hC := hC)).obj p).point
          start_eq := (marksOf_levelMap (SimplexCategory.δ (1 : Fin 2)) _ 0).trans (he p 0)
          end_eq := (marksOf_levelMap (SimplexCategory.δ (0 : Fin 2)) _ 0).trans (he p 1) }
      map f := (labelHoPoint hD (hC := hC)).map f
      map_id _ := (labelHoPoint hD (hC := hC)).map_id _
      map_comp _ _ := (labelHoPoint hD (hC := hC)).map_comp _ _ }
  refine ⟨Ψ, ⟨fun {p q} f => ?_⟩, fun u => labelHoPoint_obj hD (hC := hC) u,
    fun P => arrow_labelHoPoint hD (hC := hC) P⟩
  obtain ⟨u, rfl⟩ := hoCat.mk_bijective.2 p
  obtain ⟨v, rfl⟩ := hoCat.mk_bijective.2 q
  obtain ⟨P, hP⟩ := exists_labelArrow_eq D f (labelHoPoint_obj hD (hC := hC) u)
    (labelHoPoint_obj hD (hC := hC) v)
  exact ⟨hoCat.homMk P,
    HoPoint.arrow_injective ((arrow_labelHoPoint hD (hC := hC) P).trans hP.symm)⟩

variable {hA : IsSymmetricMonoidalComplete (arrows D)}
  (ha : a.mark = labelMark x) (hb : b.mark = labelMark y) {f g : a ⟶ b}
  {u v : ((D.obj oneLabel).homSpace x y).Obj} (hf : f.edge = labelEdge D u)
  (hg : g.edge = labelEdge D v)
  (hfix : ∀ P Q : (((D.obj oneLabel).homSpace x y).homSpace u u).Obj,
    ∃ z : hoCat.mk P ⟶ hoCat.mk Q, ∀ (i : hoCat.mk P ≅ hoCat.mk P) (j : hoCat.mk Q ≅ hoCat.mk Q),
      i.hom ≫ z ≫ j.hom = z)
  (hswap : ∀ c : (((D.obj oneLabel).homSpace x y).homSpace u u).Obj,
    Nontrivial (hoCat.mk c ⟶ hoCat.mk (((D.obj oneLabel).homSpace x y).idHom u)) ↔
      Nontrivial (hoCat.mk (((D.obj oneLabel).homSpace x y).idHom u) ⟶ hoCat.mk c))

include hD hfix ha hb hf hswap in
/-- **Symmetry at an endomorphism.** -/
theorem hasTwoCells_swap_id_iff (p : f ⟶ f) :
    HasTwoCells hA (identityArrow_arrowSource D) (identityArrow_arrowTarget D) (𝟙 f) p ↔
      HasTwoCells hA (identityArrow_arrowSource D) (identityArrow_arrowTarget D) p (𝟙 f) := by
  obtain ⟨Ψ, hΨ, he, hm⟩ := exists_labelFunctor hD ha hb
  exact relation_swap_id_iff (isCompleteNFoldSegal_homSpace (hD.2 oneLabel) x y) Ψ
    (fun {_ _} p q =>
      HasTwoCells hA (identityArrow_arrowSource D) (identityArrow_arrowTarget D) p q)
    (hasTwoCells_conj_iff _ _)
    (fun P Q => by
      obtain ⟨z, hz⟩ := hfix P Q
      exact hasTwoCells_iff_nontrivial hD _ _ (he u) (he u) (hm P) (hm Q) z hz)
    (eqToIso (MarkedArr.ext' ((he u).trans hf.symm))) hswap p

include hD hfix ha hb hf hg in
/-- **Cyclic permutation** from that of the morphisms of classes of 2-morphisms. -/
theorem hasTwoCells_comp_id_iff_of_cyclic
    (hfix' : ∀ P Q : (((D.obj oneLabel).homSpace x y).homSpace v v).Obj,
      ∃ z : hoCat.mk P ⟶ hoCat.mk Q,
        ∀ (i : hoCat.mk P ≅ hoCat.mk P) (j : hoCat.mk Q ≅ hoCat.mk Q), i.hom ≫ z ≫ j.hom = z)
    (hcyc : ∀ (d : (((D.obj oneLabel).homSpace x y).homSpace u v).Obj)
      (e : (((D.obj oneLabel).homSpace x y).homSpace v u).Obj)
      (c : (((D.obj oneLabel).homSpace x y).homSpace u u).Obj)
      (c' : (((D.obj oneLabel).homSpace x y).homSpace v v).Obj),
      hoCat.homMk c = hoCat.homMk d ≫ hoCat.homMk e →
      hoCat.homMk c' = hoCat.homMk e ≫ hoCat.homMk d →
      (Nontrivial (hoCat.mk c ⟶ hoCat.mk (((D.obj oneLabel).homSpace x y).idHom u)) ↔
        Nontrivial (hoCat.mk c' ⟶ hoCat.mk (((D.obj oneLabel).homSpace x y).idHom v))))
    (p : f ⟶ g) (q : g ⟶ f) :
    HasTwoCells hA (identityArrow_arrowSource D) (identityArrow_arrowTarget D) (p ≫ q) (𝟙 f) ↔
      HasTwoCells hA (identityArrow_arrowSource D) (identityArrow_arrowTarget D) (q ≫ p) (𝟙 g) := by
  obtain ⟨Ψ, hΨ, he, hm⟩ := exists_labelFunctor hD ha hb
  exact relation_comp_id_iff_of_cyclic (isCompleteNFoldSegal_homSpace (hD.2 oneLabel) x y) Ψ
    (fun {_ _} p q =>
      HasTwoCells hA (identityArrow_arrowSource D) (identityArrow_arrowTarget D) p q)
    (hasTwoCells_conj_iff _ _)
    (fun P Q => by
      obtain ⟨z, hz⟩ := hfix P Q
      exact hasTwoCells_iff_nontrivial hD _ _ (he u) (he u) (hm P) (hm Q) z hz)
    (fun P Q => by
      obtain ⟨z, hz⟩ := hfix' P Q
      exact hasTwoCells_iff_nontrivial hD _ _ (he v) (he v) (hm P) (hm Q) z hz)
    (eqToIso (MarkedArr.ext' ((he u).trans hf.symm)))
    (eqToIso (MarkedArr.ext' ((he v).trans hg.symm)))
    hcyc p q

end Functor

end FusionFieldTheory.Extension
