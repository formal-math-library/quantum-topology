/-
Adjoints of all 1-morphisms from adjoints of those at the unit.
-/
import Canon.BraidedDualizability.TensExistence.Proofs.Homotopy.Gamma
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.CellsFunctor
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Induction.Iterated
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.AdjointablePart
import Canon.Lemmas.BraidedDualizability.RigidGeneration
import Canon.Lemmas.HigherCat.HoArrow

/-!
# Adjoints of all 1-morphisms from adjoints of those at the unit

In a symmetric monoidal complete 2-fold Segal space in whose homotopy category every object has a
dual, a 1-morphism is a composite of tensor products of identities with a 1-morphism out of the
unit and with one into the unit, and of equivalences. Adjointable 1-morphisms are closed under
these operations, so all 1-morphisms have adjoints as soon as those with an end at the unit have.

## Main definitions and results

* `BraidedDualizability.adjointableClasses hC`: the morphisms of the homotopy category on points
  whose 1-cells are adjointable.
* `BraidedDualizability.forall_isAdjointable_of_unitEnds`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge MonoidalCategory
open CategoryTheory.Prod HigherCat.NUpleSimplicialSpace CobordismLow.DimensionTwo.DualPart

namespace BraidedDualizability

/-- The component of the arrow under the image of an arrow is the image of that under it. -/
theorem edgeClass_map {X X' : SimplicialObject SSet.{u}} (φ : X ⟶ X') (a : HoArrow X) :
    (a.map φ).edgeClass = SSet.mapπ₀ (φ.app (op ⦋1⦌)) a.edgeClass := by
  obtain ⟨x, y, c⟩ := a
  obtain ⟨t, rfl⟩ := SSet.π₀.mk_surjective c
  simp only [HoArrow.map, HoArrow.edgeClass, SSet.mapπ₀_mk]
  exact congrArg SSet.π₀.mk (hoPullback.map_fst_app _ _ _ _ _ _ t)

/-- The component under a class of arrows, at a point of the class. -/
theorem edgeClass_arrow_eq {Z : SimplicialObject SSet.{u}} {hZ : IsSegalSpace Z}
    {p q : HoPoint hZ} {f : p ⟶ q} (k : (mapSpace Z p.point q.point) _⦋0⦌)
    (hk : SSet.π₀.mk k = (f : SSet.π₀ (mapSpace Z p.point q.point))) :
    (HoPoint.arrow f).edgeClass = SSet.π₀.mk ((hoPullback.fst _ _).app (op ⦋0⦌) k) := by
  subst hk
  exact SSet.mapπ₀_mk _ _

/-- An arrow of a space of arrows has in `X_1` an edge between the components of its ends. -/
theorem exists_edge_of_hom {Z : SimplicialObject SSet.{u}} {hZ : IsSegalSpace Z}
    {p q : HoPoint hZ} (f : p ⟶ q) :
    ∃ e, SSet.π₀.mk e = (HoPoint.arrow f).edgeClass ∧
      SSet.π₀.mk (edgeSource Z e) = SSet.π₀.mk p.point ∧
      SSet.π₀.mk (edgeTarget Z e) = SSet.π₀.mk q.point := by
  obtain ⟨k, hk⟩ := SSet.π₀.mk_surjective (f : SSet.π₀ (mapSpace Z p.point q.point))
  obtain ⟨a, P, Q, hP₀, hP₁, hQ₀, hQ₁, hkP⟩ :=
    mapSpace.exists_eq_pathPoint Z (SSet.yonedaEquiv.symm k)
  refine ⟨a, ?_, ?_, ?_⟩
  · have h : (hoPullback.fst _ _).app (op ⦋0⦌) k = a := by
      have h' := congrArg (fun t => SSet.yonedaEquiv (t ≫ hoPullback.fst _ _)) hkP
      refine (congrArg _ (Equiv.apply_symm_apply SSet.yonedaEquiv k).symm).trans ?_
      refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
      exact h'.trans ((congrArg SSet.yonedaEquiv (hoPullback.mk_fst ..)).trans
        (SSet.yonedaEquiv_const a))
    exact (congrArg SSet.π₀.mk h).symm.trans (edgeClass_arrow_eq k hk).symm
  · have e := edgeOfEndpoints P hP₀ hP₁
    rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at e
    exact SSet.π₀.sound e
  · have e := edgeOfEndpoints Q hQ₀ hQ₁
    rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at e
    exact SSet.π₀.sound e

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2} (hC : IsSymmetricMonoidalComplete C)

/-- The index of the levels of the first direction. -/
abbrev rowIndex (l : ℕ) : Fin 2 → SimplexCategory :=
  (sliceFunctor (0 : Fin 2) (zeroIndex 2)).obj ⦋l⦌

/-- The edge of the level of arrows of the first direction. -/
abbrev rowEdge : cellIndex 1 0 ⟶ rowIndex 1 :=
  edgeHom (K := rowIndex 1) (𝟙 _) (𝟙 _)

/-- The morphisms of the homotopy category on points with adjointable 1-cells. -/
def adjointableClasses : MorphismProperty (gammaLevel (hoPointsDiagram hC.1) 1) := fun _ _ f =>
  ∃ e : ((C.obj (1 : ℕ)).obj (op (rowIndex 1))) _⦋0⦌,
    SSet.π₀.mk e = (HoPoint.arrow f).edgeClass ∧
    IsAdjointable ((C.obj (1 : ℕ)).cells 1) (edgeImage (𝟙 _) rowEdge e)

variable {hC}

/-- Any 1-cell of an adjointable class is adjointable. -/
theorem adjointableClasses.of_class {p q : gammaLevel (hoPointsDiagram hC.1) 1} {f : p ⟶ q}
    (h : adjointableClasses hC f) {e : ((C.obj (1 : ℕ)).obj (op (rowIndex 1))) _⦋0⦌}
    (he : SSet.π₀.mk e = (HoPoint.arrow f).edgeClass) :
    IsAdjointable ((C.obj (1 : ℕ)).cells 1) (edgeImage (𝟙 _) rowEdge e) := by
  obtain ⟨e', he', ha⟩ := h
  exact ha.congr (π₀_edgeImage_congr _ _ (he'.trans he.symm))

variable (hC)

/-- Adjointable classes are stable under composition. -/
instance : (adjointableClasses hC).IsStableUnderComposition where
  comp_mem {p q r} f g hf hg := by
    obtain ⟨t, h₁, h₂, h₃⟩ := HoPoint.isComposite_composite (isSegalSpace_firstSlice hC.1 _)
      (f : SSet.π₀ (mapSpace _ p.point q.point)) g
    let s : ((C.obj (1 : ℕ)).obj (op (rowIndex 2))) _⦋0⦌ := (hoPullback.fst _ _).app (op ⦋0⦌) t
    let S := sliceFunctor (0 : Fin 2) (zeroIndex 2)
    let face (j : Fin 3) : ((C.obj (1 : ℕ)).obj (op (rowIndex 1))) _⦋0⦌ :=
      ((C.obj (1 : ℕ)).map (S.map (SimplexCategory.δ j)).op).app (op ⦋0⦌) s
    have side : ∀ (j : Fin 3) (a b : Fin 3) (hab : a ≤ b),
        SimplexCategory.δ j = SimplexCategory.mkOfLe a b hab →
        edgeImage (𝟙 _) rowEdge (face j) =
          edgeImage (𝟙 _) (edgeHom (K := rowIndex 2) (SimplexCategory.mkOfLe a b hab) (𝟙 _)) s := by
      intro j a b hab hj
      rw [edgeImage_map]
      refine congrArg (fun v => edgeImage (𝟙 _) v s) (hom_two_ext ?_ ?_)
      · exact (Category.id_comp _).trans hj
      · rfl
    have cls : ∀ {x y : gammaLevel (hoPointsDiagram hC.1) 1} (h : x ⟶ y) (j : Fin 3)
        (k : (mapSpace _ x.point y.point) _⦋0⦌),
        SSet.π₀.mk k = (h : SSet.π₀ (mapSpace _ x.point y.point)) →
        (hoPullback.fst _ _).app (op ⦋0⦌) k = face j →
        SSet.π₀.mk (face j) = (HoPoint.arrow h).edgeClass := fun h j k hk e =>
      (congrArg SSet.π₀.mk e).symm.trans (edgeClass_arrow_eq k hk).symm
    have a₂ := hf.of_class (cls f 2 _ h₁ (hoPullback.map_fst_app _ _ _ _ _ _ t))
    have a₀ := hg.of_class (cls g 0 _ h₂ (hoPullback.map_fst_app _ _ _ _ _ _ t))
    refine ⟨face 1, cls (f ≫ g) 1 _ h₃ (hoPullback.map_fst_app _ _ _ _ _ _ t), ?_⟩
    rw [side 1 0 2 (by decide) (by decide)]
    rw [side 2 0 1 (by decide) (by decide)] at a₂
    rw [side 0 1 2 (by decide) (by decide)] at a₀
    exact isAdjointable_edgeImage_triangle hC (𝟙 _) (by decide) (by decide) (𝟙 _) s a₂ a₀

/-- Isomorphisms have adjointable classes. -/
theorem isomorphisms_le_adjointableClasses :
    MorphismProperty.isomorphisms _ ≤ adjointableClasses hC := by
  intro p q f hf
  have : IsIso f := hf
  have hc : IsCompleteSegalSpace ((C.obj (1 : ℕ)).slice 0 (zeroIndex 2)) := by
    have h := (hC.2 (1 : ℕ)).2.2 0 (zeroIndex 2)
    rwa [show zeroAfter (0 : Fin 2) (zeroIndex 2) = zeroIndex 2 from
      funext fun j => ite_self _] at h
  obtain ⟨g, -, -, hg⟩ := @isPath_of_isIso _ (isSegalSpace_firstSlice hC.1 _) hc _ _ f this
  obtain ⟨z, hz⟩ := SSet.π₀.mk_surjective g.edgeClass
  refine ⟨((constMap ((C.obj (1 : ℕ)).slice 0 (zeroIndex 2))).app (op ⦋1⦌)).app (op ⦋0⦌) z,
    ?_, ?_⟩
  · exact (SSet.mapπ₀_mk _ _).symm.trans ((congrArg _ hz).trans
      ((edgeClass_map _ g).symm.trans (congrArg HoArrow.edgeClass hg)))
  · refine (congrArg (IsAdjointable _) (edgeImage_map _ _ _ z)).mpr ?_
    exact isAdjointable_edgeImage_const _ _ 0 (SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun _ => Subsingleton.elim (α := Fin 1) _ _))) z

/-- A morphism over `⟨2⟩` whose components have adjointable classes has an adjointable fold. -/
theorem adjointableClasses_fold {W W' : gammaLevel (hoPointsDiagram hC.1) 2} (φ : W ⟶ W')
    (h : ∀ β, adjointableClasses hC
      ((gammaPr (hoPointsDiagram hC.1) (SegalGamma.segalMorphism 2 β)).map φ)) :
    adjointableClasses hC ((gammaPr (hoPointsDiagram hC.1) gammaFold).map φ) := by
  obtain ⟨e, he⟩ := SSet.π₀.mk_surjective (HoPoint.arrow φ).edgeClass
  have image : ∀ g : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ),
      SSet.π₀.mk (((C.map g).app (op (rowIndex 1))).app (op ⦋0⦌) e) =
        (HoPoint.arrow ((gammaPr (hoPointsDiagram hC.1) g).map φ)).edgeClass := fun g =>
    ((SSet.mapπ₀_mk _ _).symm.trans (congrArg _ he)).trans
      (edgeClass_map (Functor.whiskerLeft (sliceFunctor 0 (zeroIndex 2)).op (C.map g))
        (HoPoint.arrow φ)).symm
  have eq : ∀ g : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ),
      edgeImage (𝟙 _) rowEdge (((C.map g).app (op (rowIndex 1))).app (op ⦋0⦌) e) =
        edgeImage g rowEdge e := fun g =>
    (edgeImage_gammaMap g (𝟙 _) rowEdge e).trans (by rw [Category.comp_id])
  refine ⟨_, image gammaFold, ?_⟩
  rw [eq]
  exact isAdjointable_edgeImage_of_segalMorphism hC rowEdge e
    (fun β => by rw [← eq]; exact (h β).of_class (image _)) _

/-- The tensor product of two morphisms with adjointable classes has an adjointable class. -/
theorem adjointableClasses_tensor {a a' b b' : gammaLevel (hoPointsDiagram hC.1) 1}
    {f : a ⟶ a'} {g : b ⟶ b'} (hf : adjointableClasses hC f) (hg : adjointableClasses hC g) :
    adjointableClasses hC
      ((segalDiagram_hoPointsDiagram hC.1).tensorFunctor.map (f ×ₘ g)) := by
  let hP := segalDiagram_hoPointsDiagram hC.1
  have := hP.isEquivalence_pair
  let E := (SegalDiagram.pair (hoPointsDiagram hC.1)).asEquivalence
  refine adjointableClasses_fold hC (E.inverse.map (f ×ₘ g)) fun β => ?_
  have iso := fun {x y : gammaLevel (hoPointsDiagram hC.1) 1} (i : x ≅ y) =>
    isomorphisms_le_adjointableClasses hC i.hom (.infer_property _)
  have key : E.functor.map (E.inverse.map (f ×ₘ g)) =
      E.counit.app (a, b) ≫ (f ×ₘ g) ≫ E.counitInv.app (a', b') :=
    E.fun_inv_map (a, b) (a', b') (f ×ₘ g)
  fin_cases β
  · change adjointableClasses hC (E.functor.map (E.inverse.map (f ×ₘ g))).1
    rw [key]
    exact MorphismProperty.comp_mem _ _ _
      (iso ((CategoryTheory.Prod.fst _ _).mapIso (E.counitIso.app (a, b))))
      (MorphismProperty.comp_mem _ _ _ hf
        (iso ((CategoryTheory.Prod.fst _ _).mapIso (E.counitIso.app (a', b')).symm)))
  · change adjointableClasses hC (E.functor.map (E.inverse.map (f ×ₘ g))).2
    rw [key]
    exact MorphismProperty.comp_mem _ _ _
      (iso ((CategoryTheory.Prod.snd _ _).mapIso (E.counitIso.app (a, b))))
      (MorphismProperty.comp_mem _ _ _ hg
        (iso ((CategoryTheory.Prod.snd _ _).mapIso (E.counitIso.app (a', b')).symm)))

/-- A 1-cell of a diagram of bisimplicial spaces over Segal's category has an end at the unit if
that end is, up to a path, the image of a point over `⟨0⟩`. -/
def HasUnitEnd (K : SegalGamma ⥤ SimplicialObject (SimplicialObject SSet.{u}))
    (f : levelPoint (K.obj (1 : ℕ)) 1) : Prop :=
  ∃ t : levelPoint (K.obj (0 : ℕ)) 0,
    SSet.π₀.mk (startOf f) = SSet.π₀.mk (mapPoint (K.map (SegalGamma.unitHom (1 : ℕ))) t) ∨
      SSet.π₀.mk (endOf f) = SSet.π₀.mk (mapPoint (K.map (SegalGamma.unitHom (1 : ℕ))) t)

include hC in
/-- The 1-morphisms with an end at the unit are adjointable when they have adjoints. -/
theorem isAdjointable_of_hasUnitEnd
    (h : ∀ f, HasUnitEnd (C ⋙ cellsFunctor 1 2) f → HasAdjointCells ((C.obj (1 : ℕ)).cells 1) f)
    {f : Edges C} (hf : HasUnitEnd (C ⋙ cellsFunctor 1 2) f) :
    IsAdjointable ((C.obj (1 : ℕ)).cells 1) f := by
  refine ⟨{g | HasUnitEnd (C ⋙ cellsFunctor 1 2) g}, hf, fun g hg => ?_⟩
  obtain ⟨⟨ω, hω, e⟩, ⟨ω', hω', e'⟩⟩ := h g hg
  have tri := fun {z : levelPoint ((C.obj (1 : ℕ)).cells 1) 4}
      (hz : AdmitsAdjoints.IsAdjunctionCell _ z) (i : Fin 3) =>
    IsMarked.π₀_levelMap_eq (SimplexCategory.const ⦋0⦌ ⦋2⦌ i)
      (π₀_triangleOf_eq (isSegalSpace_cells_row hC _) (isCompleteSegalSpace_cells_row hC _ _) hz)
  have vertex : ∀ (z : levelPoint ((C.obj (1 : ℕ)).cells 1) 4) (a b c : Fin 5) (i : Fin 3)
      (r : Fin 5), (SimplexCategory.const ⦋0⦌ ⦋2⦌ i ≫ SimplexCategory.mkOfLeComp a (a ⊔ b)
        (a ⊔ b ⊔ c) le_sup_left le_sup_left) = SimplexCategory.const ⦋0⦌ ⦋4⦌ r →
      levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ i) (triangleOf _ z a b c) =
        levelMap (SimplexCategory.const ⦋0⦌ ⦋4⦌ r) z :=
    fun z a b c i r hr => IsPinned.levelMap_levelMap hr z
  have sides : ∀ (z : levelPoint ((C.obj (1 : ℕ)).cells 1) 4) (a b : Fin 5), a ≤ b →
      startOf (edgeOf _ z a b) = levelMap (SimplexCategory.const ⦋0⦌ ⦋4⦌ a) z ∧
        endOf (edgeOf _ z a b) = levelMap (SimplexCategory.const ⦋0⦌ ⦋4⦌ b) z :=
    fun z a b hab => IsPinned.levelMap_edge_vertex z hab
  have v₁₃ : ∀ {z : levelPoint ((C.obj (1 : ℕ)).cells 1) 4},
      AdmitsAdjoints.IsAdjunctionCell _ z →
      SSet.π₀.mk (levelMap (SimplexCategory.const ⦋0⦌ ⦋4⦌ 1) z) =
        SSet.π₀.mk (levelMap (SimplexCategory.const ⦋0⦌ ⦋4⦌ 3) z) := fun {z} hz => by
    have := tri hz 1
    rwa [vertex z 0 1 2 1 1 (by decide), vertex z 2 3 4 1 3 (by decide)] at this
  obtain ⟨t, ht⟩ := hg
  refine ⟨⟨ω, hω, e, t, ?_⟩, ⟨ω', hω', e', t, ?_⟩⟩
  · have s := sides ω 1 2 (by decide)
    have s' := sides ω 2 3 (by decide)
    exact ht.symm.imp
      (fun he => (congrArg SSet.π₀.mk (s'.1.trans s.2.symm)).trans
        ((IsMarked.π₀_levelMap_eq _ e).trans he))
      (fun hs => ((congrArg SSet.π₀.mk s'.2).trans ((v₁₃ hω).symm.trans
        (congrArg SSet.π₀.mk s.1.symm))).trans ((IsMarked.π₀_levelMap_eq _ e).trans hs))
  · have s := sides ω' 2 3 (by decide)
    have s' := sides ω' 1 2 (by decide)
    exact ht.symm.imp
      (fun he => ((congrArg SSet.π₀.mk s'.1).trans ((v₁₃ hω').trans
        (congrArg SSet.π₀.mk s.2.symm))).trans ((IsMarked.π₀_levelMap_eq _ e').trans he))
      (fun hs => (congrArg SSet.π₀.mk (s'.2.trans s.1.symm)).trans
        ((IsMarked.π₀_levelMap_eq _ e').trans hs))

/-- **Adjoints from the unit.** If every object has a dual in the homotopy category and every
1-morphism with an end at the unit has both adjoints, every 1-morphism is adjointable. -/
theorem forall_isAdjointable_of_unitEnds
    (dual : letI := (segalDiagram_hoPointsDiagram hC.1).monoidalCategory
      ∀ x : gammaLevel (hoPointsDiagram hC.1) 1, ∃ y, Nonempty (ExactPairing x y))
    (h : ∀ f, HasUnitEnd (C ⋙ cellsFunctor 1 2) f → HasAdjointCells ((C.obj (1 : ℕ)).cells 1) f)
    (f : Edges C) :
    IsAdjointable ((C.obj (1 : ℕ)).cells 1) f := by
  let hP := segalDiagram_hoPointsDiagram hC.1
  let := hP.monoidalCategory
  let z₀ : gammaLevel (hoPointsDiagram hC.1) 0 := hP.lift Fin.elim0
  let w₀ : cellIndex 0 0 ⟶ rowIndex 0 := fun j => match j with
    | ⟨0, _⟩ => 𝟙 _
    | ⟨1, _⟩ => 𝟙 _
  let v (i : Fin 2) := (sliceFunctor (0 : Fin 2) (zeroIndex 2)).map
    (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)
  -- the ends of the 1-cell of an edge
  have ends : ∀ (e : ((C.obj (1 : ℕ)).obj (op (rowIndex 1))) _⦋0⦌) (i : Fin 2),
      levelMap (W := (C.obj (1 : ℕ)).cells 1) (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)
          (edgeImage (𝟙 _) rowEdge e) =
        ((C.obj (1 : ℕ)).map w₀.op).app (op ⦋0⦌)
          (((C.obj (1 : ℕ)).map (v i).op).app (op ⦋0⦌) e) := by
    intro e i
    rw [edgeImage_id]
    refine (HigherCat.Bridge.map_app_map_app _ _ _ _).trans ((congrArg (fun u =>
      ((C.obj (1 : ℕ)).map (Quiver.Hom.op u)).app (op ⦋0⦌) e) (hom_two_ext ?_ ?_)).trans
        (map_app_map_app _ _ _ _).symm)
    · exact (Category.comp_id (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)).trans
        (Category.id_comp (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)).symm
    · rfl
  have unit : ∀ {p q : gammaLevel (hoPointsDiagram hC.1) 1} (φ : p ⟶ q),
      p = 𝟙_ _ ∨ q = 𝟙_ _ → adjointableClasses hC φ := by
    intro p q φ hpq
    obtain ⟨e, he, hs, ht⟩ := exists_edge_of_hom φ
    refine ⟨e, he, isAdjointable_of_hasUnitEnd hC h
      ⟨((C.obj (0 : ℕ)).map w₀.op).app (op ⦋0⦌) z₀.point, ?_⟩⟩
    have hu : ((C.obj (1 : ℕ)).map w₀.op).app (op ⦋0⦌)
          (𝟙_ (gammaLevel (hoPointsDiagram hC.1) 1)).point =
        mapPoint ((C ⋙ cellsFunctor 1 2).map (SegalGamma.unitHom (1 : ℕ)))
          (((C.obj (0 : ℕ)).map w₀.op).app (op ⦋0⦌) z₀.point) := by
      rw [show SegalGamma.unitHom (1 : ℕ) = gammaFromZero from SegalGamma.hom_ext (by decide)]
      exact (congrArg (fun t => t.app (op ⦋0⦌) z₀.point)
        ((C.map gammaFromZero).naturality w₀.op)).symm
    rw [← hu]
    refine hpq.imp (fun hp => ?_) fun hq => ?_
    · subst hp
      refine (congrArg SSet.π₀.mk ((congrArg (fun θ => levelMap θ _)
        (show SimplexCategory.δ (1 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 by decide)).trans
          (ends e 0))).trans ?_
      exact π₀_mk_app_eq _ hs
    · subst hq
      refine (congrArg SSet.π₀.mk ((congrArg (fun θ => levelMap θ _)
        (show SimplexCategory.δ (0 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 by decide)).trans
          (ends e 1))).trans ?_
      exact π₀_mk_app_eq _ ht
  have top : adjointableClasses hC = ⊤ :=
    morphismProperty_eq_top_of_unitEnds _ (isomorphisms_le_adjointableClasses hC)
      (fun X _ _ φ hφ => adjointableClasses_tensor hC
        (isomorphisms_le_adjointableClasses hC (𝟙 X) (.infer_property _)) hφ)
      (fun φ X hφ => adjointableClasses_tensor hC hφ
        (isomorphisms_le_adjointableClasses hC (𝟙 X) (.infer_property _)))
      (fun φ => unit φ (.inl rfl)) (fun φ => unit φ (.inr rfl)) dual
  let w : rowIndex 1 ⟶ cellIndex 1 0 := fun j => match j with
    | ⟨0, _⟩ => 𝟙 _
    | ⟨1, _⟩ => 𝟙 _
  let e : ((C.obj (1 : ℕ)).obj (op (rowIndex 1))) _⦋0⦌ :=
    ((C.obj (1 : ℕ)).map w.op).app (op ⦋0⦌) f
  let φ : (⟨edgeSource _ e⟩ : gammaLevel (hoPointsDiagram hC.1) 1) ⟶ ⟨edgeTarget _ e⟩ :=
    SSet.π₀.mk (mapSpace.ofEdge ((C.obj (1 : ℕ)).slice 0 (zeroIndex 2)) e)
  have ha := adjointableClasses.of_class (top ▸ trivial : adjointableClasses hC φ)
    (HoArrow.edgeClass_ofEdge (X := (C.obj (1 : ℕ)).slice 0 (zeroIndex 2)) e).symm
  have hw : rowEdge ≫ w = 𝟙 _ :=
    hom_two_ext (Category.id_comp (𝟙 ⦋1⦌)) (Category.id_comp (𝟙 ⦋0⦌))
  have he : edgeImage (𝟙 _) rowEdge e = f :=
    (edgeImage_map _ _ w f).trans (((congrArg (fun v => edgeImage (𝟙 _) v f) hw).trans
      (edgeImage_id _ f)).trans (congrArg (fun t => t.app (op ⦋0⦌) f) ((C.obj (1 : ℕ)).map_id _)))
  rwa [he] at ha

end BraidedDualizability
