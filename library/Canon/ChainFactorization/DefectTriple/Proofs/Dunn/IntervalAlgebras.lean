/-
Unions of intervals and families of algebra colours.
-/
import Canon.ChainFactorization.DefectTriple.Proofs.Assembly
import Canon.FactorizationHomology.IteratedAlgebra
import Canon.HomologyTheories.Proofs.Model.CoherentNerveFullyFaithful
import Canon.Lemmas.FactorizationHomology.ChiralInvariant
import Canon.Lemmas.FieldTheoryResults.DefectTriple.AlgebraCubes
import Canon.Lemmas.FieldTheoryResults.DefectTriple.GridCubes
import Canon.Lemmas.FieldTheoryResults.DefectTriple.IntervalColours

/-!
# Unions of intervals and families of algebra colours

Reading the order of the intervals gives a symmetric monoidal map from the families of unions of
intervals to the families of algebra colours.  Laying out the colours as intervals gives one in
the other direction which is a section of it up to natural equivalence, and on grids the first
map gives the cells as algebra colours: associative algebras are algebras over little intervals
(Lurie, *Higher algebra*, Example 5.1.0.7).

## Main results

* `FieldTheoryResults.DefectTriple.exists_intervalsAlgebraFamilies`: the two maps.
-/

open CategoryTheory Simplicial Opposite SSet MonoidalCategory FactorizationHomology InfinityCat
open ChainFactorization InfinityCat.OperadicNerve

noncomputable section

namespace FieldTheoryResults.DefectTriple

open HalfIntervals

/-- A morphism of families without half open intervals is the one of its unions. -/
theorem plainFamilies_forget {B B' : CubeObj.Families 1}
    (F : plainFamilies.obj B ⟶ plainFamilies.obj B') :
    plainFamilies.map ((forgetFamilies 0).map F) = F := by
  refine Subtype.ext (funext fun i => ?_)
  change componentMap (HalfCubes.plain 0) (componentMap (HalfCubes.forget 0) (F.1 i)) = F.1 i
  rcases F.1 i with u | ⟨j, f⟩ <;> rfl

/-- A morphism of families without half open intervals, renamed. -/
theorem eq_conj_plainFamilies_forget {A A' : HalfIntervals.Families} {B B' : CubeObj.Families 1}
    (hA : A = plainFamilies.obj B) (hA' : A' = plainFamilies.obj B') (F : A ⟶ A')
    (h : A = plainFamilies.obj ((forgetFamilies 0).obj A))
    (h' : plainFamilies.obj ((forgetFamilies 0).obj A') = A') :
    F = eqToHom h ≫ plainFamilies.map ((forgetFamilies 0).map F) ≫ eqToHom h' := by
  subst hA hA'
  refine (plainFamilies_forget F).symm.trans ?_
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- Two ways to rename a morphism are equal. -/
theorem eqToHom_conj_comp {C : Type*} [Category C] {a a' x y y' y'' : C} (P : x ⟶ y)
    (h₁ : a = x) (h₂ : y = y') (h₃ : y' = y'') (h₄ : a = a') (h₅ : a' = x) (h₆ : y = y'') :
    (eqToHom h₁ ≫ P ≫ eqToHom h₂) ≫ eqToHom h₃ = eqToHom h₄ ≫ eqToHom h₅ ≫ P ≫ eqToHom h₆ := by
  subst h₁ h₂ h₃ h₄
  simp

/-- Functors with one value give one map from the operadic nerve. -/
theorem toNerve_congr {D : Type 1} [Category.{0} D] {G G' : CubeObj.Families 1 ⥤ D}
    {hG : CoherentNerve.IsConstantOnEdges G} {hG' : CoherentNerve.IsConstantOnEdges G'}
    (h : G = G') : toNerve hG = toNerve hG' := by
  subst h
  rfl

/-- The operation of a renaming keeps the indices. -/
theorem index_operation_eqToHom {X Y : AlgebraColours} (h : intervals X.obj = intervals Y.obj)
    (hc : FinPtd.of.{1} X.obj.card = FinPtd.of Y.obj.card) :
    (algebraInclusion ⋙ ModuleFamily.indexFunctor).map (operation (eqToHom h)) = eqToHom hc := by
  refine (represents_operation _).1.symm.trans ?_
  exact (eqToHom_map (Fam.indexFunctor (HalfCubes.points 0) HalfCubes.continuous_comp) h).trans rfl

/-- The operation of a renaming, as an isomorphism. -/
def operationIso {X Y : AlgebraColours} (h : intervals X.obj = intervals Y.obj) : X ≅ Y where
  hom := operation (eqToHom h)
  inv := operation (eqToHom h.symm)
  hom_inv_id := by
    rw [← operation_comp, eqToHom_trans, eqToHom_refl, operation_id]
  inv_hom_id := by
    rw [← operation_comp, eqToHom_trans, eqToHom_refl, operation_id]

/-- Classes of morphisms of intervals as operations. -/
def classColours : Classes ⥤ AlgebraColours :=
  CategoryTheory.Quotient.lift orderRel (forgetFamilies 0 ⋙ readColours) fun X Y F G h => by
    obtain ⟨γ, h₀, h₁⟩ := exists_path h
    have hc : Continuous fun t => (forgetFamilies 0).map (γ t) :=
      (continuous_familyFunctor_map HalfCubes.keepsDisjoint_forget
        HalfCubes.continuous_forget_map X Y).comp γ.continuous
    have := readColours_map_eq_of_path ⟨_, hc⟩ (0 : unitInterval) 1
    rw [← h₀, ← h₁]
    exact this

/-- The classes of operations read as the operations. -/
def classColoursIso : algebraInclusion ⋙ intervalClasses ⋙ classColours ≅ 𝟭 AlgebraColours :=
  NatIso.ofComponents
    (fun X => operationIso ((intervals_coloursOf _).trans (intervals_eq_plain X).symm))
    fun {X Y} f => by
      have hf : f = operation (slots f.hom) := (operation_eq (represents_slots f.hom)).symm
      have hU : slots f.hom = eqToHom (intervals_eq_plain X) ≫
          plainFamilies.map ((forgetFamilies 0).map (slots f.hom)) ≫
          eqToHom (intervals_eq_plain Y).symm :=
        eq_conj_plainFamilies_forget (intervals_eq_plain X) (intervals_eq_plain Y) _ _ _
      change readColours.map ((forgetFamilies 0).map (slots f.hom)) ≫
        operation (eqToHom _) = operation (eqToHom _) ≫ f
      conv_rhs => rw [hf, ← operation_comp, hU]
      exact (operation_comp _ _).symm.trans
        (congrArg operation (eqToHom_conj_comp _ _ _ _ _ _ _))

/-! ### Grids -/

/-- A grid as a family of intervals. -/
def gridUnions : CubeGrid.{1} 1 ⥤ CubeObj.Families 1 where
  obj g := cubesOf fun _ : Fin (DeltaN.numCells g.shape) => ULift.up 1
  map γ := CubeObj.ofRectHom
    ⟨(CubeGrid.toCubes 1).map γ, CubeGrid.isRectilinear_cubesMap γ⟩
  map_id g := by
    refine (CubeObj.homHomeomorph _ _).injective ((Homeomorph.apply_symm_apply _ _).trans ?_)
    exact Subtype.ext ((CubeGrid.toCubes 1).map_id g)
  map_comp γ γ' := by
    refine (CubeObj.homHomeomorph _ _).injective ((Homeomorph.apply_symm_apply _ _).trans
      (Eq.trans ?_ (CubeObj.toRectHom_comp _ _).symm))
    refine Eq.trans ?_ (congrArg₂ (· ≫ ·)
      ((CubeObj.homHomeomorph _ _).apply_symm_apply _).symm
      ((CubeObj.homHomeomorph _ _).apply_symm_apply _).symm)
    exact Subtype.ext ((CubeGrid.toCubes 1).map_comp γ γ')

/-- The members of the intervals of a grid are single intervals. -/
theorem gridUnions_member_eq (g : CubeGrid.{1} 1) :
    ((forgetFamilies 0).obj (gridFamilies.obj g)).2 = (gridUnions.obj g).2 :=
  funext fun z => ULift.ext _ _ (card_gridFamilies g z)

/-- The unions of a grid are those of its intervals. -/
theorem gridUnions_obj_eq (g : CubeGrid.{1} 1) :
    (forgetFamilies 0).obj (gridFamilies.obj g) = gridUnions.obj g :=
  congrArg cubesOf (gridUnions_member_eq g)

/-- **The unions of a morphism of grids are those of its intervals.** -/
theorem gridUnions_map_eq {g g' : CubeGrid.{1} 1} (γ : g ⟶ g') :
    gridUnions.map γ = eqToHom (gridUnions_obj_eq g).symm ≫
      (forgetFamilies 0).map (gridFamilies.map γ) ≫ eqToHom (gridUnions_obj_eq g') := by
  refine Subtype.ext (funext fun (z : Fin (DeltaN.numCells g.shape)) => ?_)
  refine Eq.trans ?_ (component_conj (gridUnions_member_eq g) (gridUnions_member_eq g')
    ((forgetFamilies 0).map (gridFamilies.map γ)) z).symm
  have hidx : Fam.Hom.index (gridHom γ) = Grid.cells.map γ := (represents_gridHom γ).1
  rcases hF : (gridHom γ).1 z with u | ⟨j, f⟩
  · have hc : Grid.cells.map γ z = none :=
      (congrFun hidx _).symm.trans (Fam.Hom.index_of_eq_inl _ hF)
    refine Eq.trans ?_ (congrArg (fun c => renameComponent (gridUnions_member_eq g)
      (gridUnions_member_eq g') (componentMap (HalfCubes.forget 0) c)) hF).symm
    have hs : ((CubeGrid.toCubes 1).map γ).1 z = Sum.inl PUnit.unit :=
      congrArg (fun o => FrFam.Slot.ofOption (Y := CubeGrid.cubes g') o
        fun i' => some (CubeGrid.boxEmb g g' z i')) hc
    exact (congrArg CubeObj.ofSlot (Subtype.ext hs :
      (⟨_, CubeGrid.isRectilinear_cubesMap γ z⟩ : {s : FrFam.Slot _ _ // s.IsRect}) =
        ⟨Sum.inl PUnit.unit, trivial⟩)).trans rfl
  · have hc : Grid.cells.map γ z = some j :=
      (congrFun hidx _).symm.trans (Fam.Hom.index_of_eq_inr _ hF)
    refine Eq.trans ?_ (congrArg (fun c => renameComponent (gridUnions_member_eq g)
      (gridUnions_member_eq g') (componentMap (HalfCubes.forget 0) c)) hF).symm
    have hs : ((CubeGrid.toCubes 1).map γ).1 z = Sum.inr ⟨j, CubeGrid.boxEmb g g' z j⟩ :=
      (congrArg (fun o => FrFam.Slot.ofOption (Y := CubeGrid.cubes g') o
        fun i' => some (CubeGrid.boxEmb g g' z i')) hc).trans rfl
    refine (congrArg CubeObj.ofSlot (Subtype.ext hs :
      (⟨_, CubeGrid.isRectilinear_cubesMap γ z⟩ : {s : FrFam.Slot _ _ // s.IsRect}) =
        ⟨Sum.inr ⟨j, CubeGrid.boxEmb g g' z j⟩, Emb1.isRect_ofRect _⟩)).trans ?_
    refine congrArg (fun e => (Sum.inr ⟨j, e⟩ :
      Fam.Component (gridUnions.obj g) (gridUnions.obj g') z)) (Subtype.ext ?_)
    refine Emb1.eq_of_isRect_of_map_eq (Emb1.isRect_ofRect _) (Subtype.property _)
      (ContinuousMap.ext fun p => ?_)
    obtain ⟨c, y⟩ := p
    refine Eq.trans ?_ (map_conj _ _ _ _).symm
    let c' := Fin.cast (congrArg ULift.down (congrFun (gridUnions_member_eq g).symm z)) c
    have hm : ((HalfCubes.forget 0).map f).1.map (c', y) =
        (HalfCubes.target f c', (gridRel g g' z j).apply y) := by
      refine (HalfCubes.map_points f c' y).trans (Prod.ext rfl ?_)
      exact congrArg (fun ρ : RectMap 1 => ρ.apply y)
        ((pointTarget_of_eq hF c').2.symm.trans (pointPart_gridHom γ (pointTarget_of_eq hF c').1))
    refine Eq.trans ?_ (congrArg (fun r => (Fin.cast (congrArg ULift.down
      (congrFun (gridUnions_member_eq g') j)) r.1, r.2)) hm).symm
    exact Prod.ext (Subsingleton.elim (α := Fin 1) _ _) rfl

/-- The unions of grids as algebra colours are the cells. -/
def gridColoursIso :
    gridUnions ⋙ readColours ≅ hasNoModulePoint.lift gridModulesFunctor.{1} fun _ => rfl :=
  NatIso.ofComponents
    (fun g => operationIso ((intervals_coloursOf _).trans
      ((congrArg plainFamilies.obj (gridUnions_obj_eq g)).symm.trans
        (intervals_eq_plain
          ((hasNoModulePoint.lift gridModulesFunctor.{1} fun _ => rfl).obj g)).symm)))
    fun {g g'} γ => by
      let L := hasNoModulePoint.lift gridModulesFunctor.{1} fun _ => rfl
      have hf : L.map γ = operation (gridHom γ) :=
        (operation_eq (represents_gridHom γ)).symm
      have hU : gridHom γ = eqToHom (intervals_eq_plain (L.obj g)) ≫
          plainFamilies.map ((forgetFamilies 0).map (gridFamilies.map γ)) ≫
          eqToHom (intervals_eq_plain (L.obj g')).symm :=
        eq_conj_plainFamilies_forget (intervals_eq_plain (L.obj g))
          (intervals_eq_plain (L.obj g')) _ _ _
      change readColours.map (gridUnions.map γ) ≫ operation (eqToHom _) =
        operation (eqToHom _) ≫ L.map γ
      rw [hf]
      refine (operation_comp _ _).symm.trans (Eq.trans (congrArg operation ?_) (operation_comp _ _))
      rw [gridUnions_map_eq, hU]
      simp only [Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans_assoc]
      simp only [eqToHom_trans]
      exact eqToHom_conj_comp _ _ _ _ _ _ _

/-- The map of grids to families of unions of cubes is that of their unions of intervals. -/
theorem toCubeFamilies_eq_gridUnions :
    CubeGrid.toCubeFamilies.{1} 1 =
      nerveMap gridUnions ≫ CoherentNerve.ofNerve (CubeObj.Families 1) ≫ (cubesAsNerve 1).inv := by
  have hF : gridUnions ⋙ CoherentNerve.underlying (CubeObj.functor 1) ⋙
      CoherentNerve.underlying RectFam.functor = CubeGrid.toCubes.{1} 1 :=
    CategoryTheory.Functor.hext (fun _ => rfl) fun g g' γ => heq_of_eq
      ((congrArg (CoherentNerve.underlying RectFam.functor).map
        (CubeObj.underlying_functor_map _)).trans ((RectFam.underlying_functor_map _).trans
          (congrArg Subtype.val ((CubeObj.homHomeomorph _ _).apply_symm_apply _))))
  rw [← cancel_mono (cubeFamilies.{1} 1).ι]
  change nerveMap (CubeGrid.toCubes 1) ≫ FrOp.ofNerve 1 = nerveMap gridUnions ≫
    CoherentNerve.ofNerve (CubeObj.Families 1) ≫ CoherentNerve.mapOfEnriched (CubeObj.functor 1) ≫
      CoherentNerve.mapOfEnriched RectFam.functor
  rw [← Category.assoc (CoherentNerve.ofNerve _), HomologyTheories.ofNerve_comp_mapOfEnriched,
    Category.assoc, HomologyTheories.ofNerve_comp_mapOfEnriched, ← hF]
  rfl

/-- Chains of unions of intervals read as chains of colours. -/
theorem ofNerve_comp_toNerve_readColours :
    CoherentNerve.ofNerve (CubeObj.Families 1) ≫ toNerve isConstantOnEdges_readColours =
      nerveMap readColours := by
  ext d x
  exact CoherentNerve.toNerveApp_ofOrderFunctor isConstantOnEdges_readColours _ x

/-- Reading unions of intervals after forgetting the half open ones is reading the classes. -/
theorem operadicNerveMap_forget_comp_toNerve :
    operadicNerveMap HalfCubes.keepsDisjoint_forget
        (HalfCubes.continuous_forget_map (d := 0)) ≫ toNerve isConstantOnEdges_readColours =
      toClasses ≫ nerveMap classColours := by
  have h : CoherentNerve.IsConstantOnEdges (classOf ⋙ classColours) := fun X Y e =>
    congrArg classColours.map (isConstantOnEdges_classOf e)
  ext d S
  refine (HomologyTheories.toNerveApp_comp_enriched (familyEnrichedFunctor
    HalfCubes.keepsDisjoint_forget (HalfCubes.continuous_forget_map (d := 0))) h
      isConstantOnEdges_readColours ?_ _ S).trans rfl
  exact CategoryTheory.Functor.hext (fun _ => rfl) fun X Y F => heq_of_eq
    (congrArg readColours.map (underlying_familyEnrichedFunctor_map _ _ F))

/-- **Unions of intervals and families of algebra colours**: reading is symmetric monoidal, has a
symmetric monoidal section up to natural equivalence over the pointed finite sets, and takes
grids to their cells. -/
theorem exists_intervalsAlgebraFamilies :
    ∃ (π : (cubeFamilies.{1} 1 : SSet.{1}) ⟶ nerve hasNoModulePoint.{1}.FullSubcategory)
      (σ : nerve hasNoModulePoint.{1}.FullSubcategory ⟶ (cubeFamilies.{1} 1 : SSet.{1})),
      IsSymMonFunctor (cubeFamilies.proj.{1} 1) algebraEnvelope π ∧
      IsSymMonFunctor algebraEnvelope (cubeFamilies.proj.{1} 1) σ ∧
      AreNaturallyEquivalentOver algebraEnvelope (σ ≫ π) (𝟙 _) ∧
      AreNaturallyEquivalentOver algebraEnvelope (CubeGrid.toCubeFamilies 1 ≫ π)
        gridAlgebraModules := by
  obtain ⟨Λ, hΛ, hΛp⟩ := exists_moduleIntervals
  let π : (cubeFamilies.{1} 1 : SSet.{1}) ⟶ nerve hasNoModulePoint.{1}.FullSubcategory :=
    (cubesAsNerve 1).hom ≫ toNerve isConstantOnEdges_readColours
  let σ₀ : nerve hasNoModulePoint.{1}.FullSubcategory ⟶
      OperadicNerve (CubeObj.points 1) (CubeObj.continuous_comp (n := 1)) :=
    nerveMap algebraInclusion ≫ Λ ≫
      operadicNerveMap HalfCubes.keepsDisjoint_forget (HalfCubes.continuous_forget_map (d := 0))
  have hπ₀ : toNerve isConstantOnEdges_readColours ≫ algebraEnvelope =
      proj (CubeObj.points 1) (CubeObj.continuous_comp (n := 1)) := by
    have h : CoherentNerve.IsConstantOnEdges
        (readColours ⋙ algebraInclusion ⋙ ModuleFamily.indexFunctor) := fun X Y e =>
      congrArg (algebraInclusion ⋙ ModuleFamily.indexFunctor).map
        (isConstantOnEdges_readColours e)
    refine Eq.trans (b := toNerve h) (by ext d S; rfl)
      ((toNerve_congr readColours_index).trans toNerve_indexFunctor)
  have hinv : (cubesAsNerve 1).inv ≫ cubeFamilies.proj.{1} 1 =
      proj (CubeObj.points 1) (CubeObj.continuous_comp (n := 1)) :=
    (isPullback_cubesAsNerve_inv 1).w.trans (Category.comp_id _)
  have hhom := (cubesAsNerve 1).hom_comp
  have hsym := isSymMonFunctor_iso_over (cubesAsNerve 1).toIso hhom
  have hsym' := isSymMonFunctor_iso_over (cubesAsNerve 1).symm
    (q := cubeFamilies.proj.{1} 1) hinv
  refine ⟨π, σ₀ ≫ (cubesAsNerve 1).inv, ⟨?_, fun e he => ?_⟩, ⟨?_, fun e he => ?_⟩, ?_, ?_⟩
  · exact (Category.assoc _ _ _).trans ((congrArg _ hπ₀).trans hhom)
  · obtain ⟨B, B', F, hF⟩ := exists_edge_eq ((cubesAsNerve 1).hom.app (op ⦋1⦌) e)
    have hF' := hsym.2 e he
    rw [hF] at hF'
    change IsCoCartesianEdge _ ((toNerve isConstantOnEdges_readColours).app _
      ((cubesAsNerve 1).hom.app (op ⦋1⦌) e))
    rw [hF, toNerve_app_edge]
    exact isCoCartesianEdge_readColours F ((isCoCartesianEdge_edge_iff_existsUnique F).1 hF')
  · have h₁ : (cubesAsNerve 1).inv ≫ cubeFamilies.proj.{1} 1 = proj _ _ := hsym'.1
    simp only [σ₀, Category.assoc, h₁, operadicNerveMap_comp_proj]
    exact (congrArg _ hΛp).trans nerveMap_algebraInclusion_comp
  · refine hsym'.2 _ ?_
    obtain ⟨X, Y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
    obtain ⟨F, hF, hFf⟩ := exists_edge_of_lift hΛ f.hom
    change IsCoCartesianEdge _ ((operadicNerveMap _ _).app _
      (Λ.app _ ((nerveMap algebraInclusion).app _ (ComposableArrows.mk₁ f))))
    rw [CategoryTheory.nerveMap_app_mk₁]
    refine (congrArg (IsCoCartesianEdge (proj (CubeObj.points 1)
      (CubeObj.continuous_comp (n := 1)))) ((congrArg ((operadicNerveMap
        HalfCubes.keepsDisjoint_forget (HalfCubes.continuous_forget_map (d := 0))).app (op ⦋1⦌))
          hF).trans (operadicNerveMap_app_edge _ _ F))).mpr
      (isCoCartesianEdge_edge_of_existsUnique _ fun q => ?_)
    have hu := existsUnique_pointTarget f.hom ((isCoCartesianEdge_algebraEnvelope_iff f).1 he)
      hFf.2.1
    have ht : ∀ p, cubeTarget ((forgetFamilies 0).map F) p = pointTarget F p := fun ⟨i, c⟩ => by
      change Sum.elim _ _ (componentMap (HalfCubes.forget 0) (F.1 i)) = Sum.elim _ _ (F.1 i)
      rcases F.1 i with u | ⟨j, g⟩ <;> rfl
    obtain ⟨p, hp, hpu⟩ := hu q
    exact ⟨p, (ht p).trans hp, fun p' hp' => hpu p' ((ht p').symm.trans hp')⟩
  · have he : (σ₀ ≫ (cubesAsNerve 1).inv) ≫ π =
        nerveMap (algebraInclusion ⋙ intervalClasses ⋙ classColours) := by
      simp only [π, σ₀, Category.assoc, Iso.inv_hom_id_assoc, operadicNerveMap_forget_comp_toNerve]
      rw [reassoc_of% hΛ]
      rfl
    rw [he]
    exact areNaturallyEquivalentOver_nerveMap_of_natIso
      (algebraInclusion ⋙ ModuleFamily.indexFunctor) classColoursIso
      fun X => ⟨rfl, index_operation_eqToHom
        ((intervals_coloursOf _).trans (intervals_eq_plain X).symm) rfl⟩
  · have he : CubeGrid.toCubeFamilies.{1} 1 ≫ π = nerveMap (gridUnions ⋙ readColours) := by
      rw [toCubeFamilies_eq_gridUnions]
      refine (Category.assoc _ _ _).trans ?_
      exact congrArg (nerveMap gridUnions ≫ ·) ((Category.assoc _ _ _).trans
        ((congrArg (CoherentNerve.ofNerve (CubeObj.Families 1) ≫ ·)
          (Iso.inv_hom_id_assoc _ _)).trans ofNerve_comp_toNerve_readColours))
    rw [he]
    exact areNaturallyEquivalentOver_nerveMap_of_natIso
      (algebraInclusion ⋙ ModuleFamily.indexFunctor) gridColoursIso
      fun g => ⟨rfl, index_operation_eqToHom ((intervals_coloursOf _).trans
        ((congrArg plainFamilies.obj (gridUnions_obj_eq g)).symm.trans
          (intervals_eq_plain ((hasNoModulePoint.lift gridModulesFunctor.{1} fun _ => rfl).obj g)
            ).symm)) rfl⟩

end FieldTheoryResults.DefectTriple

end
