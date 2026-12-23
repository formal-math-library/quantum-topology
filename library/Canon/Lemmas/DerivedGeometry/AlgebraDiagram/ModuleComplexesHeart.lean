import Canon.Lemmas.DerivedGeometry.AlgebraDiagram.ModuleComplexes
import Canon.Lemmas.DerivedGeometry.DGModule.HeartEquivalence
import Canon.Lemmas.DerivedGeometry.DGModule.HomologyMap
import Canon.Lemmas.InfinityCat.CoherentNerveDiscrete
import Canon.Lemmas.InfinityCat.CoreflectionRestrictionAdjoint
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.EquivalenceFullyFaithful
import Canon.Lemmas.Quasicategory.NerveArrows

/-!
# Modules over a field are the discrete connective complexes

On the heart of the modules over an algebra `H₀` is an equivalence to the nerve of the category
of modules over `H₀`.  Over a field `H₀` of the complex of a module is that module, so the
complexes of modules are an equivalence onto the discrete connective complexes.

## Main results

* `DerivedGeometry.isEquivalence_heart_moduleHomology`
* `DerivedGeometry.exists_isEquivalence_discreteComplexes`
* `DerivedGeometry.isFullyFaithful_moduleComplexes`
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory InfinityCat
open DerivedGeometry.DGModule (levelHom homologyMap homCycles cycleHomologyMap)

namespace DerivedGeometry

section Heart

/-- The value of a composite, from the value of the first map. -/
theorem comp_app_of_app_eq {X Y Z : SSet.{u}} (a : X ⟶ Y) (b : Y ⟶ Z) {d : SimplexCategoryᵒᵖ}
    {x : X.obj d} {y : Y.obj d} (h : a.app d x = y) : (a ≫ b).app d x = b.app d y := by
  subst h
  rfl

/-- Maps which agree on edges agree on vertices. -/
theorem app_zero_eq_of_app_one_eq {X Y : SSet.{u}} (f g : X ⟶ Y)
    (h : ∀ e : X _⦋1⦌, f.app _ e = g.app _ e) (v : X _⦋0⦌) : f.app _ v = g.app _ v := by
  have hv : X.map (SimplexCategory.δ (1 : Fin 2)).op
      (X.map (SimplexCategory.σ (0 : Fin 1)).op v) = v := by
    rw [← Functor.map_comp_apply, ← op_comp, show SimplexCategory.δ (1 : Fin 2) ≫
      SimplexCategory.σ (0 : Fin 1) = 𝟙 _ from SimplexCategory.isTerminalZero.hom_ext _ _,
      op_id, CategoryTheory.Functor.map_id_apply]
  rw [← hv]
  exact ((NatTrans.naturality_apply f _ _).trans (congrArg _ (h _))).trans
    (NatTrans.naturality_apply g _ _).symm

variable {k : Type u} [CommRing k] [Algebra ℚ k]
  (R : {R : CommDGAlgCat.{u} k // IsSemifree R})

/-- On the heart, `H₀` is an equivalence. -/
theorem isEquivalence_heart_moduleHomology :
    IsEquivalence ((InfinityCat.fullSubcomplex (moduleCategory R) (heartObjects R)).ι ≫
      moduleHomology R) := by
  have hA := IsSemifree.deg_eq_bot R.2
  have hM : ∀ M : (heartModules R).Obj, ∀ m < 0, M.1.toDGModule.HomologyVanishes m :=
    fun M m hm => M.2 m hm.ne
  have hN : ∀ N : (heartModules R).Obj, ∀ m, 0 < m → N.1.toDGModule.HomologyVanishes m :=
    fun N m hm => N.2 m hm.ne'
  have : ∀ M N : (heartModules R).Obj, SSet.KanComplex (sHom M N) := kanComplex_heartModules R
  have : (heartHomology R).EssSurj := ⟨fun V => by
    obtain ⟨M, hvan, ⟨e⟩⟩ := exists_semifree_of_zeroHomologyModule hA V
    exact ⟨(⟨M, hvan⟩ : HeartModule R), ⟨e.toModuleIso⟩⟩⟩
  have := isIso_toHeart R
  have : SSet.Quasicategory (SimplicialNerve (heartModules R).Obj) :=
    CoherentNerve.quasicategory_simplicialNerve
  refine IsEquivalence.of_comp_left (isEquivalence_of_isIso (toHeart R)) ?_
  refine CoherentNerve.isEquivalence_of_toNerveApp (isConstantOnEdges_heartHomology R)
    (fun M N φ => ?_) (fun M N f g h => ?_) (fun M N n β => ?_) fun d S => ?_
  · obtain ⟨c, hc⟩ := (SemifreeModule.homologyZeroMap_bijective hA (hM M) (hN N)).2 φ.hom
    obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective c
    refine ⟨⟨moduleHom (homOfCycle c), trivial⟩, ModuleCat.hom_ext ?_⟩
    refine (congrArg (homologyMap (R := R.1)) (strictHom_eq (g := homOfCycle c) ?_)).trans hc
    exact (congrArg toMapSimplex (CoherentNerve.constSimplex_zero _).symm).trans
      (toMapSimplex_constSimplex_moduleHom _)
  · obtain ⟨E, hE₁, hE₀⟩ := DGModule.exists_edge hA (hM M) (hN N)
      (f := strictHom (homEquiv' _ _ f.1)) (g := strictHom (homEquiv' _ _ g.1))
      (congrArg ModuleCat.Hom.hom h)
    exact exists_heart_edge R f g E (hE₁.trans (levelHom_strictHom _))
      (hE₀.trans (levelHom_strictHom _))
  · obtain ⟨σ, hσ⟩ := DGModule.exists_boundary_filler hA (hM M) (hN N)
      (β ≫ (heartMapIso R M N).hom)
    exact ⟨σ ≫ (heartMapIso R M N).inv, by
      rw [← Category.assoc, hσ, Category.assoc, Iso.hom_inv_id, Category.comp_id]⟩
  · show CoherentNerve.toNerveApp (isConstantOnEdges_moduleHomologyFunctor R) d.unop.len
      ((inv (toModuleCategory R)).app d ((toModuleCategory R).app d
        ((CoherentNerve.mapOfEnriched (heartModules R).inclusion).app d S))) = _
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, IsIso.hom_inv_id]
    refine CategoryTheory.Functor.ext (fun _ => rfl) fun i j f => ?_
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    let S' : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (d.unop.len + 1))))
      (heartModules R).Obj := S
    show (moduleHomologyFunctor R).map ((CoherentNerve.underlying
        (S'.comp SSet (heartModules R).inclusion)).map (CoherentNerve.edgePath _ _ _)) =
      (moduleHomologyFunctor R).map ((CoherentNerve.underlying S').map
        (CoherentNerve.edgePath _ _ _)).1
    rw [CoherentNerve.underlying_comp_map, CoherentNerve.underlying_map (heartModules R).inclusion]
    refine congrArg (moduleHomologyFunctor R).map ((Equiv.symm_apply_eq _).2 ?_)
    exact homEquiv'_heartModules _

end Heart

section Field

variable {k : Type u} [Field k]

/-- A linear map, as a cycle of degree zero of the maps of complexes. -/
noncomputable def moduleCycle {V W : ModuleCat.{u} k} (f : V ⟶ W) :
    homCycles (moduleComplex V).toDGModule (moduleComplex W).toDGModule 0 :=
  ⟨moduleCoordsMap f, ⟨fun {m x} hx => by
      rw [add_zero]
      by_cases hm : m = 0
      · exact hm ▸ mem_moduleComplex_zero W _
      · obtain rfl : x = 0 := eq_zero_of_mem_moduleComplex hm hx
        exact (congrArg (· ∈ _) (map_zero (moduleCoordsMap f))).mpr (zero_mem _),
    fun {e a} _ x => by
      rw [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul]
      exact (congrArg (fun v => moduleToCoords W (f.hom v))
        (moduleOfCoords_smul V a x)).trans
        ((congrArg (moduleToCoords W) (map_smul f.hom (show k from a) _)).trans
          (map_smul (Module.Free.chooseBasis k W).repr (show k from a) _))⟩,
    AddMonoidHom.ext fun x => by
      rw [DGModule.homD_apply, moduleComplex_d, moduleComplex_d, map_zero, smul_zero, sub_zero]
      rfl⟩

theorem moduleCycle_apply {V W : ModuleCat.{u} k} (f : V ⟶ W)
    (x : (moduleComplex V).toDGModule.carrier) : (moduleCycle f).1 x = moduleCoordsMap f x := rfl

/-- The chain map of a linear map is its map of one-member tuples. -/
theorem chainMapHom_moduleCycle {V W : ModuleCat.{u} k} (f : V ⟶ W) :
    chainMapHom (R := groundSemifree k) (moduleCycle f) = moduleHomTuple f :=
  Subtype.ext (ModuleTuple.Hom.ext rfl rfl fun _ _ => rfl)

/-- The class of an element, in `H₀` of the complex of its module. -/
noncomputable def degreeZeroClass (V : ModuleCat.{u} k) :
    V →+ (moduleComplex V).toDGModule.homology 0 :=
  (QuotientAddGroup.mk' _).comp ((moduleToCoords V).codRestrict
    ((moduleComplex V).toDGModule.cycles 0) fun v =>
      ⟨mem_moduleComplex_zero V _, moduleComplex_d V _⟩)

/-- The cycle of an element. -/
noncomputable def moduleCycleOf (V : ModuleCat.{u} k) (v : V) :
    (moduleComplex V).toDGModule.cycles 0 :=
  ⟨moduleToCoords V v, mem_moduleComplex_zero V _, moduleComplex_d V _⟩

theorem degreeZeroClass_apply (V : ModuleCat.{u} k) (v : V) :
    degreeZeroClass V v = QuotientAddGroup.mk (moduleCycleOf V v) := rfl

/-- An element is determined by its class, and every class is one of an element. -/
theorem bijective_degreeZeroClass (V : ModuleCat.{u} k) :
    Function.Bijective (degreeZeroClass V) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun v hv => ?_, fun c => ?_⟩
  · rw [degreeZeroClass_apply] at hv
    obtain ⟨y, -, hy⟩ := (DGModule.mk_eq_zero_iff (M := (moduleComplex V).toDGModule)
      (moduleCycleOf V v)).1 hv
    have h0 : moduleToCoords V v = 0 := hy.symm.trans (moduleComplex_d V y)
    exact (moduleOfCoords_toCoords V v).symm.trans
      ((congrArg (moduleOfCoords V) h0).trans (map_zero (moduleOfCoords V)))
  · obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective c
    refine ⟨moduleOfCoords V x.1, (degreeZeroClass_apply V _).trans ?_⟩
    exact congrArg QuotientAddGroup.mk (Subtype.ext (moduleToCoords_ofCoords V x.1))

/-- A linear map carries classes to classes. -/
theorem cycleHomologyMap_degreeZeroClass {V W : ModuleCat.{u} k} (f : V ⟶ W) (v : V) :
    cycleHomologyMap (moduleCycle f) (degreeZeroClass V v) = degreeZeroClass W (f.hom v) :=
  congrArg QuotientAddGroup.mk (Subtype.ext
    (congrArg (fun w => moduleToCoords W (f.hom w)) (moduleOfCoords_toCoords V v)))

variable (k) in
/-- The scalars in `H₀` of the ground algebra. -/
noncomputable def groundScalars : k →+* CommDGAlgCat.zeroHomology (groundAlgebra k) :=
  algebraMap k _

theorem surjective_groundScalars : Function.Surjective (groundScalars k) := fun c => by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
  exact ⟨a.1, congrArg (Ideal.Quotient.mk _) (Subtype.ext rfl)⟩

/-- Classes are linear for the scalars. -/
theorem degreeZeroClass_smul (V : ModuleCat.{u} k) (r : k) (v : V) :
    degreeZeroClass V (r • v) = groundScalars k r • degreeZeroClass V v :=
  congrArg QuotientAddGroup.mk (Subtype.ext
    (map_smul (Module.Free.chooseBasis k V).repr r v))

variable (k) in
/-- `H₀` of the complexes of modules. -/
noncomputable def degreeZeroClasses :
    ModuleCat.{u} k ⥤ ModuleCat.{u} (CommDGAlgCat.zeroHomology (groundSemifree k).1) where
  obj V := ModuleCat.of _ ((moduleComplex V).toDGModule.homology 0)
  map f := ModuleCat.ofHom (cycleHomologyMap (moduleCycle f))
  map_id V := ModuleCat.hom_ext (LinearMap.ext fun c => by
    obtain ⟨v, rfl⟩ := (bijective_degreeZeroClass V).2 c
    exact cycleHomologyMap_degreeZeroClass (𝟙 V) v)
  map_comp {U V W} f g := ModuleCat.hom_ext (LinearMap.ext fun c => by
    obtain ⟨v, rfl⟩ := (bijective_degreeZeroClass U).2 c
    exact (cycleHomologyMap_degreeZeroClass (f ≫ g) v).trans
      ((congrArg (cycleHomologyMap (moduleCycle g)) (cycleHomologyMap_degreeZeroClass f v)).trans
        (cycleHomologyMap_degreeZeroClass g (f.hom v))).symm)

theorem isEquivalence_degreeZeroClasses : (degreeZeroClasses k).IsEquivalence where
  faithful := ⟨fun {V W f g} h => ModuleCat.hom_ext (LinearMap.ext fun v => by
    refine (bijective_degreeZeroClass W).1 ?_
    rw [← cycleHomologyMap_degreeZeroClass f v, ← cycleHomologyMap_degreeZeroClass g v]
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) (degreeZeroClass V v))⟩
  full := ⟨fun {V W} h => by
    let e := AddEquiv.ofBijective (degreeZeroClass W) (bijective_degreeZeroClass W)
    refine ⟨ModuleCat.ofHom
      { toFun := fun v => e.symm (h.hom (degreeZeroClass V v))
        map_add' := fun a b => (congrArg (fun c => e.symm (h.hom c))
          (map_add (degreeZeroClass V) a b)).trans
            ((congrArg e.symm (map_add h.hom _ _)).trans (map_add e.symm _ _))
        map_smul' := fun r v => e.injective ?_ }, ?_⟩
    · exact (AddEquiv.apply_symm_apply e _).trans
        ((congrArg h.hom (degreeZeroClass_smul V r v)).trans
        ((map_smul h.hom (groundScalars k r) _).trans ((congrArg (groundScalars k r • ·)
          (AddEquiv.apply_symm_apply e _).symm).trans (degreeZeroClass_smul W r _).symm)))
    · refine ModuleCat.hom_ext (LinearMap.ext fun c => ?_)
      obtain ⟨v, rfl⟩ := (bijective_degreeZeroClass V).2 c
      exact (cycleHomologyMap_degreeZeroClass _ v).trans (AddEquiv.apply_symm_apply e _)⟩
  essSurj := ⟨fun M => by
    let _ : Module k M := Module.compHom M (groundScalars k)
    let V : ModuleCat.{u} k := ModuleCat.of k M
    refine ⟨V, ⟨(LinearEquiv.ofBijective
      ({ toFun := degreeZeroClass V, map_add' := map_add _, map_smul' := fun c v => ?_ } :
        M →ₗ[CommDGAlgCat.zeroHomology (groundSemifree k).1]
          (moduleComplex V).toDGModule.homology 0)
      (bijective_degreeZeroClass V)).symm.toModuleIso⟩⟩
    obtain ⟨r, rfl⟩ := surjective_groundScalars (k := k) c
    exact degreeZeroClass_smul V r v⟩

/-- The edge of a linear map is that of its chain map. -/
theorem connectiveToModules_moduleComplexes_edge {V W : ModuleCat.{u} k} (f : V ⟶ W) :
    (moduleComplexes k ≫ connectiveToModules k).app (op ⦋1⦌) (ComposableArrows.mk₁ f) =
      (chainMapEdge (R := groundSemifree k) (moduleCycle f)).edge := by
  have key : (ComposableArrows.mk₁ f ⋙ moduleOperators k :
      ComposableArrows (SemifreeOperators (groundAlgebra k)) 1) =
        ComposableArrows.mk₁ (chainMapHom (R := groundSemifree k) (moduleCycle f)) :=
    ComposableArrows.ext₁ rfl rfl
      ((chainMapHom_moduleCycle f).symm.trans ((Category.id_comp _).trans (Category.comp_id _)).symm)
  exact Subtype.ext (congrArg ((constantForms (groundSemifree k)).app (op ⦋1⦌)) key)

variable [CharZero k]

/-- `H₀` at the edge of a linear map. -/
theorem moduleHomology_edge_moduleCycle {V W : ModuleCat.{u} k} (f : V ⟶ W) :
    (moduleHomology (groundSemifree k)).app (op ⦋1⦌)
        (chainMapEdge (R := groundSemifree k) (moduleCycle f)).edge =
      (nerveMap (degreeZeroClasses k)).app (op ⦋1⦌) (ComposableArrows.mk₁ f) := by
  refine (moduleHomology_chainMapEdge (R := groundSemifree k) (P := moduleComplex V)
    (Q := moduleComplex W) (moduleCycle f)).trans ?_
  exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- `H₀` on the complexes of modules is `H₀` of modules. -/
theorem moduleComplexes_moduleHomology :
    moduleComplexes k ≫ connectiveToModules k ≫ moduleHomology (groundSemifree k) =
      nerveMap (degreeZeroClasses k) := by
  have h₁ : ∀ e : (nerve (ModuleCat.{u} k) : SSet.{u + 1}) _⦋1⦌,
      (moduleComplexes k ≫ connectiveToModules k ≫ moduleHomology (groundSemifree k)).app _ e =
        (nerveMap (degreeZeroClasses k)).app _ e := fun e => by
    obtain ⟨V, W, f, rfl⟩ := ComposableArrows.mk₁_surjective e
    refine (?_ : _ = _).trans (moduleHomology_edge_moduleCycle f)
    rw [← Category.assoc]
    exact comp_app_of_app_eq _ _ (connectiveToModules_moduleComplexes_edge f)
  exact CategoryTheory.nerve.hom_ext_of_edges (app_zero_eq_of_app_one_eq _ _ h₁) h₁

/-- The connective complexes map onto a full part of the modules over the ground ring. -/
theorem bijective_discreteToHeart (d : SimplexCategoryᵒᵖ)
    (c : (InfinityCat.fullSubcomplex _ (discreteConnectiveComplexes k) : SSet.{u + 1}) ⟶
      (InfinityCat.fullSubcomplex _ (heartObjects (groundSemifree k)) : SSet.{u + 1}))
    (hc : c ≫ (InfinityCat.fullSubcomplex _ (heartObjects (groundSemifree k))).ι =
      (InfinityCat.fullSubcomplex _ (discreteConnectiveComplexes k)).ι ≫ connectiveToModules k) :
    Function.Bijective (c.app d) := by
  refine ⟨fun x y h => ?_, fun z => ?_⟩
  · have e : (connectiveToModules k).app d x.1 = (connectiveToModules k).app d y.1 := by
      have hx := ConcreteCategory.congr_hom (NatTrans.congr_app hc d) x
      have hy := ConcreteCategory.congr_hom (NatTrans.congr_app hc d) y
      exact hx.symm.trans ((congrArg Subtype.val h).trans hy)
    refine Subtype.ext (Subtype.ext ?_)
    exact Subtype.ext (congrArg (fun w => w.1) e :)
  · let x₀ : (connectiveVect k : SSet.{u + 1}).obj d :=
      ⟨z.1.1, fun v a i hi => z.2 v a i hi.ne⟩
    let x₁ : (InfinityCat.underlying (connectiveVectProj k) : SSet.{u + 1}).obj d := ⟨x₀, z.1.2⟩
    refine ⟨⟨x₁, fun v => z.2 v⟩, Subtype.ext ?_⟩
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hc d)
      (⟨x₁, fun v => z.2 v⟩ :
        (InfinityCat.fullSubcomplex _ (discreteConnectiveComplexes k) : SSet.{u + 1}).obj d)

variable (k) in
/-- The complexes of modules are an equivalence onto the discrete connective complexes. -/
theorem exists_isEquivalence_discreteComplexes :
    ∃ m : (nerve (ModuleCat.{u} k) : SSet.{u + 1}) ⟶
      (InfinityCat.fullSubcomplex _ (discreteConnectiveComplexes k) : SSet.{u + 1}),
      m ≫ (InfinityCat.fullSubcomplex _ (discreteConnectiveComplexes k)).ι = moduleComplexes k ∧
        IsEquivalence m := by
  let D := InfinityCat.fullSubcomplex _ (discreteConnectiveComplexes k)
  let T := InfinityCat.fullSubcomplex _ (heartObjects (groundSemifree k))
  let m : (nerve (ModuleCat.{u} k) : SSet.{u + 1}) ⟶ (D : SSet.{u + 1}) :=
    SSet.Subcomplex.lift (moduleComplexes k) (range_le_fullSubcomplex _ fun v => by
      intro a i hi
      rintro x ⟨hx, -⟩
      rw [show x = 0 from eq_zero_of_mem_moduleComplex hi hx]
      exact zero_mem _)
  let c : (D : SSet.{u + 1}) ⟶ (T : SSet.{u + 1}) :=
    SSet.Subcomplex.lift (D.ι ≫ connectiveToModules k) (range_le_fullSubcomplex _ fun v =>
      (vertex_mem_fullSubcomplex_iff _).1 v.2)
  have : IsIso c := by
    have : ∀ d, IsIso (c.app d) := fun d => (isIso_iff_bijective _).2
      (bijective_discreteToHeart d c (SSet.Subcomplex.lift_ι _ _))
    exact NatIso.isIso_of_isIso_app _
  have h : IsEquivalence (T.ι ≫ moduleHomology (groundSemifree k)) :=
    isEquivalence_heart_moduleHomology _
  have hq : SSet.Quasicategory (T : SSet.{u + 1}) := h.1
  have : SSet.Quasicategory (D : SSet.{u + 1}) := quasicategory_of_iso (asIso c).symm
  refine ⟨m, SSet.Subcomplex.lift_ι _ _, ?_⟩
  have he := isEquivalence_degreeZeroClasses (k := k)
  refine ((isEquivalence_of_isIso c).comp h).of_comp_right ?_
  have hm : m ≫ D.ι = moduleComplexes k := SSet.Subcomplex.lift_ι _ _
  have hc : c ≫ T.ι = D.ι ≫ connectiveToModules k := SSet.Subcomplex.lift_ι _ _
  have e : m ≫ c ≫ T.ι ≫ moduleHomology (groundSemifree k) = nerveMap (degreeZeroClasses k) := by
    rw [← moduleComplexes_moduleHomology, ← Category.assoc c, hc, Category.assoc,
      ← Category.assoc m, hm]
  rw [e]
  exact CoherentNerve.isEquivalence_nerveMap (degreeZeroClasses k).asEquivalence

variable (k) in
/-- The complexes of modules are fully faithful. -/
theorem isFullyFaithful_moduleComplexes
    [SSet.Quasicategory (InfinityCat.underlying (connectiveVectProj k) : SSet.{u + 1})] :
    InfinityCat.IsFullyFaithful (moduleComplexes k) := by
  obtain ⟨m, hm, he⟩ := exists_isEquivalence_discreteComplexes k
  have := he.2.1
  have : SSet.Quasicategory (nerve (ModuleCat.{u} k) : SSet.{u + 1}) := he.1
  rw [← hm]
  exact isFullyFaithful_comp_of_quasicategory he.isFullyFaithful_mapSpace
    (isFullyFaithful_fullSubcomplex_ι _)

end Field

end DerivedGeometry
