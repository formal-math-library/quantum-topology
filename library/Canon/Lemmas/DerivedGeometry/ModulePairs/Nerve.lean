import Canon.Lemmas.DerivedGeometry.BaseChange.QuasiIsoEdges
import Canon.Lemmas.DerivedGeometry.DG.TupleNerve

/-!
# The single modules as a coherent nerve

The semifree algebras with one semifree module form a simplicial category: its maps are those of
tuples with one position that keep the position.  Its coherent nerve is the family of single
modules, and its maps are those of pairs.

## Main definitions and results

* `DerivedGeometry.pairs k`: the simplicial category;
* `DerivedGeometry.pairNerveIso k`: its coherent nerve is the family of single modules;
* `DerivedGeometry.pairs.nerveIso k`: the nerve of its underlying category is that of pairs.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat

namespace DerivedGeometry

variable (k : Type u) [CommRing k]

/-- The simplicial category of semifree algebras with one semifree module. -/
noncomputable def pairs : SimplicialSubcategory
    (SimplicialObject (ModuleTuple.{u} k)) (SemifreePair k) where
  obj X := X.tuple.forms
  hom X Y := tupleMaps X.tuple Y.tuple ⊓
    { obj := fun d => Set.ofPred fun F : (SimplicialCategory.sHom X.tuple.forms
        Y.tuple.forms).obj d => ∀ (e : SimplexCategoryᵒᵖ) (θ : d ⟶ e),
          (F.app e θ).indexHom = 𝟙 (FinPtd.of.{u} 1)
      map := fun f _ hF e θ => hF e (f ≫ θ) }
  id_mem X := ⟨(moduleTuples k).id_mem X.tuple, fun _ _ => rfl⟩
  comp_mem {X Y Z d a b} ha hb :=
    ⟨(moduleTuples k).comp_mem (x := X.tuple) (y := Y.tuple) (z := Z.tuple) ha.1 hb.1,
      fun e θ => by
        show (a.app e θ).indexHom ≫ (b.app e θ).indexHom = _
        rw [ha.2 e θ, hb.2 e θ]
        exact Category.id_comp _⟩

/-- The inclusion in the simplicial category of all tuples. -/
noncomputable def pairsIncl : EnrichedFunctor SSet.{u} (pairs k).Obj (moduleTuples k).Obj where
  obj X := SemifreePair.tuple X
  map X Y := SSet.Subcomplex.homOfLE (inf_le_left : (pairs k).hom X Y ≤ _)
  map_id _ := rfl
  map_comp _ _ _ := rfl

/-- The coherent nerve of the pairs, in the family of modules. -/
noncomputable def pairNerveMap : SimplicialNerve (pairs k).Obj ⟶ moduleFamily k :=
  CoherentNerve.mapOfEnriched (pairsIncl k)

/-- The map of coherent nerves is injective. -/
theorem pairNerveMap_injective (d : SimplexCategoryᵒᵖ) :
    Function.Injective ((pairNerveMap k).app d) :=
  CoherentNerve.comp_injective (G := pairsIncl k)
    (fun X Y h => by
      obtain ⟨R, M⟩ := X
      obtain ⟨S, N⟩ := Y
      obtain ⟨rfl, -, h⟩ := SemifreeTuple.mk.inj h
      exact congrArg (SemifreePair.mk R) (congrFun (eq_of_heq h) 0))
    (fun _ _ _ _ _ h => Subtype.ext (congrArg Subtype.val h :))

/-- The image of the coherent nerve consists of single modules. -/
theorem pairNerveMap_mem {d : SimplexCategoryᵒᵖ} (T : (SimplicialNerve (pairs k).Obj).obj d) :
    (pairNerveMap k).app d T ∈ (singleModules k).obj d := by
  refine (mem_ofSimplex_vertex_iff _ _).2 ?_
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun i j f => ?_
  refine Eq.trans ?_ (Category.id_comp _ |>.trans (Category.comp_id _)).symm
  change (moduleTuplesToFinPtd k).map ((CoherentNerve.underlying
    (show EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (d.unop.len + 1))))
      (moduleTuples k).Obj from (pairNerveMap k).app d T)).map
    (CoherentNerve.edgePath _ _
      (show ULift.up.{u} i ≤ ULift.up j from ULift.up_le.mpr (leOfHom f)))) = _
  rw [CoherentNerve.underlying_map]
  exact ((((show EnrichedFunctor SSet.{u}
    (SimplicialThickening (ULift.{u} (Fin (d.unop.len + 1))))
    (pairs k).Obj from T).map ⟨⟨i⟩⟩ ⟨⟨j⟩⟩).app (op ⦋0⦌)
      (SimplicialCategory.homEquiv' _ _ (CoherentNerve.edgePath _ _
        (show ULift.up.{u} i ≤ ULift.up j from ULift.up_le.mpr (leOfHom f))))).2.2 (op ⦋0⦌) _)

/-- Every simplex of single modules comes from the coherent nerve. -/
theorem exists_of_mem_singleModules {d : SimplexCategoryᵒᵖ}
    (x : (singleModules k : SSet.{u + 1}).obj d) : ∃ T, (pairNerveMap k).app d T = x.1 := by
  obtain ⟨S, hN⟩ := x
  have hN' := (mem_ofSimplex_vertex_iff _ _).1 hN
  let S' : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (d.unop.len + 1))))
    (moduleTuples k).Obj := S
  have hex : ∀ a, ∃ X : SemifreePair k, S'.obj ⟨a⟩ = X.tuple := by
    intro a
    have h₂ : (S'.obj ⟨a⟩).index.card = 1 :=
      congrArg (fun F : ComposableArrows FinPtd.{u + 1} d.unop.len => (F.obj a.down).card) hN'
    generalize S'.obj ⟨a⟩ = X at h₂
    obtain ⟨alg, ⟨m⟩, obj⟩ := X
    obtain rfl : m = 1 := h₂
    exact ⟨⟨alg, obj 0⟩, congrArg (SemifreeTuple.mk alg (FinPtd.of 1)) (funext fun i => by
      obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
      rfl)⟩
  choose M hM using hex
  refine CoherentNerve.exists_comp_eq (G := pairsIncl k)
    (fun _ _ _ x y h => Subtype.ext (congrArg Subtype.val h :)) S' M hM fun a b e s => ?_
  have key : ∀ {X Y : (moduleTuples k).Obj} (hX : X = (M a).tuple)
      (hY : Y = (M b).tuple) (x : (SimplicialCategory.sHom X Y).obj e),
      (∀ m θ, HEq (x.1.app m θ).indexHom (𝟙 (FinPtd.of.{u} 1))) →
      ∃ w, ((pairsIncl k).map (M a) (M b)).app e w = CoherentNerve.sCast hX hY x := by
    intro X Y hX hY x hx
    subst hX hY
    exact ⟨⟨x.1, x.2, fun m θ => eq_of_heq (hx m θ)⟩, Subtype.ext rfl⟩
  refine key (hM a) (hM b) _ fun m θ => ?_
  rw [indexHom_eq_edgePath S' a b s m θ]
  refine (heq_of_eq (Functor.congr_hom hN'
    (homOfLE (show a.down ≤ b.down from (s.obj 0).left_le b (s.obj 0).right)))).trans ?_
  have key : ∀ {X Y : FinPtd.{u + 1}} (hX : X = FinPtd.of 1) (hY : FinPtd.of 1 = Y),
      HEq (eqToHom hX ≫ 𝟙 (FinPtd.of.{u + 1} 1) ≫ eqToHom hY) (𝟙 (FinPtd.of.{u} 1)) := by
    intro X Y hX hY
    subst hX hY
    simp only [eqToHom_refl, Category.id_comp]
    exact HEq.rfl
  exact key _ _

/-- The coherent nerve of the pairs, as a map to the single modules. -/
noncomputable def toSingleModules :
    SimplicialNerve (pairs k).Obj ⟶ (singleModules k : SSet.{u + 1}) :=
  SSet.Subcomplex.lift (pairNerveMap k) (by
    rintro d _ ⟨T, rfl⟩
    exact pairNerveMap_mem k T)

instance : IsIso (toSingleModules k) := by
  have : ∀ d, IsIso ((toSingleModules k).app d) := fun d => by
    rw [isIso_iff_bijective]
    refine ⟨fun T T' h => pairNerveMap_injective k d (congrArg Subtype.val h), fun x => ?_⟩
    obtain ⟨T, hT⟩ := exists_of_mem_singleModules k x
    exact ⟨T, Subtype.ext hT⟩
  exact NatIso.isIso_of_isIso_app _

/-- The single modules are the coherent nerve of the pairs. -/
noncomputable def pairNerveIso :
    SimplicialNerve (pairs k).Obj ≅ (singleModules k : SSet.{u + 1}) :=
  asIso (toSingleModules k)

namespace SemifreePair

/-- Pairs and their maps, in the simplicial category. -/
noncomputable def toPairs : SemifreePair k ⥤ (pairs k).Obj where
  obj X := X
  map {X Y} f := ⟨((toTuples k ⋙ tupleConstantForms k).map f).1,
    ((toTuples k ⋙ tupleConstantForms k).map f).2,
    fun e _ => tupleExtension_indexHom (tupleHom (X := X) (Y := Y) f) e⟩
  map_id X := Subtype.ext (congrArg Subtype.val ((toTuples k ⋙ tupleConstantForms k).map_id X) :)
  map_comp f g := Subtype.ext
    (congrArg Subtype.val ((toTuples k ⋙ tupleConstantForms k).map_comp f g) :)

variable {k}

theorem toPairs_map_injective {X Y : SemifreePair k} {f g : X ⟶ Y}
    (h : (toPairs k).map f = (toPairs k).map g) : f = g := by
  have key : tupleExtension (tupleHom f) (op ⦋0⦌) = tupleExtension (tupleHom g) (op ⦋0⦌) :=
    congrArg (fun m : @Quiver.Hom (pairs k).Obj _ X Y => m.1.app (op ⦋0⦌)) h
  have hfib (f : X ⟶ Y) (a : Fin 1) :
      Koszul.fibre (tupleExtension (tupleHom f) (op ⦋0⦌)).indexHom a = {a} := by
    rw [tupleExtension_indexHom]
    exact ModuleTuple.fibre_id.{u} a
  refine DGModuleOver.hom_ext_gen (M := X.module) (Y := Y.toSemifreeOver.toDGModuleOver) ?_ ?_
  · have halg : formsMap (algMap f) (op ⦋0⦌) = formsMap (algMap g) (op ⦋0⦌) :=
      (tupleExtension_algHom (tupleHom f) (op ⦋0⦌)).symm.trans
        ((congrArg ModuleTuple.Hom.algHom key).trans (tupleExtension_algHom (tupleHom g) (op ⦋0⦌)))
    have h₀ := (constIncl_formsMap (algMap f) (op ⦋0⦌)).symm.trans
      ((congrArg ((constIncl X.alg.1).app (op ⦋0⦌) ≫ ·) halg).trans
        (constIncl_formsMap (algMap g) (op ⦋0⦌)))
    exact DGAlgCat.Hom.ext (AlgHom.ext fun x => DGModule.constIncl_zero_bijective.1
      (congrArg (fun m => m.hom.toAlgHom x) h₀))
  · intro i
    have hon : ∀ {G G' : X.tuple.level (op ⦋0⦌) ⟶ Y.tuple.level (op ⦋0⦌)} (_ : G = G') (a : Fin 1)
        (h : Koszul.fibre G.indexHom a = {a}) (h' : Koszul.fibre G'.indexHom a = {a}) (n : ℤ) u,
        ModuleTuple.onDegree G h n u = ModuleTuple.onDegree G' h' n u := by
      rintro G _ rfl _ _ _ _ _
      rfl
    exact DGModule.toLevel_bijective_zero.1
      ((coe_onDegree_tupleExtension f (op ⦋0⦌) 0 (hfib f 0) (X.module.gen i).mem).symm.trans
        ((congrArg Subtype.val (hon key 0 _ _ _ _)).trans
          (coe_onDegree_tupleExtension g (op ⦋0⦌) 0 (hfib g 0) (X.module.gen i).mem)))

instance : (toPairs k).Faithful := ⟨toPairs_map_injective⟩

instance : (toPairs k).Full := ⟨fun {X Y} m => by
  obtain ⟨f, hf⟩ := exists_map_eq (X := X) (Y := Y) ⟨m.1, m.2.1⟩ (m.2.2 (op ⦋0⦌) (𝟙 _))
  exact ⟨f, Subtype.ext (congrArg Subtype.val hf :)⟩⟩

instance : (toPairs k).EssSurj := ⟨fun X => ⟨X, ⟨Iso.refl _⟩⟩⟩

instance : (toPairs k).IsEquivalence where

variable (k) in
theorem toPairs_comp :
    (nerveMap (toPairs k) ≫ CoherentNerve.ofNerve (pairs k).Obj) ≫ toSingleModules k =
      toSingle k := by
  rw [← cancel_mono (singleModules k).ι]
  rfl

end SemifreePair

namespace pairs

variable {k}

/-- The edge of a map of pairs, among the single modules. -/
theorem toSingleModules_ofNerve {X Y : SemifreePair k} (g : X ⟶ Y) :
    (toSingleModules k).app (op ⦋1⦌) ((CoherentNerve.ofNerve (pairs k).Obj).app (op ⦋1⦌)
      (ComposableArrows.mk₁ ((SemifreePair.toPairs k).map g))) = SemifreePair.edgeOne g := by
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app (SemifreePair.toPairs_comp k)
    (op ⦋1⦌)) (ComposableArrows.mk₁ g))
  refine congrArg (fun x => (toSingleModules k).app (op ⦋1⦌)
    ((CoherentNerve.ofNerve (pairs k).Obj).app (op ⦋1⦌) x)) ?_
  exact ComposableArrows.ext₁ rfl rfl ((Category.comp_id _).symm.trans (Category.id_comp _).symm)

theorem exists_toPairs_map_eq {X Y : SemifreePair k}
    (f : (SemifreePair.toPairs k).obj X ⟶ (SemifreePair.toPairs k).obj Y) :
    ∃ g : X ⟶ Y, (SemifreePair.toPairs k).map g = f :=
  (SemifreePair.toPairs k).map_surjective f

variable (k) in
/-- The functor from the simplicial category of pairs back to pairs. -/
noncomputable def toSemifreePair : (pairs k).Obj ⥤ SemifreePair k where
  obj X := X
  map f := (exists_toPairs_map_eq f).choose
  map_id X := SemifreePair.toPairs_map_injective ((exists_toPairs_map_eq _).choose_spec.trans
    ((SemifreePair.toPairs k).map_id X).symm)
  map_comp f g := SemifreePair.toPairs_map_injective ((exists_toPairs_map_eq _).choose_spec.trans
    (((SemifreePair.toPairs k).map_comp _ _).trans (congrArg₂ (· ≫ ·)
      (exists_toPairs_map_eq f).choose_spec (exists_toPairs_map_eq g).choose_spec)).symm)

variable (k) in
/-- The underlying category of the simplicial category of pairs has the nerve of pairs. -/
noncomputable def nerveIso : nerve (SemifreePair k) ≅ nerve (pairs k).Obj where
  hom := nerveMap (SemifreePair.toPairs k)
  inv := nerveMap (toSemifreePair k)
  hom_inv_id := congrArg nerveMap (CategoryTheory.Functor.hext
    (F := SemifreePair.toPairs k ⋙ toSemifreePair k) (G := 𝟭 _) (fun _ => rfl) fun _ _ _ =>
      heq_of_eq (SemifreePair.toPairs_map_injective (exists_toPairs_map_eq _).choose_spec))
  inv_hom_id := congrArg nerveMap (CategoryTheory.Functor.hext
    (F := toSemifreePair k ⋙ SemifreePair.toPairs k) (G := 𝟭 _) (fun _ => rfl) fun _ _ _ =>
      heq_of_eq (exists_toPairs_map_eq _).choose_spec)

end pairs

end DerivedGeometry
