import Canon.Lemmas.DerivedGeometry.DG.TupleSimplices
import Canon.Lemmas.DerivedGeometry.DGModule.DerivedBaseChange
import Canon.Lemmas.DerivedGeometry.DGModule.ModuleNerve
import Canon.Lemmas.DerivedGeometry.FlatDescent.AlgebraCone
import Canon.Lemmas.InfinityCat.AbelianCones.VertexValue

/-!
# Simplices of maps out of a module mapping to the cones

A map `g` from a semifree module `K` over `R` to the module of cones gives, for every chain of
paths from the apex, a simplex of maps from `K` to the modules of the diagram over the maps of
algebras: on a generator it takes the values of its cone.  These are compatible with the
operators, natural in the chain and compatible with composition.

## Main definitions and results

* `DerivedGeometry.ModuleDiagram.AlgebraCone.apexSimplex`;
* `DerivedGeometry.ModuleDiagram.AlgebraCone.apexSimplex_unique`: the characterisation.
-/

universe u

open CategoryTheory Opposite Simplicial CoherentNerve DerivedGeometry.Koszul

namespace DerivedGeometry.ModuleDiagram.AlgebraCone

variable {k : Type u} [CommRing k] {P : Type u} [Category.{u} P] {D : ModuleDiagram k P}
  {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} (Y : D.AlgebraCone R)

/-- The index of a chain of paths from the apex. -/
noncomputable abbrev index {n : ℕ} (σ : ComposableArrows P n) (j : Level.{u} n)
    (d : SimplexCategoryᵒᵖ)
    (s : (Chains (apex n) (aboveApex n j)).obj d) :
    ConeIndex (⊤ : (nerve P).Subcomplex) (SSet.stdSimplex.obj ⦋0⦌ : SSet.{u}) :=
  ⟨n, ⟨σ, Set.mem_univ _⟩, j, d, pointSimplex d, s⟩

variable {K : SemifreeModule R.1.obj} (g : K.toDGModule ⟶ D.coneModule Y.scalars)
  {n : ℕ} (σ : ComposableArrows P n) (j : Level.{u} n) (d : SimplexCategoryᵒᵖ)
  (s : (Chains (apex n) (aboveApex n j)).obj d)

/-- The semilinear map from the base change of `K` at one index. -/
noncomputable def apexMap :
    (K.baseChange ((constIncl R.1).app d).hom).toDGModule ⟶
      DGModule.restrictScalars (Y.levelAlgHom σ j d s).hom (D.indexModule (index σ j d s)) :=
  DGModule.baseChangeLift ((constIncl R.1).app d).hom
    (show K.toDGModule ⟶ DGModule.restrictScalars ((constIncl R.1).app d).hom
        (DGModule.restrictScalars (Y.levelAlgHom σ j d s).hom (D.indexModule (index σ j d s))) from
      g ≫ D.evalCone Y.scalars (index σ j d s))

/-- On a generator it is the value of the cone. -/
theorem apexMap_gen (b : K.basis) :
    (Y.apexMap g σ j d s).toLinearMap ((K.baseChange ((constIncl R.1).app d).hom).gen b).val =
      (D.evalCone Y.scalars (index σ j d s)).toLinearMap (g.toLinearMap (K.gen b).val) :=
  DGModule.baseChangeLift_gen ((constIncl R.1).app d).hom
    (M := K) (P := DGModule.restrictScalars (Y.levelAlgHom σ j d s).hom
      (D.indexModule (index σ j d s))) _ b

/-- The map of positions from one position. -/
noncomputable def apexIndexHom (p : P) : InfinityCat.FinPtd.of.{u} 1 ⟶ (D.tuple p).index :=
  fun _ => some (D.position p)

/-- The one position is alone over the position. -/
theorem fibre_apexIndexHom (p : P) (a : Fin (D.tuple p).index.card) :
    fibre (apexIndexHom (D := D) p) a = {0} := by
  ext c
  refine ⟨fun _ => Finset.mem_singleton.2 (Fin.fin_one_eq_zero c), fun _ => mem_fibre.2 ?_⟩
  exact congrArg some (D.eq_position p a).symm

/-- The morphism at one level. -/
noncomputable def apexLevel :
    (oneTuple R K).level d ⟶ (D.indexTuple (index σ j d s)).level d where
  algHom := Y.levelAlgHom σ j d s
  indexHom := apexIndexHom (σ.obj j.down)
  maps a := by
    obtain rfl := D.eq_position (σ.obj j.down) a
    exact MultilinearMap.ofSemilinear (Y.levelAlgHom σ j d s).hom ((oneTuple R K).level d).obj
      (0 : Fin 1)
      (fibre_apexIndexHom _ _) _ (Y.apexMap g σ j d s).toLinearMap.toAddMonoidHom
      (fun h => (Y.apexMap g σ j d s).map_mem h)
      (fun r x => (Y.apexMap g σ j d s).toLinearMap.map_smul r x)
      (fun x => (Y.apexMap g σ j d s).map_d x)

/-- On a generator the morphism takes the value of the cone. -/
theorem onDegree_apexLevel (b : K.basis) (h : fibre (Y.apexLevel g σ j d s).indexHom
      (D.position (σ.obj j.down)) = {(0 : Fin 1)}) :
    (ModuleTuple.onDegree (Y.apexLevel g σ j d s) h (K.degree b)
      ⟨((K.baseChange ((constIncl R.1).app d).hom).gen b).val,
        (K.baseChange ((constIncl R.1).app d).hom).gen_mem b⟩).1 =
      (D.evalCone Y.scalars (index σ j d s)).toLinearMap (g.toLinearMap (K.gen b).val) := by
  refine (ModuleTuple.coe_onDegree _ h _ _
    (DGModule.slot (fun c => (⟨0, 0, zero_mem _⟩ : (((oneTuple R K).level d).obj c).Homog))
      (0 : Fin 1)
      ⟨K.degree b, _, _⟩) (Function.update_self ..)).trans ?_
  refine Eq.trans ?_ (Y.apexMap_gen g σ j d s b)
  exact congrArg (fun z : (((oneTuple R K).level d).obj (0 : Fin 1)).Homog =>
    (Y.apexMap g σ j d s).toLinearMap z.val) (Function.update_self ..)

/-- The simplex of maps at a chain of paths from the apex. -/
noncomputable def apexSimplex :
    (SimplicialCategory.sHom (show (moduleTuples k).Obj from oneTuple R K)
      (show (moduleTuples k).Obj from D.tuple (σ.obj j.down))).obj d :=
  let h := exists_tupleSimplex (X := oneTuple R K) (Y := D.tuple (σ.obj j.down))
    ((Y.diagram σ).app (apex n) (aboveApex n j) d s).1 (Y.apexLevel g σ j d s) rfl
  ⟨h.choose, by
    show (algebraPart _ _).app d h.choose ∈ (mapsUnderForms R.1 _).obj d
    rw [h.choose_spec.1]
    exact ((Y.diagram σ).app (apex n) (aboveApex n j) d s).2⟩

/-- Its algebra part is that of the diagram of algebras. -/
theorem map_apexSimplex :
    ((moduleTuplesToAlgebras k).map _ _).app d (Y.apexSimplex g σ j d s) =
      (Y.diagram σ).app (apex n) (aboveApex n j) d s :=
  Subtype.ext (exists_tupleSimplex (X := oneTuple R K) (Y := D.tuple (σ.obj j.down))
    ((Y.diagram σ).app (apex n) (aboveApex n j) d s).1 (Y.apexLevel g σ j d s) rfl).choose_spec.1

/-- At the simplex itself it is the morphism of that level. -/
theorem apexSimplex_app : (Y.apexSimplex g σ j d s).1.app d (𝟙 d) = Y.apexLevel g σ j d s :=
  (exists_tupleSimplex (X := oneTuple R K) (Y := D.tuple (σ.obj j.down))
    ((Y.diagram σ).app (apex n) (aboveApex n j) d s).1 (Y.apexLevel g σ j d s) rfl).choose_spec.2

/-- The simplex is the only one over the diagram of algebras with these values on generators. -/
theorem apexSimplex_unique
    (v : (SimplicialCategory.sHom (show (moduleTuples k).Obj from oneTuple R K)
      (show (moduleTuples k).Obj from D.tuple (σ.obj j.down))).obj d)
    (hA : ((moduleTuplesToAlgebras k).map _ _).app d v =
      (Y.diagram σ).app (apex n) (aboveApex n j) d s)
    (hI : (v.1.app d (𝟙 d)).indexHom = apexIndexHom (σ.obj j.down))
    (hgen : ∀ (b : K.basis) (h : fibre (v.1.app d (𝟙 d)).indexHom
        (D.position (σ.obj j.down)) = {(0 : Fin 1)}),
      (ModuleTuple.onDegree (v.1.app d (𝟙 d)) h (K.degree b)
        ⟨((K.baseChange ((constIncl R.1).app d).hom).gen b).val,
          (K.baseChange ((constIncl R.1).app d).hom).gen_mem b⟩).1 =
        (D.evalCone Y.scalars (index σ j d s)).toLinearMap (g.toLinearMap (K.gen b).val)) :
    v = Y.apexSimplex g σ j d s := by
  have hA' := hA.trans (Y.map_apexSimplex g σ j d s).symm
  refine Subtype.ext (tupleSimplex_ext (X := oneTuple R K) (Y := D.tuple (σ.obj j.down))
    (congrArg Subtype.val hA') ?_)
  refine (SemifreeTuple.hom_ext_gen (oneTuple R K) ?_ ?_ fun a i => ?_).trans
    (Y.apexSimplex_app g σ j d s).symm
  · exact congrArg (fun w => w.1.app d (𝟙 d)) hA
  · exact hI
  obtain rfl := D.eq_position _ a
  have h : fibre (v.1.app d (𝟙 d)).indexHom (D.position (σ.obj j.down)) = {(0 : Fin 1)} := by
    rw [hI]
    exact fibre_apexIndexHom _ _
  have h0 : (0 : Fin 1) ∈ fibre (v.1.app d (𝟙 d)).indexHom (D.position (σ.obj j.down)) :=
    h.symm ▸ Finset.mem_singleton_self _
  have hx : genTuple (M := (oneTuple R K).levelModule d) i (0 : Fin 1) =
      ⟨K.degree (i ⟨0, h0⟩), ((K.baseChange ((constIncl R.1).app d).hom).gen (i ⟨0, h0⟩)).val,
        (K.baseChange ((constIncl R.1).app d).hom).gen_mem (i ⟨0, h0⟩)⟩ :=
    genTuple_of_mem i h0
  refine (ModuleTuple.coe_onDegree _ h _
    ⟨_, (K.baseChange ((constIncl R.1).app d).hom).gen_mem (i ⟨0, h0⟩)⟩ _ hx).symm.trans
      ((hgen _ h).trans ?_)
  refine (Y.onDegree_apexLevel g σ j d s _ (fibre_apexIndexHom _ _)).symm.trans ?_
  exact ModuleTuple.coe_onDegree (Y.apexLevel g σ j d s) (fibre_apexIndexHom _ _) _
    ⟨_, (K.baseChange ((constIncl R.1).app d).hom).gen_mem (i ⟨0, h0⟩)⟩ _ hx

/-- The values of a cone behind a generator. -/
theorem exists_cone_gen (b : K.basis) :
    ∃ h : (D.elements (K.degree b)).cones (⊤ : (nerve P).Subcomplex)
        (SSet.stdSimplex.obj ⦋0⦌ : SSet.{u}),
      ∀ i, (D.evalCone Y.scalars i).toLinearMap (g.toLinearMap (K.gen b).val) =
        (h.1 i.n i.σ i.j i.d i.b i.s).1 :=
  (D.mem_coneModule_deg_iff Y.scalars).1 (g.map_mem (K.gen_mem b))

/-- The simplices commute with the operators. -/
theorem apexSimplex_map {d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') :
    Y.apexSimplex g σ j d' ((Chains _ _).map θ s) =
      (SimplicialCategory.sHom _ _).map θ (Y.apexSimplex g σ j d s) := by
  let v := (SimplicialCategory.sHom (show (moduleTuples k).Obj from oneTuple R K)
    (show (moduleTuples k).Obj from D.tuple (σ.obj j.down))).map θ (Y.apexSimplex g σ j d s)
  refine (Y.apexSimplex_unique g σ j d' _ v ?_ ?_ fun b h => ?_).symm
  · exact (NatTrans.naturality_apply ((moduleTuplesToAlgebras k).map _ _) θ
      (Y.apexSimplex g σ j d s)).trans ((congrArg ((SimplicialCategory.sHom _ _).map θ)
        (Y.map_apexSimplex g σ j d s)).trans
          ((Y.diagram σ).app_map (apex n) (aboveApex n j) θ s).symm)
  · change ((Y.apexSimplex g σ j d s).1.app d' (θ ≫ 𝟙 d')).indexHom = _
    rw [Category.comp_id]
    have hr := indexHom_restrict k (Y.apexSimplex g σ j d s).1 (𝟙 d) θ
    rw [Category.id_comp] at hr
    exact hr.trans (congrArg ModuleTuple.Hom.indexHom (Y.apexSimplex_app g σ j d s))
  · obtain ⟨c, hc⟩ := Y.exists_cone_gen g b
    have hd : fibre ((Y.apexSimplex g σ j d s).1.app d (𝟙 d)).indexHom
        (D.position (σ.obj j.down)) = {(0 : Fin 1)} := by
      rw [Y.apexSimplex_app]
      exact fibre_apexIndexHom _ _
    have hgen : ((oneTuple R K).degreePart (0 : Fin 1) (K.degree b)).map θ
        ⟨((K.baseChange ((constIncl R.1).app d).hom).gen b).val,
          (K.baseChange ((constIncl R.1).app d).hom).gen_mem b⟩ =
        ⟨((K.baseChange ((constIncl R.1).app d').hom).gen b).val,
          (K.baseChange ((constIncl R.1).app d').hom).gen_mem b⟩ := by
      refine Subtype.ext ?_
      change Finsupp.mapRange.addMonoidHom
          ((tensorForms R.1).map θ).hom.toAlgHom.toRingHom.toAddMonoidHom (Finsupp.single b 1) =
        Finsupp.single b 1
      rw [Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_single]
      exact congrArg _ (map_one ((tensorForms R.1).map θ).hom.toAlgHom)
    refine (congrArg (fun x => (ModuleTuple.onDegree (v.1.app d' (𝟙 d')) h _ x).1)
      hgen.symm).trans ?_
    refine (congrArg Subtype.val ((D.tuple (σ.obj j.down)).onDegree_map
      (Y.apexSimplex g σ j d s).1 θ hd h (K.degree b) _)).trans ?_
    refine Eq.trans ?_ ((hc (index σ j d' ((Chains _ _).map θ s))).trans (congrArg Subtype.val
      ((congrArg (fun p => c.1 n ⟨σ, Set.mem_univ _⟩ j d' p ((Chains _ _).map θ s))
        (eq_pointSimplex ((SSet.stdSimplex.obj ⦋0⦌ : SSet.{u}).map θ (pointSimplex d))).symm).trans
          (AbDiagram.cones.val_map c ⟨σ, Set.mem_univ _⟩ j θ (pointSimplex d) s)))).symm
    refine congrArg ((D.tuple (σ.obj j.down)).restrict θ _) ?_
    refine Eq.trans ?_ (hc (index σ j d s))
    exact (congrArg Subtype.val (DFunLike.congr_fun
      (ModuleTuple.onDegree_congr _ _ _ (Y.apexSimplex_app g σ j d s)
        (fibre_apexIndexHom _ _)) _)).trans
        (Y.onDegree_apexLevel g σ j d s b _)

/-- The simplices are natural in the chain. -/
theorem apexSimplex_comap {m : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (j : Level.{u} m)
    (s : (Chains (apex m) (aboveApex m j)).obj d) :
    Y.apexSimplex g (σ.whiskerLeft (SimplexCategory.toCat.map f).toFunctor) j d s =
      Y.apexSimplex g σ (levelMap f j) d (Chains.push (coneMap f) s) := by
  refine Y.apexSimplex_unique g σ (levelMap f j) d _
    (Y.apexSimplex g (σ.whiskerLeft (SimplexCategory.toCat.map f).toFunctor) j d s) ?_ ?_
    fun b h => ?_
  · exact (Y.map_apexSimplex g (σ.whiskerLeft (SimplexCategory.toCat.map f).toFunctor) j d s).trans
      (Y.diagram_comap f σ j d s).symm
  · exact (congrArg ModuleTuple.Hom.indexHom (Y.apexSimplex_app g _ j d s) :)
  · obtain ⟨c, hc⟩ := Y.exists_cone_gen g b
    refine (congrArg Subtype.val (DFunLike.congr_fun (ModuleTuple.onDegree_congr _ _ _
      (Y.apexSimplex_app g _ j d s) (fibre_apexIndexHom _ _)) _)).trans
        ((Y.onDegree_apexLevel g _ j d s b _).trans ((hc _).trans ?_))
    exact (congrArg Subtype.val
      (AbDiagram.cones.val_comap c f ⟨σ, Set.mem_univ _⟩ j _ s)).symm.trans
      (hc (index σ (levelMap f j) d (Chains.push (coneMap f) s))).symm

/-- The simplices are compatible with composition. -/
theorem apexSimplex_comp (i : Level.{u} n) (s : (Chains (apex n) (aboveApex n i)).obj d)
    (t : (Chains i j).obj d) :
    Y.apexSimplex g σ j d (Chains.comp s (Chains.push (aboveApex n) t)) =
      sComp (Y.apexSimplex g σ i d s) ((D.diagram σ).app i j d t) := by
  let v := sComp (C := (moduleTuples k).Obj) (Y.apexSimplex g σ i d s) ((D.diagram σ).app i j d t)
  have hv : v.1.app d (𝟙 d) = Y.apexLevel g σ i d s ≫ D.levelMor σ i j d t :=
    (ModuleDiagram.sComp_app _ _).trans
      (congrArg (· ≫ D.levelMor σ i j d t) (Y.apexSimplex_app g σ i d s))
  refine (Y.apexSimplex_unique g σ j d _ v ?_ ?_ fun b h => ?_).symm
  · refine (map_app_sComp (moduleTuplesToAlgebras k) _ _).trans ?_
    refine Eq.trans ?_ ((Y.diagram σ).app_comp (apex n) (aboveApex n i) (aboveApex n j) d s
      (Chains.push (aboveApex n) t)).symm
    exact congrArg₂ sComp (Y.map_apexSimplex g σ i d s) (Y.diagram_aboveApex σ i j d t).symm
  · refine funext fun c => ?_
    rw [hv]
    change ((apexIndexHom (σ.obj i.down)) c).bind _ = some _
    exact mem_fibre.1 ((D.fibre_levelMor σ i j d t).symm ▸ Finset.mem_singleton_self _)
  · obtain ⟨c, hc⟩ := Y.exists_cone_gen g b
    have h' : fibre (Y.apexLevel g σ i d s ≫ D.levelMor σ i j d t).indexHom
        (D.position (σ.obj j.down)) = {(0 : Fin 1)} := hv ▸ h
    refine (congrArg Subtype.val
      ((DFunLike.congr_fun (ModuleTuple.onDegree_congr _ _ _ hv h') _).trans
      (DFunLike.congr_fun (ModuleTuple.onDegree_comp _ (fibre_apexIndexHom _ _) _ _
        (D.fibre_levelMor σ i j d t) h') _))).trans ?_
    refine Eq.trans ?_ ((hc (index σ j d (Chains.comp s (Chains.push (aboveApex n) t)))).trans
      (congrArg Subtype.val
        (AbDiagram.cones.val_comp c ⟨σ, Set.mem_univ _⟩ i j (pointSimplex d) s t))).symm
    exact congrArg (fun x => ((D.elements (K.degree b)).act σ i j d t x).1)
      (Subtype.ext ((Y.onDegree_apexLevel g σ i d s b _).trans (hc (index σ i d s))))

end DerivedGeometry.ModuleDiagram.AlgebraCone
