import Canon.Lemmas.DerivedGeometry.DG.TupleElements
import Canon.Lemmas.DerivedGeometry.DGModule.PairEdges
import Canon.Lemmas.DerivedGeometry.FlatDescent.HomologyBaseChange
import Canon.Lemmas.DerivedGeometry.FlatDescent.SingleModules
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.CycleMaps
import Canon.Lemmas.InfinityCat.CoCartesianInvertible

/-!
# CoCartesian edges between single modules

An edge of the family of modules between single modules over the identity of the position is the
edge of a semilinear map of semifree modules.  It is coCartesian over semifree algebras times
pointed finite sets exactly when the extension of the map to the base change is a
quasi-isomorphism, that is, over a flat map of algebras, when the map exhibits the homology of
the target as the base change of that of the source.

## Main results

* `DerivedGeometry.SemifreePair.isCoCartesianEdge_edge_proj_iff`;
* `DerivedGeometry.SemifreePair.isCoCartesianEdge_edge_proj_iff_isSemilinearBaseChange`;
* `DerivedGeometry.SemifreePair.exists_edge_eq`;
* `DerivedGeometry.SemifreePair.coe_onDegree_tupleExtension`.
-/

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory InfinityCat
  DerivedGeometry.Koszul

namespace DerivedGeometry

/-- A map of dg modules is a quasi-isomorphism exactly when it is bijective on homology in every
degree. -/
theorem DGModule.quasiIsomorphisms_iff_bijective_homologyMapDegree {k : Type u} [CommRing k]
    {A : CommDGAlgCat.{u} k} {M N : DGModule A.obj} (g : M ⟶ N) :
    DGModule.quasiIsomorphisms A.obj g ↔
      ∀ n, Function.Bijective (DGModule.homologyMapDegree g n) := by
  refine ⟨fun h n => ⟨(injective_iff_map_eq_zero _).2 fun c hc => ?_, fun c => ?_⟩,
    fun h n => ⟨fun y hy => ?_, fun x hx hb => ?_⟩⟩
  · obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective c
    exact (QuotientAddGroup.eq_zero_iff _).2 ((h n).2 x.1 x.2
      ((QuotientAddGroup.eq_zero_iff (DGModule.cyclesMap g n x)).1 hc))
  · obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective c
    obtain ⟨x, hx, hxy⟩ := (h n).1 y.1 y.2
    refine ⟨QuotientAddGroup.mk ⟨x, hx⟩, sub_eq_zero.1 ?_⟩
    rw [DGModule.homologyMapDegree_mk, ← QuotientAddGroup.mk_sub, QuotientAddGroup.eq_zero_iff]
    exact hxy
  · obtain ⟨c, hc⟩ := (h n).2 (QuotientAddGroup.mk ⟨y, hy⟩)
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective c
    rw [DGModule.homologyMapDegree_mk, ← sub_eq_zero, ← QuotientAddGroup.mk_sub,
      QuotientAddGroup.eq_zero_iff] at hc
    exact ⟨x.1, x.2, hc⟩
  · exact (QuotientAddGroup.eq_zero_iff (⟨x, hx⟩ : M.cycles n)).1
      ((injective_iff_map_eq_zero _).1 (h n).1 _
        ((QuotientAddGroup.eq_zero_iff (DGModule.cyclesMap g n ⟨x, hx⟩)).2 hb))

namespace SemifreePair

variable {k : Type u} [CommRing k] {X Y Z : SemifreePair k}

/-- The edges of two maps of pairs and of their composite bound a triangle. -/
theorem exists_triangle (f : X ⟶ Y) (g : Y ⟶ Z) :
    ∃ t : (moduleFamily k) _⦋2⦌, (moduleFamily k).δ 2 t = edge f ∧
      (moduleFamily k).δ 0 t = edge g ∧ (moduleFamily k).δ 1 t = edge (f ≫ g) := by
  let t : (moduleFamily k) _⦋2⦌ := (toFamily k).app (op ⦋2⦌) (ComposableArrows.mk₂ f g)
  have hface : ∀ j : Fin 3, (moduleFamily k).δ j t =
      (toFamily k).app (op ⦋1⦌) ((nerve (SemifreePair k)).δ j (ComposableArrows.mk₂ f g)) :=
    fun j => (SSet.δ_naturality_apply (toFamily k) j _).symm
  exact ⟨t, (hface 2).trans (congrArg _ (nerve.δ₂_mk₂_eq f g)),
    (hface 0).trans (congrArg _ (nerve.δ₀_mk₂_eq f g)),
    (hface 1).trans (congrArg _ (nerve.δ₁_mk₂_eq f g))⟩

/-- A map of pairs is the map to the base change followed by its extension. -/
theorem toBaseChange_comp_baseChangeLift (f : X ⟶ Y) :
    toBaseChange (algMap f) X.module ≫
        ofHom (DGModule.baseChangeLift (DGModuleOver.Hom.algHom f) (DGModuleOver.Hom.map f)) =
      f :=
  DGModuleOver.hom_ext (Category.comp_id _) fun x =>
    congrArg (fun e => e.toLinearMap x) (DGModule.toBaseChangeHom_baseChangeLift
      (DGModuleOver.Hom.algHom f) (DGModuleOver.Hom.map f))

variable {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} {M N : SemifreeModule R.1.obj}

/-- A map of tuples with one module each over the identity of the position is that of a map of
pairs. -/
theorem exists_map_eq (m : @Quiver.Hom (moduleTuples k).Obj _ X.tuple Y.tuple)
    (hm : (moduleTuplesToFinPtd k).map m = 𝟙 _) :
    ∃ f : X ⟶ Y, (toTuples k ⋙ tupleConstantForms k).map f = m := by
  let A' : (semifreeAlgebras k).Obj := Y.alg
  let a : @Quiver.Hom (semifreeAlgebras k).Obj _ X.alg A' :=
    (CoherentNerve.underlying (moduleTuplesToAlgebras k)).map m
  let φ : X.alg.1 ⟶ Y.alg.1 := underlyingAlgMap a
  have ha : a = algebraMapHom φ := Subtype.ext (app_eq_tensorFormsHom a)
  let B : (moduleTuples k).Obj := baseChangeTuple φ 1 fun _ => X.module
  let T : (moduleTuples k).Obj := Y.tuple
  obtain ⟨m', hm', hyv, hcomp⟩ :=
    CoherentNerve.IsStrictlyCoCartesianPair.exists_comp_eq.{u, u + 1} (moduleTuplesToAlgebras k)
      (moduleTuplesToFinPtd k) (isStrictlyCoCartesianPair_baseChangeHom φ 1 fun _ => X.module)
      (Z := T) m (g := 𝟙 A') (β := 𝟙 _) (ha.trans (Category.comp_id _).symm)
      (hm.trans (Category.comp_id _).symm)
  have hA : ∀ n, (m'.1.app n).algHom = 𝟙 ((tensorForms Y.alg.1).obj n) := fun n =>
    congrArg (fun b : A' ⟶ A' => b.1.app n) hm'
  have hI : ∀ n, (m'.1.app n).indexHom = 𝟙 (FinPtd.of.{u} 1) := fun n => by
    have h := congrArg ModuleTuple.Hom.indexHom
      (m'.1.naturality (SimplexCategory.const n.unop ⦋0⦌ 0).op)
    change 𝟙 _ ≫ (m'.1.app n).indexHom = (m'.1.app (op ⦋0⦌)).indexHom ≫ 𝟙 _ at h
    exact (Category.id_comp _).symm.trans (h.trans ((Category.comp_id _).trans hyv))
  obtain ⟨g, hg⟩ := (moduleHom_bijective (R := Y.alg)
    (X.module.baseChange φ.hom : (semifreeModules Y.alg).Obj) Y.module).2
      ⟨m'.1, fun n _ => ⟨hA n, hI n⟩⟩
  refine ⟨toBaseChange φ X.module ≫ ofHom g, ?_⟩
  refine ((toTuples k ⋙ tupleConstantForms k).map_comp _ _).trans (Eq.trans ?_ hcomp)
  refine congrArg₂ (fun u (v : B ⟶ T) => u ≫ v) (map_toBaseChange φ X.module)
    ((map_ofHom g).trans ?_)
  rw [hg]
  exact Subtype.ext rfl

/-- The extension of a map of pairs to a level of forms, on the constants of degree `e`. -/
theorem coe_onDegree_tupleExtension (f : X ⟶ Y) (n : SimplexCategoryᵒᵖ) (a : Fin 1)
    (h : fibre (tupleExtension (tupleHom f) n).indexHom a = {a}) {e : ℤ}
    {u : X.module.toDGModule.carrier} (hu : u ∈ X.module.toDGModule.deg e) :
    (ModuleTuple.onDegree (tupleExtension (tupleHom f) n) h e
        ⟨X.module.toBaseChange ((constIncl X.alg.1).app n).hom u,
          X.module.toBaseChange_mem _ hu⟩).1 =
      Y.module.toBaseChange ((constIncl Y.alg.1).app n).hom (DGModuleOver.Hom.apply f u) := by
  let x : ∀ b : Fin 1, ((X.tuple.toModuleTuple).obj b).Homog :=
    DGModule.slot (fun _ => ⟨0, 0, zero_mem _⟩) a ⟨e, u, hu⟩
  have hx : x a = ⟨e, u, hu⟩ := Function.update_self ..
  refine (ModuleTuple.coe_onDegree _ h e _
    (baseChangeElements X.tuple.obj ((constIncl X.alg.1).app n).hom x) ?_).trans ?_
  · exact DGModule.Homog.ext (congrArg DGModule.Homog.degree hx :)
      (congrArg (fun z : (X.module.toDGModule).Homog =>
        X.module.toBaseChange ((constIncl X.alg.1).app n).hom z.val) hx :)
  refine ((SemifreeTuple.constants_comp_maps (tupleExtension (tupleHom f) n) a x).symm.trans
    (congrArg (fun G : X.tuple.toModuleTuple ⟶ Y.tuple.level n => (G.maps a).toFun x)
      (constants_tupleExtension (tupleHom f) n))).trans ?_
  change ((crossing _ _ _).negOnePow : ℤ) •
    Y.module.toBaseChange ((constIncl Y.alg.1).app n).hom (DGModuleOver.Hom.apply f (x a).val) = _
  rw [show crossing (tupleHom f).indexHom _ _ = 0 from Koszul.crossing_id_eq_zero _ _,
    Int.negOnePow_zero, Units.val_one, one_smul, hx]

/-- Every edge between single modules is the edge of a map of pairs. -/
theorem exists_edge_eq (e : (singleModules k : SSet.{u + 1}) _⦋1⦌) :
    ∃ (X Y : SemifreePair k) (f : X ⟶ Y), edge f = e.1 := by
  let S : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 2)))
    (moduleTuples k).Obj := e.1
  have hN := (mem_ofSimplex_vertex_iff (NFin.pt.{u + 1} 1) _).1 e.2
  let P₀ : SemifreeTuple k := S.obj ⟨⟨0⟩⟩
  let P₁ : SemifreeTuple k := S.obj ⟨⟨1⟩⟩
  let m : @Quiver.Hom (moduleTuples k).Obj _ P₀ P₁ := (CoherentNerve.underlying S).map
    (CoherentNerve.edgePath (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2)))
  have h₀ : FinPtd.of.{u + 1} P₀.index.card = FinPtd.of 1 :=
    congrArg (fun F : ComposableArrows FinPtd.{u + 1} 1 => F.obj 0) hN
  have h₁ : FinPtd.of.{u + 1} P₁.index.card = FinPtd.of 1 :=
    congrArg (fun F : ComposableArrows FinPtd.{u + 1} 1 => F.obj 1) hN
  have hmap : (moduleTuplesToFinPtd k).map m = eqToHom h₀ ≫ 𝟙 _ ≫ eqToHom h₁.symm :=
    Functor.congr_hom hN (homOfLE (Fin.zero_le (1 : Fin 2)))
  suffices ∀ (P Q : SemifreeTuple k) (hP : FinPtd.of.{u + 1} P.index.card = FinPtd.of 1)
      (hQ : FinPtd.of.{u + 1} Q.index.card = FinPtd.of 1)
      (m : @Quiver.Hom (moduleTuples k).Obj _ P Q),
      (moduleTuplesToFinPtd k).map m = eqToHom hP ≫ 𝟙 _ ≫ eqToHom hQ.symm →
      ∃ (X Y : SemifreePair k) (f : X ⟶ Y), edge f =
        (CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌) (ComposableArrows.mk₁ m) by
    obtain ⟨X, Y, f, hf⟩ := this P₀ P₁ h₀ h₁ m hmap
    exact ⟨X, Y, f, hf.trans (CoherentNerve.eq_ofOrderFunctor_mk₁ S).symm⟩
  rintro ⟨A, ⟨p⟩, objP⟩ ⟨B, ⟨q⟩, objQ⟩ hP hQ m hm
  obtain rfl : p = 1 := congrArg (fun j : FinPtd.{u + 1} => j.card) hP
  obtain rfl : q = 1 := congrArg (fun j : FinPtd.{u + 1} => j.card) hQ
  obtain ⟨M, rfl⟩ : ∃ M, objP = fun _ => M :=
    ⟨objP 0, funext fun i => congrArg objP (Fin.fin_one_eq_zero i)⟩
  obtain ⟨N, rfl⟩ : ∃ N, objQ = fun _ => N :=
    ⟨objQ 0, funext fun i => congrArg objQ (Fin.fin_one_eq_zero i)⟩
  obtain ⟨f, hf⟩ := exists_map_eq (X := ⟨A, M⟩) (Y := ⟨B, N⟩) m
    (hm.trans ((Category.id_comp _).trans (Category.comp_id _)))
  refine ⟨_, _, f, congrArg ((CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌))
    (ComposableArrows.ext₁ rfl rfl ?_)⟩
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact hf

variable [Algebra ℚ k]

/-- A map over one algebra whose class in the homotopy category of modules is invertible is a
quasi-isomorphism. -/
theorem quasiIsomorphisms_of_isInvertibleEdge {g : M.toDGModule ⟶ N.toDGModule}
    (hg : (moduleCategory R).IsInvertibleEdge
      (chainMapEdge (R := R) (DGModule.homCycleOfHom g)).edge) :
    DGModule.quasiIsomorphisms R.1.obj g := by
  have := quasicategory_moduleCategory R
  obtain ⟨y, hy₁, hy₂⟩ := ((SSet.isInvertibleEdge_iff_isIso_homMk _).1 hg).out
  obtain ⟨c, rfl⟩ := exists_homMk_chainMapEdge (R := R) (P := N) (Q := M) y
  obtain ⟨g', rfl⟩ := exists_homCycleOfHom_eq c
  have key : ∀ {P Q : SemifreeModule R.1.obj} (p : P.toDGModule ⟶ Q.toDGModule)
      (p' : Q.toDGModule ⟶ P.toDGModule),
      Truncated.HomotopyCategory.homMk
          (chainMapEdge (R := R) (DGModule.homCycleOfHom p)).toTruncated ≫
          Truncated.HomotopyCategory.homMk
            (chainMapEdge (R := R) (DGModule.homCycleOfHom p')).toTruncated =
          𝟙 (SSet.hoObj (moduleObject R P)) →
      ∀ n, ∀ x ∈ P.toDGModule.cycles n,
        p'.toLinearMap (p.toLinearMap x) - x ∈ P.toDGModule.boundaries n := by
    intro P Q p p' h n x hx
    have h := homMk_chainMapEdge_eq_iff.1
      (((homMk_chainMapEdge_comp _ _).symm.trans h).trans homMk_chainMapEdge_id.symm)
    obtain ⟨w, hw, hwd⟩ := (DGModule.homClass_eq_zero_iff _).1
      ((QuotientAddGroup.mk_sub _ _ _).trans (sub_eq_zero.2 h))
    refine AddSubgroup.mem_map.2 ⟨w x, ?_, ?_⟩
    · have := hw.1 hx.1
      rwa [show n + (0 + 1) = n + 1 by ring] at this
    · have e := DFunLike.congr_fun hwd x
      rw [DGModule.homD_apply, show P.toDGModule.d x = 0 from hx.2, map_zero, smul_zero,
        sub_zero] at e
      exact e
  have hgg' := key g g' hy₁
  have hg'g := key g' g hy₂
  refine fun n => ⟨fun y hy => ⟨g'.toLinearMap y, DGModule.map_mem_cycles g' hy, hg'g n y hy⟩,
    fun x hx hb => ?_⟩
  have := sub_mem (DGModule.map_mem_boundaries g' hb) (hgg' n x hx)
  rwa [sub_sub_cancel] at this

/-- A map over one algebra with a coCartesian edge is a quasi-isomorphism. -/
theorem quasiIsomorphisms_of_isCoCartesianEdge {g : M.toDGModule ⟶ N.toDGModule}
    (hg : IsCoCartesianEdge (moduleFamilyProj k) (edge (ofHom g))) :
    DGModule.quasiIsomorphisms R.1.obj g := by
  refine quasiIsomorphisms_of_isInvertibleEdge ?_
  let s : (DGAlgebra k ⊗ NFin.{u + 1}) _⦋0⦌ := (algebraVertex R, NFin.pt 1)
  let e₀ := (chainMapEdge (R := R) (DGModule.homCycleOfHom g)).edge
  have hmem : (moduleCategoryIncl R).app (op ⦋1⦌) e₀ ∈
      (fibre (moduleFamilyProj k) s).obj (op ⦋1⦌) :=
    (mem_ofSimplex_vertex_iff s _).2 (Prod.ext ((mem_ofSimplex_vertex_iff _ _).1 e₀.1.2)
      ((mem_ofSimplex_vertex_iff _ _).1 e₀.2))
  let L : (fibre (moduleFamilyProj k) s : SSet.{u + 1}) ⟶ moduleCategory R :=
    Subcomplex.lift (Subcomplex.lift (fibre (moduleFamilyProj k) s).ι (by
      rintro d _ ⟨x, rfl⟩
      exact (mem_ofSimplex_vertex_iff _ _).2
        (congrArg Prod.fst ((mem_ofSimplex_vertex_iff s _).1 x.2)))) (by
      rintro d _ ⟨x, rfl⟩
      exact (mem_ofSimplex_vertex_iff _ _).2
        (congrArg Prod.snd ((mem_ofSimplex_vertex_iff s _).1 x.2)))
  let e' : (fibre (moduleFamilyProj k) s : SSet.{u + 1}) _⦋1⦌ := ⟨_, hmem⟩
  have := innerFibration_moduleFamilyProj k
  have hI := LocalizationExistence.isInvertibleEdge_app L (e := e')
    (IsCoCartesianEdge.invStruct_fibre (Edge.mk' e') (by rwa [edge_ofHom] at hg))
  rwa [show L.app (op ⦋1⦌) e' = e₀ from Subtype.ext (Subtype.ext rfl)] at hI

/-- The edge of a semilinear map is coCartesian over semifree algebras times pointed finite sets
exactly when its extension to the base change is a quasi-isomorphism. -/
theorem isCoCartesianEdge_edge_proj_iff (f : X ⟶ Y) :
    IsCoCartesianEdge (moduleFamilyProj k) (edge f) ↔
      DGModule.quasiIsomorphisms Y.alg.1.obj
        (DGModule.baseChangeLift (DGModuleOver.Hom.algHom f) (DGModuleOver.Hom.map f)) := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : Quasicategory InfinityCat.NFin.{u + 1} :=
    inferInstanceAs (Quasicategory (nerve InfinityCat.FinPtd.{u + 1}))
  have := InfinityCat.quasicategory_tensorObj (DGAlgebra k) InfinityCat.NFin.{u + 1}
  have hp := innerFibration_moduleFamilyProj k
  let b := toBaseChange (algMap f) X.module
  let q := ofHom (DGModule.baseChangeLift (DGModuleOver.Hom.algHom f) (DGModuleOver.Hom.map f))
  obtain ⟨t, h₂, h₀, h₁⟩ := exists_triangle b q
  replace h₁ : (moduleFamily k).δ 1 t = edge f :=
    h₁.trans (congrArg edge (toBaseChange_comp_baseChangeLift f))
  have hb : IsCoCartesianEdge (moduleFamilyProj k) ((moduleFamily k).δ 2 t) := by
    rw [h₂, edge_toBaseChange]
    exact isCoCartesianEdge_baseChangeEdge_proj _ 1 _
  refine ⟨fun h => quasiIsomorphisms_of_isCoCartesianEdge ?_, isCoCartesianEdge_edge_proj f⟩
  rw [← h₁] at h
  have := IsCoCartesianEdge.second_of_triangle hp t hb h
  rwa [h₀] at this

/-- Over a flat map of algebras the edge of a semilinear map is coCartesian exactly when the map
exhibits the homology of the target as the base change of that of the source. -/
theorem isCoCartesianEdge_edge_proj_iff_isSemilinearBaseChange (f : X ⟶ Y)
    (hf : CommDGAlgCat.IsFlatMap (algMap f)) :
    IsCoCartesianEdge (moduleFamilyProj k) (edge f) ↔
      ∀ n, (DGModule.homologyMapAlong (algMap f) (DGModuleOver.Hom.map f)
        n).IsSemilinearBaseChange := by
  rw [isCoCartesianEdge_edge_proj_iff, DGModule.quasiIsomorphisms_iff_bijective_homologyMapDegree]
  refine forall_congr' fun n => Iff.symm ?_
  refine (SemifreeModule.isSemilinearBaseChange_baseChangeHomology hf X.module n).bijective_iff
    (DGModule.homologyMapDegree (DGModule.baseChangeLift (DGModuleOver.Hom.algHom f)
      (DGModuleOver.Hom.map f)) n) _ fun c => ?_
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective c
  exact congrArg QuotientAddGroup.mk (Subtype.ext (congrArg (fun e => e.toLinearMap x.1)
    (DGModule.toBaseChangeHom_baseChangeLift (DGModuleOver.Hom.algHom f)
      (DGModuleOver.Hom.map f))))

end SemifreePair

end DerivedGeometry
