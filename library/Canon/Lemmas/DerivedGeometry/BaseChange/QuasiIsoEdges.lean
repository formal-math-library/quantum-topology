import Canon.Lemmas.DerivedGeometry.BaseChange.SemifreeLift
import Canon.Lemmas.DerivedGeometry.DG.ModuleTransports
import Canon.Lemmas.DerivedGeometry.DGModule.MappingHomotopy
import Canon.Lemmas.DerivedGeometry.DGModule.RestrictionCartesian
import Canon.Lemmas.DerivedGeometry.FlatDescent.CoCartesianEdges
import Canon.Lemmas.InfinityCat.CartesianEdgeDual

/-!
# Cartesian edges between single modules are the quasi-isomorphisms

An edge of single modules is the edge of a semilinear map of semifree modules.  It is Cartesian
over semifree algebras exactly when the map is a quasi-isomorphism from the source to the
restriction of scalars of the target: factor the map through a semifree resolution of the
restriction, whose edge is Cartesian.

## Main definitions and results

* `DerivedGeometry.SemifreePair.toSingle`: pairs as simplices of the family of single modules.
* `DerivedGeometry.SemifreePair.isCartesianEdge_edgeOne_iff`: Cartesian edges.
* `DerivedGeometry.SemifreePair.isQuasiIsoEdge_edge_iff`: quasi-isomorphism edges.
-/

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory InfinityCat
  DerivedGeometry.Koszul

namespace DerivedGeometry.SemifreePair

variable {k : Type u} [CommRing k]

section LevelZero

variable {R : CommDGAlgCat.{u} k} {M : SemifreeModule R.obj} {n : ℤ}
  {u : M.toDGModule.carrier}

/-- The cycles on a point are those of the module. -/
theorem mem_cycles_toLevel_zero_iff :
    DGModule.toLevel M (op ⦋0⦌) u ∈ (DGModule.levelMod M (op ⦋0⦌)).toDGModule.cycles n ↔
      u ∈ M.toDGModule.cycles n := by
  have hd : (DGModule.levelMod M (op ⦋0⦌)).toDGModule.d (DGModule.toLevel M (op ⦋0⦌) u) =
      DGModule.toLevel M (op ⦋0⦌) (M.toDGModule.d u) := (M.toBaseChange_d ((constIncl R).app (op ⦋0⦌)).hom u).symm
  refine ⟨fun h => ⟨DGModule.mem_degSubgroup_of_toBaseChange_mem h.1, ?_⟩,
    fun h => ⟨M.toBaseChange_mem _ h.1, ?_⟩⟩
  · exact DGModule.toLevel_bijective_zero.1
      (hd.symm.trans ((AddMonoidHom.mem_ker.1 h.2).trans (map_zero _).symm))
  · exact AddMonoidHom.mem_ker.2
      (hd.trans ((congrArg _ (AddMonoidHom.mem_ker.1 h.2)).trans (map_zero _)))

/-- The boundaries on a point are those of the module. -/
theorem mem_boundaries_toLevel_zero_iff :
    DGModule.toLevel M (op ⦋0⦌) u ∈ (DGModule.levelMod M (op ⦋0⦌)).toDGModule.boundaries n ↔
      u ∈ M.toDGModule.boundaries n := by
  have hd : ∀ v, (DGModule.levelMod M (op ⦋0⦌)).toDGModule.d (DGModule.toLevel M (op ⦋0⦌) v) =
      DGModule.toLevel M (op ⦋0⦌) (M.toDGModule.d v) := fun v =>
    (M.toBaseChange_d ((constIncl R).app (op ⦋0⦌)).hom v).symm
  refine ⟨fun ⟨w, hw, hwd⟩ => ?_, fun ⟨w, hw, hwd⟩ =>
    ⟨_, M.toBaseChange_mem _ hw, (hd w).trans (congrArg _ hwd)⟩⟩
  obtain ⟨v, rfl⟩ := DGModule.toLevel_bijective_zero.2 w
  exact ⟨v, DGModule.mem_degSubgroup_of_toBaseChange_mem hw,
    DGModule.toLevel_bijective_zero.1 ((hd v).symm.trans hwd)⟩

end LevelZero

theorem toFamily_comp_toNFin :
    toFamily k ≫ moduleFamilyToNFin k = SSet.const (NFin.pt.{u + 1} 1) := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
  refine (CoherentNerve.toNerveApp_ofOrderFunctor (isConstantOnEdges_moduleTuplesToFinPtd k)
    d.unop.len _).trans ?_
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun i j e => heq_of_eq ?_
  exact tupleExtension_indexHom (tupleHom (X := x.obj i) (Y := x.obj j) (x.map e)) (op ⦋0⦌)

variable (k) in
/-- Pairs, as simplices of the family of single modules. -/
noncomputable def toSingle :
    nerve (SemifreePair k) ⟶ (singleModules k : SSet.{u + 1}) :=
  Subcomplex.lift (toFamily k) (range_le_fibre _ _ _ (toFamily_comp_toNFin (k := k)))

variable {X Y : SemifreePair k}

/-- The edge of a map of pairs between single modules. -/
noncomputable abbrev edgeOne (f : X ⟶ Y) : (singleModules k : SSet.{u + 1}) _⦋1⦌ :=
  (toSingle k).app (op ⦋1⦌) (ComposableArrows.mk₁ f)

theorem edgeOne_val (f : X ⟶ Y) : (edgeOne f).1 = edge f := rfl

/-- Every edge of single modules is that of a map of pairs. -/
theorem exists_edgeOne_eq (e : (singleModules k : SSet.{u + 1}) _⦋1⦌) :
    ∃ (X Y : SemifreePair k) (f : X ⟶ Y), edgeOne f = e := by
  obtain ⟨X, Y, f, hf⟩ := exists_edge_eq e
  exact ⟨X, Y, f, Subtype.ext hf⟩

/-- The edge of a map into a restriction of scalars is the restriction edge. -/
theorem restrictionEdge_eq_edge {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (φ : R.1 ⟶ Y.alg.1) (M : SemifreeModule R.1.obj)
    (q : M.toDGModule ⟶ Y.module.toDGModule.restrictScalars φ.hom) :
    restrictionEdge (Y := Y.tuple) φ (fun _ => M) (fun _ => q) =
      edge (show (⟨R, M⟩ : SemifreePair k) ⟶ Y from ⟨φ.hom, q⟩) := by
  let f : (⟨R, M⟩ : SemifreePair k) ⟶ Y := ⟨φ.hom, q⟩
  refine congrArg ((CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌))
    (ComposableArrows.ext₁ rfl rfl ?_)
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  refine Subtype.ext (NatTrans.ext (funext fun n => ?_))
  show restrictionLevelHom (Y := Y.tuple) φ (fun _ => M) (fun _ => q) n =
    tupleExtension (tupleHom f) n
  refine SemifreeTuple.hom_ext_constants (tupleExtension_algHom (tupleHom f) n).symm
    (tupleExtension_indexHom (tupleHom f) n).symm ?_
  refine Eq.trans ?_ (constants_tupleExtension (tupleHom f) n).symm
  refine ModuleTuple.Hom.ext (constIncl_formsMap φ n) ?_ fun a x => ?_
  · rfl
  · refine (SemifreeTuple.constants_comp_maps (X := (⟨R, FinPtd.of 1, fun _ => M⟩ :
      SemifreeTuple k)) (restrictionLevelHom (Y := Y.tuple) φ (fun _ => M) (fun _ => q) n)
      a x).trans ?_
    refine ((isLevelwiseMap_restrictionLevel (Y := Y.tuple) φ (fun _ => M) (fun _ => q) a).constants
      n (x a).val).trans ?_
    show _ = ((crossing _ _ _).negOnePow : ℤ) • _
    rw [show crossing (tupleHom f).indexHom _ _ = 0 from Koszul.crossing_id_eq_zero _ _,
      Int.negOnePow_zero, Units.val_one, one_smul]
    rfl

variable [Algebra ℚ k]

/-- A semilinear map is a quasi-isomorphism to the restriction exactly when its edge is
Cartesian over semifree algebras. -/
theorem isCartesianEdge_edgeOne_iff (f : X ⟶ Y) :
    SSet.IsCartesianEdge (moduleOneProj k) (edgeOne f) ↔
      DGModule.quasiIsomorphisms X.alg.1.obj (DGModuleOver.Hom.map f) := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : Quasicategory InfinityCat.NFin.{u + 1} :=
    inferInstanceAs (Quasicategory (nerve InfinityCat.FinPtd.{u + 1}))
  have := InfinityCat.quasicategory_tensorObj (DGAlgebra k) InfinityCat.NFin.{u + 1}
  obtain ⟨R, M⟩ := X
  let φ : R.1 ⟶ Y.alg.1 := algMap f
  obtain ⟨M', q, hq⟩ := DGModule.exists_semifree_resolution
    (Y.module.toDGModule.restrictScalars φ.hom)
  obtain ⟨g, hg⟩ := M.exists_comp_eq hq (DGModuleOver.Hom.map f)
  let qp : (⟨R, M'⟩ : SemifreePair k) ⟶ Y := ⟨φ.hom, q⟩
  have hgq : ofHom g ≫ qp = f := DGModuleOver.hom_ext (Category.id_comp _) fun x =>
    congrArg (fun e => e.toLinearMap x) hg
  have hproj := innerFibration_moduleFamilyProj k
  have hqC : SSet.IsCartesianEdge (moduleFamilyProj k) (edge qp) := by
    rw [← restrictionEdge_eq_edge]
    exact isCartesianEdge_restrictionEdge _ _ _ fun _ => hq
  have hone : InnerFibration (moduleOneProj k) :=
    ⟨MorphismProperty.of_isPullback (isPullback_moduleOneProj (k := k)) hproj.mem⟩
  have hbase : ∀ {e : (singleModules k : SSet.{u + 1}) _⦋1⦌},
      SSet.IsCartesianEdge (moduleFamilyProj k) e.1 →
        SSet.IsCartesianEdge (moduleOneProj k) e := fun {e} he => by
    have : (opFunctor.{u + 1}).IsEquivalence := opEquivalence.isEquivalence_functor
    rw [isCartesianEdge_iff_isCoCartesianEdge_op] at he ⊢
    exact IsCoCartesianEdge.of_isPullback
      ((isPullback_moduleOneProj (k := k)).map opFunctor) he
  let t : (singleModules k : SSet.{u + 1}) _⦋2⦌ :=
    (toSingle k).app (op ⦋2⦌) (ComposableArrows.mk₂ (ofHom g) qp)
  have hface : ∀ j : Fin 3, (singleModules k : SSet.{u + 1}).δ j t =
      (toSingle k).app (op ⦋1⦌)
        ((nerve (SemifreePair k)).δ j (ComposableArrows.mk₂ (ofHom g) qp)) :=
    fun j => (SSet.δ_naturality_apply (toSingle k) j _).symm
  have h₂ : (singleModules k : SSet.{u + 1}).δ 2 t = edgeOne (ofHom g) := by
    rw [hface, nerve.δ₂_mk₂_eq]
  have h₀ : (singleModules k : SSet.{u + 1}).δ 0 t = edgeOne qp := by
    rw [hface, nerve.δ₀_mk₂_eq]
  have h₁ : (singleModules k : SSet.{u + 1}).δ 1 t = edgeOne f := by
    rw [hface, nerve.δ₁_mk₂_eq, hgq]
  have hqi : DGModule.quasiIsomorphisms R.1.obj (DGModuleOver.Hom.map f) ↔
      DGModule.quasiIsomorphisms R.1.obj g := by
    rw [← hg]
    exact ⟨fun h => (DGModule.quasiIsomorphisms R.1.obj).of_postcomp g q hq.quasiIsomorphisms h,
      fun h => (DGModule.quasiIsomorphisms R.1.obj).comp_mem g q h hq.quasiIsomorphisms⟩
  rw [hqi]
  refine ⟨fun hf => ?_, fun h => ?_⟩
  · rw [← h₁] at hf
    have hgC := IsCartesianEdge.first_of_triangle hone t (h₀ ▸ hbase hqC) hf
    rw [h₂] at hgC
    have hinv := IsCartesianEdge.isInvertibleEdge_of_degenerate hone
      (SSet.Edge.mk' (edgeOne (ofHom g))) hgC (s := algebraVertex R)
      ((congrArg ((moduleFamilyToAlgebra k).app (op ⦋1⦌)) (edge_ofHom g)).trans
        ((mem_ofSimplex_vertex_iff _ _).1
          (chainMapEdge (R := R) (DGModule.homCycleOfHom g)).edge.1.2))
    refine quasiIsomorphisms_of_isCoCartesianEdge ?_
    have hX : Quasicategory (moduleFamily k) := quasicategory_of_innerFibration (moduleFamilyProj k)
    obtain ⟨a, b, ⟨c⟩, ⟨c'⟩⟩ := hinv.map (singleModules k).ι
    obtain ⟨I⟩ := SSet.isInvertibleEdge_of_left_right _ c c'
    exact isCoCartesianEdge_of_isInvertibleEdge hproj
      ((SSet.Edge.mk' (edgeOne (ofHom g))).map (singleModules k).ι) ⟨I⟩
  · rw [← h₁]
    refine IsCartesianEdge.long_of_triangle hone t (h₀ ▸ hbase hqC) (h₂ ▸ hbase ?_)
    obtain ⟨I⟩ := isInvertibleEdge_edge_ofHom h
    exact isCartesianEdge_of_isInvertibleEdge hproj (SSet.Edge.mk' (edge (ofHom g)))
      (InfinityCat.isInvertibleEdge_of_edge_eq rfl ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩)

omit [Algebra ℚ k] in
/-- The edge of a semilinear map is a quasi-isomorphism exactly when the map is one. -/
theorem isQuasiIsoEdge_edge_iff (f : X ⟶ Y) :
    IsQuasiIsoEdge (edge f) ↔
      DGModule.quasiIsomorphisms X.alg.1.obj (DGModuleOver.Hom.map f) := by
  have e : IsQuasiIsoEdge (edge f) ↔
      ModuleTuple.IsQuasiIso (((toTuples k ⋙ tupleConstantForms k).map f).1.app (op ⦋0⦌)) :=
    iff_of_eq (congrArg (fun m : @Quiver.Hom (moduleTuples k).Obj _ X.tuple Y.tuple =>
        ModuleTuple.IsQuasiIso (m.1.app (op ⦋0⦌)))
      (CoherentNerve.underlying_ofOrderFunctor_map_edgePath _ _ _ _))
  let G := tupleExtension (tupleHom f) (op ⦋0⦌)
  let tX := X.module.toBaseChange ((constIncl X.alg.1).app (op ⦋0⦌)).hom
  let tY := Y.module.toBaseChange ((constIncl Y.alg.1).app (op ⦋0⦌)).hom
  have hX : Function.Bijective tX := DGModule.toLevel_bijective_zero
  have hY : Function.Bijective tY := DGModule.toLevel_bijective_zero
  have hfib : ∀ a : Fin 1, fibre G.indexHom a = {a} := fun a => by
    rw [show G.indexHom = 𝟙 _ from tupleExtension_indexHom _ _]
    exact ModuleTuple.fibre_id.{u} a
  have hval : ∀ (a : Fin 1) {n : ℤ} (u : X.module.toDGModule.carrier)
      (hu : u ∈ X.module.toDGModule.deg n),
      (G.maps a).single a n (tX u) (X.module.toBaseChange_mem _ hu) =
        tY (DGModuleOver.Hom.apply f u) := fun a n u hu =>
    (rfl : _ = (ModuleTuple.onDegree G (hfib a) n ⟨tX u, X.module.toBaseChange_mem _ hu⟩).1).trans
      (coe_onDegree_tupleExtension f (op ⦋0⦌) a (hfib a) hu)
  have hcycX : ∀ (a : Fin 1) (n : ℤ) u,
      (tX u ∈ ((X.tuple.level (op ⦋0⦌)).obj a).cycles n ↔ u ∈ X.module.toDGModule.cycles n) :=
    fun a n u => mem_cycles_toLevel_zero_iff
  have hcycY : ∀ (a : Fin 1) (n : ℤ) u,
      (tY u ∈ ((Y.tuple.level (op ⦋0⦌)).obj a).cycles n ↔ u ∈ Y.module.toDGModule.cycles n) :=
    fun a n u => mem_cycles_toLevel_zero_iff
  have hbX : ∀ (a : Fin 1) (n : ℤ) u, (tX u ∈ ((X.tuple.level (op ⦋0⦌)).obj a).boundaries n ↔
      u ∈ X.module.toDGModule.boundaries n) := fun a n u => mem_boundaries_toLevel_zero_iff
  have hbY : ∀ (a : Fin 1) (n : ℤ) u, (tY u ∈ ((Y.tuple.level (op ⦋0⦌)).obj a).boundaries n ↔
      u ∈ Y.module.toDGModule.boundaries n) := fun a n u => mem_boundaries_toLevel_zero_iff
  rw [e]
  show IsIso G.indexHom ∧
      (∀ a j : Fin 1, G.indexHom a = some j → (G.maps j).IsQuasiIsoAt a) ↔ _
  refine ⟨fun ⟨_, h⟩ n => ?_, fun h => ⟨?_, fun a j hj n => ?_⟩⟩
  · have hj : G.indexHom (0 : Fin 1) = some (0 : Fin 1) := by
      rw [show G.indexHom = 𝟙 _ from tupleExtension_indexHom _ _]
      rfl
    obtain ⟨hs, hi⟩ := h 0 0 hj n
    refine ⟨fun y hy => ?_, fun x hx hb => ?_⟩
    · obtain ⟨x, hx, hxy⟩ := hs (tY y) ((hcycY 0 n y).2 hy)
      obtain ⟨u, rfl⟩ := hX.2 x
      have hu := (hcycX 0 n u).1 hx
      refine ⟨u, hu, (hbY 0 n _).1 ?_⟩
      exact ((map_sub tY _ y).trans (congrArg (· - tY y) (hval 0 u hu.1).symm)).symm ▸ hxy
    · exact (hbX 0 n x).1 (hi (tX x) ((hcycX 0 n x).2 hx) ((hval 0 x hx.1).symm ▸
        (hbY 0 n _).2 hb))
  · rw [show G.indexHom = 𝟙 _ from tupleExtension_indexHom _ _]
    exact inferInstanceAs (IsIso (𝟙 (FinPtd.of.{u} 1)))
  · obtain rfl : a = j := Subsingleton.elim (α := Fin 1) _ _
    refine ⟨fun y hy => ?_, fun x hx hb => ?_⟩
    · obtain ⟨w, rfl⟩ := hY.2 y
      obtain ⟨u, hu, hb⟩ := (h n).1 w ((hcycY a n w).1 hy)
      refine ⟨tX u, (hcycX a n u).2 hu, ?_⟩
      rw [hval a u hu.1]
      exact (map_sub tY _ w) ▸ (hbY a n _).2 hb
    · obtain ⟨u, rfl⟩ := hX.2 x
      have hu := (hcycX a n u).1 hx
      rw [hval a u hu.1] at hb
      exact (hbX a n u).2 ((h n).2 u hu ((hbY a n _).1 hb))

end DerivedGeometry.SemifreePair
