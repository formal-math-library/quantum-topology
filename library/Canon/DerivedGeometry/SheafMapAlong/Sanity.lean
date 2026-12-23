import Canon.DerivedGeometry.NegatedSheaves.Sanity
import Canon.DerivedGeometry.SheafMapAlong
import Canon.Lemmas.DerivedGeometry.SmoothDescent.SheafPointBaseChange
import Canon.Lemmas.DerivedGeometry.SmoothDescent.SignTwistedDatum

/-!
# Tests for the map of a sheaf along a map of points

Along every map of dg points a sheaf has exactly one map.  It runs between the values of the sheaf,
over the map of algebras, its linear extension to the pullback is a quasi-isomorphism, it is the
identity along constant maps, and along triangles the maps compose on homology.  The edge of a map
does not depend on how the map is extended to the polynomial forms.

The structure sheaf sends the generator to the generator, and along a loop of the classifying space
of the signs its map is the identity; the sheaf twisted by the signs has negation there.
-/

namespace DerivedGeometry.SheafMapAlongSanity

universe u

open CategoryTheory Simplicial Opposite SSet Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- Along every map of dg points a sheaf has a map. -/
theorem exists_isMapAlong (Y : Prestack k) (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌)
    {v w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (E : SSet.Edge v w) :
    ∃ (P Q : SemifreePair k) (f : P ⟶ Q), IsMapAlong Y F E f :=
  ⟨_, _, sheafEdge F E, SemifreePair.edge_edgeMap (E.map (sheafSingle F))⟩

/-- A map of dg points has at most one map of the sheaf along it. -/
theorem isMapAlong_unique (Y : Prestack k) (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌)
    {v w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (E : SSet.Edge v w) {P Q : SemifreePair k}
    {f g : P ⟶ Q} (hf : IsMapAlong Y F E f) (hg : IsMapAlong Y F E g) : f = g :=
  Arrow.mk_injective _ _ (SemifreePair.arrowMk_eq_of_edge_eq f g (hf.trans hg.symm))

section General

variable (Y : Prestack k) (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌)
  {v w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (E : SSet.Edge v w) {P Q : SemifreePair k}

/-- A map of semifree modules has exactly one extension to the forms on all simplices that agrees
with it on the constants, and it lies along a map of dg points exactly when the edge of that
extension is the value of the sheaf there. -/
theorem isMapAlong_iff_extension (f : P ⟶ Q) :
    ∃ G : Quiver.Hom (V := (moduleTuples k).Obj) P.tuple Q.tuple,
      (∀ G' : Quiver.Hom (V := (moduleTuples k).Obj) P.tuple Q.tuple,
        (∀ n, P.tuple.constants n ≫ G'.1.app n =
          SemifreePair.tupleHom f ≫ Q.tuple.constants n) ↔ G' = G) ∧
      (IsMapAlong Y F E f ↔
        (CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌) (ComposableArrows.mk₁ G) =
          (sectionMap Y F).app _ E.edge) := by
  refine ⟨(SemifreePair.toTuples k ⋙ tupleConstantForms k).map f, fun G' => ⟨fun h => ?_, ?_⟩, ?_⟩
  · refine Subtype.ext (NatTrans.ext (funext fun n => ?_))
    refine SemifreeTuple.hom_ext_constants ?_ ?_
      ((h n).trans (constants_tupleExtension (SemifreePair.tupleHom f) n).symm)
    · refine Eq.trans ?_ (tupleExtension_algHom (SemifreePair.tupleHom f) n).symm
      refine CommDGAlgCat.tensor_hom_ext ?_ ?_
      · exact (congrArg ModuleTuple.Hom.algHom (h n)).trans (constIncl_formsMap _ n).symm
      · exact (G'.2 n (SimplexCategory.const n.unop ⦋0⦌ 0).op).trans (formsIncl_formsMap _ n).symm
    · refine Eq.trans ?_ (tupleExtension_indexHom (SemifreePair.tupleHom f) n).symm
      exact (Category.id_comp _).symm.trans
        ((congrArg ModuleTuple.Hom.indexHom (h n)).trans (Category.comp_id _))
  · rintro rfl n
    exact constants_tupleExtension (SemifreePair.tupleHom f) n
  · refine Eq.congr ?_ rfl
    refine congrArg ((CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌)) ?_
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The map lies between the values of the sheaf at the two points, over the map of algebras. -/
theorem ends_of_isMapAlong {f : P ⟶ Q} (hf : IsMapAlong Y F E f) :
    P.tuple = valueTuple Y F v ∧ Q.tuple = valueTuple Y F w ∧
      (algebraEdge (SemifreePair.algMap f)).edge = (dgPoints.algebra Y).app _ E.edge := by
  have h := arrowMk_sheafEdge F E f hf
  obtain rfl : sheafPair F v = P := congrArg (fun a : Arrow (SemifreePair k) => a.left) h
  obtain rfl : sheafPair F w = Q := congrArg (fun a : Arrow (SemifreePair k) => a.right) h
  obtain rfl := Arrow.mk_injective _ _ h
  exact ⟨tuple_sheafPair F v, tuple_sheafPair F w, algebraEdge_sheafEdge F E⟩

/-- The map identifies the pullback of the first module with the second: its linear extension to
the base change is a quasi-isomorphism. -/
theorem quasiIsomorphisms_of_isMapAlong {f : P ⟶ Q} (hf : IsMapAlong Y F E f) :
    DGModule.quasiIsomorphisms Q.alg.1.obj
      (DGModule.baseChangeLift (DGModuleOver.Hom.algHom f) (DGModuleOver.Hom.map f)) :=
  (SemifreePair.isCoCartesianEdge_edge_proj_iff f).1 (by
    rw [show SemifreePair.edge f = (sectionMap Y F).app _ E.edge from hf]
    exact isCoCartesianEdge_sectionMap F E.edge)

/-- Along the constant map at a point the map is the identity of the value. -/
theorem isMapAlong_id_iff (hP : P.tuple = valueTuple Y F v) (f : P ⟶ P) :
    IsMapAlong Y F (SSet.Edge.id v) f ↔ f = 𝟙 P := by
  have hid : IsMapAlong Y F (SSet.Edge.id v) (𝟙 P) := by
    refine (congrArg ((SemifreePair.toFamily k).app (op ⦋1⦌)) (nerve.σ₀_mk₀_eq P).symm).trans ?_
    refine (σ_naturality_apply (SemifreePair.toFamily k) 0 _).trans
      (Eq.trans (congrArg _ ?_) (σ_naturality_apply (sectionMap Y F) 0 v).symm)
    refine Eq.trans ?_ (tupleVertex_tupleOf ((sectionMap Y F).app _ v))
    rw [tupleOf_sectionMap, ← hP]
    exact congrArg ((CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋0⦌))
      (ComposableArrows.ext₀ rfl)
  refine ⟨fun h => Arrow.mk_injective _ _
    (SemifreePair.arrowMk_eq_of_edge_eq f (𝟙 P) (Eq.trans h hid.symm)), ?_⟩
  rintro rfl
  exact hid

/-- For a triangle of points the maps compose on homology. -/
theorem homologyMap_comp_of_isMapAlong {x : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    {E' : SSet.Edge w x} {E'' : SSet.Edge v x} (t : SSet.Edge.CompStruct E E' E'')
    {R : SemifreePair k} {f : P ⟶ Q} {g : Q ⟶ R} {h : P ⟶ R} (hf : IsMapAlong Y F E f)
    (hg : IsMapAlong Y F E' g) (hh : IsMapAlong Y F E'' h) (n : ℤ) :
    SemifreePair.ringHomologyMapIn n f ≫ SemifreePair.ringHomologyMapIn n g =
      SemifreePair.ringHomologyMapIn n h := by
  have h₁ := arrowMk_sheafEdge F E f hf
  have h₂ := arrowMk_sheafEdge F E' g hg
  have h₃ := arrowMk_sheafEdge F E'' h hh
  obtain rfl : sheafPair F v = P := congrArg (fun a : Arrow (SemifreePair k) => a.left) h₁
  obtain rfl : sheafPair F w = Q := congrArg (fun a : Arrow (SemifreePair k) => a.right) h₁
  obtain rfl : sheafPair F x = R := congrArg (fun a : Arrow (SemifreePair k) => a.right) h₂
  obtain rfl := Arrow.mk_injective _ _ h₁
  obtain rfl := Arrow.mk_injective _ _ h₂
  obtain rfl := Arrow.mk_injective _ _ h₃
  exact ringHomologyMap_edgeMap_comp (t.map (sheafSingle F))

end General

/-- The structure sheaf sends the generator to the generator. -/
theorem apply_unitGen_of_isMapAlong (Y : Prestack k) {v w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    (E : SSet.Edge v w)
    (f : (⟨algebraOf ((dgPoints.algebra Y).app _ v),
        SemifreeModule.unit (algebraOf ((dgPoints.algebra Y).app _ v)).1.obj⟩ : SemifreePair k) ⟶
      ⟨algebraOf ((dgPoints.algebra Y).app _ w),
        SemifreeModule.unit (algebraOf ((dgPoints.algebra Y).app _ w)).1.obj⟩)
    (hf : IsMapAlong Y (freeSheaf Y 0) E f) :
    DGModuleOver.Hom.apply f (unitGen _) = unitGen _ :=
  apply_unitGen_of_edge f (algebra_edge_of_sectionMap Y E f hf).2

/-- Along the loop of sign `-1` the structure sheaf gives the identity, and no other map. -/
theorem isMapAlong_signLoop_iff (k : Type u) [CommRing k] [Algebra ℚ k]
    (f : (⟨algebraOf ((dgPoints.algebra (signSpace k)).app _ (signLoopPoint k)),
        SemifreeModule.unit (algebraOf ((dgPoints.algebra (signSpace k)).app _
          (signLoopPoint k))).1.obj⟩ : SemifreePair k) ⟶
      ⟨algebraOf ((dgPoints.algebra (signSpace k)).app _ (signLoopPoint k)),
        SemifreeModule.unit (algebraOf ((dgPoints.algebra (signSpace k)).app _
          (signLoopPoint k))).1.obj⟩) :
    IsMapAlong (signSpace k) (freeSheaf (signSpace k) 0) (signLoop k) f ↔ f = 𝟙 _ := by
  refine ⟨fun h => isMapAlong_unique _ _ _ h (sectionMap_signLoop k), ?_⟩
  rintro rfl
  exact sectionMap_signLoop k

omit [Algebra ℚ k] in
/-- The edge of the negation of a module is that of negation of tuples. -/
theorem edge_neg (R : {A : CommDGAlgCat.{u} k // IsSemifree A}) (M : SemifreeModule R.1.obj) :
    SemifreePair.edge (SemifreePair.ofHom (-𝟙 M.toDGModule)) =
      SemifreeTuple.negEdge (⟨R, InfinityCat.FinPtd.of 1, fun _ => M⟩ : SemifreeTuple k) := by
  have h : (SemifreePair.toTuples k ⋙ tupleConstantForms k).map
      (SemifreePair.ofHom (-𝟙 M.toDGModule)) =
        SemifreeTuple.negHom ⟨R, InfinityCat.FinPtd.of 1, fun _ => M⟩ := by
    refine Subtype.ext (NatTrans.ext (funext fun n => ?_))
    change tupleExtension (SemifreePair.tupleHom (SemifreePair.ofHom (-𝟙 M.toDGModule))) n =
      SemifreeTuple.negLevel ⟨R, InfinityCat.FinPtd.of 1, fun _ => M⟩ n
    refine SemifreeTuple.hom_ext_constants ((tupleExtension_algHom _ n).trans (formsMap_id R n))
      (tupleExtension_indexHom _ n) ((constants_tupleExtension _ n).trans
        (ModuleTuple.Hom.ext ((Category.id_comp _).trans (Category.comp_id _).symm) rfl
          fun a x => ?_))
    refine Eq.trans ?_ (SemifreeTuple.constants_comp_maps
      (SemifreeTuple.negLevel ⟨R, InfinityCat.FinPtd.of 1, fun _ => M⟩ n) a x).symm
    change ((Koszul.crossing _ _ _).negOnePow : ℤ) •
      M.toBaseChange ((constIncl R.1).app n).hom (-(x a).val) =
        -M.toBaseChange ((constIncl R.1).app n).hom (x a).val
    rw [show Koszul.crossing (SemifreePair.tupleHom
        (SemifreePair.ofHom (R := R) (-𝟙 M.toDGModule))).indexHom _ _ = 0 from
      Koszul.crossing_id_eq_zero _ _, Int.negOnePow_zero, Units.val_one, one_smul]
    exact map_neg (M.toBaseChange ((constIncl R.1).app n).hom) (x a).val
  refine congrArg ((CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌))
    (ComposableArrows.ext₁ rfl rfl ?_)
  exact h.trans ((Category.id_comp _).trans (Category.comp_id _)).symm

open NegatedSheavesSanity MonoidalCategory CartesianMonoidalCategory in
/-- A sheaf on the de Rham prestack of the classifying prestack of the signs, free of rank one at
the points over each algebra, gives negation along a map of points, and no other map. -/
theorem exists_isMapAlong_iff_eq_neg (k : Type u) [CommRing k] [Algebra ℚ k] :
    ∃ F : (QCoh (signPrestack k).deRham : SSet.{u + 1}) _⦋0⦌,
      ∀ R : {A : CommDGAlgCat.{u} k // IsSemifree A},
        ∃ (v w : (dgPoints (signPrestack k).deRham : SSet.{u + 1}) _⦋0⦌) (E : SSet.Edge v w),
          let M := RanContractible.coefficients (SemifreeModule.unit (groundAlgebra k).obj) R.1
          ∀ f : (⟨R, M⟩ : SemifreePair k) ⟶ ⟨R, M⟩,
            IsMapAlong _ F E f ↔ f = SemifreePair.ofHom (-𝟙 M.toDGModule) := by
  have halg : twistSection (k := k) ≫ moduleFamilyToAlgebra k = dgPoints.algebra _ :=
    (Category.assoc _ _ _).trans ((congrArg _ (twistMap_algebra _)).trans (lift_snd _ _))
  have hfin : twistSection (k := k) ≫ moduleFamilyToNFin k =
      SSet.const (InfinityCat.NFin.pt.{u + 1} 1) :=
    (Category.assoc _ _ _).trans ((congrArg _ (twistMap_toNFin _)).trans (SSet.comp_const _ _))
  let x : (QCohTensor (signPrestack k).deRham : SSet.{u + 1}) _⦋0⦌ :=
    ⟨(InfinityCat.homVertexEquiv _ _ twistSection, InfinityCat.NFin.pt.{u + 1} 1),
      (QCohSanity.vertex_mem_iff _ _ _).2 ⟨halg, hfin, fun e => isCoCartesianEdge_twistMap _ _⟩⟩
  let F : (QCoh (signPrestack k).deRham : SSet.{u + 1}) _⦋0⦌ :=
    ⟨x, (QCohSanity.mem_QCoh_iff _ x).2 rfl⟩
  refine ⟨F, fun R => ?_⟩
  obtain ⟨e, ⟨hs, -⟩, hR⟩ := exists_isSignLoop R
  refine ⟨_, _, SSet.Edge.mk' e, ?_⟩
  intro M f
  have he : (sectionMap _ F).app _ e =
      SemifreePair.edge (SemifreePair.ofHom (R := R) (-𝟙 M.toDGModule)) := by
    refine Eq.trans ?_ (edge_neg R _).symm
    refine Eq.trans ?_ (twistMap_eq_negEdge (SemifreeModule.unit (groundAlgebra k).obj) R _ hs)
    refine (congrArg (fun φ : (dgPoints (signPrestack k).deRham : SSet.{u + 1}) ⟶ moduleFamily k =>
      φ.app _ e) ((InfinityCat.homVertexEquiv _ _).symm_apply_apply twistSection)).trans ?_
    exact congrArg (fun T =>
      (NegatedSheavesSanity.twistMap (SemifreeModule.unit (groundAlgebra k).obj)).app (op ⦋1⦌)
        (e.1.1.1.1, T)) hR
  refine ⟨fun h => Arrow.mk_injective _ _ (SemifreePair.arrowMk_eq_of_edge_eq f _ (h.trans he)), ?_⟩
  rintro rfl
  exact he.symm

end DerivedGeometry.SheafMapAlongSanity
