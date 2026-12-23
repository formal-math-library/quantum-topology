import Canon.DerivedGeometry.DG.EdgeMap
import Canon.DerivedGeometry.DG.ModuleFamily.Total.Sanity
import Canon.Lemmas.DerivedGeometry.DG.TupleEdges
import Canon.Lemmas.DerivedGeometry.DGExamples.GroundEdge

/-!
# Tests of the map of an edge of the family of modules

* Every edge is that of exactly one map `F` of tuples of semifree modules over a map of algebras,
  and its map at level zero sends `x ⊗ 1` to `F x ⊗ 1`.  Every map at level zero comes from exactly
  one edge.
* The edge of the product of elements of the ground ring multiplies the elements `c ⊗ 1`; with no
  inputs its value is `1 ⊗ 1`.
* A degenerate edge gives the identity and the edge of a composite gives the composite.  In a
  triangle the long edge and the composite of the other two are the ends of a family of maps over
  the interval.
* Quasi-isomorphisms are recognised on it.
-/

namespace DerivedGeometry.EdgeMapSanity

universe u

open CategoryTheory Opposite Simplicial InfinityCat SimplicialCategory

variable {k : Type u} [CommRing k]

/-- The edge of a map `F` of tuples of semifree modules, over any map of algebras, sends `x ⊗ 1` to
`F x ⊗ 1`. -/
theorem constants_moduleEdgeMap {X Y : SemifreeTuples k} (F : X ⟶ Y) :
    SemifreeTuple.constants X (op ⦋0⦌) ≫ moduleEdgeMap (SemifreeTuples.edge F) =
      F.hom ≫ SemifreeTuple.constants Y (op ⦋0⦌) :=
  (congrArg (fun g : (tupleConstantForms k).obj X ⟶ (tupleConstantForms k).obj Y =>
      SemifreeTuple.constants X (op ⦋0⦌) ≫ g.1.app (op ⦋0⦌))
    (CoherentNerve.underlying_ofOrderFunctor_map_edgePath
      (CoherentNerve.down.{u} 1 ⋙ ComposableArrows.mk₁ F ⋙ tupleConstantForms k) ⟨0⟩ ⟨1⟩
        (Fin.zero_le (1 : Fin 2)))).trans (constants_tupleExtension F.hom (op ⦋0⦌))

/-- Every edge is that of exactly one map `F` of tuples of semifree modules, and its map sends
`x ⊗ 1` to `F x ⊗ 1`. -/
theorem existsUnique_edge (e : (moduleFamily k) _⦋1⦌) :
    ∃! F : @Quiver.Hom (SemifreeTuples k) _ (tupleOf ((moduleFamily k).δ 1 e))
        (tupleOf ((moduleFamily k).δ 0 e)), SemifreeTuples.edge F = e ∧
      SemifreeTuple.constants _ (op ⦋0⦌) ≫ moduleEdgeMap e =
        F.hom ≫ SemifreeTuple.constants _ (op ⦋0⦌) := by
  let X : SemifreeTuples k := tupleOf ((moduleFamily k).δ 1 e)
  let Y : SemifreeTuples k := tupleOf ((moduleFamily k).δ 0 e)
  let S : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 2)))
    (moduleTuples k).Obj := e
  obtain ⟨E, hE⟩ := ModuleFamilySanity.exists_mapsEquiv (k := k) X Y
  obtain ⟨b, hb, -⟩ := ModuleFamilySanity.exists_constants_inverse (k := k) Y
  have hcancel {F G : X.toModuleTuple ⟶ Y.toModuleTuple}
      (h : F ≫ SemifreeTuple.constants Y (op ⦋0⦌) = G ≫ SemifreeTuple.constants Y (op ⦋0⦌)) :
      F = G := by
    have h' := congrArg (· ≫ b) h
    simpa only [Category.assoc, hb, Category.comp_id] using h'
  obtain ⟨F, hF⟩ := E.surjective ((CoherentNerve.underlying S).map
    (CoherentNerve.edgePath (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2))))
  have he : SemifreeTuple.constants X (op ⦋0⦌) ≫ moduleEdgeMap e =
      F ≫ SemifreeTuple.constants Y (op ⦋0⦌) :=
    (congrArg (fun f => SemifreeTuple.constants X (op ⦋0⦌) ≫ f.1.app (op ⦋0⦌)) hF).symm.trans
      (hE F _)
  have hmap : (tupleConstantForms k).map (InducedCategory.homMk F : X ⟶ Y) = E F := by
    obtain ⟨G, hG⟩ := E.surjective ((tupleConstantForms k).map (InducedCategory.homMk F : X ⟶ Y))
    refine hG.symm.trans (congrArg E (hcancel ((hE G _).symm.trans ((congrArg (fun f =>
      SemifreeTuple.constants X (op ⦋0⦌) ≫ f.1.app (op ⦋0⦌)) hG).trans
        (constants_tupleExtension F _)))))
  refine ⟨InducedCategory.homMk F, ⟨?_, he⟩, fun G hG =>
    InducedCategory.hom_ext (hcancel (hG.2.symm.trans he))⟩
  refine Eq.trans ?_ (CoherentNerve.eq_ofOrderFunctor_mk₁ S).symm
  exact congrArg ((CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌))
    (ComposableArrows.ext₁ rfl rfl ((hmap.trans hF).trans ((Category.id_comp _).trans
      (Category.comp_id _)).symm))

/-- Every map of tuples at level zero is that of the edge of exactly one map of tuples of semifree
modules. -/
theorem existsUnique_moduleEdgeMap_eq {X Y : SemifreeTuple k}
    (G : X.level (op ⦋0⦌) ⟶ Y.level (op ⦋0⦌)) :
    ∃! F : @Quiver.Hom (SemifreeTuples k) _ X Y, moduleEdgeMap (SemifreeTuples.edge F) = G := by
  obtain ⟨a, -, ha⟩ := ModuleFamilySanity.exists_constants_inverse X
  obtain ⟨b, hb, hb'⟩ := ModuleFamilySanity.exists_constants_inverse Y
  have key (F : X.toModuleTuple ⟶ Y.toModuleTuple) (M : X.level (op ⦋0⦌) ⟶ Y.level (op ⦋0⦌))
      (h : X.constants (op ⦋0⦌) ≫ M = F ≫ Y.constants (op ⦋0⦌)) :
      M = G ↔ F = X.constants (op ⦋0⦌) ≫ G ≫ b := by
    constructor
    · rintro rfl
      rw [← Category.assoc, h, Category.assoc, hb, Category.comp_id]
    · rintro rfl
      have h' := congrArg (a ≫ ·) h
      simpa only [Category.assoc, hb', Category.comp_id, reassoc_of% ha, Category.id_comp] using h'
  exact ⟨InducedCategory.homMk _, (key _ _ (constants_moduleEdgeMap _)).2 rfl,
    fun F hF => InducedCategory.hom_ext ((key F.hom _ (constants_moduleEdgeMap F)).1 hF)⟩

open DGExamples in
/-- The edge of the product of elements of the ground ring multiplies the elements `c ⊗ 1` over each
position. -/
theorem moduleEdgeMap_groundProduct {p q : ℕ} (α : FinPtd.of.{u} p ⟶ FinPtd.of q) (c : Fin p → k)
    (j : Fin q) :
    ((moduleEdgeMap ((constantForms ⟨groundAlgebra k, isSemifree_groundAlgebra k⟩).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (groundProduct α))).1).maps j).toFun
      (baseChangeElements (fun _ : Fin p => groundLine k)
        ((constIncl (groundAlgebra k)).app (op ⦋0⦌)).hom fun a => groundElement (c a)) =
    (groundLine k).toBaseChange ((constIncl (groundAlgebra k)).app (op ⦋0⦌)).hom
      (groundElement (∏ a ∈ Koszul.fibre α j, c a)).val := by
  let R : {R : CommDGAlgCat.{u} k // IsSemifree R} := ⟨groundAlgebra k, isSemifree_groundAlgebra k⟩
  refine (congrArg (fun g : (constantFormsFunctor R).obj (groundLines k p) ⟶
      (constantFormsFunctor R).obj (groundLines k q) => ((g.1.app (op ⦋0⦌)).maps j).toFun _)
    (CoherentNerve.underlying_ofOrderFunctor_map_edgePath (CoherentNerve.down.{u} 1 ⋙
      ComposableArrows.mk₁ (groundProduct α) ⋙ constantFormsFunctor R) ⟨0⟩ ⟨1⟩
        (Fin.zero_le (1 : Fin 2)))).trans ?_
  exact (levelExtension_baseChangeElements (R := R) (groundProduct α) _ j _).trans
    (congrArg _ (congrArg (fun a => (groundElement a).val)
      (Finset.prod_congr rfl fun a _ => groundCoord_groundElement (c a))))

/-- The edge of a map of tuples gives back the map at level zero. -/
theorem moduleEdgeMap_ofNerve {X Y : (moduleTuples k).Obj} (f : X ⟶ Y) :
    moduleEdgeMap ((CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌)
      (ComposableArrows.mk₁ f)) = f.1.app (op ⦋0⦌) :=
  congrArg (fun g : X ⟶ Y => g.1.app (op ⦋0⦌))
    (CoherentNerve.underlying_ofOrderFunctor_map_edgePath
      (CoherentNerve.down.{u} 1 ⋙ ComposableArrows.mk₁ f) ⟨0⟩ ⟨1⟩ (Fin.zero_le (1 : Fin 2)))

/-- The edge of an identity gives the identity of the level tuple. -/
theorem moduleEdgeMap_id (X : (moduleTuples k).Obj) :
    moduleEdgeMap ((CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌)
      (ComposableArrows.mk₁ (𝟙 X))) = 𝟙 (SemifreeTuple.level X (op ⦋0⦌)) :=
  moduleEdgeMap_ofNerve (𝟙 X)

/-- The edge of a composite gives the composite. -/
theorem moduleEdgeMap_comp {X Y Z : (moduleTuples k).Obj} (f : X ⟶ Y) (g : Y ⟶ Z) :
    moduleEdgeMap ((CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌)
      (ComposableArrows.mk₁ (f ≫ g))) =
    moduleEdgeMap ((CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌)
      (ComposableArrows.mk₁ f)) ≫
    moduleEdgeMap ((CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌)
      (ComposableArrows.mk₁ g)) :=
  (moduleEdgeMap_ofNerve (f ≫ g)).trans
    (congrArg₂ (· ≫ ·) (moduleEdgeMap_ofNerve f) (moduleEdgeMap_ofNerve g)).symm

/-- The tuple at a vertex of a triangle. -/
def vertexTuple (σ : (moduleFamily k) _⦋2⦌) (i : Fin 3) : SemifreeTuple k :=
  (show EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 3)))
    (moduleTuples k).Obj from σ).obj ⟨⟨i⟩⟩

/-- The map of the long edge of a triangle. -/
noncomputable def longEdge (σ : (moduleFamily k) _⦋2⦌) :
    (vertexTuple σ 0).level (op ⦋0⦌) ⟶ (vertexTuple σ 2).level (op ⦋0⦌) :=
  moduleEdgeMap ((moduleFamily k).δ 1 σ)

/-- The composite of the maps of the other two edges. -/
noncomputable def shortEdges (σ : (moduleFamily k) _⦋2⦌) :
    (vertexTuple σ 0).level (op ⦋0⦌) ⟶ (vertexTuple σ 2).level (op ⦋0⦌) :=
  CategoryStruct.comp (Y := (vertexTuple σ 1).level (op ⦋0⦌))
    (moduleEdgeMap ((moduleFamily k).δ 2 σ)) (moduleEdgeMap ((moduleFamily k).δ 0 σ))

/-- In a triangle the map of the long edge and the composite of the other two are the ends of a
family of maps over the interval. -/
theorem exists_homotopy (σ : (moduleFamily k) _⦋2⦌) :
    ∃ H : (vertexTuple σ 0).toModuleTuple ⟶ (vertexTuple σ 2).level (op ⦋1⦌),
      H ≫ SemifreeTuple.levelMap _ (SimplexCategory.δ 1).op =
        SemifreeTuple.constants _ _ ≫ longEdge σ ∧
      H ≫ SemifreeTuple.levelMap _ (SimplexCategory.δ 0).op =
        SemifreeTuple.constants _ _ ≫ shortEdges σ := by
  let S : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 3)))
    (moduleTuples k).Obj := σ
  obtain ⟨e, h₁, h₀⟩ := CoherentNerve.exists_edge_of_two_simplex S
  have hface (i : Fin 3) :=
    congrArg (fun f => f.1.app (op ⦋0⦌)) (CoherentNerve.underlying_face_map S i)
  have key (i : Fin 2) (L : @Quiver.Hom (moduleTuples k).Obj _ (S.obj ⟨⟨0⟩⟩) (S.obj ⟨⟨2⟩⟩))
      (hL : (homEquiv' _ _).symm ((sHom (S.obj ⟨⟨0⟩⟩) (S.obj ⟨⟨2⟩⟩)).δ i e) = L) :
      ((vertexTuple σ 0).constants _ ≫ e.1.app (op ⦋1⦌) (𝟙 _)) ≫
        (vertexTuple σ 2).levelMap (SimplexCategory.δ i).op =
          (vertexTuple σ 0).constants _ ≫ L.1.app (op ⦋0⦌) := by
    let θ := (SimplexCategory.δ i).op
    have hL' : e.1.app (op ⦋0⦌) (𝟙 _ ≫ θ) = L.1.app (op ⦋0⦌) :=
      (congrArg (e.1.app (op ⦋0⦌)) ((Category.id_comp θ).trans (Category.comp_id θ).symm)).trans
        (congrArg (fun v : (sHom (S.obj ⟨⟨0⟩⟩) (S.obj ⟨⟨2⟩⟩)) _⦋0⦌ => v.1.app (op ⦋0⦌) (𝟙 _))
          ((Equiv.symm_apply_eq _).1 hL))
    have hθ : e.1.app (op ⦋1⦌) (𝟙 _) ≫ (vertexTuple σ 2).levelMap θ =
        (vertexTuple σ 0).levelMap θ ≫ L.1.app (op ⦋0⦌) :=
      (e.1.naturality θ (𝟙 _)).symm.trans (congrArg ((vertexTuple σ 0).levelMap θ ≫ ·) hL')
    exact (Category.assoc _ _ _).trans ((congrArg (SemifreeTuple.constants _ _ ≫ ·) hθ).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ L.1.app (op ⦋0⦌))
        (SemifreeTuple.constants_levelMap θ))))
  exact ⟨(vertexTuple σ 0).constants _ ≫ e.1.app (op ⦋1⦌) (𝟙 _),
    (key 1 _ h₁).trans (congrArg (SemifreeTuple.constants _ _ ≫ ·) (hface 1).symm),
    (key 0 _ h₀).trans (congrArg (SemifreeTuple.constants _ _ ≫ ·)
      (congrArg₂ (· ≫ ·) (hface 2).symm (hface 0).symm))⟩

/-- An edge is a quasi-isomorphism exactly when its map at level zero is one. -/
theorem isQuasiIsoEdge_iff (e : (moduleFamily k) _⦋1⦌) :
    IsQuasiIsoEdge e ↔ ModuleTuple.IsQuasiIso (moduleEdgeMap e) :=
  Iff.rfl

end DerivedGeometry.EdgeMapSanity
