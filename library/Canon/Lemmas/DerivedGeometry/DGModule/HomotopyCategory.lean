import Canon.DerivedGeometry.DG.ModuleMaps
import Canon.Lemmas.DerivedGeometry.DGModule.HomotopyClasses
import Canon.Lemmas.DerivedGeometry.DGModule.MappingEquiv
import Canon.Lemmas.InfinityCat.CoherentRelative
import Canon.Lemmas.InfinityCat.CoherentVertices
import Canon.Lemmas.InfinityCat.LocalizationNerve
import Canon.Lemmas.InfinityCat.TwoCells
import Canon.Lemmas.DerivedGeometry.DGModule.DiscreteColimits
import Canon.Lemmas.DerivedGeometry.DGModule.LocalisationModules

/-!
# The homotopy category of modules

Every object of the infinity-category of modules over `R` is a semifree module, and its maps in
the homotopy category are the homotopy classes of chain maps of degree zero, composed as chain
maps.

## Main results

* `DerivedGeometry.exists_eq_moduleObject`, `DerivedGeometry.exists_homMk_chainMapEdge`:
  objects and maps are semifree modules and chain maps.
* `DerivedGeometry.homMk_chainMapEdge_eq_iff`: equal classes exactly for homotopic maps.
* `DerivedGeometry.homMk_chainMapEdge_comp`, `DerivedGeometry.homMk_chainMapEdge_id`.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory InfinityCat DerivedGeometry.Koszul

namespace DerivedGeometry

open DGModule (LevelHom levelMod levelAlg pullbackMap levelHom homClass homCycleOfHom)

variable {k : Type u} [CommRing k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  {P Q S : SemifreeModule R.1.obj} {n : SimplexCategoryᵒᵖ}

/-- The constant simplex of a map is its extension to the forms. -/
theorem ofLevelHom_levelHom (g : P.toDGModule ⟶ Q.toDGModule) :
    ofLevelHom (levelHom g n) = levelExtension (chainMapHom (homCycleOfHom g)) n := by
  suffices ∀ F : (⟨FinPtd.of 1, fun _ => P⟩ : SemifreeOperators R.1) ⟶ ⟨FinPtd.of 1, fun _ => Q⟩,
      F.1.indexHom = 𝟙 _ → (oneTuple R P).constants n ≫ ofLevelHom (levelHom g n) =
        F.1 ≫ (oneTuple R Q).constants n → ofLevelHom (levelHom g n) = levelExtension F n by
    refine this _ rfl ?_
    refine ModuleTuple.Hom.ext ?_ ?_ ?_
    · show (constIncl R.1).app n ≫ 𝟙 _ = 𝟙 R.1 ≫ (constIncl R.1).app n
      exact (Category.comp_id _).trans (Category.id_comp _).symm
    · show 𝟙 _ ≫ 𝟙 (FinPtd.of.{u} 1) = 𝟙 _ ≫ 𝟙 _
      rfl
    · intro a x
      refine (SemifreeTuple.constants_comp_maps (X := oneTuple R P) _ a x).trans ?_
      refine Eq.trans ?_ (show ((crossing _ _ _).negOnePow : ℤ) •
        (((oneTuple R Q).constants n).maps a).toFun _ =
          (((chainMapHom (homCycleOfHom g)).1 ≫ (oneTuple R Q).constants n).maps a).toFun x
        from rfl)
      rw [show crossing (chainMapHom (homCycleOfHom g)).1.indexHom _ _ = 0 from
        Koszul.crossing_id_eq_zero _ _, Int.negOnePow_zero, Units.val_one, one_smul]
      exact DGModule.levelHom_toLevel g (x a).val
  intro F hI hF
  refine SemifreeTuple.hom_ext_constants (X := oneTuple R P)
    ((levelExtension_algHom F n).symm : _) ((hI.symm.trans (levelExtension_indexHom F n).symm) :
        _) ?_
  exact hF.trans (constants_levelExtension F n).symm

/-- A map of modules in the simplicial category is its extension to the forms. -/
theorem moduleHom_app (g : P.toDGModule ⟶ Q.toDGModule) :
    (moduleHom (M := (P : (semifreeModules R).Obj)) (N := Q) g).1.app n =
      levelExtension (chainMapHom (homCycleOfHom g)) n := by
  refine Eq.trans ?_ (ofLevelHom_levelHom g)
  rw [← toMapSimplex_constSimplex_moduleHom (M := (P : (semifreeModules R).Obj)) (N := Q) g]
  refine Eq.trans ?_ (ofLevelHom_toMapSimplex _).symm
  rfl

/-- The edge of a chain map is the edge of the map in the simplicial category. -/
theorem toModuleCategory_edge (g : P.toDGModule ⟶ Q.toDGModule) :
    (toModuleCategory R).app (op ⦋1⦌) ((CoherentNerve.ofNerve (semifreeModules R).Obj).app (op ⦋1⦌)
      (ComposableArrows.mk₁ (moduleHom (M := (P : (semifreeModules R).Obj)) (N := Q) g))) =
      (chainMapEdge (homCycleOfHom g)).edge := by
  refine Subtype.ext (Subtype.ext ?_)
  show (moduleNerveMap R).app (op ⦋1⦌) ((CoherentNerve.ofNerve (semifreeModules R).Obj).app (op ⦋1⦌)
    (ComposableArrows.mk₁ (moduleHom (M := (P : (semifreeModules R).Obj)) (N := Q) g))) =
    (CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌)
      (ComposableArrows.mk₁ (chainMapHom (homCycleOfHom g)) ⋙ constantFormsFunctor R)
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app
    (CoherentNerve.ofNerve_comp_mapOfEnriched (semifreeModulesIncl R)) (op ⦋1⦌)) _).trans ?_
  refine congrArg ((CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌))
    (ComposableArrows.ext₁ rfl rfl ?_)
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact Subtype.ext (NatTrans.ext (funext fun m => moduleHom_app (n := m) g))

/-- A cycle of degree zero is a map of modules. -/
theorem exists_homCycleOfHom_eq (c : DGModule.homCycles P.toDGModule Q.toDGModule 0) :
    ∃ g : P.toDGModule ⟶ Q.toDGModule, homCycleOfHom g = c :=
  ⟨⟨{ toFun := c.1
      map_add' := map_add c.1
      map_smul' := DGModule.gradedHom_zero_smul c.2.1 },
    fun {n x} hx => by simpa using c.2.1.1 hx,
    fun x => (DGModule.d_apply_of_mem_homCycles c.2 x).symm⟩,
    Subtype.ext (AddMonoidHom.ext fun _ => rfl)⟩

/-- The object of the modules at a semifree module. -/
theorem toModuleCategory_vertexOf (M : SemifreeModule R.1.obj) :
    (toModuleCategory R).app (op ⦋0⦌) (CoherentNerve.vertexOf (M : (semifreeModules R).Obj)) =
      moduleObject R M := by
  refine Subtype.ext (Subtype.ext ?_)
  exact CoherentNerve.eq_vertexOf_obj _ |>.trans (CoherentNerve.eq_vertexOf_obj _).symm

/-- Every object of the modules over `R` is a semifree module. -/
theorem exists_eq_moduleObject (x : (moduleCategory R) _⦋0⦌) :
    ∃ M : SemifreeModule R.1.obj, x = moduleObject R M := by
  obtain ⟨M, hM⟩ := CoherentNerve.exists_eq_vertexOf ((moduleNerveIso R).inv.app (op ⦋0⦌) x)
  refine ⟨(M : SemifreeModule R.1.obj), ?_⟩
  refine Eq.trans ?_ (toModuleCategory_vertexOf _)
  refine Eq.trans ?_ (congrArg ((toModuleCategory R).app (op ⦋0⦌)) hM)
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (moduleNerveIso R).inv_hom_id _) x).symm

/-- A chain map, as an edge of the coherent nerve of modules. -/
noncomputable abbrev nerveArrow (g : P.toDGModule ⟶ Q.toDGModule) :
    (SimplicialNerve (semifreeModules R).Obj) _⦋1⦌ :=
  (CoherentNerve.ofNerve (semifreeModules R).Obj).app (op ⦋1⦌)
    (ComposableArrows.mk₁ (moduleHom (M := (P : (semifreeModules R).Obj)) (N := Q) g))

/-- Every edge between two modules is the edge of a chain map. -/
theorem exists_chainMapEdge_eq (e : SSet.Edge (moduleObject R P) (moduleObject R Q)) :
    ∃ c, e = chainMapEdge c := by
  let S := (moduleNerveIso R).inv.app (op ⦋1⦌) e.edge
  have hv : ∀ (j : Fin 2) (M : SemifreeModule R.1.obj),
      (moduleCategory R).δ j e.edge = moduleObject R M →
      (SimplicialNerve (semifreeModules R).Obj).δ j S =
        CoherentNerve.vertexOf (C := (semifreeModules R).Obj) M := fun j M h => by
    refine (SSet.δ_naturality_apply (moduleNerveIso R).inv (n := 0) j e.edge).symm.trans ?_
    rw [h, ← toModuleCategory_vertexOf]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (moduleNerveIso R).hom_inv_id _) _
  obtain ⟨x₀, x₁, f, hf, h₀, h₁⟩ : ∃ (x₀ x₁ : (semifreeModules R).Obj) (f : x₀ ⟶ x₁),
      S = (CoherentNerve.ofNerve _).app (op ⦋1⦌) (ComposableArrows.mk₁ f) ∧
        (SimplicialNerve (semifreeModules R).Obj).δ 1 S = CoherentNerve.vertexOf x₀ ∧
        (SimplicialNerve (semifreeModules R).Obj).δ 0 S = CoherentNerve.vertexOf x₁ :=
    ⟨_, _, _, CoherentNerve.eq_ofOrderFunctor_mk₁ S, CoherentNerve.eq_vertexOf_obj _,
      CoherentNerve.eq_vertexOf_obj _⟩
  obtain rfl : x₀ = (P : (semifreeModules R).Obj) :=
    congrArg (fun v : (SimplicialNerve (semifreeModules R).Obj) _⦋0⦌ => v.obj ⟨⟨0⟩⟩)
      (h₀.symm.trans (hv 1 P e.src_eq))
  obtain rfl : x₁ = (Q : (semifreeModules R).Obj) :=
    congrArg (fun v : (SimplicialNerve (semifreeModules R).Obj) _⦋0⦌ => v.obj ⟨⟨0⟩⟩)
      (h₁.symm.trans (hv 0 Q e.tgt_eq))
  obtain ⟨g, rfl⟩ := (moduleHom_bijective (R := R) _ _).2 f
  refine ⟨homCycleOfHom g, SSet.Edge.ext ?_⟩
  refine Eq.trans ?_ (toModuleCategory_edge g)
  refine Eq.trans ?_ (congrArg ((toModuleCategory R).app (op ⦋1⦌)) hf)
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (moduleNerveIso R).inv_hom_id _) _).symm

variable (R P) in
/-- The edge of the identity is the degenerate one. -/
theorem chainMapEdge_id :
    (chainMapEdge (R := R) (homCycleOfHom (𝟙 P.toDGModule))).edge =
      (SSet.Edge.id (moduleObject R P)).edge := by
  let Φ := CoherentNerve.ofNerve (semifreeModules R).Obj ≫ toModuleCategory R
  refine (toModuleCategory_edge _).symm.trans ?_
  refine (congrArg (fun f => Φ.app (op ⦋1⦌) (ComposableArrows.mk₁ f))
    (moduleHom_id (R := R) P)).trans ?_
  refine (congrArg (fun e => (SSet.Edge.map e Φ).edge)
    (nerve.edgeMk_id (C := (semifreeModules R).Obj) P)).trans ?_
  refine (congrArg SSet.Edge.edge (SSet.Edge.map_id _ Φ)).trans ?_
  refine congrArg ((moduleCategory R).σ 0) ?_
  refine Eq.trans ?_ (toModuleCategory_vertexOf P)
  exact congrArg ((toModuleCategory R).app (op ⦋0⦌)) (CoherentNerve.eq_vertexOf_obj _)

/-- Composites of chain maps give composites of edges. -/
theorem nonempty_compStruct_chainMapEdge (g : P.toDGModule ⟶ Q.toDGModule)
    (h : Q.toDGModule ⟶ S.toDGModule) :
    Nonempty (SSet.Edge.CompStruct (chainMapEdge (R := R) (homCycleOfHom g))
      (chainMapEdge (R := R) (homCycleOfHom h)) (chainMapEdge (R := R) (homCycleOfHom (g ≫ h))))
          := by
  let Φ := CoherentNerve.ofNerve (semifreeModules R).Obj ≫ toModuleCategory R
  obtain ⟨t⟩ := (nerve.nonempty_compStruct_iff
    (moduleHom (M := (P : (semifreeModules R).Obj)) (N := Q) g)
    (moduleHom (M := (Q : (semifreeModules R).Obj)) (N := S) h)
    (moduleHom (M := (P : (semifreeModules R).Obj)) (N := S) (g ≫ h))).2
      (moduleHom_comp g h).symm
  exact ⟨(t.map Φ).ofEq (toModuleCategory_edge g) (toModuleCategory_edge h)
    (toModuleCategory_edge (g ≫ h))⟩

/-- The vertices of the space of maps at the ends of a simplex of maps. -/
theorem δ_eq_homEquiv'_iff (E : (sHom (C := (semifreeModules R).Obj) P Q) _⦋1⦌) (j : Fin 2)
    (g : P.toDGModule ⟶ Q.toDGModule) :
    (sHom (C := (semifreeModules R).Obj) P Q).δ j E = homEquiv' _ _ (moduleHom g) ↔
      pullbackMap (SimplexCategory.δ j).op (toMapSimplex E) = levelHom g (op ⦋0⦌) := by
  have ha := toMapSimplex_map (SimplexCategory.δ j).op E
  have hb : toMapSimplex (homEquiv' (C := (semifreeModules R).Obj) P Q (moduleHom g)) =
      levelHom g (op ⦋0⦌) :=
    (congrArg toMapSimplex (CoherentNerve.constSimplex_zero (moduleHom g)).symm).trans
      (toMapSimplex_constSimplex_moduleHom g)
  exact ⟨fun h => ha.symm.trans ((congrArg toMapSimplex h).trans hb),
    fun h => toMapSimplex_injective (ha.trans (h.trans hb.symm))⟩

/-- The class of the identity is the identity. -/
theorem homMk_chainMapEdge_id :
    SSet.Truncated.HomotopyCategory.homMk
        (chainMapEdge (R := R) (homCycleOfHom (𝟙 P.toDGModule))).toTruncated =
      𝟙 (SSet.hoObj (moduleObject R P)) := by
  rw [show chainMapEdge (R := R) (homCycleOfHom (𝟙 P.toDGModule)) = SSet.Edge.id _ from
    SSet.Edge.ext (chainMapEdge_id R P)]
  exact SSet.Truncated.HomotopyCategory.homMk_id _

/-- The class of a composite of cycles is the composite of the classes. -/
theorem homMk_chainMapEdge_comp (c : DGModule.homCycles P.toDGModule Q.toDGModule 0)
    (d : DGModule.homCycles Q.toDGModule S.toDGModule 0) :
    SSet.Truncated.HomotopyCategory.homMk (chainMapEdge (R := R) c).toTruncated ≫
        SSet.Truncated.HomotopyCategory.homMk (chainMapEdge (R := R) d).toTruncated =
      SSet.Truncated.HomotopyCategory.homMk (chainMapEdge (R := R)
        ⟨d.1.comp c.1, DGModule.comp_mem_homCycles (add_zero 0) d.2 c.2⟩).toTruncated := by
  obtain ⟨g, rfl⟩ := exists_homCycleOfHom_eq c
  obtain ⟨h, rfl⟩ := exists_homCycleOfHom_eq d
  obtain ⟨t⟩ := nonempty_compStruct_chainMapEdge g h
  exact SSet.Truncated.HomotopyCategory.homMk_comp_homMk t.toTruncated

/-- Every map of the homotopy category between two modules is the class of a chain map. -/
theorem exists_homMk_chainMapEdge
    (y : SSet.hoObj (moduleObject R P) ⟶ SSet.hoObj (moduleObject R Q)) :
    ∃ c, SSet.Truncated.HomotopyCategory.homMk (chainMapEdge (R := R) c).toTruncated = y := by
  have := quasicategory_moduleCategory R
  obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq y
  obtain ⟨c, rfl⟩ := exists_chainMapEdge_eq e
  exact ⟨c, rfl⟩

variable [Algebra ℚ k]

/-- Edges of chain maps have one class in the homotopy category exactly when the maps are
homotopic. -/
theorem homMk_chainMapEdge_eq_iff
    {c c' : DGModule.homCycles P.toDGModule Q.toDGModule 0} :
    SSet.Truncated.HomotopyCategory.homMk (chainMapEdge (R := R) c).toTruncated =
        SSet.Truncated.HomotopyCategory.homMk (chainMapEdge (R := R) c').toTruncated ↔
      homClass c = homClass c' := by
  obtain ⟨f, rfl⟩ := exists_homCycleOfHom_eq c
  obtain ⟨g, rfl⟩ := exists_homCycleOfHom_eq c'
  have := quasicategory_moduleCategory R
  let Φ := CoherentNerve.ofNerve (semifreeModules R).Obj ≫ toModuleCategory R
  have hid : (toModuleCategory R).app (op ⦋1⦌) ((CoherentNerve.ofNerve _).app (op ⦋1⦌)
      (ComposableArrows.mk₁ (CategoryStruct.id (obj := (semifreeModules R).Obj) Q))) =
        (SSet.Edge.id (moduleObject R Q)).edge := by
    refine Eq.trans ?_ ((toModuleCategory_edge _).trans (chainMapEdge_id R Q))
    exact congrArg (fun f => Φ.app (op ⦋1⦌) (ComposableArrows.mk₁ f)) (moduleHom_id (R := R) Q).symm
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨t⟩ := homotopicL_of_homMk_eq h
    let T := (moduleNerveIso R).inv.app (op ⦋2⦌) (SSet.Edge.CompStruct.ofTruncated t).simplex
    have key : ∀ (j : Fin 3) (a : (SimplicialNerve (semifreeModules R).Obj) _⦋1⦌),
        (moduleCategory R).δ j (SSet.Edge.CompStruct.ofTruncated t).simplex =
          (toModuleCategory R).app (op ⦋1⦌) a →
        (SimplicialNerve (semifreeModules R).Obj).δ j T = a := fun j a ha => by
      refine (SSet.δ_naturality_apply (moduleNerveIso R).inv (n := 1) j _).symm.trans ?_
      rw [ha]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (moduleNerveIso R).hom_inv_id _) _
    obtain ⟨E, hE₁, hE₀⟩ := (CoherentNerve.exists_two_simplex_iff
      (moduleHom (M := (P : (semifreeModules R).Obj)) (N := Q) g) (moduleHom f)).1
        ⟨T, key 0 _ ((SSet.Edge.CompStruct.ofTruncated t).d₀.trans hid.symm),
          key 1 _ ((SSet.Edge.CompStruct.ofTruncated t).d₁.trans (toModuleCategory_edge g).symm),
          key 2 _ ((SSet.Edge.CompStruct.ofTruncated t).d₂.trans (toModuleCategory_edge f).symm)⟩
    exact (DGModule.homClass_eq_of_edge (toMapSimplex E) ((δ_eq_homEquiv'_iff E 1 g).1 hE₁)
      ((δ_eq_homEquiv'_iff E 0 f).1 hE₀)).symm
  · obtain ⟨e, he₁, he₀⟩ := DGModule.exists_edge_of_homClass_eq h.symm
    obtain ⟨E, rfl⟩ := toMapSimplex_surjective (M := (P : (semifreeModules R).Obj)) (N := Q) e
    obtain ⟨T, hT₀, hT₁, hT₂⟩ := (CoherentNerve.exists_two_simplex_iff
      (moduleHom (M := (P : (semifreeModules R).Obj)) (N := Q) g) (moduleHom f)).2
        ⟨E, (δ_eq_homEquiv'_iff E 1 g).2 he₁, (δ_eq_homEquiv'_iff E 0 f).2 he₀⟩
    have key : ∀ j : Fin 3, (moduleCategory R).δ j ((toModuleCategory R).app (op ⦋2⦌) T) =
        (toModuleCategory R).app (op ⦋1⦌) ((SimplicialNerve (semifreeModules R).Obj).δ j T) :=
      fun j => (SSet.δ_naturality_apply (toModuleCategory R) (n := 1) j T).symm
    let t : SSet.Edge.CompStruct (chainMapEdge (R := R) (homCycleOfHom f))
        (SSet.Edge.id (moduleObject R Q)) (chainMapEdge (R := R) (homCycleOfHom g)) :=
      SSet.Edge.CompStruct.mk ((toModuleCategory R).app (op ⦋2⦌) T)
        ((key 2).trans ((congrArg _ hT₂).trans (toModuleCategory_edge f)))
        ((key 0).trans ((congrArg _ hT₀).trans hid))
        ((key 1).trans ((congrArg _ hT₁).trans (toModuleCategory_edge g)))
    exact (Category.comp_id _).symm.trans ((congrArg (_ ≫ ·)
      (SSet.Truncated.HomotopyCategory.homMk_id _).symm).trans
        (SSet.Truncated.HomotopyCategory.homMk_comp_homMk t.toTruncated))

end DerivedGeometry
