import Canon.Lemmas.DerivedGeometry.DGModule.UnaryMaps
import Canon.Lemmas.InfinityCat.CoherentChains

/-!
# Mapping objects of the semifree modules

The mapping objects of the simplicial category of semifree modules over `R` are the simplicial
groups of maps, and composition and the maps given by strict maps correspond.

## Main definitions and results

* `DerivedGeometry.mapSpaceIso M N`: the isomorphism of simplicial sets.
* `DerivedGeometry.toMapSimplex_sComp`: composition.
* `DerivedGeometry.moduleHom g`: a strict map, as a morphism of the simplicial category.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory InfinityCat DerivedGeometry.Koszul

namespace DerivedGeometry

open DGModule (LevelHom levelMod levelAlg pullbackMap restrictLevel mapSpace levelHom)

variable {k : Type u} [CommRing k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  {M N P : (semifreeModules R).Obj} {d e : SimplexCategoryᵒᵖ}

/-- A simplex of a mapping object, as a simplex of maps of modules. -/
noncomputable def toMapSimplex (F : (sHom M N).obj d) : LevelHom M N d :=
  toLevelHom (C := F.1.app d (𝟙 d)) ⟨(F.2 d (𝟙 d)).1, (F.2 d (𝟙 d)).2⟩

theorem ofLevelHom_toMapSimplex (F : (sHom M N).obj d) :
    ofLevelHom (toMapSimplex F) = F.1.app d (𝟙 d) :=
  ofLevelHom_toLevelHom _

theorem ofLevelHom_injective :
    Function.Injective (ofLevelHom : LevelHom M N d → _) := fun g g' h => by
  rw [← toLevelHom_ofLevelHom g, ← toLevelHom_ofLevelHom g']
  simp only [h]

theorem toMapSimplex_injective :
    Function.Injective (toMapSimplex : (sHom M N).obj d → LevelHom M N d) := fun F G h => by
  refine Subtype.ext (tupleSimplex_ext ?_ ?_)
  · refine Functor.functorHom_ext fun n θ => ?_
    exact (F.2 n θ).1.trans (G.2 n θ).1.symm
  · rw [← ofLevelHom_toMapSimplex, ← ofLevelHom_toMapSimplex, h]

theorem toMapSimplex_surjective :
    Function.Surjective (toMapSimplex : (sHom M N).obj d → LevelHom M N d) := fun g => by
  obtain ⟨F, hA, hF⟩ := exists_tupleSimplex (X := oneTuple R M) (Y := oneTuple R N)
    { app := fun n _ => 𝟙 ((tensorForms R.1).obj n)
      naturality := fun f _ => by
        change (tensorForms R.1).map f ≫ 𝟙 _ = 𝟙 _ ≫ (tensorForms R.1).map f
        rw [Category.id_comp, Category.comp_id] }
    (ofLevelHom g) rfl
  have hI : ∀ (n : SimplexCategoryᵒᵖ) (θ : d ⟶ n),
      (F.app n θ).indexHom = 𝟙 (FinPtd.of.{u} 1) := fun n θ => by
    have := indexHom_restrict k F (𝟙 d) θ
    rw [Category.id_comp, hF] at this
    exact this
  refine ⟨⟨F, fun n θ => ⟨congrArg (fun ψ : (sHom (tensorForms R.1) (tensorForms R.1)).obj d =>
    ψ.app n θ) hA, hI n θ⟩⟩, ofLevelHom_injective ?_⟩
  exact (ofLevelHom_toMapSimplex _).trans hF

/-- Restriction of simplices corresponds to pullback. -/
theorem toMapSimplex_map (f : d ⟶ e) (F : (sHom M N).obj d) :
    toMapSimplex ((sHom M N).map f F) = pullbackMap f (toMapSimplex F) := by
  refine (levelMod M e).hom_ext fun j => ?_
  have hF : IsUnary (F.1.app d (𝟙 d)) := ⟨(F.2 d (𝟙 d)).1, (F.2 d (𝟙 d)).2⟩
  refine (toLevelHom_gen _ j).trans (Eq.trans ?_ (DGModule.pullbackMap_gen f (toMapSimplex F) j).symm)
  let S : Finset (Fin 1) := fibre (F.1.app d (𝟙 d)).indexHom (0 : Fin 1)
  let i : Gens ((oneTuple R M).levelModule d) S := fun _ => j
  have h := restrict_maps_genTuple F.1 f (0 : Fin 1) i
  have hgen : ∀ (n : SimplexCategoryᵒᵖ) (b : Fin 1),
      genTuple (M := (oneTuple R M).levelModule n) (S := S) i b = (levelMod M n).gen j := fun n b => by
    obtain rfl : b = (0 : Fin 1) := Fin.fin_one_eq_zero b
    exact genTuple_of_mem (M := (oneTuple R M).levelModule n) i (mem_fibre_zero hF)
  refine Eq.trans ?_ (((congrArg ((F.1.app e f).maps (0 : Fin 1)).toFun
    (funext (hgen e)).symm).trans h).trans (congrArg (restrictLevel f N) ?_))
  · show unaryValue (F.1.app e (f ≫ 𝟙 e)) _ = _
    rw [Category.comp_id]
    rfl
  · exact (congrArg ((F.1.app d (𝟙 d)).maps (0 : Fin 1)).toFun (funext (hgen d))).trans
      (toLevelHom_gen (d := d) hF j).symm

/-- Composition of simplices corresponds to composition of maps. -/
theorem toMapSimplex_sComp (F : (sHom M N).obj d) (G : (sHom N P).obj d) :
    toMapSimplex (CoherentNerve.sComp F G) = toMapSimplex F ≫ toMapSimplex G := by
  refine ofLevelHom_injective ?_
  exact (ofLevelHom_toMapSimplex _).trans
    ((congrArg₂ (· ≫ ·) (ofLevelHom_toMapSimplex F) (ofLevelHom_toMapSimplex G)).symm.trans
      (ofLevelHom_comp _ _).symm)

/-- The identity simplices correspond to the identities. -/
theorem toMapSimplex_sId : toMapSimplex (CoherentNerve.sId M d) = 𝟙 _ := by
  refine ofLevelHom_injective ?_
  refine (ofLevelHom_toMapSimplex _).trans ?_
  refine ModuleTuple.Hom.ext rfl rfl fun a x => ?_
  obtain rfl : a = (0 : Fin 1) := Fin.fin_one_eq_zero a
  rfl

variable (M N)

/-- The mapping object is the simplicial group of maps. -/
noncomputable def mapSpaceIso :
    sHom M N ≅ (mapSpace M N ⋙ forget AddCommGrpCat.{u} : SSet.{u}) :=
  NatIso.ofComponents
    (fun _ => (Equiv.ofBijective _ ⟨toMapSimplex_injective, toMapSimplex_surjective⟩).toIso)
    fun {_ _} f => by
      ext F
      exact toMapSimplex_map f F

theorem mapSpaceIso_hom_apply (F : (sHom M N).obj d) :
    (mapSpaceIso M N).hom.app d F = toMapSimplex F :=
  rfl

variable {M N}

/-- The vertex given by a strict map. -/
theorem exists_vertex (g : SemifreeModule.toDGModule (M : SemifreeModule R.1.obj) ⟶
    SemifreeModule.toDGModule (N : SemifreeModule R.1.obj)) :
    ∃ F : (sHom M N) _⦋0⦌, toMapSimplex F = levelHom g (op ⦋0⦌) :=
  toMapSimplex_surjective _

/-- A strict map of modules, as a morphism of the simplicial category. -/
noncomputable def moduleHom (g : SemifreeModule.toDGModule (M : SemifreeModule R.1.obj) ⟶
    SemifreeModule.toDGModule (N : SemifreeModule R.1.obj)) : M ⟶ N :=
  (homEquiv' M N).symm (exists_vertex g).choose

/-- The constant simplices at a strict map correspond to the constant simplices of maps. -/
theorem toMapSimplex_constSimplex_moduleHom (g : SemifreeModule.toDGModule
    (M : SemifreeModule R.1.obj) ⟶ SemifreeModule.toDGModule (N : SemifreeModule R.1.obj)) :
    toMapSimplex (CoherentNerve.constSimplex (moduleHom g) d) = levelHom g d := by
  refine (toMapSimplex_map _ _).trans ?_
  rw [moduleHom, Equiv.apply_symm_apply, (exists_vertex g).choose_spec]
  exact DGModule.pullbackMap_levelHom _ g

end DerivedGeometry
