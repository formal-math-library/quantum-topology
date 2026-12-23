import Canon.DerivedGeometry.DG.ModuleObjects
import Canon.Lemmas.DerivedGeometry.DGModule.DiscreteColimits
import Canon.Lemmas.DerivedGeometry.DGModule.HeartObjects
import Canon.Lemmas.DerivedGeometry.DGModule.HomologyNerve
import Canon.Lemmas.DerivedGeometry.DGModule.MappingEquiv
import Canon.Lemmas.DerivedGeometry.DGModule.MappingHomotopy
import Canon.Lemmas.InfinityCat.CoherentNerveDiscrete
import Mathlib.Algebra.Category.ModuleCat.Basic

/-!
# The heart of the modules over a semifree algebra

The semifree modules with homology in degree zero alone form a simplicial category whose mapping
objects are discrete up to homotopy, with the maps on `H₀` as components.  Hence the full
subcategory of `moduleCategory R` on them is equivalent to the category of `H₀(R)`-modules.

## Main definitions and results

* `DerivedGeometry.heartModules R`: the simplicial category of these modules.
* `DerivedGeometry.heartHomology R`: the functor `H₀`.
* `DerivedGeometry.exists_isEquivalence_heart`.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory InfinityCat HomotopicalAlgebra
open SSet.modelCategoryQuillen

namespace DerivedGeometry

open DGModule (LevelHom levelHom mapSpace pullbackMap homologyMap homCycleOfHom)

variable {k : Type u} [CommRing k]

variable {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}

variable (R)

/-- The semifree modules over `R` with homology in degree zero alone. -/
abbrev HeartModule : Type (u + 1) :=
  {M : SemifreeModule R.1.obj // ∀ i : ℤ, i ≠ 0 → M.toDGModule.HomologyVanishes i}

/-- The simplicial category of semifree modules with homology in degree zero alone. -/
noncomputable def heartModules :
    SimplicialSubcategory (semifreeModules R).Obj (HeartModule R) where
  obj M := M.1
  hom _ _ := ⊤
  id_mem _ := trivial
  comp_mem _ _ := trivial

variable {R}

theorem homEquiv'_heartModules {M N : (heartModules R).Obj} (f : M ⟶ N) :
    (homEquiv' M N f).1 = homEquiv' _ _ f.1 :=
  congrArg Subtype.val ((SSet.unitHomEquiv ((heartModules R).hom M N : SSet.{u})).apply_symm_apply
    ⟨homEquiv' _ _ f.1, f.2⟩)

theorem homEquiv'_symm_heartModules {M N : (heartModules R).Obj}
    (v : (sHom M N) _⦋0⦌) :
    ((homEquiv' M N).symm v).1 = (homEquiv' _ _).symm v.1 := by
  obtain ⟨f, rfl⟩ := (homEquiv' M N).surjective v
  rw [Equiv.symm_apply_apply, homEquiv'_heartModules, Equiv.symm_apply_apply]

variable (R)

/-- The homology in degree zero of the modules in the heart. -/
noncomputable def heartHomology :
    (heartModules R).Obj ⥤ ModuleCat.{u} (CommDGAlgCat.zeroHomology R.1) where
  obj M := (moduleHomologyFunctor R).obj M.1
  map f := (moduleHomologyFunctor R).map f.1
  map_id _ := (moduleHomologyFunctor R).map_id _
  map_comp f g := (moduleHomologyFunctor R).map_comp f.1 g.1

/-- The mapping objects of the heart are the spaces of maps. -/
noncomputable def heartMapIso (M N : (heartModules R).Obj) :
    sHom M N ≅ (mapSpace M.1 N.1 ⋙ forget AddCommGrpCat.{u} : SSet.{u}) :=
  (SSet.Subcomplex.topIso (sHom ((heartModules R).obj M) ((heartModules R).obj N)) :
    sHom M N ≅ _) ≪≫ mapSpaceIso (R := R) M.1 N.1

/-- The mapping objects of the heart are Kan complexes. -/
theorem kanComplex_heartModules (M N : (heartModules R).Obj) : SSet.KanComplex (sHom M N) :=
  have := DGModule.kanComplex_mapSpace (M := M.1) (N := N.1)
  isFibrant_of_fibration (heartMapIso R M N).hom

variable {R} in
/-- The vertices of an edge of the heart, read as simplices of maps. -/
theorem toMapSimplex_δ {M N : (heartModules R).Obj} (e : (sHom M N) _⦋1⦌) (i : Fin 2) :
    toMapSimplex ((sHom M N).δ i e).1 =
      pullbackMap (SimplexCategory.δ i).op (toMapSimplex e.1) :=
  toMapSimplex_map (SimplexCategory.δ i).op e.1

/-- A simplex of maps between two morphisms is an edge between them. -/
theorem exists_heart_edge {M N : (heartModules R).Obj} (f g : M ⟶ N)
    (E : LevelHom M.1 N.1 (op ⦋1⦌))
    (h₁ : pullbackMap (SimplexCategory.δ 1).op E = toMapSimplex (homEquiv' _ _ f.1))
    (h₀ : pullbackMap (SimplexCategory.δ 0).op E = toMapSimplex (homEquiv' _ _ g.1)) :
    ∃ e : (sHom M N) _⦋1⦌, (sHom M N).δ 1 e = homEquiv' M N f ∧
      (sHom M N).δ 0 e = homEquiv' M N g := by
  obtain ⟨e, rfl⟩ := toMapSimplex_surjective E
  refine ⟨⟨e, trivial⟩, Subtype.ext (toMapSimplex_injective ?_),
    Subtype.ext (toMapSimplex_injective ?_)⟩
  · exact ((toMapSimplex_δ (⟨e, trivial⟩ : (sHom M N) _⦋1⦌) 1).trans h₁).trans
      (congrArg toMapSimplex (homEquiv'_heartModules f).symm)
  · exact ((toMapSimplex_δ (⟨e, trivial⟩ : (sHom M N) _⦋1⦌) 0).trans h₀).trans
      (congrArg toMapSimplex (homEquiv'_heartModules g).symm)

variable [Algebra ℚ k]

/-- `H₀` takes the same value on the two ends of an edge. -/
theorem isConstantOnEdges_heartHomology : CoherentNerve.IsConstantOnEdges (heartHomology R) := by
  intro M N e
  refine Eq.trans (congrArg ((moduleHomologyFunctor R).map) (homEquiv'_symm_heartModules _))
    (Eq.trans ?_ (congrArg ((moduleHomologyFunctor R).map) (homEquiv'_symm_heartModules _)).symm)
  exact isConstantOnEdges_moduleHomologyFunctor R e.1

/-- **The simplicial category of the heart is that of the `H₀(R)`-modules up to homotopy.** -/
theorem exists_isEquivalence_heartNerve :
    ∃ H : SimplicialNerve (heartModules R).Obj ⟶
      nerve (ModuleCat.{u} (CommDGAlgCat.zeroHomology R.1)), IsEquivalence H := by
  have hA := IsSemifree.deg_eq_bot R.2
  have hM : ∀ M : (heartModules R).Obj, ∀ m < 0, M.1.toDGModule.HomologyVanishes m :=
    fun M m hm => M.2 m hm.ne
  have hN : ∀ N : (heartModules R).Obj, ∀ m, 0 < m → N.1.toDGModule.HomologyVanishes m :=
    fun N m hm => N.2 m hm.ne'
  have : ∀ M N : (heartModules R).Obj, SSet.KanComplex (sHom M N) := kanComplex_heartModules R
  have : (heartHomology R).EssSurj := ⟨fun V => by
    obtain ⟨M, hvan, ⟨e⟩⟩ := exists_semifree_of_zeroHomologyModule hA V
    exact ⟨(⟨M, hvan⟩ : HeartModule R), ⟨e.toModuleIso⟩⟩⟩
  refine CoherentNerve.exists_isEquivalence_nerve_of_discrete
    (isConstantOnEdges_heartHomology R) (fun M N φ => ?_) (fun M N f g h => ?_)
    fun M N n β => ?_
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

omit [Algebra ℚ k] in
/-- The vertices of the image of the heart have homology in degree zero alone. -/
theorem heartNerveMap_mem {d : SimplexCategoryᵒᵖ}
    (T : (SimplicialNerve (heartModules R).Obj).obj d) :
    (toModuleCategory R).app d
        ((CoherentNerve.mapOfEnriched (heartModules R).inclusion).app d T) ∈
      (InfinityCat.fullSubcomplex (moduleCategory R) (heartObjects R)).obj d := by
  intro v a i hi
  exact ((show EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (d.unop.len + 1))))
    (heartModules R).Obj from T).obj ⟨⟨v.toOrderHom 0⟩⟩).2 i hi

/-- The coherent nerve of the heart, in the full subcategory on the heart. -/
noncomputable def toHeart : SimplicialNerve (heartModules R).Obj ⟶
    (InfinityCat.fullSubcomplex (moduleCategory R) (heartObjects R) : SSet.{u + 1}) :=
  SSet.Subcomplex.lift
    (CoherentNerve.mapOfEnriched (heartModules R).inclusion ≫ toModuleCategory R) (by
      rintro d _ ⟨T, rfl⟩
      exact heartNerveMap_mem R T)

omit [Algebra ℚ k] in
/-- The coherent nerve of the heart is the full subcategory on the heart. -/
theorem isIso_toHeart : IsIso (toHeart R) := by
  have : ∀ d, IsIso ((toHeart R).app d) := fun d => by
    have hbij : Function.Bijective ((toModuleCategory R).app d) :=
      (isIso_iff_bijective _).1 inferInstance
    rw [isIso_iff_bijective]
    refine ⟨fun T T' h => CoherentNerve.comp_injective (G := (heartModules R).inclusion)
      Subtype.val_injective (fun _ _ _ _ _ h => Subtype.ext h)
      (hbij.1 (congrArg Subtype.val h)), fun x => ?_⟩
    obtain ⟨S, hS⟩ := hbij.2 x.1
    let S' : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (d.unop.len + 1))))
      (semifreeModules R).Obj := S
    have hobj : ∀ a, ∀ i : ℤ, i ≠ 0 →
        (SemifreeModule.toDGModule (S'.obj ⟨a⟩ : SemifreeModule R.1.obj)).HomologyVanishes i := by
      intro a i hi
      have h := x.2 (SimplexCategory.const ⦋0⦌ d.unop a.down)
      rw [← hS] at h
      exact h (0 : Fin 1) i hi
    obtain ⟨T, hT⟩ := CoherentNerve.exists_comp_eq (G := (heartModules R).inclusion)
      (fun _ _ _ _ _ h => Subtype.ext h) S' (fun a => (⟨S'.obj ⟨a⟩, hobj a⟩ : HeartModule R))
      (fun _ => rfl) fun a b e s => ⟨⟨(S'.map ⟨a⟩ ⟨b⟩).app e s, trivial⟩, rfl⟩
    exact ⟨T, Subtype.ext ((congrArg ((toModuleCategory R).app d) hT).trans hS)⟩
  exact NatIso.isIso_of_isIso_app _

/-- **The heart.**  The modules with homology in degree zero alone form the category of modules
over `H₀(R)`. -/
theorem exists_isEquivalence_heart :
    ∃ H : (InfinityCat.fullSubcomplex (moduleCategory R) (heartObjects R) : SSet.{u + 1}) ⟶
      nerve (ModuleCat.{u} (CommDGAlgCat.zeroHomology R.1)), IsEquivalence H := by
  obtain ⟨H, hH⟩ := exists_isEquivalence_heartNerve R
  have := isIso_toHeart R
  have : SSet.Quasicategory (SimplicialNerve (heartModules R).Obj) := hH.1
  have h : IsEquivalence (toHeart R) := isEquivalence_of_isIso _
  refine ⟨inv (toHeart R) ≫ H, IsEquivalence.of_comp_left h ?_⟩
  rwa [IsIso.hom_inv_id_assoc]

end DerivedGeometry
