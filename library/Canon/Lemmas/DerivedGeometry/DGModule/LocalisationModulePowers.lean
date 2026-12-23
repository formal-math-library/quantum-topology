import Canon.InfinityCat.Localization
import Canon.Lemmas.DerivedGeometry.DGModule.LocalisationHomotopy
import Canon.Lemmas.DerivedGeometry.DGModule.LocalisationModules
import Canon.Lemmas.InfinityCat.CoherentInverse
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.PathObjectLocalization.Powers

/-!
# Powers and quasi-isomorphisms of semifree modules

The simplicial category of semifree modules over one algebra has powers by simplices, their
projections are quasi-isomorphisms, and quasi-isomorphisms become invertible in its coherent
nerve.

## Main definitions and results

* `DerivedGeometry.modulePowers R`: the powers.
* `DerivedGeometry.moduleQuasiIsos R`: the quasi-isomorphisms.
* `DerivedGeometry.moduleQuasiIsos_proj`: projections of powers are quasi-isomorphisms.
* `DerivedGeometry.invertsEdge_of_moduleQuasiIsos`: quasi-isomorphisms are inverted.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory InfinityCat

namespace DerivedGeometry

open DGModule

section QuasiIsomorphisms

variable {k : Type u} [CommRing k] (R : {R : CommDGAlgCat.{u} k // IsSemifree R})

/-- The quasi-isomorphisms of the simplicial category of semifree modules. -/
abbrev moduleQuasiIsos : MorphismProperty (semifreeModules R).Obj :=
  (SemifreeModuleCat.quasiIsomorphisms R.1.obj).strictMap (moduleFunctor R)

variable {R}

/-- A map of modules is a quasi-isomorphism of the simplicial category only when it is one. -/
theorem moduleQuasiIsos_moduleHom_iff {M N : (semifreeModules R).Obj}
    (h : SemifreeModule.toDGModule (M : SemifreeModule R.1.obj) ⟶
      SemifreeModule.toDGModule (N : SemifreeModule R.1.obj)) :
    moduleQuasiIsos R (moduleHom h) ↔ DGModule.quasiIsomorphisms R.1.obj h := by
  refine ⟨fun hh => ?_, fun hh => MorphismProperty.map_mem_strictMap _ (moduleFunctor R)
    (InducedCategory.homMk h) hh⟩
  suffices ∀ f : M ⟶ N, moduleQuasiIsos R f → f = moduleHom h →
      DGModule.quasiIsomorphisms R.1.obj h from this _ hh rfl
  rintro _ ⟨hg⟩ e
  rw [← (moduleHom_bijective _ _).1 e]
  exact hg

/-- Quasi-isomorphisms become invertible in the coherent nerve. -/
theorem invertsEdge_of_moduleQuasiIsos {M N : (semifreeModules R).Obj} {f : M ⟶ N}
    (hf : moduleQuasiIsos R f) :
    InvertsEdge (CoherentNerve.ofNerve (semifreeModules R).Obj) (ComposableArrows.mk₁ f) := by
  obtain ⟨h, rfl⟩ := (moduleHom_bijective M N).2 f
  obtain ⟨g, ⟨H₁, a₁, b₁⟩, H₂, a₂, b₂⟩ :=
    exists_interval_inverse ((moduleQuasiIsos_moduleHom_iff h).1 hf)
  obtain ⟨s, hs⟩ := mapAdjoint_bijective.2 H₁
  obtain ⟨t, ht⟩ := mapAdjoint_bijective.2 H₂
  have face : ∀ {P : (semifreeModules R).Obj} (r : (sHom P P) _⦋1⦌) (i : Fin 2)
      (p : SemifreeModule.toDGModule (P : SemifreeModule R.1.obj) ⟶
        SemifreeModule.toDGModule (P : SemifreeModule R.1.obj)),
      mapAdjoint r ≫ levelModuleMap (P : SemifreeModule R.1.obj) (SimplexCategory.δ i).op =
        p ≫ constantsMap _ (op ⦋0⦌) →
      (sHom P P).δ i r = homEquiv' P P (moduleHom p) := fun r i p hp =>
    mapAdjoint_bijective.1 ((mapAdjoint_map _ r).trans (hp.trans (mapAdjoint_homEquiv' p).symm))
  obtain ⟨e, he, ⟨I⟩⟩ := CoherentNerve.exists_invStruct_of_homotopies
    (moduleHom h) (moduleHom g)
    s ((face s 1 (𝟙 _) (by rw [hs, a₁, Category.id_comp])).trans
      (congrArg _ (moduleHom_id M)))
    ((face s 0 (h ≫ g) (by rw [hs, b₁])).trans (congrArg _ (moduleHom_comp h g)))
    t ((face t 1 (𝟙 _) (by rw [ht, a₂, Category.id_comp])).trans
      (congrArg _ (moduleHom_id N)))
    ((face t 0 (g ≫ h) (by rw [ht, b₂])).trans (congrArg _ (moduleHom_comp g h)))
  exact InfinityCat.isInvertibleEdge_of_edge_eq he
    ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩

end QuasiIsomorphisms

variable {k : Type u} [Field k] (R : {R : CommDGAlgCat.{u} k // IsSemifree R})

/-- The powers of semifree modules: the semifree models of forms with coefficients. -/
noncomputable def modulePowers : CoherentNerve.Powers (semifreeModules R).Obj where
  pow Y m := pathObject (Y : SemifreeModule R.1.obj) (op m)
  ev Y m := (Equiv.ofBijective _ mapAdjoint_bijective).symm (pathUnfold Y (op m))
  bijective X Y m := by
    let P : (semifreeModules R).Obj := pathObject (Y : SemifreeModule R.1.obj) (op m)
    let x : (sHom P Y).obj (op m) :=
      (Equiv.ofBijective _ mapAdjoint_bijective).symm (pathUnfold Y (op m))
    have key : (fun h => mapAdjoint (CoherentNerve.sComp
        (CoherentNerve.constSimplex (moduleHom (M := X) (N := P) h) (op m)) x)) =
        fun h => h ≫ pathUnfold (Y : SemifreeModule R.1.obj) (op m) := funext fun h =>
      (mapAdjoint_sComp_moduleHom h x).trans (congrArg (h ≫ ·)
        ((Equiv.ofBijective (mapAdjoint (M := P) (N := Y) (d := op m))
          mapAdjoint_bijective).apply_symm_apply _))
    refine (Function.Bijective.of_comp_iff' mapAdjoint_bijective _).1
      ((Function.Bijective.of_comp_iff _ (moduleHom_bijective X P)).1 ?_)
    exact Eq.mpr (congrArg Function.Bijective key) (comp_pathUnfold_bijective _ _)

/-- The evaluation is the comparison with the forms. -/
theorem mapAdjoint_modulePowers_ev (Y : (semifreeModules R).Obj) (m : SimplexCategory) :
    mapAdjoint ((modulePowers R).ev Y m) = pathUnfold (Y : SemifreeModule R.1.obj) (op m) :=
  (Equiv.ofBijective _ mapAdjoint_bijective).apply_symm_apply _

/-- A projection of a power is evaluation at a vertex. -/
theorem modulePowers_proj (Y : (semifreeModules R).Obj) (m : SimplexCategory)
    (t : Fin (m.len + 1)) :
    (modulePowers R).proj Y m t =
      moduleHom (pathVertex (Y : SemifreeModule R.1.obj) (SimplexCategory.const ⦋0⦌ m t).op) := by
  refine (homEquiv' _ _).injective (((homEquiv' _ _).apply_symm_apply _).trans
    (mapAdjoint_bijective.1 ?_))
  refine (mapAdjoint_map _ _).trans (Eq.trans ?_ (mapAdjoint_homEquiv' _).symm)
  refine Eq.trans (congrArg (· ≫ levelModuleMap _ _) (mapAdjoint_modulePowers_ev R Y m)) ?_
  exact ((congrArg (pathUnfold (Y : SemifreeModule R.1.obj) _ ≫ ·)
    ((congrArg (levelModuleMap (Y : SemifreeModule R.1.obj) _ ≫ ·)
      (pointInverse_constantsMap _)).trans (Category.comp_id _)).symm).trans
      ((congrArg (pathUnfold (Y : SemifreeModule R.1.obj) _ ≫ ·) (Category.assoc _ _ _).symm).trans
        (Category.assoc _ _ _).symm))

variable {R}

/-- Projections of powers are quasi-isomorphisms. -/
theorem moduleQuasiIsos_proj [CharZero k] (Y : (semifreeModules R).Obj) (m : SimplexCategory)
    (t : Fin (m.len + 1)) : moduleQuasiIsos R ((modulePowers R).proj Y m t) := by
  rw [modulePowers_proj]
  exact (moduleQuasiIsos_moduleHom_iff _).2 (quasiIsomorphisms_pathVertex _ _)

end DerivedGeometry
