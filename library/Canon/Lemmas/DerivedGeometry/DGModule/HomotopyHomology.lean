import Canon.DerivedGeometry.DG.Coherent
import Canon.Lemmas.DerivedGeometry.DGModule.LocalisationModules
import Canon.Lemmas.DerivedGeometry.DGModule.MappingHomotopy
import Canon.Lemmas.DerivedGeometry.DGModule.ModuleNerve
import Canon.Lemmas.InfinityCat.PrLDuality.NerveTrivialFibration
import Mathlib.CategoryTheory.Quotient
import Mathlib.CategoryTheory.Retract

/-!
# Homology in the homotopy category of modules

Two maps of semifree modules are identified when they differ by boundaries on every cycle.  The
passage from the simplicial category of semifree modules to this quotient is constant on edges,
so it factors through the homotopy category of the infinity-category of modules.  In particular a
retract in that homotopy category has vanishing, or finitely generated, homology wherever the
object it is a retract of has.

## Main results

* `DerivedGeometry.moduleClasses R`: the map to the nerve of the quotient category.
* `DerivedGeometry.exists_maps_of_retract`: a retraction is given by maps of modules that
  compose to the identity on homology.
* `DerivedGeometry.forall_tupleOf_of_retract`: properties of homology pass to retracts.
* `DerivedGeometry.DGModule.IsCoherent.of_maps`: coherence passes to retracts on homology.
-/

universe u v

open CategoryTheory Opposite Simplicial SimplicialCategory InfinityCat

namespace DerivedGeometry

namespace DGModule

section Retraction

variable {k : Type v} [CommRing k] {A : DGAlgCat.{u} k} {M N : DGModule A}

variable (g : M ⟶ N) (h : N ⟶ M)
  (hgh : ∀ n, ∀ z ∈ M.cycles n, h.toLinearMap (g.toLinearMap z) - z ∈ M.boundaries n)

include hgh

/-- Vanishing of homology passes to retracts on homology. -/
theorem HomologyVanishes.of_maps {n : ℤ} (hN : N.HomologyVanishes n) :
    M.HomologyVanishes n := fun z hz => by
  have := sub_mem (map_mem_boundaries h (hN (map_mem_cycles g hz))) (hgh n z hz)
  simpa using this

/-- Finite generation of homology passes to retracts on homology. -/
theorem HasFiniteHomology.of_maps {n : ℤ} (hN : N.HasFiniteHomology n) :
    M.HasFiniteHomology n := by
  classical
  obtain ⟨s, hs, hgen⟩ := hN
  refine ⟨s.image h.toLinearMap, fun x hx => ?_, fun z hz => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    exact map_mem_cycles h (hs hy)
  · obtain ⟨c, hc, b, hb, e⟩ := AddSubgroup.mem_sup.1 (hgen (map_mem_cycles g hz))
    have hc' : h.toLinearMap c ∈ AddSubgroup.closure
        {y | ∃ a ∈ A.deg 0, A.d a = 0 ∧ ∃ x ∈ s.image h.toLinearMap, a • x = y} := by
      refine AddSubgroup.closure_induction (fun y hy => ?_) ?_ (fun _ _ _ _ hp hq => ?_)
        (fun _ _ hp => ?_) hc
      · obtain ⟨a, ha, hda, x, hx, rfl⟩ := hy
        exact AddSubgroup.subset_closure
          ⟨a, ha, hda, _, Finset.mem_image_of_mem _ hx, (map_smul _ _ _).symm⟩
      · rw [map_zero]; exact zero_mem _
      · rw [map_add]; exact add_mem hp hq
      · rw [map_neg]; exact neg_mem hp
    refine AddSubgroup.mem_sup.2 ⟨_, hc', _,
      sub_mem (map_mem_boundaries h hb) (hgh n z hz), ?_⟩
    rw [← e, map_add]
    abel

/-- Coherence passes to retracts on homology. -/
theorem IsCoherent.of_maps (hN : N.IsCoherent) : M.IsCoherent :=
  ⟨hN.1.imp fun _ hb => hb.imp fun _ hab n hn => (hab n hn).of_maps g h hgh,
    fun n => (hN.2 n).of_maps g h hgh⟩

end Retraction

end DGModule

open DGModule

/-- A map to the nerve of a category, as a functor on the homotopy category. -/
noncomputable def homotopyLift.{b, c} {X : SSet.{max b c}} {D : Type b} [Category.{c} D]
    (F : X ⟶ nerve D) : ((SSet.truncation 2).obj X).HomotopyCategory ⥤ D :=
  SSet.Truncated.HomotopyCategory.lift
    (fun x => nerveEquiv (F.app _ x))
    (fun e => nerve.homEquiv ((SSet.Edge.ofTruncated e).map F))
    (fun x => (congrArg nerve.homEquiv (SSet.Edge.map_id x F)).trans (nerve.homEquiv_id _))
    (fun h => nerve.homEquiv_comp ((SSet.Edge.CompStruct.ofTruncated h).map F))

variable {k : Type u} [CommRing k] (R : {R : CommDGAlgCat.{u} k // IsSemifree R})

/-- Two maps are related when they differ by boundaries on every cycle. -/
def homologyRel : HomRel (SemifreeModuleCat R.1.obj) := fun X _ f g =>
  ∀ n, ∀ z ∈ (SemifreeModule.toDGModule X).cycles n,
    g.hom.toLinearMap z - f.hom.toLinearMap z ∈ (SemifreeModule.toDGModule _).boundaries n

instance : Congruence (homologyRel R) where
  equivalence :=
    ⟨fun f n z _ => by rw [sub_self]; exact zero_mem _,
      fun hf n z hz => by
        have := neg_mem (hf n z hz)
        rwa [neg_sub] at this,
      fun hf hg n z hz => by
        have := add_mem (hg n z hz) (hf n z hz)
        rwa [sub_add_sub_cancel] at this⟩
  comp_left f _ _ hf n z hz := hf n _ (map_mem_cycles f.hom hz)
  comp_right g hf n z hz := by
    have := map_mem_boundaries g.hom (hf n z hz)
    rw [map_sub] at this
    exact this

/-- Semifree modules and maps of modules up to boundaries on cycles. -/
abbrev HomologyClassCat : Type (u + 1) := CategoryTheory.Quotient (homologyRel R)

variable {R}

/-- The map of modules of a morphism of the simplicial category. -/
noncomputable def homOfModuleHom {M N : (semifreeModules R).Obj} (f : M ⟶ N) :
    SemifreeModule.toDGModule (M : SemifreeModule R.1.obj) ⟶
      SemifreeModule.toDGModule (N : SemifreeModule R.1.obj) :=
  (Equiv.ofBijective _ (moduleHom_bijective M N)).symm f

theorem moduleHom_homOfModuleHom {M N : (semifreeModules R).Obj} (f : M ⟶ N) :
    moduleHom (homOfModuleHom f) = f :=
  (Equiv.ofBijective _ (moduleHom_bijective M N)).apply_symm_apply f

variable (R)

variable [Algebra ℚ k]

/-- The class of a morphism of the simplicial category of semifree modules. -/
noncomputable def homologyClassFunctor : (semifreeModules R).Obj ⥤ HomologyClassCat R where
  obj M := (Quotient.functor (homologyRel R)).obj M
  map {M N} f := (Quotient.functor (homologyRel R)).map (InducedCategory.homMk (homOfModuleHom f))
  map_id M := by
    refine (congrArg _ (InducedCategory.Hom.ext ?_)).trans
      ((Quotient.functor (homologyRel R)).map_id _)
    exact (moduleHom_bijective M M).1 ((moduleHom_homOfModuleHom _).trans (moduleHom_id M).symm)
  map_comp {M N P} f g := by
    refine (congrArg _ (InducedCategory.Hom.ext ?_)).trans
      ((Quotient.functor (homologyRel R)).map_comp _ _)
    refine (moduleHom_bijective M P).1 ((moduleHom_homOfModuleHom _).trans ?_)
    exact ((moduleHom_comp _ _).trans
      (congrArg₂ (· ≫ ·) (moduleHom_homOfModuleHom f) (moduleHom_homOfModuleHom g))).symm

/-- Morphisms joined by an edge have one class. -/
theorem isConstantOnEdges_homologyClassFunctor :
    CoherentNerve.IsConstantOnEdges (homologyClassFunctor R) := fun M N e => by
  have key : ∀ (i : Fin 2),
      pullbackMap (SimplexCategory.δ i).op (toMapSimplex e) =
        levelHom (homOfModuleHom ((homEquiv' M N).symm ((sHom M N).δ i e))) (op ⦋0⦌) := by
    intro i
    rw [← toMapSimplex_constSimplex_moduleHom, moduleHom_homOfModuleHom,
      CoherentNerve.constSimplex_zero, Equiv.apply_symm_apply]
    exact (toMapSimplex_map _ e).symm
  exact (Quotient.functor_map_eq_iff (homologyRel R) _ _).2 fun _ _ hz =>
    sub_mem_boundaries_of_edge (toMapSimplex e) (key 1) (key 0) hz

/-- The map from the modules to the classes of maps up to boundaries on cycles. -/
noncomputable def moduleClasses : moduleCategory R ⟶ nerve (HomologyClassCat R) :=
  (moduleNerveIso R).inv ≫
    { app := fun d => ↾fun S =>
        CoherentNerve.toNerveApp (isConstantOnEdges_homologyClassFunctor R) d.unop.len S
      naturality := fun d d' g => by
        ext S
        exact CoherentNerve.toNerveApp_naturality
          (isConstantOnEdges_homologyClassFunctor R) g.unop S }

/-- The module of an object of the modules over `R`. -/
noncomputable def moduleOf (x : (moduleCategory R) _⦋0⦌) : SemifreeModule R.1.obj :=
  (show EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 1)))
    (semifreeModules R).Obj from (moduleNerveIso R).inv.app _ x).obj ⟨⟨0⟩⟩

omit [Algebra ℚ k] in
theorem tupleOf_moduleCategoryIncl (x : (moduleCategory R) _⦋0⦌) :
    tupleOf ((moduleCategoryIncl R).app _ x) = oneTuple R (moduleOf R x) := by
  conv_lhs => rw [← Iso.inv_hom_id_app_apply (moduleNerveIso R) (op ⦋0⦌) x]
  rfl

/-- The functor on the homotopy category of modules to classes of maps of modules. -/
noncomputable def moduleClassesFunctor :
    ((SSet.truncation 2).obj (moduleCategory R)).HomotopyCategory ⥤ HomologyClassCat R :=
  homotopyLift (moduleClasses R)

variable {R}

/-- A retraction in the homotopy category of modules is given by maps of modules composing to
the identity on homology. -/
theorem exists_maps_of_retract {x y : (moduleCategory R) _⦋0⦌}
    (r : Retract (SSet.hoObj x) (SSet.hoObj y)) :
    ∃ (g : (moduleOf R x).toDGModule ⟶ (moduleOf R y).toDGModule)
      (h : (moduleOf R y).toDGModule ⟶ (moduleOf R x).toDGModule),
      ∀ n, ∀ z ∈ (moduleOf R x).toDGModule.cycles n,
        h.toLinearMap (g.toLinearMap z) - z ∈ (moduleOf R x).toDGModule.boundaries n := by
  let r' : Retract ((Quotient.functor (homologyRel R)).obj (moduleOf R x))
      ((Quotient.functor (homologyRel R)).obj (moduleOf R y)) :=
    r.map (moduleClassesFunctor R)
  obtain ⟨g, hg⟩ := (Quotient.functor (homologyRel R)).map_surjective r'.i
  obtain ⟨h, hh⟩ := (Quotient.functor (homologyRel R)).map_surjective r'.r
  refine ⟨g.hom, h.hom, fun n z hz =>
    (Quotient.functor_map_eq_iff (homologyRel R) (𝟙 _) (g ≫ h)).1 ?_ n z hz⟩
  rw [CategoryTheory.Functor.map_comp, hg, hh, r'.retract, CategoryTheory.Functor.map_id]

/-- A property of modules that passes to retracts on homology passes to retracts in the
homotopy category of modules over any algebra. -/
theorem forall_tupleOf_of_retract {v : (DGAlgebra k) _⦋0⦌}
    {x y : (underlying (modProj v) : SSet.{u + 1}) _⦋0⦌}
    (r : Retract (SSet.hoObj x) (SSet.hoObj y))
    (P : ∀ {A : DGAlgCat.{u} k}, DGModule A → Prop)
    (hP : ∀ {A : DGAlgCat.{u} k} {M N : DGModule A} (g : M ⟶ N) (h : N ⟶ M),
      (∀ n, ∀ z ∈ M.cycles n, h.toLinearMap (g.toLinearMap z) - z ∈ M.boundaries n) →
        P N → P M)
    (hy : ∀ a, P ((tupleOf y.1.1).obj a).toDGModule) :
    ∀ a, P ((tupleOf x.1.1).obj a).toDGModule := by
  obtain ⟨R, rfl⟩ : ∃ R, v = algebraVertex R := ⟨_, CoherentNerve.eq_ofNerve_zero v⟩
  obtain ⟨g, h, hgh⟩ := exists_maps_of_retract r
  rw [show tupleOf y.1.1 = _ from tupleOf_moduleCategoryIncl R y] at hy
  rw [show tupleOf x.1.1 = _ from tupleOf_moduleCategoryIncl R x]
  exact fun _ => hP g h hgh (hy 0)

end DerivedGeometry
