import Canon.Lemmas.DerivedGeometry.DG.TupleEdges
import Canon.Lemmas.InfinityCat.CoherentRelative
import Canon.Lemmas.DerivedGeometry.DG.UnaryPart
import Canon.Lemmas.DerivedGeometry.DGModule.LocalisationModules
import Canon.Lemmas.DerivedGeometry.DGModule.ModuleNerve
import Canon.Lemmas.DerivedGeometry.DGModule.PairEdges
import Canon.Lemmas.DerivedGeometry.DGModule.ResolutionFunctor

/-!
# Diagrams of tuples with one module over one algebra

A diagram of semifree tuples with one position over a fixed algebra, whose maps fix the algebra
and the position, is a diagram of semifree modules over that algebra, and its simplices in the
family of modules are those of that diagram.

## Main definitions and results

* `DerivedGeometry.oneModuleTuples`, `DerivedGeometry.oneModuleFunctor`: the two diagrams;
* `DerivedGeometry.nerveMap_oneModuleTuples`: their simplices in the family of modules.
-/

universe u

open CategoryTheory Simplicial InfinityCat SSet DerivedGeometry.Koszul

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] (Q : {R : CommDGAlgCat.{u} k // IsSemifree R})

/-- The semifree tuple of a module at the only position. -/
abbrev positionTuple (M : Fin 1 → SemifreeModule Q.1.obj) : SemifreeTuples k :=
  ⟨Q, FinPtd.of 1, M⟩

variable {Q} {C : Type (u + 1)} [Category.{u} C] (M : C → Fin 1 → SemifreeModule Q.1.obj)
  (m : ∀ {c d : C}, (c ⟶ d) →
    ((positionTuple Q (M c)).toModuleTuple ⟶ (positionTuple Q (M d)).toModuleTuple))
  (hid : ∀ c, m (𝟙 c) = 𝟙 (positionTuple Q (M c)).toModuleTuple)
  (hcomp : ∀ {c d e : C} (f : c ⟶ d) (g : d ⟶ e), m (f ≫ g) = m f ≫ m g)
  (halg : ∀ {c d : C} (f : c ⟶ d), (m f).algHom = 𝟙 Q.1)
  (hidx : ∀ {c d : C} (f : c ⟶ d), (m f).indexHom = 𝟙 (FinPtd.of.{u} 1))

/-- The diagram of tuples. -/
def oneModuleTuples : C ⥤ SemifreeTuples k where
  obj c := positionTuple Q (M c)
  map f := InducedCategory.homMk (m f)
  map_id c := InducedCategory.hom_ext (hid c)
  map_comp f g := InducedCategory.hom_ext (hcomp f g)

include hidx in
theorem fibre_oneModule {c d : C} (f : c ⟶ d) :
    Koszul.fibre (m f).indexHom (0 : Fin 1) = ({0} : Finset (Fin 1)) := by
  rw [hidx f]
  exact ModuleTuple.fibre_id _

/-- The map of modules of a map of the diagram. -/
def oneModuleMap {c d : C} (f : c ⟶ d) : (M c 0).toDGModule ⟶ (M d 0).toDGModule :=
  DGModule.ofRestrictId (ModuleTuple.unaryPart (X := (positionTuple Q (M c)).toModuleTuple)
    (Y := (positionTuple Q (M d)).toModuleTuple) (m f) (φ := 𝟙 Q.1) (halg f)
    (fibre_oneModule M m hidx f))

/-- The diagram of modules. -/
def oneModuleFunctor : C ⥤ SemifreeModuleCat Q.1.obj where
  obj c := M c 0
  map f := InducedCategory.homMk (oneModuleMap M m halg hidx f)
  map_id c := InducedCategory.hom_ext (DGModule.hom_ext fun v =>
    (ModuleTuple.unaryPart_congr (m (𝟙 c)) (halg (𝟙 c)) (fibre_oneModule M m hidx (𝟙 c))
      (hid c) (φ' := 𝟙 Q.1) rfl
      (ModuleTuple.fibre_id _) v).trans
      (ModuleTuple.unaryPart_id (positionTuple Q (M c)).toModuleTuple rfl
        (ModuleTuple.fibre_id _) v))
  map_comp {c d e} f g := InducedCategory.hom_ext (DGModule.hom_ext fun v =>
    (ModuleTuple.unaryPart_congr (m (f ≫ g)) (halg (f ≫ g)) (fibre_oneModule M m hidx (f ≫ g))
      (hcomp f g) (φ' := 𝟙 Q.1)
      (by rw [← hcomp]; exact halg _) (by rw [← hcomp]; exact fibre_oneModule M m hidx _) v).trans
      (ModuleTuple.unaryPart_comp (m f) (halg f) (fibre_oneModule M m hidx f) (m g) (halg g)
        (fibre_oneModule M m hidx g) _ _ v))

/-- The diagram of tuples is that of the modules at the position. -/
theorem oneModuleTuples_eq_pairs :
    oneModuleTuples M m hid hcomp ⋙ tupleConstantForms k =
      oneModuleFunctor M m hid hcomp halg hidx ⋙ moduleFunctor Q ⋙
        CoherentNerve.underlying (semifreeModulesIncl Q) := by
  refine CategoryTheory.Functor.hext (fun c => ?_) fun c d f => ?_
  · exact congrArg (SemifreeTuple.mk Q _) (funext fun i => congrArg (M c) (Fin.fin_one_eq_zero i))
  have key : ∀ {M' N' : SemifreeModule Q.1.obj}
      (g : (positionTuple Q fun _ => M').toModuleTuple ⟶
        (positionTuple Q fun _ => N').toModuleTuple)
      (hg : g.algHom = 𝟙 Q.1) (hi : g.indexHom = 𝟙 (FinPtd.of.{u} 1))
      (ha : Koszul.fibre g.indexHom (0 : Fin 1) = ({0} : Finset (Fin 1))),
      g = SemifreePair.tupleHom (SemifreePair.ofHom
        (DGModule.ofRestrictId (ModuleTuple.unaryPart g (φ := 𝟙 Q.1) hg ha))) := by
    intro M' N' g hg hi ha
    refine ModuleTuple.Hom.ext hg hi fun j x => ?_
    obtain rfl : j = (0 : Fin 1) := Fin.fin_one_eq_zero j
    exact ModuleTuple.unaryPart_spec g hg ha x
  have key' : ∀ (A B : Fin 1 → SemifreeModule Q.1.obj)
      (g : (positionTuple Q A).toModuleTuple ⟶ (positionTuple Q B).toModuleTuple)
      (hg : g.algHom = 𝟙 Q.1) (hi : g.indexHom = 𝟙 (FinPtd.of.{u} 1))
      (ha : Koszul.fibre g.indexHom (0 : Fin 1) = ({0} : Finset (Fin 1))),
      HEq ((tupleConstantForms k).map (X := positionTuple Q A) (Y := positionTuple Q B)
          (InducedCategory.homMk g))
        ((CoherentNerve.underlying (semifreeModulesIncl Q)).map
          (moduleHom (M := (A 0 : (semifreeModules Q).Obj)) (N := B 0)
            (DGModule.ofRestrictId (ModuleTuple.unaryPart (X := (positionTuple Q A).toModuleTuple)
              (Y := (positionTuple Q B).toModuleTuple) g (φ := 𝟙 Q.1) hg ha)))) := by
    intro A B g hg hi ha
    obtain ⟨M', rfl⟩ : ∃ M', A = fun _ => M' :=
      ⟨A 0, funext fun i => congrArg A (Fin.fin_one_eq_zero i)⟩
    obtain ⟨N', rfl⟩ : ∃ N', B = fun _ => N' :=
      ⟨B 0, funext fun i => congrArg B (Fin.fin_one_eq_zero i)⟩
    exact heq_of_eq ((congrArg (fun t => (tupleConstantForms k).map (InducedCategory.homMk t))
      (key g hg hi ha)).trans (SemifreePair.map_ofHom _))
  exact key' (M c) (M d) (m f) (halg f) (hidx f) _

/-- The simplices of the diagram of tuples in the family of modules are those of the diagram of
modules. -/
theorem nerveMap_oneModuleTuples :
    nerveMap (oneModuleTuples M m hid hcomp) ≫ SemifreeTuples.toFamily k =
      nerveMap (oneModuleFunctor M m hid hcomp halg hidx) ≫ nerveMap (moduleFunctor Q) ≫
        CoherentNerve.ofNerve (semifreeModules Q).Obj ≫ moduleNerveMap Q := by
  refine (congrArg (fun F => nerveMap F ≫ CoherentNerve.ofNerve (moduleTuples k).Obj)
    (oneModuleTuples_eq_pairs M m hid hcomp halg hidx)).trans ?_
  exact congrArg (fun t => nerveMap (oneModuleFunctor M m hid hcomp halg hidx) ≫
    nerveMap (moduleFunctor Q) ≫ t)
    (CoherentNerve.ofNerve_comp_mapOfEnriched (semifreeModulesIncl Q)).symm

end DerivedGeometry

end
