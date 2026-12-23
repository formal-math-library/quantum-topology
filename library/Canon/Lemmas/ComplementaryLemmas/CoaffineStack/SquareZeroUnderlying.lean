import Canon.Lemmas.ComplementaryLemmas.CoaffineStack.SquareZeroAlgebra
import Canon.Lemmas.DerivedGeometry.DGModule.HomotopyCategory
import Canon.Lemmas.DerivedGeometry.DGModule.LocalisationModules
import Canon.Lemmas.SatakeTheory.GroundLinear.VectorHomology

/-!
# The complexes underlying trivial square-zero extensions

The complex underlying the commutative algebra object `k ⊕ M` is the complex `k ⊕ M`, which maps to
`M`, naturally.

## Main results

* `ComplementaryLemmas.CoaffineStack.extensionFunctor k`: the functor `M ↦ k ⊕ M`.
* `ComplementaryLemmas.CoaffineStack.projection k`: the projections to `M`.
* `ComplementaryLemmas.CoaffineStack.toAlgebras_forget`: the underlying complexes.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  InfinityCat DerivedGeometry DerivedGeometry.Koszul

namespace ComplementaryLemmas.CoaffineStack

variable {k : Type u} [CommRing k]

/-- A map of dg modules given by an additive map. -/
def homOfAdd {A : DGAlgCat.{u} k} {M N : DGModule A} (f : M.carrier →+ N.carrier)
    (hs : ∀ (a : A.carrier) (x : M.carrier), f (a • x) = a • f x)
    (hm : ∀ {n : ℤ} {x : M.carrier}, x ∈ M.deg n → f x ∈ N.deg n)
    (hd : ∀ x, f (M.d x) = N.d (f x)) : M ⟶ N :=
  ⟨{ f with map_smul' := hs }, hm, hd⟩

section Maps

variable {M N : SemifreeModule (groundAlgebra k).obj}

/-- A map of complexes, extended by the identity of `k`. -/
noncomputable def extensionMap (g : M.toDGModule ⟶ N.toDGModule) :
    (extension M).toDGModule ⟶ (extension N).toDGModule :=
  homOfAdd ((ofRing N).comp ((ringMap g).toLinearMap.toAddMonoidHom.comp (toRing M)))
    (fun r x => (congrArg (fun t => ofRing N (ringMap g t)) (toRing_smul r x)).trans
      ((congrArg (ofRing N) (map_smul (ringMap g) r _)).trans (ofRing_smul _ _)))
    (fun {n x} hx => by
      have h := toRing_mem ⟨n, x, hx⟩
      refine ofRing_mem_iff.2 ⟨?_, ?_⟩
      · exact (fst_ringMap g (toRing M x)).symm ▸ h.1
      · exact (snd_ringMap g (toRing M x)).symm ▸ g.map_mem h.2)
    fun x => (congrArg (fun t => ofRing N (ringMap g t)) (toRing_d x)).trans
      (d_ofRing_ringMap g (toRing M x)).symm

/-- The projection of `k ⊕ M` to `M`. -/
noncomputable def projectionMap (M : SemifreeModule (groundAlgebra k).obj) :
    (extension M).toDGModule ⟶ M.toDGModule :=
  homOfAdd ((TrivSqZeroExt.sndHom k (M.basis →₀ k)).toAddMonoidHom.comp (toRing M))
    (fun r x => congrArg TrivSqZeroExt.snd (toRing_smul r x))
    (fun {n x} hx => (toRing_mem ⟨n, x, hx⟩).2) fun x => congrArg TrivSqZeroExt.snd (toRing_d x)

/-- The inclusion of `M` in `k ⊕ M`. -/
noncomputable def inclusionMap (M : SemifreeModule (groundAlgebra k).obj) :
    M.toDGModule ⟶ (extension M).toDGModule :=
  SemifreeModule.mapBasis (M := M) (M' := extension M) some (fun _ => rfl) fun _ => rfl

/-- The inclusion of `M` is a section of the projection. -/
theorem inclusionMap_projectionMap (M : SemifreeModule (groundAlgebra k).obj) :
    inclusionMap M ≫ projectionMap M = 𝟙 M.toDGModule :=
  M.hom_ext fun i => (congrArg (projectionMap M).toLinearMap (SemifreeModule.mapBasis_gen
    (M' := extension M) some (fun _ => rfl) (fun _ => rfl) i)).trans
      (Finsupp.some_single_some i (1 : k))

end Maps

variable (k) in
/-- The functor that takes a complex `M` to `k ⊕ M`. -/
noncomputable def extensionFunctor :
    SemifreeModuleCat (groundAlgebra k).obj ⥤ SemifreeModuleCat (groundAlgebra k).obj where
  obj M := extension M
  map g := InducedCategory.homMk (extensionMap g.hom)
  map_id M := InducedCategory.hom_ext (DGModule.hom_ext fun x =>
    (congrArg (ofRing M) (ringMap_id (toRing M x))).trans (ofRing_toRing x))
  map_comp {L M N} f g := InducedCategory.hom_ext (DGModule.hom_ext fun x => by
    refine (congrArg (ofRing N) (ringMap_comp f.hom g.hom (toRing L x))).trans ?_
    exact congrArg (fun t => ofRing N (ringMap g.hom t)) (toRing_ofRing _).symm)

variable (k) in
/-- The projections of `k ⊕ M` to `M`. -/
noncomputable def projection : extensionFunctor k ⟶ 𝟭 _ where
  app M := InducedCategory.homMk (projectionMap M)
  naturality M N g := InducedCategory.hom_ext (DGModule.hom_ext fun x => by
    refine (congrArg TrivSqZeroExt.snd (toRing_ofRing (ringMap g.hom (toRing M x)))).trans ?_
    exact snd_ringMap g.hom (toRing M x))

/-- The tuples with one position of the algebras `k ⊕ M`. -/
theorem lift_const_chains : lift (SSet.const (NFin.pt 1)) (𝟙 _) ≫ chains k =
    nerveMap (extensionFunctor k ⋙ SatakeTheory.semifreeSingle (groundAlgebra k)) := by
  ext d y
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun i j f => heq_of_eq ?_
  refine Subtype.ext (ModuleTuple.Hom.ext rfl rfl fun a x => ?_)
  exact productMap_singleton (M := y.obj i) (y.map f).hom
    (ModuleTuple.fibre_id (n := FinPtd.of.{u} 1) a) x

/-- The complex underlying the algebra `k ⊕ M` is the complex `k ⊕ M`. -/
theorem toAlgebras_forget [Algebra ℚ k] :
    toAlgebras k ≫ commutativeAlgebraForget (vectProj k) =
      nerveMap (extensionFunctor k) ≫ SatakeTheory.semifreeModule (groundSemifree k) := by
  rw [← cancel_mono (underlying (vectProj k)).ι]
  have h : toAlgebras k ≫ (operadAlgebras (𝟙 NFin.{u + 1}) (vectProj k)).ι ≫
      evalVertex (Vect k : SSet.{u + 1}) (NFin.pt 1) =
        lift (SSet.const (NFin.pt 1)) (𝟙 _) ≫ chains k ≫ constantForms (groundSemifree k) := by
    rw [toAlgebras, SSet.Subcomplex.lift_ι_assoc, evalVertex, comp_lift_assoc, SSet.comp_const,
      Category.comp_id, ← Category.id_comp (curry (diagram k)), ← lift_whiskerLeft_assoc,
      whiskerLeft_curry_ihom_ev_app]
    rfl
  refine h.trans ?_
  rw [← Category.assoc, lift_const_chains]
  rfl

/-- The two extensions of a map of semifree modules to the forms agree. -/
theorem moduleFunctor_comp_incl (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) :
    moduleFunctor R ⋙ CoherentNerve.underlying (semifreeModulesIncl R) =
      SatakeTheory.semifreeSingle R.1 ⋙ constantFormsFunctor R := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun P Q g => heq_of_eq ?_
  have h : (SatakeTheory.semifreeSingle R.1).map g =
      chainMapHom (R := R) (DGModule.homCycleOfHom g.hom) :=
    Subtype.ext (ModuleTuple.Hom.ext rfl rfl fun _ _ => rfl)
  refine Eq.trans ?_ (congrArg (constantFormsFunctor R).map h).symm
  exact Subtype.ext (NatTrans.ext (funext fun m => moduleHom_app (n := m) g.hom))

/-- Semifree modules, in the infinity-category of modules, come from their simplicial category. -/
theorem moduleFunctor_toModuleCategory (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) :
    nerveMap (moduleFunctor R) ≫ CoherentNerve.ofNerve (semifreeModules R).Obj ≫
      toModuleCategory R = SatakeTheory.semifreeModule R := by
  rw [← cancel_mono (moduleCategoryIncl R), Category.assoc, Category.assoc, toModuleCategory_incl]
  refine (congrArg (nerveMap (moduleFunctor R) ≫ ·)
    (CoherentNerve.ofNerve_comp_mapOfEnriched (semifreeModulesIncl R))).trans ?_
  exact congrArg (fun F => nerveMap F ≫ CoherentNerve.ofNerve (moduleTuples k).Obj)
    (moduleFunctor_comp_incl R)

end ComplementaryLemmas.CoaffineStack
