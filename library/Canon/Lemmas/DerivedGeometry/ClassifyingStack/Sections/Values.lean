import Canon.Lemmas.DerivedGeometry.ClassifyingStack.ComplexBridge
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.ExtensionExact
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.Functor
import Canon.Lemmas.DerivedGeometry.DGModule.StrictModuleMaps

/-!
# The values of the sections of complexes of representations

At a trivial torsor `a` the replaced extension of scalars of a complex is a semifree module over
the resolution of the algebra of `a` with a quasi-isomorphism to the extension of scalars, and a map
of complexes gives a map of these modules over the extended map.

## Main definitions and results

* `DerivedGeometry.ComoduleTuple.valueModule a M`, with `valueProj`;
* `DerivedGeometry.ComoduleTuple.exists_valueMap`: the map at `a` of a map of complexes.
-/

universe u

open CategoryTheory Opposite Simplicial InfinityCat DerivedGeometry.Koszul
  DerivedGeometry.ComoduleComplex

noncomputable section

namespace DerivedGeometry.ComoduleTuple

open TrivialTorsors

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  (a : TrivialTorsors k H) {M N : ComoduleComplex k H}

/-- The semifree algebra of a trivial torsor. -/
abbrev valueAlgebra : {R : CommDGAlgCat.{u} k // IsSemifree R} :=
  (resolutions k H).obj a

/-- The semifree module of a complex at a trivial torsor. -/
abbrev valueModule (M : ComoduleComplex k H) : SemifreeModule (valueAlgebra a).1.obj :=
  ModuleTuple.replacementModule
    (ModuleTuple.restrictObj (resolutionProjNat k) (extensionObj a (single M))) (0 : Fin 1)

/-- The map from the semifree module to the extension of scalars. -/
abbrev valueProj (M : ComoduleComplex k H) :
    (valueModule a M).toDGModule ⟶
      (M.extension a.base).restrictScalars (resolutionProj (CommDGAlgCat.ofAlgebra k a.base)).hom :=
  ModuleTuple.replacementComponent (resolutionProjNat k) (extensionObj a (single M)) (0 : Fin 1)

/-- The map from the semifree module is a quasi-isomorphism. -/
theorem quasiIsomorphisms_valueProj (M : ComoduleComplex k H) :
    DGModule.quasiIsomorphisms (valueAlgebra a).1.obj (valueProj a M) :=
  ModuleTuple.quasiIsomorphisms_replacementComponent (resolutionProjNat k)
    (extensionObj a (single M)) (0 : Fin 1)

omit [CharZero k] in
/-- A map of complexes over the point keeps the position. -/
theorem indexHom_point (φ : point M ⟶ point N) : φ.1.1.indexHom = 𝟙 (FinPtd.of.{u} 1) :=
  funext fun c => (indexHom_pos φ c).trans
    (congrArg some (Subsingleton.elim (α := Fin 1) (pos (point N)) c))

omit [CharZero k] in
/-- A map of complexes over the point is a map of complexes of vector spaces. -/
theorem exists_pointMap (φ : point M ⟶ point N) :
    ∃ f : M.toDGModule ⟶ N.toDGModule,
      ∀ x, (φ.1.1.maps (0 : Fin 1)).toFun x = f.toLinearMap (x (0 : Fin 1)).val := by
  have hI := indexHom_point φ
  obtain ⟨⟨⟨α, ι, maps⟩, hφ⟩, _⟩ := φ
  obtain rfl : α = 𝟙 (groundAlgebra k) := groundAlgebra_hom_ext _ _
  obtain rfl : ι = 𝟙 (FinPtd.of.{u} 1) := hI
  exact MultilinearMap.exists_hom_eq (maps (0 : Fin 1)) (ModuleTuple.fibre_id _)

-- The objects of the resolved base change are unfolded through the replacements.
set_option maxHeartbeats 400000 in
/-- At a trivial torsor a map of complexes gives a map of the semifree modules over the extended
map. -/
theorem exists_valueMap (φ : point M ⟶ point N) {f : M.toDGModule ⟶ N.toDGModule}
    (hf : ∀ x, (φ.1.1.maps (0 : Fin 1)).toFun x = f.toLinearMap (x (0 : Fin 1)).val) :
    ∃ g : (valueModule a M).toDGModule ⟶ (valueModule a N).toDGModule,
      (resolvedBaseChange k H).map (Prod.mkHom (𝟙 a) φ.1) = SemifreeTuples.oneHom g ∧
        ∀ x, (valueProj a N).toLinearMap (g.toLinearMap x) =
          (extendHom a.base f).toLinearMap ((valueProj a M).toLinearMap x) := by
  classical
  let F : @Quiver.Hom (SemifreeTuples k) _ (oneTuple (valueAlgebra a) (valueModule a M))
      (oneTuple (valueAlgebra a) (valueModule a N)) :=
    (resolvedBaseChange k H).map (Prod.mkHom (𝟙 a) φ.1)
  obtain ⟨g, hg⟩ := SemifreeTuples.exists_eq_oneHom F
    ((congrArg resolutionMap (show CommDGAlgCat.ofAlgebraMap (𝟙 a : a ⟶ a).base.hom =
        𝟙 (CommDGAlgCat.ofAlgebra k a.base) from rfl)).trans (resolutionMap_id _))
    (indexHom_point φ)
  refine ⟨g, hg, ?_⟩
  let μ := (extensionMap (𝟙 a) φ.1).maps (0 : Fin 1)
  obtain ⟨T, hT⟩ : ∃ T : M.extension a.base ⟶ (N.extension a.base).restrictScalars
      (CommDGAlgCat.ofAlgebraMap (𝟙 a : a ⟶ a).base.hom).hom,
      ∀ y, μ.toFun y = T.toLinearMap (y (0 : Fin 1)).val :=
    MultilinearMap.exists_semilinear μ (a := (0 : Fin 1)) (fibre_pos φ)
  have hT' : ∀ x, T.toLinearMap x = (extendHom a.base f).toLinearMap x := by
    let L : ((Σ n, M.IndexIn n) →₀ a.base) →ₗ[a.base] ((Σ n, N.IndexIn n) →₀ a.base) :=
      T.toLinearMap
    refine eq_of_adaptedBasis a.base (F := L) (G := (extendHom a.base f).toLinearMap) fun i => ?_
    let z : Fin 1 → M.toDGModule.Homog := fun _ => ⟨i.1, M.adaptedBasis i, M.adaptedBasis_mem i⟩
    refine (hT (extensionTuple a.base z)).symm.trans ?_
    refine (twistMap_apply (𝟙 a : a ⟶ a).base (pointHom (𝟙 a)) (φ.1.1.maps (0 : Fin 1))
      z).trans ?_
    refine (twist_counit N _).trans ?_
    exact (congrArg (N.toExtension a.base) (hf z)).trans
      (extendHom_toExtension a.base f (M.adaptedBasis i)).symm
  intro x
  induction x using DGModule.induction_on (M := (valueModule a M).toDGModule) with
  | h₀ =>
    exact (congrArg (valueProj a N).toLinearMap (map_zero g.toLinearMap)).trans
      ((map_zero (valueProj a N).toLinearMap).trans ((congrArg (extendHom a.base f).toLinearMap
        (map_zero (valueProj a M).toLinearMap)).trans (map_zero (extendHom a.base f).toLinearMap)).symm)
  | hadd u v hu hv =>
    exact (congrArg (valueProj a N).toLinearMap (map_add g.toLinearMap u v)).trans
      ((map_add (valueProj a N).toLinearMap _ _).trans ((congrArg₂ (· + ·) hu hv).trans
        ((congrArg (extendHom a.base f).toLinearMap
          (map_add (valueProj a M).toLinearMap u v)).trans
            (map_add (extendHom a.base f).toLinearMap _ _)).symm))
  | hmem n u hu =>
    let z : Fin 1 → (valueModule a M).toDGModule.Homog := fun _ => ⟨n, u, hu⟩
    have h₁ : (F.hom.maps (0 : Fin 1)).toFun z = g.toLinearMap u := by
      rw [hg]
      rfl
    refine (congrArg (valueProj a N).toLinearMap h₁).symm.trans ?_
    refine (ModuleTuple.replacementComponent_map (resolutionProjNat k)
      (extensionMap (𝟙 a) φ.1) (0 : Fin 1) z).trans ((hT _).trans ?_)
    exact hT' ((valueProj a M).toLinearMap u)

end DerivedGeometry.ComoduleTuple
