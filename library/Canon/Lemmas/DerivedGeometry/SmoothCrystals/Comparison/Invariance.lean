import Canon.Lemmas.DerivedGeometry.DGModule.BaseChangeSwap
import Canon.Lemmas.DerivedGeometry.DGModule.DegreeBaseChange
import Canon.Lemmas.DerivedGeometry.DGModule.PairEdges
import Canon.Lemmas.DerivedGeometry.DGModule.SurjectiveBaseChange
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Comparison.BaseChange
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Comparison.FibreMaps
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Comparison.Functor

/-!
# CoCartesian edges and quasi-isomorphisms under the comparison

When the models map to the algebras of the points by surjections with acyclic kernels, a map of
points with a quasi-isomorphism of K-projective complexes of modules over the operators goes to a
coCartesian edge of the family of modules, and over the identity of a point to an invertible one.

## Main definitions and results

* `DerivedGeometry.SmoothCrystals.PointModels.IsResolved`;
* `DerivedGeometry.SmoothCrystals.PointModels.isCoCartesianEdge_comparison`;
* `DerivedGeometry.SmoothCrystals.PointModels.isInvertibleEdge_comparison`.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial InfinityCat

namespace DerivedGeometry.SemifreePair

variable {k : Type u} [CommRing k] [Algebra ℚ k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  {M N : SemifreeModule R.1.obj}

/-- A map over the identity whose extension to the base change is a quasi-isomorphism gives an
invertible edge. -/
theorem isInvertibleEdge_edge_of_eq_id (f : (⟨R, M⟩ : SemifreePair k) ⟶ ⟨R, N⟩)
    (hid : DGModuleOver.Hom.algHom f = 𝟙 R.1.obj)
    (hf : DGModule.quasiIsomorphisms R.1.obj
      (DGModule.baseChangeLift (DGModuleOver.Hom.algHom f) (DGModuleOver.Hom.map f))) :
    (moduleFamily k).IsInvertibleEdge (edge f) := by
  obtain ⟨φ, m⟩ := f
  change φ = 𝟙 R.1.obj at hid
  subst hid
  let g : M.toDGModule ⟶ N.toDGModule :=
    { toLinearMap :=
        { toFun := fun x => m.toLinearMap x
          map_add' := m.toLinearMap.map_add
          map_smul' := fun a x => m.toLinearMap.map_smul a x }
      map_mem := fun h => m.map_mem h
      map_d := m.map_d }
  rw [show (⟨𝟙 R.1.obj, m⟩ : (⟨R, M⟩ : SemifreePair k) ⟶ ⟨R, N⟩) = ofHom g from
    DGModuleOver.hom_ext rfl fun _ => rfl]
  exact isInvertibleEdge_edge_ofHom
    (DGModule.quasiIsomorphisms_of_baseChangeLift_id (g := g) (f := m) (fun _ => rfl) hf)

end DerivedGeometry.SemifreePair

namespace DerivedGeometry.SmoothCrystals

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]

namespace PointModels

/-- The models map to the algebras of the points by surjections with acyclic kernels. -/
structure IsResolved (Q : PointModels k R) : Prop where
  surjective : ∀ (z : ClassicalPoint k R) (n : ℤ)
    (b : (CommDGAlgCat.ofAlgebra k z.alg).obj.carrier),
    b ∈ (CommDGAlgCat.ofAlgebra k z.alg).obj.deg n →
      ∃ a ∈ (Q.alg.obj z).1.obj.deg n, (Q.aug z).toAlgHom a = b
  acyclic_kernel : ∀ (z : ClassicalPoint k R) (m : ℤ) (a : (Q.alg.obj z).1.obj.carrier),
    a ∈ (Q.alg.obj z).1.obj.deg (m - 1) → (Q.aug z).toAlgHom a = 0 →
      (Q.alg.obj z).1.obj.d a = 0 →
      ∃ c ∈ (Q.alg.obj z).1.obj.deg m, (Q.aug z).toAlgHom c = 0 ∧ (Q.alg.obj z).1.obj.d c = a

variable [Algebra.FiniteType k R] [∀ n, Module.Finite R (PrincipalParts k R n)]
  [∀ n, Module.Projective R (PrincipalParts k R n)] (Q : PointModels k R)
  {p q : ClassicalPoint k R × CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ}
  (f : p ⟶ q)

/-- The map of the resolutions of the crystal. -/
abbrev resolvedMap :
    (DGModulePair.resolution k).obj (Q.crystal.obj p) ⟶
      (DGModulePair.resolution k).obj (Q.crystal.obj q) :=
  (DGModulePair.resolution k).map (Q.crystal.map f)

omit Q in
/-- A map of fibres is the map along the map of points followed by that of the complexes. -/
theorem fibreMap_eq {z w : ClassicalPoint k R} (g : z ⟶ w)
    {L L' : CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ} (u : L ⟶ L') (n : ℤ)
    (x : (fibreComplex z L).X n) :
    fibreMap g u n x = ((fibreComplexMap w u).f n).hom (fibreMap g (𝟙 L) n x) := by
  refine Eq.trans ?_ (fibreMap_id_eq w u n _)
  refine Eq.trans ?_ (fibreHom_comp g (𝟙 w) ((𝟙 L : L ⟶ L).f n) (u.f n) x)
  rw [Category.comp_id, HomologicalComplex.id_f, Category.id_comp]
  rfl

omit Q in
/-- The same on the sums. -/
theorem sumMap_fibreMap_eq {z w : ClassicalPoint k R} (g : z ⟶ w)
    {L L' : CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ} (u : L ⟶ L')
    (x : DirectSum ℤ fun n : ℤ => (fibreComplex z L).X (-n)) :
    DGModule.sumMap g.toAlgHom (fibreMap g u) x =
      (DGModule.ofComplexMap k (fibreComplexMap w u)).toLinearMap
        (DGModule.sumMap g.toAlgHom (fibreMap g (𝟙 L)) x) :=
  (DGModule.sumMap_sumMap g.toAlgHom (fibreMap g (𝟙 L)) (AlgHom.id k w.alg)
    (fun n => ((fibreComplexMap w u).f n).hom) g.toAlgHom (fibreMap g u)
    (fibreMap_eq g u) x).trans (DGModule.ofComplexMap_apply _ _).symm

/-- The values of the maps of resolutions lie over those of the crystal. -/
theorem totalMap_resolvedMap (x : ((DGModulePair.resolution k).obj
      (Q.crystal.obj p)).module.toDGModule.carrier) :
    (DGModule.Resolution.totalMap (Q.crystalObj q).module).toLinearMap
        (DGModuleOver.Hom.apply (Q.resolvedMap f) x) =
      DGModuleOver.Hom.apply (Q.crystalMap f)
        ((DGModule.Resolution.totalMap (Q.crystalObj p).module).toLinearMap x) :=
  congrArg (fun h : ((DGModuleOver.resolution k).obj (Q.crystalObj p).toDGModuleOver).toDGModuleOver ⟶
    (Q.crystalObj q).toDGModuleOver => DGModuleOver.Hom.apply h x)
      (DGModuleOver.resolutionMap_naturality (Q.crystalMap f))

omit Q in
/-- Along a map of points, the base change of a semifree resolution of the fibre of a K-projective
complex resolves the next fibre, and so that of a quasi-isomorphic complex. -/
theorem quasiIsomorphisms_baseChangeLift_fibre {z w : ClassicalPoint k R} (g : z ⟶ w)
    {L L' : CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ} [L.IsKProjective]
    (u : L ⟶ L') [QuasiIso (fibreComplexMap w u)]
    {P : SemifreeModule (CommDGAlgCat.ofAlgebra k z.alg).obj}
    {ρ : P.toDGModule ⟶ DGModule.ofComplex k (fibreComplex z L)}
    (hρ : DGModule.quasiIsomorphisms _ ρ) :
    DGModule.quasiIsomorphisms (CommDGAlgCat.ofAlgebra k w.alg).obj
      (DGModule.baseChangeLift (DGModule.degreeZeroHom g.toAlgHom)
        (ρ ≫ DGModuleOver.Hom.map
          (DGModule.ofComplexHom g.toAlgHom (fibreMap g u) (fibreMap_d g u)))) := by
  have : (fibreComplex z L).IsKProjective := isKProjective_fibreComplex z L
  let ψ := DGModule.degreeZeroHom (k := k) g.toAlgHom
  let f₁ : P.toDGModule ⟶ (DGModule.ofComplex k (fibreComplex w L)).restrictScalars ψ :=
    ρ ≫ DGModuleOver.Hom.map
      (DGModule.ofComplexHom g.toAlgHom (fibreMap g (𝟙 L)) (fibreMap_d g (𝟙 L)))
  have hl : DGModule.quasiIsomorphisms (CommDGAlgCat.ofAlgebra k w.alg).obj
      (DGModule.baseChangeLift ψ f₁) :=
    DGModule.quasiIsomorphisms_baseChangeLift_of_isKProjective g.toAlgHom hρ
      (fibreMap g (𝟙 L)) (fibreMap_d g (𝟙 L)) (bijective_extendLift_fibreMap g L) (fun _ => rfl)
  have e : DGModule.baseChangeLift ψ f₁ ≫ DGModule.ofComplexMap k (fibreComplexMap w u) =
      DGModule.baseChangeLift ψ (ρ ≫ DGModuleOver.Hom.map
        (DGModule.ofComplexHom g.toAlgHom (fibreMap g u) (fibreMap_d g u))) :=
    (P.baseChange ψ).hom_ext fun i =>
      ((congrArg (DGModule.ofComplexMap k (fibreComplexMap w u)).toLinearMap
        (DGModule.baseChangeLift_gen ψ f₁ i)).trans
          (sumMap_fibreMap_eq g u (ρ.toLinearMap (P.gen i).val)).symm).trans
        (DGModule.baseChangeLift_gen ψ (ρ ≫ DGModuleOver.Hom.map
          (DGModule.ofComplexHom g.toAlgHom (fibreMap g u) (fibreMap_d g u))) i).symm
  exact e ▸ (DGModule.quasiIsomorphisms _).comp_mem _ _ hl
    (DGModule.quasiIsomorphisms_ofComplexMap _)

variable {Q}

/-- Along a map of points and a quasi-isomorphism of fibres the extension of the map of
resolutions to the base change is a quasi-isomorphism. -/
theorem quasiIsomorphisms_resolvedMap (hQ : Q.IsResolved) [p.2.IsKProjective]
    [QuasiIso (fibreComplexMap q.1 f.2)] :
    DGModule.quasiIsomorphisms (Q.alg.obj q.1).1.obj
      (DGModule.baseChangeLift (DGModuleOver.Hom.algHom (Q.resolvedMap f))
        (DGModuleOver.Hom.map (Q.resolvedMap f))) :=
  DGModule.quasiIsomorphisms_baseChangeLift_of_swap (Q.aug_natural f.1).symm
    (DGModule.isAcyclicSurjection_toBaseChangeHom_of_kernel (Q.aug q.1) (hQ.surjective q.1)
      (hQ.acyclic_kernel q.1) _).quasiIsomorphisms
    (DGModuleOver.Hom.map (Q.resolvedMap f))
    (DGModule.Resolution.totalMap (Q.crystalObj p).module)
    (ρ' := DGModule.Resolution.totalMap (Q.crystalObj q).module)
    (DGModule.Resolution.isAcyclicSurjection_totalMap _).quasiIsomorphisms
    (DGModuleOver.Hom.map (DGModule.ofComplexHom f.1.toAlgHom (fibreMap f.1 f.2)
      (fibreMap_d f.1 f.2)))
    (Q.totalMap_resolvedMap f)
    (quasiIsomorphisms_baseChangeLift_fibre f.1 f.2
      (DGModule.quasiIsomorphisms_baseChangeLift_of_kernel (Q.aug p.1) (hQ.surjective p.1)
        (hQ.acyclic_kernel p.1)
        (DGModule.Resolution.isAcyclicSurjection_totalMap _).quasiIsomorphisms))

variable [Algebra ℚ k]

/-- The comparison sends a map of points with a quasi-isomorphism of K-projective complexes to a
coCartesian edge. -/
theorem isCoCartesianEdge_comparison (hQ : Q.IsResolved) [p.2.IsKProjective]
    [q.2.IsKProjective] [QuasiIso f.2] :
    IsCoCartesianEdge (moduleFamilyToAlgebra k)
      (Q.comparison.app (op ⦋1⦌) (ComposableArrows.mk₁ f)) := by
  have := quasiIso_fibreComplexMap q.1 f.2
  have e : Q.comparison.app (op ⦋1⦌) (ComposableArrows.mk₁ f) =
      SemifreePair.edge (Q.resolvedMap f) :=
    congrArg ((CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌))
      (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)
  rw [e]
  exact SemifreePair.isCoCartesianEdge_edge _ (quasiIsomorphisms_resolvedMap f hQ)

/-- The comparison sends a map of points with a quasi-isomorphism of K-projective complexes to a
coCartesian edge over semifree algebras times pointed finite sets. -/
theorem isCoCartesianEdge_comparison_proj (hQ : Q.IsResolved) [p.2.IsKProjective]
    [q.2.IsKProjective] [QuasiIso f.2] :
    IsCoCartesianEdge (moduleFamilyProj k)
      (Q.comparison.app (op ⦋1⦌) (ComposableArrows.mk₁ f)) := by
  have := quasiIso_fibreComplexMap q.1 f.2
  have e : Q.comparison.app (op ⦋1⦌) (ComposableArrows.mk₁ f) =
      SemifreePair.edge (Q.resolvedMap f) :=
    congrArg ((CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌))
      (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)
  rw [e]
  exact SemifreePair.isCoCartesianEdge_edge_proj _ (quasiIsomorphisms_resolvedMap f hQ)

/-- The comparison sends a quasi-isomorphism of K-projective complexes at one point to an
invertible edge. -/
theorem isInvertibleEdge_comparison (hQ : Q.IsResolved) (z : ClassicalPoint k R)
    {L L' : CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ} [L.IsKProjective]
    [L'.IsKProjective] (u : L ⟶ L') [QuasiIso u] :
    (moduleFamily k).IsInvertibleEdge (Q.comparison.app (op ⦋1⦌)
      (ComposableArrows.mk₁ (Prod.mkHom (𝟙 z) u))) := by
  have := quasiIso_fibreComplexMap z u
  let f : ((z, L) : ClassicalPoint k R × _) ⟶ (z, L') := Prod.mkHom (𝟙 z) u
  have : QuasiIso (fibreComplexMap ((z, L') : ClassicalPoint k R × _).1 f.2) := this
  have : CochainComplex.IsKProjective ((z, L) : ClassicalPoint k R × _).2 := ‹L.IsKProjective›
  have e : Q.comparison.app (op ⦋1⦌) (ComposableArrows.mk₁ f) =
      SemifreePair.edge (Q.resolvedMap f) :=
    congrArg ((CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌))
      (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)
  rw [e]
  exact SemifreePair.isInvertibleEdge_edge_of_eq_id _
    (congrArg (fun φ : Q.alg.obj z ⟶ Q.alg.obj z => φ.hom.hom) (Q.alg.map_id z))
    (quasiIsomorphisms_resolvedMap f hQ)

end PointModels

end DerivedGeometry.SmoothCrystals
