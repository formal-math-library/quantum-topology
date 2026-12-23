import Canon.Lemmas.DerivedGeometry.BaseChange.ResolvedPushout
import Canon.Lemmas.DerivedGeometry.SmoothDescent.HeartFamilyEdges
import Canon.Lemmas.DerivedGeometry.SmoothDescent.ProductModulesExtension
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.DiscreteModuleDiagram

/-!
# The semifree resolutions of a diagram of algebras

The resolutions of the algebras of a diagram form a diagram of semifree algebras whose homology in
degree zero is the given one.  Indices whose algebras are fields are flat roots of it, if every
index has an arrow from one of them.

## Main definitions and results

* `DerivedGeometry.resolutionDiagram r`: the diagram of resolutions, with its rings
  `resolutionDiagramRings`;
* `DerivedGeometry.resolutionModels r`: the resolutions over the algebras;
* `DerivedGeometry.flatRoots_resolutionDiagram`: flat roots.
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- The resolution of an algebra in degree zero is a quasi-isomorphism. -/
theorem isHomologyBijective_resolvedAlgebrasProj (R : CommAlgCat.{u} k) :
    IsHomologyBijective ((resolvedAlgebrasProj k).app R) :=
  isHomologyBijective_resolutionProj_of_exact fun m hm x hx _ =>
    ⟨0, by rw [map_zero, CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg (k := k) hm.ne hx]⟩

/-- The map of homology in degree zero of a resolved map is the map. -/
theorem resolvedZeroProj_zeroHomologyMap {A B : CommAlgCat.{u} k} (f : A ⟶ B)
    (c : (resolvedObj k A).1.zeroHomology) :
    resolvedZeroProj B (CommDGAlgCat.zeroHomologyMap (A := (resolvedObj k A).1)
      (B := (resolvedObj k B).1) (resolutionMap ((degreeZeroAlgebras k).map f)) c) =
        f.hom (resolvedZeroProj A c) := by
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective c
  exact congrArg (fun φ : (resolvedObj k A).1 ⟶ _ => φ.hom.toAlgHom z.1)
    (resolutionMap_proj ((degreeZeroAlgebras k).map f))

variable {I : Type (u + 1)} [SmallCategory I] (r : I ⥤ CommAlgCat.{u} k)

/-- The semifree resolutions of a diagram of algebras. -/
abbrev resolutionDiagram : nerve I ⟶ DGAlgebra k :=
  CoherentNerve.nerveToCoherent (r ⋙ resolvedSemifree k)

/-- The edges of the resolutions are those of the resolved maps. -/
theorem algebraEdge_resolutionMap {a b : I} (θ : a ⟶ b) :
    (algebraEdge (R := resolvedObj k (r.obj a)) (S := resolvedObj k (r.obj b))
      (resolutionMap ((degreeZeroAlgebras k).map (r.map θ)))).edge =
        (resolutionDiagram r).app (op ⦋1⦌) (ComposableArrows.mk₁ θ) :=
  congrArg (fun y : ComposableArrows (semifreeAlgebras k).Obj 1 =>
    CoherentNerve.ofOrderFunctor (CoherentNerve.down.{u} 1 ⋙ y))
      (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)

/-- The homology in degree zero of the resolutions is the diagram. -/
def resolutionDiagramRings : DiagramRings (resolutionDiagram r) r where
  iso a := CommAlgCat.isoMk (AlgEquiv.ofBijective (resolvedZeroProj (r.obj a))
    (bijective_resolvedZeroProj (r.obj a))).symm
  natural {a b} θ φ hφ := by
    obtain rfl : φ = resolutionMap ((degreeZeroAlgebras k).map (r.map θ)) :=
      eq_of_algebraEdge_eq (hφ.trans (algebraEdge_resolutionMap r θ).symm)
    let e : ∀ a, _ ≃ₐ[k] r.obj a := fun a => AlgEquiv.ofBijective (resolvedZeroProj (r.obj a))
      (bijective_resolvedZeroProj (r.obj a))
    refine CommAlgCat.hom_ext (AlgHom.ext fun x => (e b).injective ?_)
    refine ((e b).apply_symm_apply _).trans ?_
    exact (congrArg (r.map θ).hom ((e a).apply_symm_apply x).symm).trans
      (resolvedZeroProj_zeroHomologyMap (r.map θ) ((e a).symm x)).symm

/-- The resolutions of a diagram of algebras, over the algebras. -/
abbrev resolutionModels :
    (r ⋙ degreeZeroAlgebras k ⋙ semifreeResolutionMaps k) ⋙ inducedFunctor _ ⟶
      r ⋙ degreeZeroAlgebras k :=
  Functor.whiskerLeft r (resolvedAlgebrasProj k)

variable {r}

/-- On an indexed module the resolutions are read as the algebras of the diagram. -/
theorem modelRingHom_resolutionDiagramRings (x : IndexedModule r)
    (h : (IndexedModule.resolved (resolutionModels r) x).alg =
      algebraOf ((resolutionDiagram r).app _ (nerveEquiv.symm x.base))) (c : r.obj x.base) :
    IndexedModule.modelRingHom (resolutionModels r) x
      (((resolutionDiagramRings r).isoAt h).hom.hom c) = x.iso.hom.hom c := by
  have hz : ∀ z, IndexedModule.modelRingHom (resolutionModels r) x z =
      x.iso.hom.hom (resolvedZeroProj (r.obj x.base) z) := fun z => by
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
    rfl
  refine (congrArg (fun φ => IndexedModule.modelRingHom (resolutionModels r) x (φ.hom c))
    (Category.comp_id ((resolutionDiagramRings r).iso x.base).hom)).trans ((hz _).trans ?_)
  exact congrArg x.iso.hom.hom ((AlgEquiv.ofBijective (resolvedZeroProj (r.obj x.base))
    (bijective_resolvedZeroProj (r.obj x.base))).apply_symm_apply c)

/-- **Indices whose algebras are fields are flat roots** of the resolutions. -/
theorem flatRoots_resolutionDiagram {A : Set I} (h : ∀ a, ∃ a₀ ∈ A, Nonempty (a₀ ⟶ a))
    (hA : ∀ a ∈ A, IsField (r.obj a)) : FlatRoots (resolutionDiagram r) A where
  exists_arrow := h
  isFlatMap {a b} θ R S φ ha hφ := by
    have e := hφ.trans (algebraEdge_resolutionMap r θ).symm
    obtain rfl : R = resolvedObj k (r.obj a) := eq_of_algebraVertex_eq
      ((algebraEdge φ).src_eq.symm.trans ((congrArg _ e).trans (algebraEdge _).src_eq))
    obtain rfl : S = resolvedObj k (r.obj b) := eq_of_algebraVertex_eq
      ((algebraEdge φ).tgt_eq.symm.trans ((congrArg _ e).trans (algebraEdge _).tgt_eq))
    obtain rfl := eq_of_algebraEdge_eq e
    let := (hA a ha).toField
    exact isFlatMap_resolvedObj (r.map θ) (by
      algebraize [(r.map θ).hom.toRingHom]
      exact (inferInstance : Module.Flat (r.obj a) (r.obj b)))

end DerivedGeometry
