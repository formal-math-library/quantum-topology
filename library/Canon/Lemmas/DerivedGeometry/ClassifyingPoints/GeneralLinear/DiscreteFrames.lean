import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.GeneralLinear.MatrixArrows
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.GeneralLinear.ResolvedMaps
import Canon.Lemmas.InfinityCat.CoherentNerveDiscrete

/-!
# Free modules over resolutions of ordinary algebras

The free modules of rank `ι` over the resolutions of ordinary algebras form a simplicial category
with homotopy discrete mapping objects: its components are the maps of algebras with matrices.

## Main definitions and results

* `DerivedGeometry.resolvedFrames k ι`: the simplicial category.
* `DerivedGeometry.Frame.resolvedMatrices k ι`: the functor to algebras with matrices, with
  `isConstantOnEdges_resolvedMatrices`.
* `DerivedGeometry.Frame.exists_resolved_hom`, `exists_resolved_edge`,
  `exists_resolved_sphere_filling`: the mapping objects are homotopy discrete.
* `DerivedGeometry.Frame.rlp_monomorphisms_toResolvedArrows`: the trivial fibration onto the nerve.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory SSet InfinityCat
open CoherentNerve (sComp constSimplex)

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k] {ι : Type u}

variable (k ι) in
/-- The free modules of rank `ι` over the resolutions of ordinary algebras. -/
def resolvedFrames :
    SimplicialSubcategory (SimplicialObject (ModuleTuple.{u} k)) (CommAlgCat.{u} k) where
  obj C := (frameTuple ι (resolvedObj k C)).forms
  hom C D := frameMaps ι (resolvedObj k C) (resolvedObj k D)
  id_mem C := (frameModules k ι).id_mem (resolvedObj k C)
  comp_mem {C D E} _ _ _ ha hb :=
    (frameModules k ι).comp_mem (x := resolvedObj k C) (y := resolvedObj k D)
      (z := resolvedObj k E) ha hb

/-- Two maps into a resolution with one map to the algebra have one map on homology. -/
theorem map_eq_of_pointToAlgebra_eq {X : (semifreeAlgebras k).Obj} {C : CommAlgCat.{u} k}
    (φ φ' : (sHom X (resolvedObj k C)) _⦋0⦌)
    (e : pointToAlgebra X (mapsUnderFormsEquiv X.1 _ (op ⦋0⦌) φ) =
      pointToAlgebra X (mapsUnderFormsEquiv X.1 _ (op ⦋0⦌) φ')) :
    (semifreeZeroHomology k).map ((homEquiv' X _).symm φ) =
      (semifreeZeroHomology k).map ((homEquiv' X _).symm φ') := by
  refine CommAlgCat.hom_ext (CommDGAlgCat.zeroHomology_hom_ext fun w => ?_)
  obtain ⟨v, rfl⟩ : ∃ v : CommDGAlgCat.zeroCycles X.1,
      CommDGAlgCat.zeroCyclesMap (constants X.1 (op ⦋0⦌)) v = w :=
    ⟨CommDGAlgCat.zeroCyclesMap (pointValue X.1) w, Subtype.ext (congrArg
      (fun f : (tensorForms X.1).obj (op ⦋0⦌) ⟶ _ => f.hom.toAlgHom w.1)
      (pointValue_comp_constants X.1))⟩
  refine (bijective_resolvedZeroClass C).1 ((resolvedZeroClass_map X φ v).trans
    (Eq.trans ?_ (resolvedZeroClass_map X φ' v).symm))
  rw [e]

namespace Frame

variable (ι) in
/-- A semifree algebra, as the object of its free module. -/
abbrev frameObj (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) : (frameModules k ι).Obj := R

instance kanComplex_sHom_resolved (C D : (resolvedFrames k ι).Obj) :
    SSet.KanComplex (sHom C D) :=
  kanComplex_sHom (k := k) (ι := ι) (resolvedObj k C) (resolvedObj k D)

variable [Fintype ι] [DecidableEq ι]

variable (k ι) in
/-- The free modules over resolutions among all free modules. -/
def resolvedInclusion :
    EnrichedFunctor SSet.{u} (resolvedFrames k ι).Obj (frameModules k ι).Obj where
  obj C := resolvedObj k C
  map C D := 𝟙 _
  map_id _ := rfl
  map_comp _ _ _ := rfl

variable (k ι) in
/-- Homology in degree zero of free modules over resolutions. -/
def resolvedMatrices : (resolvedFrames k ι).Obj ⥤ MatrixAlgebra k ι :=
  CoherentNerve.underlying (resolvedInclusion k ι) ⋙ zeroHomology k ι

/-- Its value at a map is that of the map of free modules. -/
theorem resolvedMatrices_map {C D : (resolvedFrames k ι).Obj}
    (φ : (sHom C D) _⦋0⦌) :
    (resolvedMatrices k ι).map ((homEquiv' C D).symm φ) =
      (zeroHomology k ι).map
        ((homEquiv' (frameObj ι (resolvedObj k C)) (frameObj ι (resolvedObj k D))).symm
          φ) := by
  refine congrArg (zeroHomology k ι).map ?_
  rw [CoherentNerve.underlying_map, Equiv.apply_symm_apply]
  rfl

/-- It is constant on edges. -/
theorem isConstantOnEdges_resolvedMatrices :
    CoherentNerve.IsConstantOnEdges (resolvedMatrices k ι) := fun C D e =>
  (resolvedMatrices_map _).trans ((isConstantOnEdges_zeroHomology (k := k) (ι := ι)
    (X := resolvedObj k C) (Y := resolvedObj k D) e).trans (resolvedMatrices_map _).symm)

omit [Algebra ℚ k] in
/-- The map of algebras of a vertex, from its algebra part. -/
theorem algebraClass_symm {R S : (frameModules k ι).Obj} (F : (sHom R S) _⦋0⦌) :
    algebraClass ((homEquiv' R S).symm F) = (semifreeZeroHomology k).map
      ((homEquiv' (show (semifreeAlgebras k).Obj from R) S).symm
        ⟨(algebraPart (frameTuple ι R) (frameTuple ι S)).app (op ⦋0⦌) F.1, F.2.1⟩) := by
  rw [algebraClass_eq, Equiv.apply_symm_apply]
  exact (semifreeZeroHomology_map_vertex (R := R) (S := S)
    ⟨(algebraPart (frameTuple ι R) (frameTuple ι S)).app (op ⦋0⦌) F.1, F.2.1⟩).symm

/-- **Every map of algebras with a matrix is that of a map of free modules.** -/
theorem exists_resolved_hom (C D : (resolvedFrames k ι).Obj) :
    Function.Surjective ((resolvedMatrices k ι).map : (C ⟶ D) → _) := fun g => by
  obtain ⟨f₀, hf₀⟩ := exists_hom_resolvedObj (resolvedObj k C) (C := D) g.base
  choose M hM using fun i j => Ideal.Quotient.mk_surjective
    (I := CommDGAlgCat.zeroBoundaries ((tensorForms (resolvedObj k D).1).obj (op ⦋0⦌)))
    (g.entries i j)
  obtain ⟨F, hA, hF⟩ := exists_simplex (ι := ι) (R := resolvedObj k C) (S := resolvedObj k D)
    (homEquiv' _ _ f₀) (Matrix.of M)
  refine ⟨(homEquiv' C D).symm F, (resolvedMatrices_map F).trans (MatrixAlgebra.Hom.ext ?_ ?_)⟩
  · refine (algebraClass_symm F).trans (Eq.trans ?_ hf₀)
    refine congrArg (semifreeZeroHomology k).map ((Equiv.symm_apply_eq _).2 ?_)
    exact Subtype.ext hA
  · show classMatrix _ = _
    refine (congrArg classMatrix (Equiv.apply_symm_apply _ F)).trans ?_
    exact Matrix.ext fun i j => (congrArg (fun N => CommDGAlgCat.toZeroHomology _ (N i j)) hF).trans
      (hM i j)

section Universal

variable {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  (η : (show (frameModules k ι).Obj from R) ⟶ (functor k ι).obj (polynomialObj ι R))

/-- Composition with a morphism after free modules of maps. -/
def universalComp (Z : (semifreeAlgebras k).Obj) :
    sHom (show (semifreeAlgebras k).Obj from polynomialObj ι R) Z ⟶
      sHom (show (frameModules k ι).Obj from R) ((functor k ι).obj Z) where
  app d := ↾fun g => sComp (constSimplex η d) (((functor k ι).map _ Z).app d g)
  naturality d d' θ := by
    ext g
    refine Eq.trans ?_ (CoherentNerve.sComp_map θ _ _).symm
    refine congrArg₂ sComp (CoherentNerve.map_constSimplex η θ).symm ?_
    exact NatTrans.naturality_apply ((functor k ι).map _ Z) θ g

omit [Fintype ι] [DecidableEq ι] in
/-- Composition with a universal morphism is invertible. -/
theorem isIso_universalComp (hη : CoherentNerve.IsUniversalHom (functor k ι) η)
    (Z : (semifreeAlgebras k).Obj) : IsIso (universalComp η Z) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro d
  rw [isIso_iff_bijective]
  exact hη Z d

end Universal

/-- **Maps of free modules over resolutions with one map of algebras with matrix are joined by an
edge.** -/
theorem exists_resolved_edge (C D : (resolvedFrames k ι).Obj) (f f' : C ⟶ D)
    (e : (resolvedMatrices k ι).map f = (resolvedMatrices k ι).map f') :
    ∃ ε : (sHom C D) _⦋1⦌, (sHom C D).δ 1 ε = homEquiv' C D f ∧
      (sHom C D).δ 0 ε = homEquiv' C D f' := by
  let R := resolvedObj k C
  let S := resolvedObj k D
  let P : (semifreeAlgebras k).Obj := polynomialObj ι R
  obtain ⟨η, hM, hA, hη⟩ := exists_isUniversalHom (ι := ι) R
  obtain ⟨g, hg⟩ := (hη S (op ⦋0⦌)).2 (homEquiv' C D f)
  obtain ⟨g', hg'⟩ := (hη S (op ⦋0⦌)).2 (homEquiv' C D f')
  have e' : (zeroHomology k ι).map ((homEquiv' (frameObj ι R) (frameObj ι S)).symm
        (homEquiv' C D f)) =
      (zeroHomology k ι).map ((homEquiv' (frameObj ι R) (frameObj ι S)).symm
        (homEquiv' C D f')) := by
    rw [← resolvedMatrices_map, ← resolvedMatrices_map, Equiv.symm_apply_apply,
      Equiv.symm_apply_apply]
    exact e
  have hb := congrArg MatrixAlgebra.Hom.base e'
  replace hb := (algebraClass_symm _).symm.trans (hb.trans (algebraClass_symm _))
  have hm := congrArg MatrixAlgebra.Hom.entries e'
  replace hm := ((congrArg classMatrix (Equiv.apply_symm_apply _ (homEquiv' C D f))).symm.trans hm).trans
    (congrArg classMatrix (Equiv.apply_symm_apply _ (homEquiv' C D f')))
  have key : ∀ (G : (sHom C D) _⦋0⦌) (u : (sHom P S) _⦋0⦌),
      sComp (constSimplex η (op ⦋0⦌)) (((functor k ι).map P S).app _ u) = G →
      (polynomialCells ι R).incl ≫ pointToAlgebra P (mapsUnderFormsEquiv P.1 S.1 _ u) =
          pointToAlgebra R (algebraMapPart G) ∧
        ∀ i j, (pointToAlgebra P (mapsUnderFormsEquiv P.1 S.1 _ u)).hom.toAlgHom
            ((polynomialCells ι R).gen (i, j)) = (resolvedZeroClass D).hom (classMatrix G i j) := by
    rintro G u rfl
    refine ⟨?_, fun i j => ?_⟩
    · exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ resolvedPointProj D)
        (algebraMapPart_sComp_functor η (op ⦋0⦌) (hA _) u).symm)
    · refine Eq.trans ?_ (resolvedZeroClass_apply D _).symm
      exact congrArg (resolvedPointProj D).hom.toAlgHom
        (simplexMatrix_sComp_functor η (op ⦋0⦌) (hM _) u i j).symm
  obtain ⟨k₁, k₂⟩ := key _ g hg
  obtain ⟨k₁', k₂'⟩ := key _ g' hg'
  have hu : pointToAlgebra P (mapsUnderFormsEquiv P.1 S.1 _ g) =
      pointToAlgebra P (mapsUnderFormsEquiv P.1 S.1 _ g') := by
    refine CellExtension.hom_ext (E := polynomialCells ι R) ?_ fun ij => ?_
    · refine k₁.trans (Eq.trans ?_ k₁'.symm)
      refine hom_degreeZero_ext R fun z => ?_
      refine (resolvedZeroClass_map R _ z).symm.trans (Eq.trans ?_ (resolvedZeroClass_map R _ z))
      exact congrArg (fun m : (semifreeZeroHomology k).obj R ⟶ (semifreeZeroHomology k).obj S =>
        (resolvedZeroClass D).hom (m.hom (CommDGAlgCat.toZeroHomology _
          (CommDGAlgCat.zeroCyclesMap (constants R.1 (op ⦋0⦌)) z)))) hb
    · obtain ⟨i, j⟩ := ij
      exact (k₂ i j).trans ((congrArg (fun N => (resolvedZeroClass D).hom (N i j)) hm).trans
        (k₂' i j).symm)
  obtain ⟨ε, h₁, h₀⟩ := exists_edge_resolvedObj P ((homEquiv' P S).symm g)
    ((homEquiv' P S).symm g') (map_eq_of_pointToAlgebra_eq g g' hu)
  rw [Equiv.apply_symm_apply] at h₁ h₀
  refine ⟨(universalComp η S).app _ ε, ?_, ?_⟩
  · exact (SSet.δ_naturality_apply (universalComp η S) 1 ε).symm.trans
      ((congrArg ((universalComp η S).app _) h₁).trans hg)
  · exact (SSet.δ_naturality_apply (universalComp η S) 0 ε).symm.trans
      ((congrArg ((universalComp η S).app _) h₀).trans hg')

/-- **The spheres of positive dimension fill.** -/
theorem exists_resolved_sphere_filling (C D : (resolvedFrames k ι).Obj) (n : ℕ)
    (β : (∂Δ[n + 2] : SSet.{u}) ⟶ sHom C D) :
    ∃ σ : Δ[n + 2] ⟶ sHom C D, ∂Δ[n + 2].ι ≫ σ = β := by
  obtain ⟨η, -, -, hη⟩ := exists_isUniversalHom (ι := ι) (resolvedObj k C)
  obtain ⟨v, -, hv⟩ := (isIso_universalComp η hη (resolvedObj k D)).out
  let β' : (∂Δ[n + 2] : SSet.{u}) ⟶
      sHom (frameObj ι (resolvedObj k C)) ((functor k ι).obj (resolvedObj k D)) := β
  obtain ⟨σ, hσ⟩ := exists_sphere_filling_resolvedObj (polynomialObj ι (resolvedObj k C)) (C := D)
    n (β' ≫ v)
  refine ⟨σ ≫ universalComp η (resolvedObj k D), ?_⟩
  show ∂Δ[n + 2].ι ≫ σ ≫ universalComp η (resolvedObj k D) = β'
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hσ).trans
    ((Category.assoc _ _ _).trans ((congrArg (β' ≫ ·) hv).trans (Category.comp_id _))))

variable (k ι) in
/-- The category of maps of algebras with matrices between resolved algebras. -/
abbrev ResolvedArrows : Type (u + 1) :=
  InducedCategory (MatrixAlgebra k ι) (resolvedMatrices k ι).obj

variable (k ι) in
/-- The map from free modules over resolutions to the nerve of their arrows. -/
def toResolvedArrows :
    SimplicialNerve (resolvedFrames k ι).Obj ⟶ nerve (ResolvedArrows k ι) :=
  CoherentNerve.mapOfEnriched
      (CoherentNerve.discretize (isConstantOnEdges_resolvedMatrices (k := k) (ι := ι))) ≫
    CoherentNerve.DiscreteHoms.toNerve (ResolvedArrows k ι) ≫
      nerveMap CoherentNerve.DiscreteHoms.forget

/-- **The free modules over resolutions map to algebras with matrices by a trivial fibration.** -/
theorem rlp_monomorphisms_toResolvedArrows :
    (MorphismProperty.monomorphisms SSet.{u + 1}).rlp (toResolvedArrows k ι) := by
  have := CoherentNerve.DiscreteHoms.isIso_toNerve (ResolvedArrows k ι)
  have : IsIso (nerveMap (CoherentNerve.DiscreteHoms.forget (D := ResolvedArrows k ι))) :=
    ⟨nerveMap CoherentNerve.DiscreteHoms.equivalence.inverse, rfl, rfl⟩
  intro A B i hi
  exact MorphismProperty.comp_mem (MorphismProperty.monomorphisms SSet.{u + 1}).rlp _ _
    (CoherentNerve.rlp_monomorphisms_mapOfEnriched
      (CoherentNerve.discretize (isConstantOnEdges_resolvedMatrices (k := k) (ι := ι)))
      (fun X => ⟨X.obj, rfl⟩)
      (CoherentNerve.rlp_monomorphisms_discretize isConstantOnEdges_resolvedMatrices
        exists_resolved_hom exists_resolved_edge exists_resolved_sphere_filling))
    (MorphismProperty.of_isIso _ _) i hi

end Frame

end DerivedGeometry

end
