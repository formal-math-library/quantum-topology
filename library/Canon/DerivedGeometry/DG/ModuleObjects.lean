import Canon.DerivedGeometry.DG.AlgebraVertex
import Canon.DerivedGeometry.DG.Homology
import Canon.DerivedGeometry.DG.ModuleFamily
import Canon.InfinityCat.SymmetricMonoidal

/-!
# Objects and maps of the family of modules

The family of modules holds the quasi-coherent sheaves on affine derived schemes: an affine scheme
is given by its algebra `R`, the sheaves on it are the modules over `R`, and the pullback along a
map of affine schemes is the base change along the map of algebras.  The ground ring is any
commutative ring; unless it contains `ℚ`, nothing is claimed of these modules.

## Main definitions

* `DerivedGeometry.algebraEdge φ`: a map of semifree algebras, as an edge of `DGAlgebra k`;
* `DerivedGeometry.tupleVertex X`: a tuple of semifree modules, in the family;
* `DerivedGeometry.baseChangeTuple φ n M`, `DerivedGeometry.baseChangeEdge φ n M`: the base change
  of a tuple and the edge to it;
* `DerivedGeometry.moduleCategory R`: the modules over an algebra;
* `DerivedGeometry.unitObject R`: the algebra as a module over itself;
* `DerivedGeometry.IsQuasiIsoEdge e`: an edge given by quasi-isomorphisms;
* `DerivedGeometry.IsRestrictionOfScalars φ G`: `G` is restriction of scalars along `φ`;
* `DerivedGeometry.heartObjects R`: the modules with homology in degree zero alone.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

variable {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}} (φ : R.1 ⟶ S.1)

/-- The map `R ⊗ Ω(Δⁿ) → S ⊗ Ω(Δⁿ)` induced by `φ`. -/
noncomputable def formsMap (n : SimplexCategoryᵒᵖ) :
    (tensorForms R.1).obj n ⟶ (tensorForms S.1).obj n :=
  CommDGAlgCat.tensorMap φ (𝟙 _)

lemma constIncl_formsMap (n : SimplexCategoryᵒᵖ) :
    (constIncl R.1).app n ≫ formsMap φ n = φ ≫ (constIncl S.1).app n :=
  CommDGAlgCat.tensorLeft_tensorMap φ (𝟙 _)

lemma formsIncl_formsMap (n : SimplexCategoryᵒᵖ) :
    (formsIncl R.1).app n ≫ formsMap φ n = (formsIncl S.1).app n :=
  (CommDGAlgCat.tensorRight_tensorMap φ (𝟙 _)).trans (Category.id_comp _)

lemma formsMap_naturality {n n' : SimplexCategoryᵒᵖ} (f : n ⟶ n') :
    (tensorForms R.1).map f ≫ formsMap φ n' = formsMap φ n ≫ (tensorForms S.1).map f := by
  show CommDGAlgCat.tensorMap (𝟙 R.1) _ ≫ CommDGAlgCat.tensorMap φ (𝟙 _) =
    CommDGAlgCat.tensorMap φ (𝟙 _) ≫ CommDGAlgCat.tensorMap (𝟙 S.1) _
  rw [← CommDGAlgCat.tensorMap_comp, ← CommDGAlgCat.tensorMap_comp, Category.id_comp,
    Category.comp_id, Category.comp_id, Category.id_comp]

/-- A map of algebras, as a map of the simplicial category of semifree algebras. -/
noncomputable def algebraMapHom :
    @Quiver.Hom (semifreeAlgebras k).Obj _ R S :=
  ⟨{ app := formsMap φ
     naturality := fun _ _ f => formsMap_naturality φ f },
    fun n _ => formsIncl_formsMap φ n⟩

/-- A map of semifree algebras, as an edge of `DGAlgebra k`.  Each edge from `R` to `S` is that of
exactly one map.

See more: standard textbooks
Convention: the map is extended over the forms as `φ ⊗ id`. -/
noncomputable def algebraEdge : SSet.Edge (algebraVertex R) (algebraVertex S) :=
  (nerve.edgeMk (algebraMapHom φ)).map (CoherentNerve.ofNerve (semifreeAlgebras k).Obj)

/-- A tuple of semifree modules, as a vertex of the family. -/
noncomputable def tupleVertex (X : SemifreeTuple k) : (moduleFamily k) _⦋0⦌ :=
  (CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋0⦌) (ComposableArrows.mk₀ X)

/-- The tuple of base changes `S ⊗_R Mₐ` along a map `φ : R → S` of semifree algebras. -/
noncomputable def baseChangeTuple (n : ℕ) (M : Fin n → SemifreeModule R.1.obj) : SemifreeTuple k :=
  ⟨S, FinPtd.of n, fun a => (M a).baseChange φ.hom⟩

variable (n : ℕ) (M : Fin n → SemifreeModule R.1.obj)

/-- The map `m ↦ 1 ⊗ m` at one level of forms, as a map of the operator category. -/
noncomputable def baseChangeLevel (d : SimplexCategoryᵒᵖ) :
    (⟨R, FinPtd.of n, M⟩ : SemifreeTuple k).level d ⟶ (baseChangeTuple φ n M).level d where
  algHom := formsMap φ d
  indexHom := 𝟙 _
  maps a := MultilinearMap.ofSemilinear (formsMap φ d).hom
    ((⟨R, FinPtd.of n, M⟩ : SemifreeTuple k).level d).obj a (ModuleTuple.fibre_id a)
    (((baseChangeTuple φ n M).level d).obj a)
    ((M a).baseChangeSquare φ.hom ((constIncl R.1).app d).hom ((constIncl S.1).app d).hom
      (formsMap φ d).hom)
    (fun h => SemifreeModule.baseChangeSquare_mem _ _ _ _ _ h)
    (fun r u => SemifreeModule.baseChangeSquare_smul _ _ _ _ _ r u)
    (fun u => SemifreeModule.baseChangeSquare_d _ _ _ _ _
      (congrArg InducedCategory.Hom.hom (constIncl_formsMap φ d)) u)

/-- The family of the maps `m ↦ 1 ⊗ m`, as a map of tuples. -/
noncomputable def baseChangeHom :
    @Quiver.Hom (moduleTuples k).Obj _ (⟨R, FinPtd.of n, M⟩ : SemifreeTuple k)
      (baseChangeTuple φ n M) :=
  ⟨{ app := baseChangeLevel φ n M
     naturality := fun d d' f => by
       refine ModuleTuple.Hom.ext (formsMap_naturality φ f) rfl fun a x => ?_
       show (Int.negOnePow (Koszul.crossing _ _ _) : ℤ) • _ =
         (Int.negOnePow (Koszul.crossing _ _ _) : ℤ) • _
       refine congrArg₂ (fun (s : ℤ) w => s • w) rfl ?_
       refine Finsupp.ext fun i => ?_
       exact congrArg (fun g : (tensorForms R.1).obj d ⟶ (tensorForms S.1).obj d' =>
         g.hom.toAlgHom ((show (M a).basis →₀ _ from (x a).val) i)) (formsMap_naturality φ f) },
    fun d _ => formsIncl_formsMap φ d⟩

/-- The edge from a tuple of modules to its base change along `φ`, given by `m ↦ 1 ⊗ m`.  It is the
arrow from a sheaf `M` on the affine scheme of `R` to its pullback to the affine scheme of `S`, not
the pullback functor: that is read off from the edges of all modules, as in any coCartesian family.

See more: gaitsgory-rozenblyum-vol1 p.43
Convention: for semifree modules over semifree algebras the tensor product is taken on the nose; an affine scheme is given by its algebra, and f* as in a coCartesian family, by one arrow M → f*M for each M; the ground ring contains ℚ, over other rings a default value, nothing is claimed. -/
noncomputable def baseChangeEdge : (moduleFamily k) _⦋1⦌ :=
  (CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌)
    (ComposableArrows.mk₁ (baseChangeHom φ n M))

/-- An edge of the family given at level zero of the forms by a quasi-isomorphism of tuples.

See more: standard textbooks -/
def IsQuasiIsoEdge (e : (moduleFamily k) _⦋1⦌) : Prop :=
  ModuleTuple.IsQuasiIso (((CoherentNerve.underlying
    (show EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 2)))
      (moduleTuples k).Obj from e)).map
    (CoherentNerve.edgePath (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩
      (Fin.zero_le (1 : Fin 2)))).1.app (op ⦋0⦌))

/-- The modules over `R`: the fibre of the family over `R` and the set with one element.  They are
the quasi-coherent sheaves on the affine derived scheme of `R`.  Only the infinity-category is
given, not the linear structure over `k` that makes it a DG category in the source.

See more: gaitsgory-rozenblyum-vol1 p.43
Convention: modules over a semifree algebra, as a model of modules over the animated algebra it defines, for a ground ring containing ℚ; over other rings a default value, nothing is claimed. -/
noncomputable abbrev moduleCategory (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) : SSet.{u + 1} :=
  underlying (modProj (algebraVertex R))

/-- The inclusion of the modules over `R` in the family. -/
noncomputable abbrev moduleCategoryIncl (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) :
    moduleCategory R ⟶ moduleFamily k :=
  (underlying (modProj (algebraVertex R))).ι ≫ (Mod (algebraVertex R)).ι

/-- A functor `G` from the modules over `S` to those over `R` is *restriction of scalars* along
`φ : R → S` if there is a natural transformation, lying over `φ`, from `G` to the identity whose
components are quasi-isomorphisms: `G N` is, naturally, a semifree model of `N` with the scalars
restricted along `φ`.

See more: standard textbooks
Convention: restriction is read up to quasi-isomorphism, semifree modules being the objects. -/
def IsRestrictionOfScalars (G : moduleCategory S ⟶ moduleCategory R) : Prop :=
  ∃ h : moduleCategory S ⊗ Δ[1] ⟶ moduleFamily k,
    h ≫ moduleFamilyToAlgebra k = snd _ Δ[1] ≫ SSet.yonedaEquiv.symm (algebraEdge φ).edge ∧
      h ≫ moduleFamilyToNFin k = SSet.const (NFin.pt 1) ∧
      SSet.ι₀ ≫ h = G ≫ moduleCategoryIncl R ∧ SSet.ι₁ ≫ h = moduleCategoryIncl S ∧
      ∀ x : (moduleCategory S) _⦋0⦌,
        IsQuasiIsoEdge (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ h))

/-- The unit tuple: the algebra as a module over itself. -/
abbrev unitTuple (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) : SemifreeTuple k :=
  ⟨R, FinPtd.of 1, fun _ => SemifreeModule.unit R.1.obj⟩

lemma tupleVertex_mem (X : SemifreeTuple k) (hc : X.index.card = 1) :
    ∃ h : tupleVertex X ∈ (Mod (algebraVertex X.alg)).obj (op ⦋0⦌),
      (⟨tupleVertex X, h⟩ : (Mod (algebraVertex X.alg) : SSet.{u + 1}) _⦋0⦌) ∈
        (underlying (modProj (algebraVertex X.alg))).obj (op ⦋0⦌) := by
  have h₁ : (moduleFamilyToAlgebra k).app (op ⦋0⦌) (tupleVertex X) = algebraVertex X.alg := by
    refine EnrichedFunctor.ext _ (fun _ => rfl) (fun i j => (Category.comp_id _).trans ?_)
    rfl
  have h₂ : (moduleFamilyToNFin k).app (op ⦋0⦌) (tupleVertex X) = NFin.pt.{u + 1} 1 := by
    refine (CoherentNerve.toNerveApp_ofOrderFunctor _ 0 _).trans ?_
    show ComposableArrows.mk₀ _ ⋙ moduleTuplesToFinPtd k = ComposableArrows.mk₀ (FinPtd.of 1)
    refine ComposableArrows.ext₀ ?_
    exact congrArg FinPtd.of hc
  refine ⟨?_, ?_⟩
  · show (moduleFamilyToAlgebra k).app (op ⦋0⦌) (tupleVertex X) ∈
      (SSet.Subcomplex.ofSimplex (algebraVertex X.alg)).obj (op ⦋0⦌)
    rw [h₁]
    exact SSet.Subcomplex.mem_ofSimplex_obj _
  · show (moduleFamilyToNFin k).app (op ⦋0⦌) (tupleVertex X) ∈
      (SSet.Subcomplex.ofSimplex (NFin.pt.{u + 1} 1)).obj (op ⦋0⦌)
    rw [h₂]
    exact SSet.Subcomplex.mem_ofSimplex_obj _

/-- The algebra `R` as an object of the modules over it.  Here `k` is any commutative ring; in the
source it is a field of characteristic zero.

See more: gaitsgory-rozenblyum-vol1 p.43
Convention: `R` is the semifree module on one generator of degree zero. -/
noncomputable def unitObject (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) :
    (moduleCategory R) _⦋0⦌ :=
  ⟨⟨tupleVertex (unitTuple R), (tupleVertex_mem (unitTuple R) rfl).1⟩,
    (tupleVertex_mem (unitTuple R) rfl).2⟩

/-- The tuple of a vertex of the family. -/
def tupleOf (v : (moduleFamily k) _⦋0⦌) : SemifreeTuple k :=
  (show EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 1)))
    (moduleTuples k).Obj from v).obj ⟨⟨0⟩⟩

/-- The modules over `R` whose homology vanishes outside degree zero.  They are the objects of the
heart of the usual t-structure; the source also forms the hearts of other t-structures.  Here `k` is
any commutative ring; in the source it is a field of characteristic zero.

See more: gaitsgory-rozenblyum-vol1 p.43
Convention: homological degrees; vanishing in every degree other than zero, on both sides. -/
def heartObjects (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) :
    Set ((moduleCategory R) _⦋0⦌) :=
  {x | ∀ a, ∀ i : ℤ, i ≠ 0 →
    ((tupleOf ((moduleCategoryIncl R).app _ x)).obj a).toDGModule.HomologyVanishes i}

end DerivedGeometry
