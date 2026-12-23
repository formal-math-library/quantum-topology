import Canon.HigherFusion.GappedBoundary.FusionTensorCocomplete
import Canon.HigherFusion.GappedBoundary.Proofs.QuasicategoryColimits.FunctorMaps
import Canon.Lemmas.HigherCat.AlgUpleNerve

/-!
# Diagrams in an infinity-category as coherent diagrams

A map `g : L ⟶ C` sends the simplices of `L` to simplices of `C`, which are the vertices of the
classifying diagram. This is the coherent map that belongs to the object `g` of the
infinity-category of functors, and it is constant when `g` is constant.

## Main definitions and results

* `HigherFusion.QuasicategoryDiagrams.simplices`: the simplices of `C` in its complete Segal space.
* `HigherFusion.QuasicategoryDiagrams.coherentDiagram`: the coherent diagram of a map.
* `HigherFusion.QuasicategoryDiagrams.objMap_functorMaps`
* `HigherFusion.QuasicategoryDiagrams.exists_coherentDiagram_eq`: every coherent diagram is one of
  these, up to equivalence.
-/

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite HigherCat
  HigherFusion InfinityCat

namespace HigherFusion.QuasicategoryDiagrams

variable {C K L : SSet.{0}}

/-- A vertex of a simplicial set as a vertex of its core. -/
def coreVertex {X : SSet.{0}} (x : X _⦋0⦌) : (core X : SSet.{0}) _⦋0⦌ :=
  ⟨x, vertex_mem_core _ _⟩

/-- The map of cores acts on vertices as the map itself. -/
theorem coreMap_coreVertex {X Y : SSet.{0}} (φ : X ⟶ Y) (x : X _⦋0⦌) :
    (coreMap φ).app (op ⦋0⦌) (coreVertex x) = coreVertex (φ.app _ x) := rfl

/-- Restriction of a simplex along a map of standard simplices is a structure map. -/
theorem pre_diagramVertex {d d' : SimplexCategory} (θ : d' ⟶ d) (x : C.obj (op d)) :
    ((MonoidalClosed.pre (SSet.stdSimplex.map θ)).app C).app (op ⦋0⦌)
        (SSet.diagramVertex (SSet.yonedaEquiv.symm x)) =
      SSet.diagramVertex (SSet.yonedaEquiv.symm (C.map θ.op x)) := by
  rw [SSet.pre_app_diagramVertex]
  exact congrArg SSet.diagramVertex (SSet.yonedaEquiv_symm_naturality_left θ x)

/-- A simplex of `C` as a vertex of the classifying diagram. -/
noncomputable def simplexVertex (C : SSet.{0}) (d : SimplexCategory) (x : C.obj (op d)) :
    (core ((ihom (SSet.stdSimplex.obj d)).obj C) : SSet.{0}) _⦋0⦌ :=
  coreVertex (SSet.diagramVertex (SSet.yonedaEquiv.symm x))

/-- The structure maps of the classifying diagram act on simplices as those of `C`. -/
theorem map_simplexVertex {d d' : SimplexCategory} (θ : d' ⟶ d) (x : C.obj (op d)) :
    (coreMap ((MonoidalClosed.pre (SSet.stdSimplex.map θ)).app C)).app (op ⦋0⦌)
      (simplexVertex C d x) = simplexVertex C d' (C.map θ.op x) :=
  (coreMap_coreVertex _ _).trans (congrArg coreVertex (pre_diagramVertex θ x))

/-- A square of maps out of discrete simplicial sets commutes when it does so on elements. -/
theorem discrete_map_comp {S T : Type} {X Y : SSet.{0}} (f : S ⟶ T) (φ : X ⟶ Y) (g : S → X _⦋0⦌)
    (h : T → Y _⦋0⦌) (w : ∀ s, h (f s) = φ.app _ (g s)) :
    discrete.map f ≫ discreteVertexMap h = discreteVertexMap g ≫ φ := by
  refine SSet.hom_ext fun r => ConcreteCategory.hom_ext _ _ fun s => ?_
  exact (congrArg (Y.map (SimplexCategory.const r.unop ⦋0⦌ 0).op) (w s)).trans
    (NatTrans.naturality_apply φ (SimplexCategory.const r.unop ⦋0⦌ 0).op (g s)).symm

/-- The simplices of `C` as the vertices of its classifying diagram. -/
noncomputable def simplices (C : SSet.{0}) :
    discreteSpace.obj C ⟶ classifyingSegalSpace.obj C where
  app l := discreteVertexMap
    (X := (core ((ihom (SSet.stdSimplex.obj (l.unop 0))).obj C) : SSet.{0}))
    (simplexVertex C (l.unop 0))
  naturality _ _ f := discrete_map_comp (C.map (f.unop 0).op)
    (coreMap ((MonoidalClosed.pre (SSet.stdSimplex.map (f.unop 0))).app C)) _ _
      fun x => (map_simplexVertex (f.unop 0) x).symm

/-- A map `g : L ⟶ C` as a homotopy coherent diagram of shape `L` in the complete Segal space of
`C`. -/
noncomputable def coherentDiagram (g : L ⟶ C) :
    CoherentMap (discreteSpace.obj L) (classifyingSegalSpace.obj C) :=
  coherentNat.ofNatTrans (discreteSpace.map g ≫ simplices C)

/-- A vertex of `C` as an object of its complete Segal space. -/
noncomputable def vertexObj (c : C _⦋0⦌) : (classifyingSegalSpace.obj C).Obj :=
  simplexVertex C ⦋0⦌ c

/-- The objects of the complete Segal space are the vertices of `C`. -/
theorem vertexObj_surjective : Function.Surjective (vertexObj (C := C)) := fun q => by
  let p : (core ((ihom (Δ[0] : SSet.{0})).obj C) : SSet.{0}) _⦋0⦌ := q
  refine ⟨SSet.yonedaEquiv (SSet.homOfVertex p.1), Subtype.ext ?_⟩
  refine (congrArg SSet.diagramVertex (Equiv.symm_apply_apply SSet.yonedaEquiv _)).trans ?_
  exact SSet.diagramVertex_homOfVertex_eq p.1

/-- The value at a simplex of `L` of the map of spaces that belongs to a functor. -/
theorem value_spaceMaps (v : (core ((ihom L).obj C) : SSet.{0}) _⦋0⦌)
    (l : (Fin 1 → SimplexCategory)ᵒᵖ) (x : L.obj (op (l.unop 0))) :
    lift (SSet.const (Y := discrete.obj (L.obj (op (l.unop 0)))) x) (𝟙 _) ≫
        NatTrans.app (F := discreteSpace.obj L ⋙ tensorRight Δ[0])
          ((spaceMaps C L).app (op ⦋0⦌) v) l =
      SSet.yonedaEquiv.symm
        ((coreMap ((MonoidalClosed.pre (SSet.yonedaEquiv.symm x)).app C)).app _ v) := by
  rfl

/-- The map of spaces that belongs to `g` sends simplices to simplices. -/
theorem spaceMaps_vertex (g : L ⟶ C) :
    (spaceMaps C L).app (op ⦋0⦌) (coreVertex (SSet.diagramVertex g)) =
      Canon.mapSpace.ofHom (discreteSpace.map g ≫ simplices C) := by
  refine NatTrans.ext (funext fun l => discrete_tensor_hom_ext fun x => ?_)
  refine SSet.yonedaEquiv.injective ?_
  refine ((congrArg SSet.yonedaEquiv (value_spaceMaps (coreVertex (SSet.diagramVertex g)) l
    x)).trans (Equiv.apply_symm_apply SSet.yonedaEquiv _)).trans ?_
  refine (coreMap_coreVertex _ _).trans ?_
  refine (congrArg coreVertex ((SSet.pre_app_diagramVertex _ _).trans (congrArg SSet.diagramVertex
    (SSet.yonedaEquiv_symm_comp x g)))).trans ?_
  exact (discreteVertexMap_app_zero (simplexVertex C (l.unop 0)) (g.app _ x)).symm

/-- The coherent map that belongs to `g` is the coherent diagram of `g`. -/
theorem coherentMaps_vertex (g : L ⟶ C) :
    (coherentMaps C L).app (op ⦋0⦌) (coreVertex (SSet.diagramVertex g)) =
      coherentDiagram g := by
  refine (congrArg ((CobordismLurie.FunctorCategory.mapsToCoherent (discreteSpace.obj L)
    (classifyingSegalSpace.obj C)).app (op ⦋0⦌)) (spaceMaps_vertex g)).trans ?_
  refine Subtype.ext (funext fun m => funext fun σ => SSet.hom_ext fun r => ?_)
  ext ⟨y, t, s⟩
  exact (CobordismLurie.FunctorCategory.mapsToCoherent_app_apply _ _ _ σ y t s).trans (congrArg
    (fun z => z.app r y) ((discreteSpace.map g ≫ simplices C).naturality σ.hom)).symm

/-- A functor out of the point with value `g` is, uncurried, `g` after the projection. -/
theorem uncurryFunctors_vertex (g : L ⟶ C) :
    (uncurryFunctors Δ[0] L C).app (op ⦋0⦌)
        (SSet.diagramVertex (SSet.yonedaEquiv.symm (SSet.diagramVertex g))) =
      SSet.diagramVertex (snd Δ[0] L ≫ g) := by
  rw [SSet.diagramVertex, SSet.diagramVertex, SSet.diagramVertex, Equiv.symm_apply_apply,
    ← SSet.yonedaEquiv_comp]
  refine congrArg SSet.yonedaEquiv (MonoidalClosed.uncurry_injective ?_)
  rw [uncurry_comp_uncurryFunctors, MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry,
    MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
  rfl

/-- The walking cell of multi-index zero is a point. -/
theorem cellProduct_zero (L : SSet.{0}) :
    cellProduct L (op (zeroIndex 1)) ≫ discreteSpace.map (snd Δ[0] L) = fst _ _ := by
  refine NatTrans.ext (funext fun l => SSet.hom_ext fun r => ?_)
  ext ⟨x, ⟨⟨c⟩⟩⟩
  rfl

/-- The object `g` of the functor category goes to the coherent diagram of `g`. -/
theorem objMap_functorMaps (g : L ⟶ C) :
    NUpleSimplicialSpace.objMap (functorMaps C L) (vertexObj (SSet.diagramVertex g)) =
      functorObj (coherentDiagram g) := by
  have h₁ : (coreMap (uncurryFunctors Δ[0] L C)).app (op ⦋0⦌)
      (simplexVertex ((ihom L).obj C) ⦋0⦌ (SSet.diagramVertex g)) =
        coreVertex (SSet.diagramVertex (snd Δ[0] L ≫ g)) :=
    (coreMap_coreVertex _ _).trans (congrArg coreVertex (uncurryFunctors_vertex g))
  have h₂ := congrArg ((coherentMaps C (Δ[0] ⊗ L)).app (op ⦋0⦌)) h₁
  have h₃ := h₂.trans (coherentMaps_vertex (snd Δ[0] L ≫ g))
  have h₄ := congrArg ((coherentNat.precomp (cellProduct L (op (zeroIndex 1)))
    (classifyingSegalSpace.obj C)).app (op ⦋0⦌)) h₃
  refine h₄.trans ((coherentNat.precomp_ofNatTrans _ _).trans
    (Eq.trans ?_ (coherentNat.precomp_ofNatTrans _ _).symm))
  refine congrArg coherentNat.ofNatTrans ?_
  rw [Functor.map_comp, Category.assoc, ← Category.assoc, cellProduct_zero]

/-- The constant diagram at a vertex is the coherent diagram of the constant map. -/
theorem constDiagram_eq (L : SSet.{0}) (c : C _⦋0⦌) :
    constDiagram (discreteSpace.obj L) (classifyingSegalSpace.obj C) (vertexObj c) =
      coherentDiagram (SSet.const c) := by
  refine congrArg coherentNat.ofNatTrans (NatTrans.ext (funext fun l => ?_))
  refine discrete_source_hom_ext fun x => ?_
  refine Eq.trans ?_ (discreteVertexMap_app_zero (simplexVertex C (l.unop 0))
    ((SSet.const c : L ⟶ C).app _ x)).symm
  have h : toZero l.unop 0 = SimplexCategory.const (l.unop 0) ⦋0⦌ 0 :=
    SimplexCategory.isTerminalZero.hom_ext _ _
  have e := map_simplexVertex (toZero l.unop 0) c
  have e' : simplexVertex C (l.unop 0) (C.map (toZero l.unop 0).op c) =
      simplexVertex C (l.unop 0) ((SSet.const c : L ⟶ C).app _ x) := by
    rw [h]
    rfl
  refine Eq.trans ?_ (e.trans e')
  exact SSet.const_app_vertex _ _

/-- Every homotopy coherent diagram in the complete Segal space is equivalent to that of a map. -/
theorem exists_coherentDiagram_eq [SSet.Quasicategory C]
    (D : CoherentMap (discreteSpace.obj L) (classifyingSegalSpace.obj C)) :
    ∃ g : L ⟶ C, SSet.π₀.mk (coherentDiagram g) = SSet.π₀.mk D := by
  obtain ⟨v, hv⟩ := (isWeakEquivalence_coherentMaps (C := C) L).bijective_mapπ₀.2 (SSet.π₀.mk D)
  obtain ⟨v, rfl⟩ := SSet.π₀.mk_surjective v
  refine ⟨SSet.homOfVertex v.1, Eq.trans ?_ hv⟩
  rw [SSet.mapπ₀_mk, ← coherentMaps_vertex, SSet.diagramVertex_homOfVertex_eq]
  rfl

end HigherFusion.QuasicategoryDiagrams
