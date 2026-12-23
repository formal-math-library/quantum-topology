/-
The underlying ∞-category of the symmetric monoidal ∞-category of marked surfaces.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.CoveringSimplices
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedSingles
import Canon.Lemmas.Links2.OperadicNerve.FibreOne

/-!
# The underlying ∞-category of the marked surfaces

The underlying ∞-category of `Mkd2Op` is the homotopy coherent nerve of the topological category
of marked surfaces and the embeddings that put their marked points in bijection.

## Main definitions and results

* `FactorizationHomology.Mkd2Op.ofSurfaceNerve`: the map from this coherent nerve.
* `FactorizationHomology.Mkd2Op.isIso_ofSurfaceNerve`: it is an isomorphism.
-/

universe u

open CategoryTheory Simplicial SimplicialCategory Opposite InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace FactorizationHomology.Mkd2Op

open MarkedPointSurface FactorizationHomology.Bridge Published2.OperadicNerve

/-! ### Families with one member -/

/-- A marked surface, as a family with one member. -/
def surfaceFamily : CoveredSurface.{u} ⥤ Families.{u} where
  obj X := Fam.singleObj forget continuous_comp X.marked
  map f := (Fam.single fun _ _ f => injective_markedForget_map f).map f.1

/-- The embeddings are a subspace of the morphisms of one-member families. -/
theorem isEmbedding_surfaceFamily_map (X Y : CoveredSurface.{u}) :
    Topology.IsEmbedding fun f : X ⟶ Y => surfaceFamily.map f :=
  (isEmbedding_single_map (fun _ _ f => injective_markedForget_map f) X.marked Y.marked).comp
    (Topology.IsEmbedding.subtypeVal (p := fun f : X.marked ⟶ Y.marked =>
      ∀ q ∈ Y.marked.marks, q ∈ Set.range (forget.map f)))

/-- The morphism of an embedding that hits every marked point does. -/
theorem coversMarks_surfaceFamily_map {X Y : CoveredSurface.{u}} (f : X ⟶ Y) :
    CoversMarks (surfaceFamily.map f) := fun j q hq => by
  obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  exact ⟨(0 : Fin 1), f.1, rfl, f.2 q hq⟩

/-- A morphism of one-member families that keeps the member and hits every marked point comes from
an embedding that does. -/
theorem exists_surfaceFamily_map_eq {X Y : CoveredSurface.{u}}
    {F : surfaceFamily.obj X ⟶ surfaceFamily.obj Y}
    (h : Fam.Hom.index F (0 : Fin 1) = some (0 : Fin 1)) (hF : CoversMarks F) :
    ∃ f : X ⟶ Y, surfaceFamily.map f = F := by
  obtain ⟨f, rfl⟩ := exists_single_map_eq (fun _ _ f => injective_markedForget_map f) h
  refine ⟨⟨f, fun q hq => ?_⟩, rfl⟩
  obtain ⟨i, g, hg, hx⟩ := hF (0 : Fin 1) q hq
  obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  obtain rfl : f = g := eq_of_heq (Sigma.mk.inj (Sum.inr.inj hg)).2
  exact hx

/-! ### The simplicial functor -/

/-- The simplicial category of marked surfaces. -/
abbrev Surfaces : Type (u + 1) :=
  Published2.OperadicNerve.Simplicial CoveredSurface.continuous_comp.{u}

/-- The simplicial functor of one-member families. -/
abbrev surfaceFunctor : EnrichedFunctor SSet.{u} Surfaces.{u} Families.{u} :=
  letI := EnrichedCategory.ofContinuousComp CoveredSurface.{u} CoveredSurface.continuous_comp
  letI := EnrichedCategory.ofContinuousComp Families.{u} Fam.continuous_comp_hom
  (EnrichedFunctor.ofContinuousMap CoveredSurface.continuous_comp Fam.continuous_comp_hom
    surfaceFamily fun X Y => (isEmbedding_surfaceFamily_map X Y).continuous).transport TopCat.toSSet

/-- The simplicial functor is injective on the simplices of morphisms. -/
theorem surfaceFunctor_map_injective (X Y : CoveredSurface.{u}) (d : SimplexCategoryᵒᵖ) :
    Function.Injective ((surfaceFunctor.map X Y).app d) := fun _ _ h =>
  (TopCat.toSSetObjEquiv (TopCat.of (X ⟶ Y)) d).injective (ContinuousMap.ext fun t =>
    (isEmbedding_surfaceFamily_map X Y).injective
      (congrArg (fun x => Fam.simplexMap (X := surfaceFamily.obj X) (Y := surfaceFamily.obj Y)
        x t) h))

/-- A simplex of morphisms of one-member families that keep the member and hit every marked point
comes from one of embeddings that do. -/
theorem exists_surfaceFunctor_map_eq (X Y : CoveredSurface.{u}) {d : SimplexCategoryᵒᵖ}
    {x : (sHom (surfaceFamily.obj X) (surfaceFamily.obj Y)).obj d}
    (hx : ∀ t, Fam.Hom.index (Fam.simplexMap x t) (0 : Fin 1) = some (0 : Fin 1))
    (hx' : ∀ t, CoversMarks (Fam.simplexMap x t)) :
    ∃ w, (surfaceFunctor.map X Y).app d w = x := by
  choose f hf using fun t => exists_surfaceFamily_map_eq (hx t) (hx' t)
  refine ⟨(TopCat.toSSetObjEquiv (TopCat.of (X ⟶ Y)) d).symm ⟨f, ?_⟩, ?_⟩
  · exact (isEmbedding_surfaceFamily_map X Y).continuous_iff.2
      ((Fam.simplexMap x).continuous.congr fun t => (hf t).symm)
  · exact Fam.simplexMap_injective (ContinuousMap.ext hf)

/-- The morphisms of a coherent diagram of one-member families hit every marked point. -/
theorem coversMarks_comp_surfaceFunctor {J : Type u} [LinearOrder J]
    (T : EnrichedFunctor SSet.{u} (SimplicialThickening J) Surfaces.{u}) {a b : J} (hab : a ≤ b) :
    CoversMarks ((CoherentNerve.underlying (T.comp SSet surfaceFunctor)).map
      (CoherentNerve.edgePath a b hab)) :=
  (coversMarks_simplexMap_iff _ _ (op ⦋0⦌) (CoherentNerve.Chains.edge _ _ hab (op ⦋0⦌)) default).1
    (coversMarks_surfaceFamily_map _)

/-- Transporting a simplex of morphisms that hit every marked point. -/
theorem coversMarks_simplexMap_sCast {A B A' B' : Families.{u}} (hA : A = A') (hB : B = B')
    {d : SimplexCategoryᵒᵖ} {x : (sHom A B).obj d} {t : stdSimplex ℝ (Fin (d.unop.len + 1))}
    (hx : CoversMarks (Fam.simplexMap x t)) :
    CoversMarks (Fam.simplexMap (CoherentNerve.sCast hA hB x) t) := by
  subst hA hB
  exact hx

/-! ### The coherent nerve -/

/-- The map from the homotopy coherent nerve of the marked surfaces to the operadic nerve. -/
def surfaceNerveMap :
    letI := EnrichedCategory.ofContinuousComp CoveredSurface.{u} CoveredSurface.continuous_comp
    topCoherentNerve CoveredSurface.{u} ⟶ OperadicNerve forget.{u} continuous_comp.{u} :=
  letI := EnrichedCategory.ofContinuousComp CoveredSurface.{u} CoveredSurface.continuous_comp
  letI := EnrichedCategory.ofContinuousComp Families.{u} Fam.continuous_comp_hom
  topCoherentNerve.map (C := CoveredSurface.{u}) (D := Families.{u})
    (EnrichedFunctor.ofContinuousMap CoveredSurface.continuous_comp Fam.continuous_comp_hom
      surfaceFamily fun X Y => (isEmbedding_surfaceFamily_map X Y).continuous)

/-- Its simplices lie over the pointed set `⟨1⟩`. -/
theorem surfaceNerveMap_comp_proj :
    letI := EnrichedCategory.ofContinuousComp CoveredSurface.{u} CoveredSurface.continuous_comp
    surfaceNerveMap.{u} ≫ proj _ _ = SSet.const (NFin.pt 1) := by
  let _ := EnrichedCategory.ofContinuousComp CoveredSurface.{u} CoveredSurface.continuous_comp
  ext d S
  refine CategoryTheory.Functor.hext (fun _ => rfl) (fun i j h => heq_of_eq ?_)
  refine funext fun (k : Fin 1) => ?_
  obtain rfl : k = 0 := Subsingleton.elim _ _
  refine (congrArg (fun f => Fam.Hom.index f (0 : Fin 1)) ((CoherentNerve.underlying_map
    (show EnrichedFunctor SSet _ Families.{u} from surfaceNerveMap.app d S)
    (CoherentNerve.edgePath ⟨i⟩ ⟨j⟩ (ULift.up_le.{0, u}.2 (leOfHom h)))).trans
      (Fam.homEquiv'_symm_eq _))).trans ?_
  rfl

/-- Their edges hit every marked point. -/
theorem surfaceNerveMap_mem {d : SimplexCategoryᵒᵖ}
    (S : letI := EnrichedCategory.ofContinuousComp CoveredSurface.{u} CoveredSurface.continuous_comp
      (topCoherentNerve CoveredSurface.{u}).obj d) :
    surfaceNerveMap.app d S ∈ coveringSubcomplex.{u}.obj d := fun e => by
  let T : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (⦋1⦌.len + 1))))
    Surfaces.{u} := (SimplicialThickening.functor e.toOrderHom.uliftMap).comp SSet S
  exact coversMarks_comp_surfaceFunctor T (a := ⟨0⟩) (b := ⟨1⟩) (Fin.zero_le (1 : Fin 2))

/-- The map from the homotopy coherent nerve of the marked surfaces to the underlying ∞-category of
`Mkd2Op`: a marked surface goes to the family with this one member. -/
def ofSurfaceNerve :
    letI := EnrichedCategory.ofContinuousComp CoveredSurface.{u} CoveredSurface.continuous_comp
    topCoherentNerve CoveredSurface.{u} ⟶ (underlying (Mkd2Op.{u}).2 : SSet.{u + 1}) :=
  letI := EnrichedCategory.ofContinuousComp CoveredSurface.{u} CoveredSurface.continuous_comp
  SSet.Subcomplex.lift (SSet.Subcomplex.lift surfaceNerveMap.{u} (by
    rintro d _ ⟨S, rfl⟩
    exact surfaceNerveMap_mem S)) (range_le_fibre _ _ _ surfaceNerveMap_comp_proj)

/-- **The underlying ∞-category of `Mkd2Op` is the homotopy coherent nerve of the topological
category of marked surfaces and the embeddings that put their marked points in bijection.** -/
theorem isIso_ofSurfaceNerve : IsIso ofSurfaceNerve.{u} := by
  let _ := EnrichedCategory.ofContinuousComp CoveredSurface.{u} CoveredSurface.continuous_comp
  have : ∀ d, IsIso (ofSurfaceNerve.{u}.app d) := fun d => by
    rw [isIso_iff_bijective]
    refine ⟨fun T T' h => CoherentNerve.comp_injective (G := surfaceFunctor.{u}) (fun M N h =>
      congrArg CoveredSurface.mk (congrFun (eq_of_heq (Sigma.mk.inj h).2) (0 : Fin 1)))
      surfaceFunctor_map_injective (congrArg (fun x => x.1.1) h), fun ⟨S, hS⟩ => ?_⟩
    obtain ⟨card, index⟩ := isOver_of_mem_ofSimplex (m := 1) hS
    have hobj : ∀ a : ULift.{u} (Fin (d.unop.len + 1)),
        ∃ M : CoveredSurface.{u}, S.1.obj ⟨a⟩ = surfaceFamily.obj M := fun a => by
      have h : (S.1.obj ⟨a⟩).1 = 1 := card a
      generalize S.1.obj ⟨a⟩ = X at h
      obtain ⟨k, X⟩ := X
      obtain rfl : k = 1 := h
      exact ⟨⟨X 0⟩, congrArg (Sigma.mk 1) (funext fun i => congrArg X (Subsingleton.elim i 0))⟩
    choose M hM using hobj
    obtain ⟨T, hT⟩ := CoherentNerve.exists_comp_eq (G := surfaceFunctor.{u})
      surfaceFunctor_map_injective S.1 M hM fun a b d' s =>
        exists_surfaceFunctor_map_eq (M a) (M b) (index_simplexMap_sCast (hM a) (hM b) _
          (index a b d' s)) fun t => coversMarks_simplexMap_sCast (hM a) (hM b)
            (coversMarks_simplexMap S a b d' s t)
    exact ⟨T, Subtype.ext (Subtype.ext hT)⟩
  exact NatIso.isIso_of_isIso_app _

end FactorizationHomology.Mkd2Op

end
