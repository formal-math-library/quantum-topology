import Canon.AlgebraicTopology.KTheory.StableCategory.Exact.Infinity
import Canon.Lemmas.ComplementaryLemmas.CatEx.Quasicategory
import Canon.Lemmas.InfinityCat.CoherentDiscrete
import Canon.Lemmas.InfinityCat.CoherentSubcategory

/-!
# The two models of the ∞-category of small stable ∞-categories

`SSet.CatExInfinity κ` is the homotopy coherent nerve of the simplicial category of small stable
∞-categories whose mapping objects are the cores of the full subcategories on the functors that
preserve `κ`-small colimits, and `SSet.catEx` is a simplicial subset of the ∞-category of
∞-categories.  For `κ = ℵ₀` they are isomorphic: the functors along the paths of a coherent diagram
are naturally equivalent to those along its edges.

## Main definitions and results

* `ComplementaryLemmas.catExInclusion`: the inclusion of simplicial categories.
* `ComplementaryLemmas.toCatEx`: the map from the homotopy coherent nerve.
* `ComplementaryLemmas.isIso_toCatEx`: it is an isomorphism.
-/

universe w u

open CategoryTheory Simplicial Opposite SSet InfinityCat SimplicialCategory MonoidalCategory

noncomputable section

namespace ComplementaryLemmas

/-- The inclusion of small stable ∞-categories and the functors that preserve `κ`-small colimits in
the simplicial category of ∞-categories. -/
def catExInclusion (κ : Cardinal.{w}) :
    EnrichedFunctor SSet.{u} (CatEx.KanCore.{w, u} κ) QCat.KanCore.{u} where
  obj X := CatEx.toQCat (κ := κ) X
  map X Y := (CatEx.homCore (κ := κ) X Y).ι
  map_id _ := rfl
  map_comp _ _ _ := rfl

/-- The inclusion is injective on objects. -/
theorem injective_catExInclusion_obj (κ : Cardinal.{w}) :
    Function.Injective (catExInclusion.{w, u} κ).obj := fun _ _ h =>
  WideSubcategory.ext (ObjectProperty.FullSubcategory.ext (congrArg (fun Z : QCat.{u} => Z.obj) h))

/-- The functors along all paths with given ends in a coherent diagram of ∞-categories are right
exact when the one along the path without intermediate vertices is. -/
theorem isRightExact_underlying_map {J : Type u} [LinearOrder J]
    (S : EnrichedFunctor SSet.{u} (SimplicialThickening J) QCat.KanCore.{u})
    {i j : SimplicialThickening J} (p : i ⟶ j)
    (h : IsRightExact ((CoherentNerve.underlying S).map
      (CoherentNerve.edgePath i.as j.as (SimplicialThickening.Path.le p))).hom) :
    IsRightExact ((CoherentNerve.underlying S).map p).hom := by
  let T : EnrichedFunctor SSet.{u} (SimplicialThickening J) CatObj.{u} :=
    EnrichedFunctor.comp SSet S FoundationalLemmas.toCatObj
  have key : ∀ q : i ⟶ j, IsRightExact ((CoherentNerve.underlying S).map q).hom ↔
      IsRightExact (X := (T.obj i).carrier) (Y := (T.obj j).carrier)
        ((CoherentNerve.underlying T).map q) := fun q => by
    rw [CoherentNerve.underlying_map, CoherentNerve.underlying_map]
    rfl
  obtain ⟨e, h₁, h₀⟩ := CoherentNerve.exists_edge_of_hom T (CoherentNerve.edgePathHom p)
  exact (key p).2 (FoundationalLemmas.isRightExact_of_areNaturallyEquivalent
    (CatTransfer.areNaturallyEquivalent_of_edge e
      ((Equiv.symm_apply_eq _).1 h₁) ((Equiv.symm_apply_eq _).1 h₀)).symm ((key _).1 h))

/-- The functor of an edge of the ∞-category of ∞-categories is its value at the path without
intermediate vertices. -/
theorem edgeFunctor_eq_underlying_map (S : quasicategoryOfQuasicategories.{u} _⦋1⦌) :
    quasicategoryOfQuasicategories.edgeFunctor S = ((CoherentNerve.underlying S).map
      (CoherentNerve.edgePath (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2)))).hom := by
  have hp : CoherentNerve.edgePath (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2)) =
      { I := Set.univ, left := trivial, right := trivial
        left_le := fun k _ => show (0 : Fin 2) ≤ k.down from Fin.zero_le _
        le_right := fun k _ => show k.down ≤ 1 from Fin.le_last _ } := by
    ext ⟨i⟩
    fin_cases i <;> simp [CoherentNerve.edgePath]
  have h := CoherentNerve.underlying_map S
    (CoherentNerve.edgePath (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2)))
  rw [hp] at h ⊢
  exact congrArg (fun f => f.hom) h.symm

/-- The functor of an edge of a coherent diagram of ∞-categories is its value at the path without
intermediate vertices. -/
theorem edgeFunctor_map_eq {n : ℕ} (S : quasicategoryOfQuasicategories.{u} _⦋n⦌) (e : ⦋1⦌ ⟶ ⦋n⦌) :
    quasicategoryOfQuasicategories.edgeFunctor (quasicategoryOfQuasicategories.map e.op S) =
      ((CoherentNerve.underlying S).map (CoherentNerve.edgePath
        (⟨e.toOrderHom 0⟩ : ULift.{u} (Fin (n + 1))) ⟨e.toOrderHom 1⟩
        (e.toOrderHom.monotone (Fin.zero_le (1 : Fin 2))))).hom := by
  have h := CoherentNerve.underlying_comp_map
    (SimplicialThickening.functor e.toOrderHom.uliftMap) S
    (CoherentNerve.edgePath (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2)))
  rw [CoherentNerve.underlying_functor_map_edgePath] at h
  exact (edgeFunctor_eq_underlying_map _).trans (congrArg (fun f => f.hom) h)

/-- A vertex of a mapping object of the simplicial category of stable ∞-categories is a functor that
preserves colimits. -/
theorem preservesCardinalSmallColimits_vertex {κ : Cardinal.{w}} {X Y : CatEx.{w, u} κ}
    (y : (CatEx.homCore X Y : SSet.{u}) _⦋0⦌) :
    PreservesCardinalSmallColimits κ (CatEx.vertexHom y.1) := by
  have h := y.2 (𝟙 _)
  rwa [op_id, Functor.map_id_apply] at h

/-- A simplex of functors belongs to the simplicial category of stable ∞-categories when all its
vertices are right exact. -/
theorem mem_homCore {X Y : CatEx.{w, u} Cardinal.aleph0} {d : SimplexCategoryᵒᵖ}
    {σ : (CatEx.kanHom X Y).obj d}
    (h : ∀ (v : ⦋0⦌ ⟶ d.unop) (f : X.toQCat ⟶ Y.toQCat),
      homEquiv' (C := QCat.KanCore.{u}) X.toQCat Y.toQCat f = (CatEx.kanHom X Y).map v.op σ →
        IsRightExact f.hom) :
    σ ∈ (CatEx.homCore X Y).obj d := fun v =>
  preservesCardinalSmallColimits_aleph0_iff.2 (h v _ (Equiv.apply_symm_apply _ _))

/-- A coherent diagram of ∞-categories whose objects are small stable ∞-categories and whose edges
are right exact functors comes from the simplicial category of small stable ∞-categories. -/
theorem exists_mapOfEnriched_catExInclusion_eq {n : ℕ}
    (S : quasicategoryOfQuasicategories.{u} _⦋n⦌)
    (h₀ : ∀ i : ⦋0⦌ ⟶ ⦋n⦌, CatEx.Obj.{w, u} Cardinal.aleph0
      ((quasicategoryOfQuasicategories.map i.op S).obj ⟨⟨0⟩⟩).obj)
    (h₁ : ∀ e : ⦋1⦌ ⟶ ⦋n⦌, IsRightExact (quasicategoryOfQuasicategories.edgeFunctor
      (quasicategoryOfQuasicategories.map e.op S))) :
    ∃ T : (CatExInfinity.{w, u} Cardinal.aleph0) _⦋n⦌,
      (CoherentNerve.mapOfEnriched (catExInclusion.{w, u} Cardinal.aleph0)).app _ T = S := by
  let obj : ULift.{u} (Fin (n + 1)) → CatEx.{w, u} Cardinal.aleph0 := fun a =>
    ⟨⟨(EnrichedFunctor.obj S ⟨a⟩).obj, h₀ (SimplexCategory.const ⦋0⦌ ⦋n⦌ a.down)⟩⟩
  refine CoherentNerve.exists_comp_eq (G := catExInclusion.{w, u} Cardinal.aleph0)
    (fun X Y d => Subtype.val_injective) S obj (fun _ => rfl)
    fun a b d s => ⟨⟨(EnrichedFunctor.map S ⟨a⟩ ⟨b⟩).app d s,
      mem_homCore (X := obj a) (Y := obj b) fun v f hf => ?_⟩, rfl⟩
  let p : (SimplicialThickening.mk a) ⟶ ⟨b⟩ :=
    (show ComposableArrows _ 0 from (CoherentNerve.Chains a b).map v.op s).obj 0
  have hp : (CoherentNerve.Chains a b).map v.op s = homEquiv' _ _ p := ComposableArrows.ext₀ rfl
  have h := isRightExact_underlying_map S p
    ((congrArg IsRightExact (edgeFunctor_map_eq S (SimplexCategory.mkOfLe a.down b.down
      (ULift.down_le.2 (SimplicialThickening.Path.le p))))).mp (h₁ _))
  have h' : homEquiv' (C := QCat.KanCore.{u}) _ _ ((CoherentNerve.underlying S).map p) =
      (EnrichedFunctor.map S ⟨a⟩ ⟨b⟩).app _ (homEquiv' _ _ p) :=
    (Equiv.eq_symm_apply _).1 (CoherentNerve.underlying_map S p)
  have h'' : homEquiv' (C := QCat.KanCore.{u}) _ _ ((CoherentNerve.underlying S).map p) =
      homEquiv' (C := QCat.KanCore.{u}) (obj a).toQCat (obj b).toQCat f :=
    h'.trans ((congrArg _ hp.symm).trans
      ((NatTrans.naturality_apply (EnrichedFunctor.map S ⟨a⟩ ⟨b⟩) v.op s).trans hf.symm))
  rw [← (homEquiv' (C := QCat.KanCore.{u}) _ _).injective h'']
  exact h

/-- Coherent diagrams of stable ∞-categories and exact functors are the coherent diagrams of
∞-categories in `catEx`. -/
theorem exists_mapOfEnriched_catExInclusion_eq_iff {n : ℕ}
    (S : quasicategoryOfQuasicategories.{u + 1} _⦋n⦌) :
    (∃ T : (CatExInfinity.{u, u + 1} Cardinal.aleph0) _⦋n⦌,
      (CoherentNerve.mapOfEnriched (catExInclusion.{u, u + 1} Cardinal.aleph0)).app _ T = S) ↔
      S ∈ catEx.{u}.obj (op ⦋n⦌) := by
  refine ⟨?_, fun hS => exists_mapOfEnriched_catExInclusion_eq S hS.1 fun e =>
    preservesCardinalSmallColimits_aleph0_iff.1 (hS.2 e)⟩
  rintro ⟨T, rfl⟩
  refine ⟨fun i => ?_, fun e => ?_⟩
  · exact (EnrichedFunctor.obj T ⟨⟨i.toOrderHom 0⟩⟩).obj.property
  · exact preservesCardinalSmallColimits_vertex
      ((EnrichedFunctor.map ((CatExInfinity.{u, u + 1} Cardinal.aleph0).map e.op T)
        ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app _ _)

/-- The homotopy coherent nerve of the simplicial category of small stable ∞-categories, in
`catEx`. -/
def toCatEx : CatExInfinity.{u, u + 1} Cardinal.aleph0 ⟶ (catEx.{u} : SSet.{u + 2}) :=
  Subcomplex.lift (CoherentNerve.mapOfEnriched (catExInclusion.{u, u + 1} Cardinal.aleph0)) (by
    rintro ⟨n⟩ _ ⟨T, rfl⟩
    exact (exists_mapOfEnriched_catExInclusion_eq_iff _).1 ⟨T, rfl⟩)

/-- **The two models agree**: the homotopy coherent nerve of the simplicial category of small stable
∞-categories is `catEx`. -/
theorem isIso_toCatEx : IsIso toCatEx.{u} := by
  refine (NatTrans.isIso_iff_isIso_app _).2 fun n => (isIso_iff_bijective _).2 ⟨fun S T h => ?_,
    fun ⟨S, hS⟩ => ?_⟩
  · exact CoherentNerve.comp_injective (injective_catExInclusion_obj _)
      (fun X Y d => Subtype.val_injective) (congrArg Subtype.val h)
  · obtain ⟨T, hT⟩ := (exists_mapOfEnriched_catExInclusion_eq_iff S).2 hS
    exact ⟨T, Subtype.ext hT⟩

end ComplementaryLemmas
