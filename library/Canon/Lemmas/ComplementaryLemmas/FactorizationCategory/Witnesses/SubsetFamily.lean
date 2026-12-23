import Canon.AlgebraicGeometry.RanSpace.FactorizationCategory.LaxUnital
import Canon.Lemmas.ComplementaryLemmas.FactorizationCategory.Unital
import Canon.Lemmas.ComplementaryLemmas.FactorizationCategory.Witnesses.Monoids
import Canon.Lemmas.ComplementaryLemmas.PresentableOperations.CoCartesian
import Canon.Lemmas.ComplementaryLemmas.SmallCocomplete.ProductImage

/-!
# A unital factorization category of sets of functions

Let `X` be a set with a point `x₀`.  To a finite set `S` of points belongs the ordered set of the
sets of functions `S → X`, to disjoint sets `S` and `T` the product of subsets, and to an inclusion
`S ⊆ T` the extension of functions by `x₀`.  This is a unital factorization category: the subsets of
a product of sets are the tensor product of the subsets of the factors.  It grows with `S`, when `X`
has more than one element.

## Main definitions and results

* `ComplementaryLemmas.SubsetFamily.category P x₀`: the factorization category.
* `ComplementaryLemmas.SubsetFamily.toPresentable_category`: the infinity-category of `S` is that of the
  subsets of the set of functions `S → X`.
-/

open CategoryTheory InfinityCat SSet Simplicial Opposite

noncomputable section

namespace ComplementaryLemmas.SubsetFamily

section Images

variable {X Y : TypeProd} {f : X ⟶ Y}

/-- **Products of power sets**: a bijection from a product to a set makes the power set of that set
the tensor product of the power sets of the factors. -/
theorem isCoCartesianEdge_powerSets (hf : ∀ j, Function.Bijective (f.map j)) :
    IsCoCartesianEdge PrLTensor.proj (PowerSets.map.app (op ⦋1⦌) (ComposableArrows.mk₁ f)) := by
  have e : PowerSets.map.app (op ⦋1⦌) (ComposableArrows.mk₁ f) =
      (CoherentNerve.ofNerve PresentableFamily.subcategory.{0, 0}.Obj).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (PowerSets.hom f)) :=
    congrArg ((CoherentNerve.ofNerve PresentableFamily.subcategory.{0, 0}.Obj).app (op ⦋1⦌))
      (nerveMap_app_mk₁ PowerSets.functor f)
  rw [e]
  refine PresentableOperations.isCoCartesianEdge_of_isUniversalMultilinear fun j => ?_
  let c (a : ∀ i : {i // f.index i = some j}, X.mem i.1) (i) (hi : f.index i = some j) := a ⟨i, hi⟩
  have hc : Function.Bijective c :=
    ⟨fun a b h => funext fun i => congrFun (congrFun h i.1) i.2, fun a => ⟨fun i => a i.1 i.2, rfl⟩⟩
  have h := SmallCocomplete.isUniversalMultilinear_of_bijective (m := f.map j ∘ c)
    (r := PowerSets.operation f j) (fun s => ?_) ((hf j).comp hc)
    (PowerSets.preservesColimitsSeparately_operation f j)
  · exact cast (congrArg (fun r => IsUniversalMultilinear.{0} (piSSetLift fun _ => r))
      (PowerSets.operation_hom f j).symm) h
  · refine Eq.trans ?_ (Set.image_comp _ _ _).symm
    refine congrArg (f.map j '' ·) (Set.ext fun x => ⟨fun hx => ⟨fun i => x i.1 i.2, ?_, rfl⟩, ?_⟩)
    · exact fun i => hx i.1 i.2
    · rintro ⟨a, ha, rfl⟩
      exact fun i hi => ha ⟨i, hi⟩

end Images

variable {P X : Type} (x₀ : X)

section Glue

variable {S T : PointFamily P} (f : S ⟶ T) (j : Fin T.card)
  (a : ∀ i, f.map i = some j → S.set i → X)

open Classical in
/-- Functions on disjoint sets, joined to one function, with the value `x₀` at the other points. -/
def glue (q : P) : X :=
  if h : ∃ i, ∃ _ : f.map i = some j, q ∈ S.set i then
    a h.choose h.choose_spec.choose ⟨q, h.choose_spec.choose_spec⟩
  else x₀

/-- The joined function at the points of one of the sets. -/
theorem glue_of_mem {i : Fin S.card} (hi : f.map i = some j) {q : P} (hq : q ∈ S.set i) :
    glue x₀ f j a q = a i hi ⟨q, hq⟩ := by
  have h : ∃ i, ∃ _ : f.map i = some j, q ∈ S.set i := ⟨i, hi, hq⟩
  have key (i' : Fin S.card) (hi' : f.map i' = some j) (hq' : q ∈ S.set i') :
      a i' hi' ⟨q, hq'⟩ = a i hi ⟨q, hq⟩ := by
    obtain rfl : i' = i := by
      by_contra hne
      exact Finset.disjoint_left.1 (f.disjoint hi' hi hne) hq' hq
    rfl
  exact (dif_pos h).trans (key _ _ _)

/-- The joined function at the other points. -/
theorem glue_of_notMem {q : P} (hq : ∀ i, f.map i = some j → q ∉ S.set i) :
    glue x₀ f j a q = x₀ :=
  dif_neg fun ⟨i, hi, h⟩ => hq i hi h

end Glue

variable (P) in
/-- The functions on the members of a family of sets, with the joining of functions on disjoint
sets. -/
def functions : PointFamily P ⥤ TypeProd where
  obj S := ⟨S.card, fun i => S.set i → X⟩
  map f := ⟨f.map, fun j a q => glue x₀ f j a q.1⟩
  map_id S := TypeProd.hom_ext rfl fun j a => funext fun q =>
    glue_of_mem x₀ (𝟙 S) j a (i := j) rfl q.2
  map_comp {S T U} f g := TypeProd.hom_ext rfl fun k a => funext fun q => by
    change glue x₀ (f ≫ g) k a q.1 = glue x₀ g k (fun j hj q => glue x₀ f j
      (fun i hi => a i (Option.bind_eq_some_iff.2 ⟨j, hi, hj⟩)) q.1) q.1
    by_cases h : ∃ i, ∃ _ : (f ≫ g).map i = some k, q.1 ∈ S.set i
    · obtain ⟨i, hi, hq⟩ := h
      obtain ⟨j, hj, hk⟩ := Option.bind_eq_some_iff.1 hi
      rw [glue_of_mem x₀ _ k a hi hq, glue_of_mem x₀ _ k _ hk (f.subset hj hq),
        glue_of_mem x₀ _ j _ hj hq]
    · rw [glue_of_notMem x₀ _ k a fun i hi hq => h ⟨i, hi, hq⟩]
      by_cases h' : ∃ j, ∃ _ : g.map j = some k, q.1 ∈ T.set j
      · obtain ⟨j, hj, hq⟩ := h'
        rw [glue_of_mem x₀ _ k _ hj hq, glue_of_notMem x₀ _ j _ fun i hi hq =>
          h ⟨i, Option.bind_eq_some_iff.2 ⟨j, hi, hj⟩, hq⟩]
      · rw [glue_of_notMem x₀ _ k _ fun j hj hq => h' ⟨j, hj, hq⟩]

/-- A function on a disjoint union of sets is a family of functions on them. -/
theorem bijective_functions_map {S T : PointFamily P} {f : S ⟶ T} (hf : f.IsUnion)
    (j : Fin T.card) : Function.Bijective (((functions P x₀).map f).map j) := by
  refine ⟨fun a b h => funext fun i => funext fun hi => funext fun q => ?_, fun b =>
    ⟨fun i hi q => b ⟨q.1, f.subset hi q.2⟩, funext fun q => ?_⟩⟩
  · exact (glue_of_mem x₀ f j a hi q.2).symm.trans
      ((congrFun h ⟨q.1, f.subset hi q.2⟩).trans (glue_of_mem x₀ f j b hi q.2))
  · obtain ⟨i, hi, hq⟩ := hf j q.1 q.2
    exact glue_of_mem x₀ f j (fun i hi q => b ⟨q.1, f.subset hi q.2⟩) hi hq

variable (P) in
/-- The sets of functions on the members of a family of sets, as presentable infinity-categories. -/
abbrev diagram : SSet.uliftFunctor.{1, 0}.obj (nerve (PointFamily P)) ⟶ PrLTensor.{0, 0} :=
  setsMap (functions P x₀) ≫ PowerSets.map

/-- The power sets of a family have its indices. -/
theorem diagram_proj : diagram P x₀ ≫ PrLTensor.proj = PointFamily.toNFinSucc P :=
  (Category.assoc _ _ _).trans (congrArg (setsMap (functions P x₀) ≫ ·) PowerSets.map_proj)

/-- **Disjoint unions go to tensor products**. -/
theorem isCoCartesianEdge_diagram (e : (nerve (PointFamily P)) _⦋1⦌)
    (he : PointFamily.IsUnionEdge e) :
    IsCoCartesianEdge PrLTensor.proj ((diagram P x₀).app _ ⟨e⟩) := by
  obtain ⟨S, T, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  exact (congrArg (fun e => IsCoCartesianEdge PrLTensor.proj (PowerSets.map.app (op ⦋1⦌) e))
    (setsMap_mk₁ (functions P x₀) f)).mpr
      (isCoCartesianEdge_powerSets (bijective_functions_map (f := f) x₀ he))

variable (P) in
/-- The presentable infinity-category of the empty set of points: the subsets of a point. -/
def base : PresentableBase.{0, 0} :=
  baseOfPresentable (diagram P x₀) (diagram_proj x₀) fun e he _ => isCoCartesianEdge_diagram x₀ e he

variable (P) in
/-- **The sets of functions, as a unital factorization category**: the infinity-category of a finite
set `S` of points is that of the sets of functions on `S`. -/
def category : UnitalFactorizationCategory P (base P x₀) where
  toLaxFactorizationCategory := ofPresentable (diagram P x₀) (diagram_proj x₀) fun e he _ =>
    isCoCartesianEdge_diagram x₀ e he
  isCoCartesianEdge_of_isUnionEdge := isCoCartesianEdge_ofPresentable (diagram P x₀)
    (diagram_proj x₀) (isCoCartesianEdge_diagram x₀)

/-- The infinity-categories of this factorization category are the power sets. -/
theorem toPresentable_category :
    (category P x₀).toPresentable = setsMap (functions P x₀) ≫ PowerSets.map :=
  toPresentable_ofPresentable _ _ _

end ComplementaryLemmas.SubsetFamily
