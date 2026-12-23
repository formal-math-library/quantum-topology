import Canon.AlgebraicGeometry.RanSpace.FactorizationCategory.Lax
import Canon.Lemmas.FurtherTheory.PrLModules.Projections
import Canon.Lemmas.InfinityCat.CommutativeModules.Insertion
import Canon.Lemmas.InfinityCat.ModuleCategory.OrderedStrictAction
import Canon.Lemmas.InfinityCat.OfOrderFunctorComp
import Canon.Lemmas.InfinityCat.OrderedMonoidModule

/-!
# Ordered commutative monoids as presentable infinity-categories with a tensor product

Let `G` be an ordered commutative monoid with all least upper bounds, which the product preserves in
each variable, and let its nerve be presentable.  Then the nerve of `G` is a commutative algebra
among the presentable infinity-categories, and the symmetric monoidal infinity-category that it
gives is the monoidal poset `G`.

## Main definitions and results

* `ComplementaryLemmas.OrderedBase.base`: the algebra.
* `ComplementaryLemmas.OrderedBase.exists_isClassifyingEquivalence`: its symmetric monoidal category.
-/

universe w

open CategoryTheory SSet Simplicial SimplicialCategory Opposite InfinityCat

noncomputable section

namespace ComplementaryLemmas.OrderedBase

variable {G : Type} [PartialOrder G]

/-- Maps to the nerve of a partial order are equal if their values at the vertices are. -/
theorem hom_ext {A : SSet.{0}} {f g : A ⟶ nerve G}
    (h : ∀ v, nerveEquiv (f.app (op ⦋0⦌) v) = nerveEquiv (g.app (op ⦋0⦌) v)) : f = g :=
  nerve_hom_ext_of_isThin fun v => nerveEquiv.injective (h v)

variable [CommMonoid G] [MulLeftMono G]

/-- The product of a family of elements, on nerves. -/
def product {ι : Type} [Fintype ι] : piSSet (fun _ : ι => nerve G) ⟶ nerve G where
  app _ := ↾fun x => Monotone.functor (f := fun t => ∏ i, (x i).obj t)
    fun _ _ h => Finset.prod_le_prod' fun i _ => leOfHom ((x i).map (homOfLE h))
  naturality _ _ _ := rfl

variable (hX : InfinityCat.IsPresentable.{w} (nerve G))
  (hmul : ∀ (g : G) (S : Set G) (b : G), IsLUB S b → IsLUB ((g * ·) '' S) (g * b))

include hmul in
theorem preservesColimitsSeparately_product {ι : Type} [Fintype ι] [DecidableEq ι] :
    PreservesColimitsSeparately.{w} (product (G := G) (ι := ι)) := by
  intro i x
  let r : G := ∏ q : {i' // i' ≠ i}, nerveEquiv (x q.1 q.2)
  have hg : Monotone fun v : G => r * v := fun _ _ h => mul_le_mul_right h r
  have e : piSSetInsert (X := fun _ : ι => nerve G) i x ≫ product = nerveMap hg.functor := by
    refine hom_ext fun v => ?_
    have hself := ConcreteCategory.congr_hom (congr_app
      (piSSetInsert_proj_self (X := fun _ : ι => nerve G) i x) (op ⦋0⦌)) v
    have hne : ∀ i' (h : i' ≠ i),
        ((piSSetInsert (X := fun _ : ι => nerve G) i x).app (op ⦋0⦌) v) i' = x i' h :=
      fun i' h => (ConcreteCategory.congr_hom (congr_app
        (piSSetInsert_proj_of_ne (X := fun _ : ι => nerve G) i x h) (op ⦋0⦌)) v).trans
          (InfinityCat.const_app_vertex _ _)
    refine (Fintype.prod_eq_mul_prod_subtype_ne (fun i' => nerveEquiv
      ((piSSetInsert (X := fun _ : ι => nerve G) i x).app (op ⦋0⦌) v i')) i).trans ?_
    rw [mul_comm]
    exact congrArg₂ (· * ·) (Fintype.prod_congr _ _ fun q => congrArg nerveEquiv (hne q.1 q.2))
      (congrArg nerveEquiv hself)
  rw [e]
  exact OrderedMonoidModule.preservesSmallColimits_nerveMap hg (hmul r)

/-- The families of copies of `G`, with the products as operations. -/
def functor : FinPtd.{1} ⥤ PresentableFamily.subcategory.{w, 0}.Obj where
  obj n := ⟨n.card, fun _ => ⟨nerve G, inferInstance, hX⟩⟩
  map {m n} f := PrLTensor.familyHom (fun _ => ⟨nerve G, inferInstance, hX⟩)
    (fun _ => ⟨nerve G, inferInstance, hX⟩) f
    (fun j => product (ι := {i // (show Fin m.card → Option (Fin n.card) from f) i = some j}))
    fun _ => preservesColimitsSeparately_product hmul
  map_id n := by
    refine Subtype.ext (Sigma.ext rfl (heq_of_eq (funext fun j => Subtype.ext ?_)))
    apply (homEquiv' _ _).symm.injective
    refine ((homEquiv' _ _).symm_apply_apply _).trans
      (Eq.trans ?_ (CatFamily.operation_id (PresentableFamily.toCatFamily
        (show PresentableFamily.subcategory.{w, 0}.Obj from
          ⟨n.card, fun _ => ⟨nerve G, inferInstance, hX⟩⟩)) j).symm)
    let j' : Fin n.card := j
    exact hom_ext fun x => Fintype.prod_eq_single (⟨j', rfl⟩ : {i // some i = some j'})
      fun i hi => absurd (Subtype.ext (Option.some.inj i.2)) hi
  map_comp {l m n} f g := by
    refine Subtype.ext (Sigma.ext rfl (heq_of_eq (funext fun k => Subtype.ext ?_)))
    apply (homEquiv' _ _).symm.injective
    refine ((homEquiv' _ _).symm_apply_apply _).trans
      (Eq.trans ?_ (CatFamily.operation_comp
        (PrLTensor.familyHom (fun _ => ⟨nerve G, inferInstance, hX⟩)
          (fun _ => ⟨nerve G, inferInstance, hX⟩)
          (show Fin l.card → Option (Fin m.card) from f) (fun _ => product)
          fun _ => preservesColimitsSeparately_product hmul).1
        (PrLTensor.familyHom (fun _ => ⟨nerve G, inferInstance, hX⟩)
          (fun _ => ⟨nerve G, inferInstance, hX⟩)
          (show Fin m.card → Option (Fin n.card) from g) (fun _ => product)
          fun _ => preservesColimitsSeparately_product hmul).1 k).symm)
    refine hom_ext fun x => ?_
    let f' : Fin l.card → Option (Fin m.card) := f
    let g' : Fin m.card → Option (Fin n.card) := g
    let k' : Fin n.card := k
    let c (p : Σ j : {j // g' j = some k'}, {i // f' i = some j.1}) :
        {i // (f' i).bind g' = some k'} := ⟨p.2.1, Option.bind_eq_some_iff.2 ⟨p.1.1, p.2.2, p.1.2⟩⟩
    have hc : Function.Bijective c := by
      refine ⟨?_, fun i => ?_⟩
      · rintro ⟨⟨j, hj⟩, ⟨i, hi⟩⟩ ⟨⟨j', hj'⟩, ⟨i', hi'⟩⟩ h
        obtain rfl : i = i' := congrArg Subtype.val h
        obtain rfl : j = j' := Option.some.inj (hi.symm.trans hi')
        rfl
      · obtain ⟨j, hj, hk⟩ := Option.bind_eq_some_iff.1 i.2
        exact ⟨⟨⟨j, hk⟩, ⟨i.1, hj⟩⟩, rfl⟩
    exact (Fintype.prod_bijective c hc (fun p => nerveEquiv (x (c p))) (fun i => nerveEquiv (x i))
      fun _ => rfl).symm.trans (Fintype.prod_sigma _)

theorem operation_map {m n : FinPtd.{1}} (f : m ⟶ n) (j : Fin n.card) :
    CatFamily.operation ((functor hX hmul).map f).1 j =
      product (G := G) (ι := {i // (show Fin m.card → Option (Fin n.card) from f) i = some j}) :=
  CatFamily.operation_homMk (X := PresentableFamily.toCatFamily ((functor hX hmul).obj m))
    (Y := PresentableFamily.toCatFamily ((functor hX hmul).obj n)) f
    (fun j => product (ι := {i // (show Fin m.card → Option (Fin n.card) from f) i =
      some (show Fin n.card from j)})) j

/-- The families of copies of `G`, as a map to the operad. -/
def sectionMap : NFin.{1} ⟶ PrLTensor.{w, 0} :=
  nerveMap (functor hX hmul) ≫ CoherentNerve.ofNerve PresentableFamily.subcategory.{w, 0}.Obj

theorem sectionMap_proj : sectionMap hX hmul ≫ PrLTensor.proj = 𝟙 _ := by
  ext d x
  refine (Conjunction.proj_app d _).trans ?_
  exact (CoherentNerve.toNerveApp_ofOrderFunctor Conjunction.isConstantOnEdges_index _ _).trans rfl

theorem isOperadMap_sectionMap :
    IsOperadMap (𝟙 NFin.{1}) PrLTensor.proj.{w, 0} (sectionMap hX hmul) := by
  refine ⟨sectionMap_proj hX hmul, fun e he => ⟨?_, ?_⟩⟩
  · have h := ConcreteCategory.congr_hom (congr_app (sectionMap_proj hX hmul) (op ⦋1⦌)) e
    exact h.symm ▸ he.1
  · obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
    let f' : Fin x.card → Option (Fin y.card) := f
    have hf : FinPtd.IsInert f := he.1
    refine (congrArg (fun e => IsCoCartesianEdge PrLTensor.proj.{w, 0}
      ((CoherentNerve.ofNerve PresentableFamily.subcategory.{w, 0}.Obj).app (op ⦋1⦌) e))
        (nerveMap_app_mk₁ (functor hX hmul) f)).mpr
          (FurtherTheory.isCoCartesianEdge_of_projections ((functor hX hmul).map f) hf
            (fun _ _ _ => Iso.refl _) fun j i => ?_)
    let j' : Fin y.card := j
    let i' : {i // f' i = some j'} := i
    exact (operation_map hX hmul f j).trans (hom_ext fun x => Fintype.prod_eq_single i'
      fun l hl => absurd (Subtype.ext ((hf j').unique l.2 i'.2)) hl)

/-- **The nerve of an ordered commutative monoid**, as a presentable infinity-category with a
symmetric tensor product. -/
def base : PresentableBase.{w, 0} :=
  algebraOfOperadMap (isOperadMap_sectionMap hX hmul)

/-- The powers of the nerve, with the products. -/
def values : FinPtd.{0} ⥤ CatObj.{0} :=
  FinPtd.changeUniverse.{1, 0} ⋙ functor hX hmul ⋙
    CoherentNerve.underlying PresentableFamily.subcategory.{w, 0}.inclusion ⋙
      CoherentNerve.underlying CatFamily.product

theorem algebraDiagram_base :
    PrLTensor.algebraDiagram (base hX hmul) = strictDiagram (values hX hmul) := by
  rw [PrLTensor.algebraDiagram, base, algebraSection_algebraOfOperadMap]
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
  refine (congrArg (CatInftyTimes.product.app d)
    (CoherentNerve.ofOrderFunctor_comp_enriched _ _)).trans ?_
  exact CoherentNerve.ofOrderFunctor_comp_enriched _ _

/-- The powers of the nerve are the nerves of the powers. -/
def powersIso (i : FinPtd.{0}) : piSSet (fun _ : Fin i.card => nerve G) ≅
    nerve (OrderedElements.Fibre (OrderedMonoidModule.monoidFunctor G) i) where
  hom :=
    { app := fun d => ↾fun x => (show ComposableArrows
          (OrderedElements.Fibre (OrderedMonoidModule.monoidFunctor G) i) d.unop.len from
        { obj := fun t => ⟨fun l => (x l).obj t⟩
          map := fun h => ⟨fun l => leOfHom ((x l).map h)⟩ })
      naturality := fun _ _ _ => rfl }
  inv := piSSetLift fun l => nerveMap
    { obj := fun a => a.val l
      map := fun h => homOfLE (h.down l) }
  hom_inv_id := piSSet_hom_ext fun _ => hom_ext fun _ => rfl
  inv_hom_id := nerve_hom_ext_of_isThin fun _ => ComposableArrows.ext₀ rfl

/-- The powers of the nerve act on the families of elements of `G`. -/
def action : FurtherNotions.AssociatedMap.StrictAction (values hX hmul)
    (nerveMap (OrderedElements.π (OrderedMonoidModule.monoidFunctor G))) :=
  OrderedElements.strictAction (fun i => powersIso i) fun {i j} f x => by
    let f' : Fin i.card → Option (Fin j.card) := f
    let x' : ∀ _ : Fin i.card, (nerve G) _⦋0⦌ := x
    refine funext fun l : Fin j.card => ?_
    refine Eq.trans (b := ∏ a : {k // f' k = some l}, nerveEquiv (x' a.1)) rfl ?_
    exact (Finset.prod_subtype (Finset.univ.filter (f' · = some l))
      (fun k => by rw [Finset.mem_filter, and_iff_right (Finset.mem_univ k)])
        fun k => nerveEquiv (x' k)).symm.trans rfl

/-- **The symmetric monoidal infinity-category of the nerve** is the monoidal poset. -/
theorem exists_isClassifyingEquivalence : ∃ c, IsClassifyingEquivalence
    (PrLTensor.algebraDiagram (base hX hmul)) (OrderedMonoidModule.proj G) c := by
  rw [algebraDiagram_base]
  let τ := action hX hmul
  obtain ⟨c, hc, -⟩ := exists_isClassifyingEquivalence_strictDiagram
    (OrderedElements.isCoCartesianFibration_nerveMap_π _) τ.act τ.act_proj τ.act_natural
    τ.isCoCartesianEdge_act τ.exists_isEquivalence
  exact ⟨c, hc⟩

end ComplementaryLemmas.OrderedBase

end
