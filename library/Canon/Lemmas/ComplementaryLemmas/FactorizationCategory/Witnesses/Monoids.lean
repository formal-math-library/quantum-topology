import Canon.Lemmas.ComplementaryLemmas.FactorizationCategory.OfPresentable
import Canon.Lemmas.ComplementaryLemmas.FactorizationCategory.Witnesses.PowerSets
import Mathlib.Algebra.Category.MonCat.Basic

/-!
# Systems of commutative monoids over finite sets

A functor from the finite sets of points to commutative monoids gives a functor from the finite
families of finite sets to the families of sets: a morphism that joins disjoint sets multiplies the
images of the elements.  The infinity-categories of subsets of these monoids are a family over the
pointed finite sets, as for a lax factorization category.

## Main definitions and results

* `ComplementaryLemmas.monoidFamilies` and `ComplementaryLemmas.monoidSubsets`
* `ComplementaryLemmas.mem_map_join`: the product of two sets of elements over disjoint sets.
* `ComplementaryLemmas.monoidOn`: a commutative monoid over some of the finite sets.
-/

open CategoryTheory SSet Simplicial Opposite InfinityCat

noncomputable section

namespace ComplementaryLemmas

variable {P : Type} (A : Finset P ⥤ CommMonCat.{0})

/-- The families of monoids of a system of commutative monoids, with the products of the images. -/
def monoidFamilies : PointFamily P ⥤ TypeProd where
  obj S := ⟨S.card, fun i => A.obj (S.set i)⟩
  map {S T} f := ⟨f.map, fun j x => ∏ i, if h : f.map i = some j then
    (A.map (homOfLE (f.subset h))).hom (x i h) else 1⟩
  map_id S := TypeProd.hom_ext rfl fun j x => by
    refine (Finset.prod_eq_single j (fun i _ hne => dif_neg fun h => hne ?_)
      fun h => absurd (Finset.mem_univ j) h).trans ((dif_pos rfl).trans ?_)
    · exact Option.some.inj h
    · exact ConcreteCategory.congr_hom (A.map_id (S.set j)) (x j rfl)
  map_comp {S T U} f g := TypeProd.hom_ext rfl fun k x => by
    have hc {i j} (h : f.map i = some j ∧ g.map j = some k) : (f ≫ g).map i = some k :=
      (congrArg (·.bind g.map) h.1).trans h.2
    change (∏ i, if h : (f ≫ g).map i = some k then
        (A.map (homOfLE ((f ≫ g).subset h))).hom (x i h) else 1) =
      ∏ j, if h : g.map j = some k then (A.map (homOfLE (g.subset h))).hom
        (∏ i, if h' : f.map i = some j then
          (A.map (homOfLE (f.subset h'))).hom (x i (hc ⟨h', h⟩)) else 1) else 1
    refine Eq.trans ?_ (Eq.symm (Finset.prod_congr rfl (g := fun j => ∏ i,
      if h : f.map i = some j ∧ g.map j = some k then
        (A.map (homOfLE ((f ≫ g).subset (hc h)))).hom (x i (hc h)) else 1) fun j _ => ?_))
    · rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases h : (f ≫ g).map i = some k
      · obtain ⟨j, hj, hjk⟩ := Option.bind_eq_some_iff.1 h
        exact (dif_pos h).trans (Eq.symm ((Finset.prod_eq_single j (fun j' _ hne => dif_neg
          fun h' => hne (Option.some.inj (h'.1.symm.trans hj))) fun h' =>
            absurd (Finset.mem_univ j) h').trans (dif_pos ⟨hj, hjk⟩)))
      · exact (dif_neg h).trans (Eq.symm (Finset.prod_eq_one fun j _ => dif_neg fun h' =>
          h (hc h')))
    · by_cases hj : g.map j = some k
      · refine (dif_pos hj).trans ((map_prod (A.map (homOfLE (g.subset hj))).hom _ _).trans
          (Finset.prod_congr rfl fun i _ => ?_))
        by_cases hi : f.map i = some j
        · rw [dif_pos hi, dif_pos ⟨hi, hj⟩]
          exact (ConcreteCategory.congr_hom (A.map_comp (homOfLE (f.subset hi))
            (homOfLE (g.subset hj))) _).symm
        · rw [dif_neg hi, dif_neg fun h => hi h.1, map_one]
      · exact (dif_neg hj).trans (Finset.prod_eq_one fun i _ => dif_neg fun h => hj h.2).symm

/-- A chain of families of finite sets as a chain of families of sets. -/
def setsMap (H : PointFamily P ⥤ TypeProd) :
    SSet.uliftFunctor.{1, 0}.obj (nerve (PointFamily P)) ⟶ nerve TypeProd where
  app d := ↾fun x => (x.down : ComposableArrows (PointFamily P) d.unop.len) ⋙ H
  naturality _ _ _ := rfl

/-- The subsets of the monoids of a system, as presentable infinity-categories. -/
abbrev monoidSubsets : SSet.uliftFunctor.{1, 0}.obj (nerve (PointFamily P)) ⟶ PrLTensor.{0, 0} :=
  setsMap (monoidFamilies A) ≫ PowerSets.map

/-- They lie over the indices of the families. -/
theorem monoidSubsets_proj : monoidSubsets A ≫ PrLTensor.proj = PointFamily.toNFinSucc P :=
  (Category.assoc _ _ _).trans (congrArg (setsMap (monoidFamilies A) ≫ ·) PowerSets.map_proj)

/-- The edge of a morphism of families. -/
theorem setsMap_mk₁ (H : PointFamily P ⥤ TypeProd) {S T : PointFamily P} (f : S ⟶ T) :
    (setsMap H).app (op ⦋1⦌) ⟨(ComposableArrows.mk₁ f : (nerve (PointFamily P)) _⦋1⦌)⟩ =
      (ComposableArrows.mk₁ (H.map f) : (nerve TypeProd) _⦋1⦌) :=
  ComposableArrows.ext₁ rfl rfl ((Category.comp_id _).trans (Category.id_comp _)).symm

/-- Forgetting members is a projection. -/
theorem isCoCartesianEdge_monoidSubsets (e : (nerve (PointFamily P)) _⦋1⦌)
    (he : PointFamily.IsUnionEdge e) (hi : NFin.IsInertEdge ((PointFamily.toNFin P).app _ e)) :
    IsCoCartesianEdge PrLTensor.proj ((monoidSubsets A).app _ ⟨e⟩) := by
  obtain ⟨S, T, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  have hf : ∀ j : Fin T.card, ∃! i : Fin S.card, f.map i = some j := hi
  refine (PowerSets.isOperadMap_map.2 ((setsMap (monoidFamilies A)).app (op ⦋1⦌)
    ⟨(ComposableArrows.mk₁ f : (nerve (PointFamily P)) _⦋1⦌)⟩) ⟨hf,
      (congrArg (IsCoCartesianEdge TypeProd.proj) (setsMap_mk₁ (monoidFamilies A) f)).mpr
        ((TypeProd.isCoCartesianEdge_mk₁_iff ((monoidFamilies A).map f)).2
          fun (j : Fin T.card) => ?_)⟩).2
  obtain ⟨i, hi, hu⟩ := hf j
  have hST : S.set i = T.set j := (f.subset hi).antisymm fun p hp => by
    obtain ⟨i', hi', hp'⟩ := he j p hp
    obtain rfl := hu i' hi'
    exact hp'
  have : IsIso (homOfLE (f.subset hi)) := ⟨homOfLE hST.ge, rfl, rfl⟩
  have hb := ConcreteCategory.bijective_of_isIso (A.map (homOfLE (f.subset hi)))
  have key (x : ∀ i', f.map i' = some j → A.obj (S.set i')) :
      (show A.obj (T.set j) from ((monoidFamilies A).map f).map j x) =
        (A.map (homOfLE (f.subset hi))).hom (x i hi) :=
    (Finset.prod_eq_single i (fun i' _ hne => dif_neg fun h => hne (hu i' h))
      fun h => absurd (Finset.mem_univ i) h).trans (dif_pos hi)
  refine ⟨fun x y hxy => funext fun i' => funext fun hi' => ?_, fun a => ?_⟩
  · obtain rfl := hu i' hi'
    exact hb.1 ((key x).symm.trans (hxy.trans (key y)))
  · obtain ⟨b, hb⟩ := hb.2 a
    exact ⟨fun i' hi' => hu i' hi' ▸ b, (key _).trans hb⟩

/-- The morphism that joins two disjoint sets and adds points. -/
def PointFamily.join {S : Fin 2 → Finset P} {U : Finset P} (hU : ∀ i, S i ⊆ U)
    (h : Disjoint (S 0) (S 1)) : (⟨2, S⟩ : PointFamily P) ⟶ PointFamily.single U where
  map _ := some (0 : Fin 1)
  subset {i _} _ := hU i
  disjoint {i i' _} _ _ := (Fin.forall_fin_two.2
    ⟨Fin.forall_fin_two.2 ⟨fun hne => absurd rfl hne, fun _ => h⟩,
      Fin.forall_fin_two.2 ⟨fun _ => h.symm, fun hne => absurd rfl hne⟩⟩ :
    ∀ i i' : Fin 2, i ≠ i' → Disjoint (S i) (S i')) i i'

/-- The product of two sets of elements over disjoint sets is the set of products. -/
theorem mem_map_join {S : Fin 2 → Finset P} {U : Finset P} (hU : ∀ i, S i ⊆ U)
    (h : Disjoint (S 0) (S 1)) (s : ∀ i, Set (A.obj (S i))) (m : A.obj U) :
    m ∈ (show Set (A.obj U) from
      (monoidFamilies A ⋙ subsetsOrder).map (PointFamily.join hU h) s (0 : Fin 1)) ↔
      ∃ a ∈ s 0, ∃ b ∈ s 1,
        (A.map (homOfLE (hU 0))).hom a * (A.map (homOfLE (hU 1))).hom b = m := by
  let j : Fin (PointFamily.single U).card := (0 : Fin 1)
  have key (x : ∀ i : Fin 2, some j = some j → A.obj (S i)) :
      (show A.obj U from ((monoidFamilies A).map (PointFamily.join hU h)).map j x) =
        (A.map (homOfLE (hU 0))).hom (x 0 rfl) * (A.map (homOfLE (hU 1))).hom (x 1 rfl) :=
    (Fin.prod_univ_two (M := A.obj U) fun i : Fin 2 =>
      if hi : (PointFamily.join hU h).map i = some j then
        (A.map (homOfLE ((PointFamily.join hU h).subset hi))).hom (x i hi) else 1).trans
          (congrArg₂ (· * ·) (dif_pos rfl) (dif_pos rfl))
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, hx (0 : Fin 2) rfl, _, hx (1 : Fin 2) rfl, (key x).symm⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    let x : ∀ i : Fin 2, some j = some j → A.obj (S i) := fun i _ =>
      match i with
      | 0 => a
      | 1 => b
    exact ⟨x, fun i _ => match i with
      | (0 : Fin 2) => ha
      | (1 : Fin 2) => hb, key x⟩

section Convex

variable (M : Type) [CommMonoid M] (c : Finset P → Prop)
  (hc : ∀ ⦃S T U : Finset P⦄, S ⊆ T → T ⊆ U → c S → c U → c T)

open Classical in
/-- A commutative monoid over the finite sets with a property that holds between any two sets that
have it.  The other finite sets have the trivial monoid. -/
def monoidOn : Finset P ⥤ CommMonCat.{0} where
  obj S := CommMonCat.of (PLift (c S) → M)
  map {S _} _ := CommMonCat.ofHom
    { toFun := fun x _ => if h : c S then x ⟨h⟩ else 1
      map_one' := funext fun _ => by simp
      map_mul' := fun x y => funext fun _ => by by_cases h : c S <;> simp [h] }
  map_id S := CommMonCat.hom_ext (MonoidHom.ext fun x => funext fun h => dif_pos h.down)
  map_comp {S T U} f g := CommMonCat.hom_ext (MonoidHom.ext fun x => funext fun h => by
    change (if h : c S then x ⟨h⟩ else 1) =
      if _ : c T then if h : c S then x ⟨h⟩ else 1 else 1
    by_cases hS : c S
    · simp [hc (leOfHom f) (leOfHom g) hS h.down]
    · simp [hS])

/-- Between sets with the property the monoid does not change. -/
theorem monoidOn_map {S T : Finset P} (f : S ⟶ T) (hS : c S) (m : M) :
    ((monoidOn M c hc).map f).hom (fun _ => m : PLift (c S) → M) =
      (fun _ => m : PLift (c T) → M) :=
  funext fun _ => dif_pos hS

end Convex

end ComplementaryLemmas

end
