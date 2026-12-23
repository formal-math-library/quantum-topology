import Canon.FactorizationHomology.Models.PushStrict
import Canon.Lemmas.InfinityCat.CoCartesian

/-!
# Simplices of families of manifolds over a fixed pointed set

A simplex of `MfldOp n` lies in the fibre of the structure map over the pointed set `⟨m⟩` exactly
when all its families have `m` members and all the morphisms of its continuous families of
morphisms have the identity of `⟨m⟩` as index map.

## Main definitions and results

* `FactorizationHomology.MfldOp.IsOver m σ`: the simplicial functor `σ` from a simplicial
  thickening to the simplicial category of families has families with `m` members and index
  maps the identity.
* `FactorizationHomology.MfldOp.isOver_of_mem_ofSimplex`,
  `FactorizationHomology.MfldOp.mem_ofSimplex_of_isOver`: a simplex of `MfldOp n` has this
  property if and only if the structure map sends it to a degeneracy of the vertex `⟨m⟩`.
-/

universe u

open CategoryTheory Simplicial SimplicialCategory Opposite

namespace FactorizationHomology

namespace MfldOp

variable {n : ℕ}

/-- A simplicial functor `σ` from the simplicial thickening of a linear order to the simplicial
category of finite families of manifolds *lies over the pointed set `⟨m⟩`*: each of its families
has `m` members, and every morphism in its continuous families of morphisms sends the member of
index `i` of its source into the member of index `i` of its target. -/
structure IsOver (m : ℕ) {J : Type u} [LinearOrder J]
    (σ : EnrichedFunctor SSet.{u} (SimplicialThickening J) (MfldOp.Fam.{u} n)) : Prop where
  /-- Each family of the simplicial functor has `m` members. -/
  card : ∀ a : J, (σ.obj ⟨a⟩).1 = m
  /-- Every morphism in the continuous families of the simplicial functor has the identity as
  index map. -/
  index : ∀ (a b : J) (d : SimplexCategoryᵒᵖ) (v : (CoherentNerve.Chains a b).obj d)
    (t : stdSimplex ℝ (Fin (d.unop.len + 1))) (i : Fin (σ.obj ⟨a⟩).1),
    Fam.Hom.index (Fam.simplexMap ((σ.map ⟨a⟩ ⟨b⟩).app d v) t) i =
      some (Fin.cast ((card a).trans (card b).symm) i)

/-- A map of pointed finite sets that comes from an equality of their numbers of points is
the identification of the two sets. -/
theorem finPtd_eqToHom_apply {k l : ℕ} (h : k = l) (i : Fin k) :
    (eqToHom (congrArg InfinityCat.FinPtd.of h) :
      InfinityCat.FinPtd.of.{u + 1} k ⟶ InfinityCat.FinPtd.of l) i = some (Fin.cast h i) := by
  subst h
  rfl

/-- Two functors all of whose objects are equal to one object `A`, and all of whose maps are
the identifications of these objects, are equal. -/
theorem functor_eq_of_map_eq_eqToHom {C D : Type*} [Category C] [Category D] {F G : C ⥤ D}
    {A : D} (hF : ∀ i, F.obj i = A) (hG : ∀ i, G.obj i = A)
    (hFm : ∀ (i j : C) (g : i ⟶ j), F.map g = eqToHom ((hF i).trans (hF j).symm))
    (hGm : ∀ (i j : C) (g : i ⟶ j), G.map g = eqToHom ((hG i).trans (hG j).symm)) : F = G := by
  refine CategoryTheory.Functor.ext (fun i => (hF i).trans (hG i).symm) fun i j g => ?_
  rw [hFm, hGm, eqToHom_trans, eqToHom_trans]

/-- A chain of composable maps of pointed finite sets is a degeneracy of the vertex `⟨m⟩` of
the nerve exactly when all its objects are `⟨m⟩` and all its maps are identifications. -/
theorem nFin_map_pt_eq_iff {m : ℕ} {d : SimplexCategoryᵒᵖ} (f : d.unop ⟶ ⦋0⦌)
    (G : ComposableArrows InfinityCat.FinPtd.{u + 1} d.unop.len) :
    (InfinityCat.NFin.{u + 1}).map f.op (InfinityCat.NFin.pt m) = G ↔
      ∃ hobj : ∀ i, G.obj i = InfinityCat.FinPtd.of m,
        ∀ (i j : Fin (d.unop.len + 1)) (g : i ⟶ j),
          G.map g = eqToHom ((hobj i).trans (hobj j).symm) := by
  constructor
  · rintro rfl
    exact ⟨fun _ => rfl, fun _ _ _ => rfl⟩
  · rintro ⟨hobj, hmap⟩
    exact functor_eq_of_map_eq_eqToHom (A := InfinityCat.FinPtd.of m)
      (F := (InfinityCat.NFin.{u + 1}).map f.op (InfinityCat.NFin.pt m))
      (fun _ => rfl) hobj (fun _ _ _ => rfl) hmap

/-- Every morphism in the continuous families of a simplicial functor from a simplicial
thickening to the families of manifolds has the same index map as the morphism at the path
without intermediate vertex. -/
theorem index_simplexMap_eq_orderFunctor_map {J : Type u} [LinearOrder J]
    (σ : EnrichedFunctor SSet.{u} (SimplicialThickening J) (MfldOp.Fam.{u} n)) {a b : J}
    (hab : a ≤ b) (d : SimplexCategoryᵒᵖ) (v : (CoherentNerve.Chains a b).obj d)
    (t : stdSimplex ℝ (Fin (d.unop.len + 1))) :
    Fam.Hom.index (Fam.simplexMap ((σ.map ⟨a⟩ ⟨b⟩).app d v) t) =
      (CoherentNerve.orderFunctor (Fam.isConstantOnEdges_indexFunctor n) σ).map (homOfLE hab) := by
  refine (Fam.over_indexFunctor_iff (X := σ.obj ⟨a⟩) (Y := σ.obj ⟨b⟩)
    ((CoherentNerve.orderFunctor (Fam.isConstantOnEdges_indexFunctor n) σ).map (homOfLE hab))
    ((σ.map ⟨a⟩ ⟨b⟩).app d v)).1 (fun i => ?_) t
  have h1 : (sHom (σ.obj ⟨a⟩) (σ.obj ⟨b⟩)).map (SimplexCategory.const ⦋0⦌ d.unop i).op
      ((σ.map ⟨a⟩ ⟨b⟩).app d v) = (σ.map ⟨a⟩ ⟨b⟩).app (op ⦋0⦌)
        ((CoherentNerve.Chains a b).map (SimplexCategory.const ⦋0⦌ d.unop i).op v) :=
    (NatTrans.naturality_apply (σ.map ⟨a⟩ ⟨b⟩) _ v).symm
  obtain ⟨p, hp⟩ := (homEquiv' (SimplicialThickening.mk a) (SimplicialThickening.mk b)).surjective
    ((CoherentNerve.Chains a b).map (SimplexCategory.const ⦋0⦌ d.unop i).op v)
  rw [h1, ← hp, ← CoherentNerve.underlying_map]
  refine (CoherentNerve.map_underlying_eq_of_hom (Fam.isConstantOnEdges_indexFunctor n) σ
    (p := CoherentNerve.edgePath a b hab) (q := p) ⟨⟨⟨?_⟩⟩⟩).symm
  intro k hk
  rcases hk with rfl | rfl
  · exact p.left
  · exact p.right

/-- A simplex of `MfldOp n` that the structure map sends to a degeneracy of the vertex `⟨m⟩` of
the nerve of pointed finite sets lies over the pointed set `⟨m⟩`. -/
theorem isOver_of_mem_ofSimplex {m : ℕ} {d : SimplexCategoryᵒᵖ} {σ : (MfldOp.{u} n).obj d}
    (h : (proj n).app d σ ∈
      (SSet.Subcomplex.ofSimplex (InfinityCat.NFin.pt.{u + 1} m)).obj d) :
    IsOver m σ := by
  obtain ⟨f, hf⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).1 h
  obtain ⟨hobj, hmap⟩ := (nFin_map_pt_eq_iff f _).1 hf
  have hcard : ∀ a : ULift.{u} (Fin (d.unop.len + 1)), (σ.obj ⟨a⟩).1 = m := fun a =>
    congrArg ULift.down (hobj a.down)
  refine ⟨hcard, fun a b d' v t i => ?_⟩
  have hab : a ≤ b := SimplicialThickening.Path.le (v.obj 0)
  rw [index_simplexMap_eq_orderFunctor_map σ hab d' v t]
  exact (congrFun (hmap a.down b.down (homOfLE hab)) i).trans
    (finPtd_eqToHom_apply ((hcard a).trans (hcard b).symm) i)

/-- The structure map sends a simplex of `MfldOp n` that lies over the pointed set `⟨m⟩` to a
degeneracy of the vertex `⟨m⟩` of the nerve of pointed finite sets. -/
theorem mem_ofSimplex_of_isOver {m : ℕ} {d : SimplexCategoryᵒᵖ} {σ : (MfldOp.{u} n).obj d}
    (h : IsOver m σ) :
    (proj n).app d σ ∈ (SSet.Subcomplex.ofSimplex (InfinityCat.NFin.pt.{u + 1} m)).obj d := by
  refine (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨SimplexCategory.const d.unop ⦋0⦌ 0, ?_⟩
  refine (nFin_map_pt_eq_iff _ _).2
    ⟨fun i => congrArg InfinityCat.FinPtd.of (h.card ⟨i⟩), fun i j g => ?_⟩
  have hab : (ULift.up i : ULift.{u} (Fin (d.unop.len + 1))) ≤ ULift.up j :=
    ULift.up_le.2 (leOfHom g)
  have h1 := index_simplexMap_eq_orderFunctor_map σ hab (op ⦋0⦌)
    (CoherentNerve.Chains.edge _ _ hab (op ⦋0⦌)) default
  refine Eq.trans ?_ (h1.symm.trans ?_)
  · rfl
  · funext k
    exact (h.index _ _ _ _ _ k).trans
      (finPtd_eqToHom_apply ((h.card ⟨i⟩).trans (h.card ⟨j⟩).symm) k).symm

end MfldOp

end FactorizationHomology
