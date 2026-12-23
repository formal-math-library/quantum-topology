/-
Maps of operadic nerves along functors that preserve disjoint unions.
-/
import Canon.Lemmas.ChainFactorization.NerveEdges
import Canon.Lemmas.ChainFactorization.OperadicNerveFunctor
import Canon.Lemmas.InfinityCat.LinearTransform.ModuleFibration
import Canon.Lemmas.InfinityCat.OperadicNerveKan
import Canon.Lemmas.InfinityCat.OperadicNerveMonoidal

/-!
# Functors that preserve disjoint unions give symmetric monoidal maps of operadic nerves

If every finite family of objects has a disjoint union that a functor carries to a disjoint union,
the map of operadic nerves sends coCartesian edges to coCartesian edges: it does so for the pushes
of families, and every coCartesian edge differs from one of them by an equivalence.

## Main results

* `ChainFactorization.isSymMonFunctor_operadicNerveMap`.
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace ChainFactorization

/-- An isomorphism over the pointed finite sets sends coCartesian edges to coCartesian edges. -/
theorem isSymMonFunctor_iso_over {X Y : SSet.{u}} {p : X ⟶ NFin.{u}} {q : Y ⟶ NFin.{u}}
    (e : X ≅ Y) (h : e.hom ≫ q = p) : IsSymMonFunctor p q e.hom := by
  refine ⟨h, fun x hx => ?_⟩
  have sq : IsPullback e.inv q p (𝟙 NFin.{u}) :=
    IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id, ← h, e.inv_hom_id_assoc]⟩
  refine IsCoCartesianEdge.of_isPullback sq ?_
  have hxe : e.inv.app _ (e.hom.app _ x) = x := by
    rw [← CategoryTheory.comp_apply, ← NatTrans.comp_app, e.hom_inv_id]
    rfl
  rwa [hxe]

variable {C : Type (u + 1)} [Category.{u} C]
  {C' : Type (u + 1)} [Category.{u} C']
  [∀ X Y : C, TopologicalSpace (X ⟶ Y)] [∀ X Y : C', TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type u} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
  {U' : C' ⥤ Type u} {hC' : ∀ X Y Z : C', Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
  {G : C ⥤ C'}

/-- The image of the edge of a push is the edge of the push of the images. -/
theorem operadicNerveMap_app_edge (hG : KeepsDisjoint U U' G)
    (hcont : ∀ X Y : C, Continuous fun f : X ⟶ Y => G.map f) {X Y : Fam U hC} (F : X ⟶ Y) :
    (operadicNerveMap (hC' := hC') hG hcont).app _ (edge F) =
      edge ((familyFunctor (hC' := hC') hG).map F) := by
  refine (mapOfEnriched_app_edge _ F).trans ?_
  rw [underlying_familyEnrichedFunctor_map]
  rfl

/-- **A functor that preserves disjoint unions gives a symmetric monoidal map of operadic
nerves.** -/
theorem isSymMonFunctor_operadicNerveMap (hG : KeepsDisjoint U U' G)
    (hcont : ∀ X Y : C, Continuous fun f : X ⟶ Y => G.map f)
    (hU : ∀ (ι : Type) [Finite ι] (M : ι → C), ∃ (S : C) (inc : ∀ i, M i ⟶ S),
      IsDisjointUnion U M S inc ∧
        IsDisjointUnion U' (fun i => G.obj (M i)) (G.obj S) fun i => G.map (inc i)) :
    IsSymMonFunctor (proj U hC) (proj U' hC') (operadicNerveMap hG hcont) := by
  refine ⟨operadicNerveMap_comp_proj hG hcont, fun ε hε => ?_⟩
  refine isCoCartesianEdge_map_of_exists_lift
    (innerFibration_of_quasicategory_nerve (D := FinPtd.{u + 1}) _)
    (innerFibration_of_quasicategory_nerve (D := FinPtd.{u + 1}) _) _ (fun x f hf => ?_) hε
  have hf' : NFin.δ 1 f = NFin.pt (family x).1 :=
    hf.trans ((congrArg ((proj U hC).app _) (vertex_family x)).symm.trans
      (proj_app_vertex (family x)))
  obtain ⟨l, α, rfl⟩ := NFin.exists_mk₁_of_δ_one f hf'
  choose Y inc hY hY' using fun j : Fin l =>
    hU {i : Fin (family x).1 // α i = some j} fun i => (family x).2 i
  refine ⟨edge (Fam.pushHom (family x) α Y inc hY), (δ_one_edge _).trans (vertex_family x), ?_,
    isCoCartesianEdge_edge_pushHom _ α Y inc hY, ?_⟩
  · refine (proj_app_edge _).trans ?_
    rw [Fam.index_pushHom]
  rw [operadicNerveMap_app_edge]
  have he : (familyFunctor (hC' := hC') hG).map (Fam.pushHom (family x) α Y inc hY) =
      Fam.pushHom (familyObj G (family x)) α (fun j => G.obj (Y j))
        (fun j i => G.map (inc j i)) hY' := by
    refine Subtype.ext (funext fun i => ?_)
    change componentMap G ((Fam.pushHom (family x) α Y inc hY).1 i) = _
    rcases hi : α i with _ | j
    · rw [Fam.pushHom_apply_of_eq_none _ _ _ _ hY hi]
      exact (Fam.pushHom_apply_of_eq_none _ _ _ _ hY' hi).symm
    · rw [Fam.pushHom_apply_of_eq_some _ _ _ _ hY hi]
      exact (Fam.pushHom_apply_of_eq_some _ _ _ _ hY' hi).symm
  rw [he]
  exact isCoCartesianEdge_edge_pushHom (familyObj G (family x)) α _ _ hY'

end ChainFactorization
