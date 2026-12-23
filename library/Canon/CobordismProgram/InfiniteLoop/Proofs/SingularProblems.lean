import Canon.CobordismProgram.Submanifolds.Proofs.FamilySpace
import Canon.Models.WeakEquivalence.Lifting

/-!
# Lifting problems of singular simplicial sets

A map of the boundary of a standard simplex into a singular simplicial set is a continuous map
of the boundary of the topological simplex, and a continuous homotopy over a topological simplex
gives a homotopy of singular simplices.

## Main definitions

* `CobordismProgram.singularBoundary γ`, `CobordismProgram.singularHomotopy K`.

## Main results

* `CobordismProgram.exists_eq_singularBoundary`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open CobordismProgram.Submanifolds WeakEquivalence
open scoped unitInterval

noncomputable section

namespace CobordismProgram

variable {Z W : TopCat.{0}} {l : ℕ}

/-- The map of the boundary of a standard simplex of a map of the topological boundary. -/
def singularBoundary (γ : C(simplexBoundary l, Z)) : (∂Δ[l] : SSet.{0}) ⟶ TopCat.toSSet.obj Z where
  app _ := ↾fun x => (Z.toSSetObjEquiv _).symm (γ.comp (FamilyClass.boundaryMap x))
  naturality _ L' α := ConcreteCategory.hom_ext _ _ fun x =>
    (Z.toSSetObjEquiv L').injective (ContinuousMap.ext fun s =>
      congrArg γ (Subtype.ext (FamilyClass.simplexMap_map α x.1 s)))

/-- A simplex of a singular simplicial set takes at a simplex of the standard simplex the values
of its map of topological simplices. -/
theorem app_ofMap {H : C(Simplex l, Z)} (L : SimplexCategoryᵒᵖ) (x : (Δ[l] : SSet.{0}).obj L) :
    (ofMap H).app L x = (Z.toSSetObjEquiv L).symm (H.comp (FamilyClass.simplexMap x)) := by
  obtain ⟨g, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective x
  have e : (ofMap H).app L (SSet.stdSimplex.objEquiv.symm g) =
      (TopCat.toSSet.obj Z).map g.op (SSet.yonedaEquiv (ofMap H)) :=
    (congrArg ((ofMap H).app L)
      (SSet.stdSimplex.objEquiv.injective (Category.comp_id g).symm)).trans
        (NatTrans.naturality_apply (ofMap H) g.op _)
  refine e.trans ((Z.toSSetObjEquiv L).injective (ContinuousMap.ext fun s => ?_))
  rw [ofMap, Equiv.apply_symm_apply]
  rfl

/-- On the boundary a simplex is its restriction. -/
theorem ι_comp_ofMap (H : C(Simplex l, Z)) :
    ∂Δ[l].ι ≫ ofMap H = singularBoundary (H.comp ⟨Subtype.val, continuous_subtype_val⟩) := by
  ext L x
  exact app_ofMap L x.1

/-- Composing with a continuous map. -/
theorem singularBoundary_comp_map (γ : C(simplexBoundary l, Z)) (g : Z ⟶ W) :
    singularBoundary γ ≫ TopCat.toSSet.map g = singularBoundary (g.hom.comp γ) := by
  ext L x
  exact (W.toSSetObjEquiv L).injective (ContinuousMap.ext fun _ => rfl)

/-- Composing a simplex with a continuous map. -/
theorem ofMap_comp_map (H : C(Simplex l, Z)) (g : Z ⟶ W) :
    ofMap H ≫ TopCat.toSSet.map g = ofMap (g.hom.comp H) :=
  toMap_injective (ContinuousMap.ext fun y => by
    rw [toMap_comp_map, toMap_ofMap, toMap_ofMap]
    rfl)

/-- A map of the topological boundary on a face. -/
theorem toMap_singularBoundary_face {m : ℕ} (γ : C(simplexBoundary (m + 1), Z)) (i : Fin (m + 2))
    (y : Simplex m) :
    toMap (SSet.boundary.ι i ≫ singularBoundary γ) y = γ ⟨face i y, face_mem_boundary i y⟩ := by
  refine congrArg γ (Subtype.ext (Subtype.ext ?_))
  exact Canon.TopologicalSimplex.map_δ_apply i y

/-- The maps of the boundary are those of the topological boundary. -/
theorem singularBoundary_injective :
    Function.Injective (singularBoundary (Z := Z) (l := l)) := fun γ γ' h => by
  cases l with
  | zero =>
    have := isEmpty_simplexBoundary_zero
    exact ContinuousMap.ext fun s => isEmptyElim s
  | succ m =>
    refine ContinuousMap.ext fun ⟨s, i, hi⟩ => ?_
    obtain ⟨y, rfl⟩ := exists_face_eq i s hi
    exact (toMap_singularBoundary_face γ i y).symm.trans
      ((congrArg (fun φ => toMap (SSet.boundary.ι i ≫ φ) y) h).trans
        (toMap_singularBoundary_face γ' i y))

/-- Every map of the boundary into a singular simplicial set comes from the topological
boundary. -/
theorem exists_eq_singularBoundary (u : (∂Δ[l] : SSet.{0}) ⟶ TopCat.toSSet.obj Z) :
    ∃ γ, singularBoundary γ = u := by
  cases l with
  | zero =>
    have := isEmpty_simplexBoundary_zero
    exact ⟨⟨fun z => isEmptyElim z, continuous_of_const fun z => isEmptyElim z⟩,
      SSet.boundary.hom_ext₀⟩
  | succ m =>
    refine ⟨boundaryMap u, SSet.boundary.hom_ext fun i => toMap_injective
      (ContinuousMap.ext fun y => ?_)⟩
    exact (toMap_singularBoundary_face _ i y).trans (boundaryMap_face u i y)

/-- A homotopy over a topological simplex as a homotopy of singular simplices. -/
def singularHomotopy (K : C(Simplex l × I, Z)) :
    (Δ[l] : SSet.{0}) ⊗ Δ[1] ⟶ TopCat.toSSet.obj Z where
  app _ := ↾fun z => (Z.toSSetObjEquiv _).symm
    (K.comp ((FamilyClass.simplexMap z.1).prodMk
      (FamilyClass.intervalPoint.comp (FamilyClass.simplexMap z.2))))
  naturality _ L' α := ConcreteCategory.hom_ext _ _ fun z =>
    (Z.toSSetObjEquiv L').injective (ContinuousMap.ext fun s => congrArg K (Prod.ext
      (FamilyClass.simplexMap_map α z.1 s)
      (congrArg FamilyClass.intervalPoint (FamilyClass.simplexMap_map α z.2 s))))

/-- The parameter of a constant simplex of the interval is the vertex. -/
theorem intervalPoint_const (L : SimplexCategoryᵒᵖ) (s : Simplex L.unop.len) :
    FamilyClass.intervalPoint (FamilyClass.simplexMap
        (SSet.stdSimplex.const 1 0 L : (Δ[1] : SSet.{0}).obj L) s) = 0 ∧
      FamilyClass.intervalPoint (FamilyClass.simplexMap
        (SSet.stdSimplex.const 1 1 L : (Δ[1] : SSet.{0}).obj L) s) = 1 := by
  have hc : ∀ (j : Fin 2) k,
      (SSet.stdSimplex.objEquiv (SSet.stdSimplex.const 1 j L :
        (Δ[1] : SSet.{0}).obj L)).toOrderHom k = j := fun j k => rfl
  refine ⟨Subtype.ext (FamilyClass.map_apply_eq_zero _ s (j := (1 : Fin 2)) fun k hk =>
    absurd ((hc 0 k).symm.trans hk) zero_ne_one), Subtype.ext ?_⟩
  have h := (Canon.TopologicalSimplex.map (SSet.stdSimplex.objEquiv
    (SSet.stdSimplex.const 1 1 L : (Δ[1] : SSet.{0}).obj L)) s).2.2
  rw [Fin.sum_univ_two, FamilyClass.map_apply_eq_zero _ s (j := (0 : Fin 2)) (fun k hk =>
    absurd ((hc 1 k).symm.trans hk) one_ne_zero), zero_add] at h
  exact h

/-- The start of a homotopy. -/
theorem ι₀_singularHomotopy (K : C(Simplex l × I, Z)) (H : C(Simplex l, Z))
    (h : ∀ s, K (s, 0) = H s) : SSet.ι₀ ≫ singularHomotopy K = ofMap H := by
  ext L x
  refine ((Z.toSSetObjEquiv L).injective (ContinuousMap.ext fun s => ?_)).trans (app_ofMap L x).symm
  exact (congrArg (fun t => K (FamilyClass.simplexMap x s, t))
    (intervalPoint_const L s).1).trans (h _)

/-- The end of a homotopy. -/
theorem ι₁_singularHomotopy (K : C(Simplex l × I, Z)) (H : C(Simplex l, Z))
    (h : ∀ s, K (s, 1) = H s) : SSet.ι₁ ≫ singularHomotopy K = ofMap H := by
  ext L x
  refine ((Z.toSSetObjEquiv L).injective (ContinuousMap.ext fun s => ?_)).trans (app_ofMap L x).symm
  exact (congrArg (fun t => K (FamilyClass.simplexMap x s, t))
    (intervalPoint_const L s).2).trans (h _)

/-- A homotopy that is constant on the boundary. -/
theorem whiskerRight_singularHomotopy (K : C(Simplex l × I, Z)) (γ : C(simplexBoundary l, Z))
    (h : ∀ (s : simplexBoundary l) t, K (s.1, t) = γ s) :
    ∂Δ[l].ι ▷ Δ[1] ≫ singularHomotopy K = fst _ _ ≫ singularBoundary γ := by
  ext L z
  exact (Z.toSSetObjEquiv L).injective (ContinuousMap.ext fun s =>
    h (FamilyClass.boundaryMap z.1 s) _)

end CobordismProgram
