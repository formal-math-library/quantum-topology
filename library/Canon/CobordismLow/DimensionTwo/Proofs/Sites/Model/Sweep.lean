import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Model.Labelled
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.EdgeParam

/-!
# Deformations natural in the simplices

A deformation gives to each simplex of a simplicial set, and to each map of parameters into that
simplex times the interval, a simplex of the target, compatibly in both.  Read along the edge
parameter it is a homotopy.  Placed labelled patches over each simplex times the interval, agreeing
on faces, are such a deformation into the labelled bordisms.

## Main definitions

* `CobordismLow.Sites.Sweep`, `CobordismLow.Sites.Sweep.homotopy`.
* `CobordismLow.Sites.Sweep.ofPatches`: the deformation of labelled patches.
* `CobordismLow.Sites.Sweep.lift`, `Sweep.comp`: into a subcomplex, along a map.

## Main results

* `CobordismLow.Sites.Sweep.isHomotopic`: its ends are homotopic.
* `CobordismLow.Sites.Sweep.finish`, `Sweep.isHomotopic_finish`: the end as a map.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Canon.Bordism HigherCat
open CobordismLow.DimensionTwo.Framed (labelType)
open CobordismLow.Opens (fieldBord)
open scoped unitInterval

noncomputable section

namespace CobordismLow.Sites

/-- A deformation of the simplices of `K` in `X`, natural in them and in the parameters. -/
structure Sweep (K X : SSet.{0}) where
  /-- The simplex along a map of parameters. -/
  value : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, K.obj L → ∀ ⦃b : ℕ⦄,
    C(Canon.TopologicalSimplex b, Canon.TopologicalSimplex L.unop.len × I) → X.obj (op ⦋b⦌)
  /-- It is natural in the parameters. -/
  map_value : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : K.obj L) ⦃b c : ℕ⦄ (α : ⦋c⦌ ⟶ ⦋b⦌)
    (w : C(Canon.TopologicalSimplex b, Canon.TopologicalSimplex L.unop.len × I)),
      X.map α.op (value x w) = value x (w.comp (Canon.TopologicalSimplex.map α))
  /-- It is natural in the simplices. -/
  value_map : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : K.obj L) ⦃b : ℕ⦄
    (w : C(Canon.TopologicalSimplex b, Canon.TopologicalSimplex L'.unop.len × I)),
      value (K.map f x) w =
        value x (((Canon.TopologicalSimplex.map f.unop).prodMap (ContinuousMap.id I)).comp w)

namespace Sweep

variable {K K' X : SSet.{0}} (H : Sweep K X)

/-- The homotopy along a deformation. -/
def homotopy : K ⊗ Δ[1] ⟶ X where
  app L := ↾fun z ↦ H.value z.1 (b := L.unop.len)
    ((ContinuousMap.id _).prodMk (edgeParam z.2))
  naturality L L' f := ConcreteCategory.hom_ext _ _ fun z ↦ by
    change H.value (K.map f z.1) ((ContinuousMap.id _).prodMk
      (edgeParam ((Δ[1] : SSet.{0}).map f z.2))) = X.map f _
    refine (H.value_map f z.1 _).trans (Eq.trans ?_
      (H.map_value z.1 (b := L.unop.len) (c := L'.unop.len) f.unop _).symm)
    rw [edgeParam_map]
    exact congrArg (H.value z.1 (b := L'.unop.len)) (ContinuousMap.ext fun s ↦ rfl)

/-- The start of the homotopy. -/
theorem ι₀_homotopy {u : K ⟶ X} (h : ∀ (L : SimplexCategoryᵒᵖ) (x : K.obj L),
    H.value x (b := L.unop.len) ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 0)) =
      u.app L x) :
    SSet.ι₀ ≫ H.homotopy = u :=
  SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun x ↦ by
    refine Eq.trans ?_ (h L x)
    change H.value x ((ContinuousMap.id _).prodMk (edgeParam ((SSet.ι₀ : K ⟶ _).app L x).2)) = _
    exact congrArg (H.value x (b := L.unop.len)) (ContinuousMap.ext fun s ↦
      Prod.ext rfl (Subtype.ext ((edgeParam_ι₀ x s).trans (by simp))))

/-- The end of the homotopy. -/
theorem ι₁_homotopy {v : K ⟶ X} (h : ∀ (L : SimplexCategoryᵒᵖ) (x : K.obj L),
    H.value x (b := L.unop.len) ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 1)) =
      v.app L x) :
    SSet.ι₁ ≫ H.homotopy = v :=
  SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun x ↦ by
    refine Eq.trans ?_ (h L x)
    change H.value x ((ContinuousMap.id _).prodMk (edgeParam ((SSet.ι₁ : K ⟶ _).app L x).2)) = _
    exact congrArg (H.value x (b := L.unop.len)) (ContinuousMap.ext fun s ↦
      Prod.ext rfl (Subtype.ext ((edgeParam_ι₁ x s).trans (by simp))))

include H in
/-- Maps joined by a deformation are homotopic. -/
theorem isHomotopic {u v : K ⟶ X}
    (h₀ : ∀ (L : SimplexCategoryᵒᵖ) (x : K.obj L), H.value x (b := L.unop.len)
      ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 0)) = u.app L x)
    (h₁ : ∀ (L : SimplexCategoryᵒᵖ) (x : K.obj L), H.value x (b := L.unop.len)
      ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 1)) = v.app L x) :
    Canon.IsHomotopic u v :=
  .of_homotopy H.homotopy (H.ι₀_homotopy h₀) (H.ι₁_homotopy h₁)

/-- The finish of a deformation is a map. -/
def finish : K ⟶ X where
  app L := ↾fun x ↦ H.value x (b := L.unop.len)
    ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 1))
  naturality L L' f := ConcreteCategory.hom_ext _ _ fun x ↦ by
    change H.value (K.map f x) _ = X.map f _
    refine (H.value_map f x _).trans (Eq.trans ?_
      (H.map_value x (b := L.unop.len) (c := L'.unop.len) f.unop _).symm)
    exact congrArg (H.value x (b := L'.unop.len)) (ContinuousMap.ext fun _ ↦ rfl)

/-- A map is homotopic to the finish of a deformation starting at it. -/
theorem isHomotopic_finish {u : K ⟶ X} (h₀ : ∀ (L : SimplexCategoryᵒᵖ) (x : K.obj L),
    H.value x (b := L.unop.len) ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 0)) =
      u.app L x) :
    Canon.IsHomotopic u H.finish :=
  H.isHomotopic h₀ fun _ _ ↦ rfl

/-- A deformation with all values in a subcomplex is one in it. -/
def lift (S : X.Subcomplex)
    (h : ∀ (L : SimplexCategoryᵒᵖ) (x : K.obj L) (b : ℕ)
      (w : C(Canon.TopologicalSimplex b, Canon.TopologicalSimplex L.unop.len × I)),
        H.value x w ∈ S.obj _) :
    Sweep K (S : SSet.{0}) where
  value L x b w := ⟨H.value x w, h L x b w⟩
  map_value _ x _ _ α w := Subtype.ext (H.map_value x α w)
  value_map _ _ f x _ w := Subtype.ext (H.value_map f x w)

/-- A deformation along a map of simplicial sets. -/
def comp (g : K' ⟶ K) : Sweep K' X where
  value L x _ w := H.value (g.app L x) w
  map_value _ _ _ _ α w := H.map_value _ α w
  value_map L _ f x _ w := (congrArg (fun y ↦ H.value y w)
    (NatTrans.naturality_apply g f x)).trans (H.value_map f (g.app L x) w)

section Patches

variable {d : Local.Index 2} {A : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, K.obj L →
    Patches (Canon.TopologicalSimplex L.unop.len × I) 2 (Bridge.toCanonGamma.obj d.1).card}
  {D : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, K.obj L →
    MovingGrid (Canon.TopologicalSimplex L.unop.len × I) fun i ↦ (d.2.unop i).len}
  (tag : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : K.obj L), Fin (A x).num →
    (Fin 2 → ℝ) × (Canon.TopologicalSimplex L.unop.len × I) → ℝ × ℝ)

/-- Placed labelled patches over each simplex times the interval, agreeing on faces, give a
deformation into the labelled bordisms. -/
def ofPatches (hA : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : K.obj L), (A x).IsPlaced (D x))
    (ha : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : K.obj L) i, ContinuousOn (tag x i) ((A x).dom i))
    (hface : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : K.obj L) ⦃b : ℕ⦄
      (w : C(Canon.TopologicalSimplex b, Canon.TopologicalSimplex L'.unop.len × I)),
        (hA (K.map f x)).labelled (ha (K.map f x)) (a := ⦋b⦌) w =
          (hA x).labelled (ha x) (a := ⦋b⦌)
            (((Canon.TopologicalSimplex.map f.unop).prodMap (ContinuousMap.id I)).comp w)) :
    Sweep K ((fieldBord labelType).obj d) where
  value _ x b w := (hA x).labelled (ha x) (a := ⦋b⦌) w
  map_value _ x b c α w := ((hA x).labelled_comp_map (ha x) (a := ⦋b⦌) (b := ⦋c⦌) w α).symm
  value_map := hface

end Patches

end Sweep

end CobordismLow.Sites
