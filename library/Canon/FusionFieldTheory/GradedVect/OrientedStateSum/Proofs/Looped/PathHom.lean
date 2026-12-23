/-
The morphisms of the homotopy category given by paths of objects.
-/
import Canon.Lemmas.HigherCat.EdgeClass
import Canon.Lemmas.HigherCat.HoCatSegalSpace

/-!
# Morphisms of paths of objects

In the homotopy category of a multisimplicial space, without a Segal condition, a path of objects
from `a` to `b` gives a morphism, the class of the degenerate arrow at `a` with the path to `b`.
It is invertible: a doubly degenerate triangle with three paths from its vertices composes
degenerate arrows with paths, and the degenerate arrow with one path on both sides is an identity.

## Main definitions

* `FusionFieldTheory.pathHom`: the morphism of a path.

## Main results

* `FusionFieldTheory.isIso_pathHom`: it is an isomorphism.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

noncomputable section

namespace FusionFieldTheory

variable {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 1)} {x a b c : X.Obj}

/-- The degenerate arrow on `x` with paths of objects from `x` to `a` and to `b`. -/
def degenerateArrow (p q : Δ[1] ⟶ X.zeroSlice _⦋0⦌)
    (hp₀ : intervalVertex 0 ≫ p = SSet.const (X.objZero x))
    (hp₁ : intervalVertex 1 ≫ p = SSet.const (X.objZero a))
    (hq₀ : intervalVertex 0 ≫ q = SSet.const (X.objZero x))
    (hq₁ : intervalVertex 1 ≫ q = SSet.const (X.objZero b)) : (X.homSpace a b).Obj :=
  SSet.yonedaEquiv (mapSpace.pathPoint X.zeroSlice ((X.zeroSlice.σ 0).app (op ⦋0⦌) (X.objZero x))
    p q (hp₀.trans (congrArg SSet.const (mapSpace.edgeSource_σ _ _).symm)) hp₁
    (hq₀.trans (congrArg SSet.const (mapSpace.edgeTarget_σ _ _).symm)) hq₁)

/-- The composition witness of a triangle with paths from its vertices. -/
def pathWitness (t : (X.zeroSlice _⦋2⦌) _⦋0⦌) (p q r : Δ[1] ⟶ X.zeroSlice _⦋0⦌)
    (hp₀ : intervalVertex 0 ≫ p = SSet.const (triangleVertex X.zeroSlice t 0))
    (hp₁ : intervalVertex 1 ≫ p = SSet.const (X.objZero a))
    (hq₀ : intervalVertex 0 ≫ q = SSet.const (triangleVertex X.zeroSlice t 1))
    (hq₁ : intervalVertex 1 ≫ q = SSet.const (X.objZero b))
    (hr₀ : intervalVertex 0 ≫ r = SSet.const (triangleVertex X.zeroSlice t 2))
    (hr₁ : intervalVertex 1 ≫ r = SSet.const (X.objZero c)) : (X.compSpace a b c).Obj :=
  SSet.yonedaEquiv (compSpace.pathPoint X.zeroSlice (x := X.objZero a) (y := X.objZero b)
    (z := X.objZero c) t p q r hp₀ hp₁ hq₀ hq₁ hr₀ hr₁)

/-- The first side of the witness is the face of the first two vertices with their paths. -/
theorem compFirst_pathWitness (t : (X.zeroSlice _⦋2⦌) _⦋0⦌) (p q r : Δ[1] ⟶ X.zeroSlice _⦋0⦌)
    (hp₀ : intervalVertex 0 ≫ p = SSet.const (triangleVertex X.zeroSlice t 0))
    (hp₁ : intervalVertex 1 ≫ p = SSet.const (X.objZero a))
    (hq₀ : intervalVertex 0 ≫ q = SSet.const (triangleVertex X.zeroSlice t 1))
    (hq₁ : intervalVertex 1 ≫ q = SSet.const (X.objZero b))
    (hr₀ : intervalVertex 0 ≫ r = SSet.const (triangleVertex X.zeroSlice t 2))
    (hr₁ : intervalVertex 1 ≫ r = SSet.const (X.objZero c)) :
    objMap (X.compFirst a b c) (pathWitness t p q r hp₀ hp₁ hq₀ hq₁ hr₀ hr₁) =
      SSet.yonedaEquiv (mapSpace.pathPoint X.zeroSlice ((X.zeroSlice.δ 2).app (op ⦋0⦌) t) p q
        (hp₀.trans (congrArg SSet.const (edgeSource_δ X.zeroSlice t 2).symm)) hp₁
        (hq₀.trans (congrArg SSet.const (edgeTarget_δ X.zeroSlice t 2).symm)) hq₁) :=
  (SSet.yonedaEquiv_comp _ _).symm.trans
    (congrArg SSet.yonedaEquiv (compSpace.pathPoint_first X.zeroSlice t p q r _ _ _ _ _ _))

/-- The second side of the witness is the face of the last two vertices with their paths. -/
theorem compSecond_pathWitness (t : (X.zeroSlice _⦋2⦌) _⦋0⦌) (p q r : Δ[1] ⟶ X.zeroSlice _⦋0⦌)
    (hp₀ : intervalVertex 0 ≫ p = SSet.const (triangleVertex X.zeroSlice t 0))
    (hp₁ : intervalVertex 1 ≫ p = SSet.const (X.objZero a))
    (hq₀ : intervalVertex 0 ≫ q = SSet.const (triangleVertex X.zeroSlice t 1))
    (hq₁ : intervalVertex 1 ≫ q = SSet.const (X.objZero b))
    (hr₀ : intervalVertex 0 ≫ r = SSet.const (triangleVertex X.zeroSlice t 2))
    (hr₁ : intervalVertex 1 ≫ r = SSet.const (X.objZero c)) :
    objMap (X.compSecond a b c) (pathWitness t p q r hp₀ hp₁ hq₀ hq₁ hr₀ hr₁) =
      SSet.yonedaEquiv (mapSpace.pathPoint X.zeroSlice ((X.zeroSlice.δ 0).app (op ⦋0⦌) t) q r
        (hq₀.trans (congrArg SSet.const (edgeSource_δ X.zeroSlice t 0).symm)) hq₁
        (hr₀.trans (congrArg SSet.const (edgeTarget_δ X.zeroSlice t 0).symm)) hr₁) :=
  (SSet.yonedaEquiv_comp _ _).symm.trans
    (congrArg SSet.yonedaEquiv (compSpace.pathPoint_second X.zeroSlice t p q r _ _ _ _ _ _))

/-- The composite of the witness is the face of the outer vertices with their paths. -/
theorem compComposite_pathWitness (t : (X.zeroSlice _⦋2⦌) _⦋0⦌) (p q r : Δ[1] ⟶ X.zeroSlice _⦋0⦌)
    (hp₀ : intervalVertex 0 ≫ p = SSet.const (triangleVertex X.zeroSlice t 0))
    (hp₁ : intervalVertex 1 ≫ p = SSet.const (X.objZero a))
    (hq₀ : intervalVertex 0 ≫ q = SSet.const (triangleVertex X.zeroSlice t 1))
    (hq₁ : intervalVertex 1 ≫ q = SSet.const (X.objZero b))
    (hr₀ : intervalVertex 0 ≫ r = SSet.const (triangleVertex X.zeroSlice t 2))
    (hr₁ : intervalVertex 1 ≫ r = SSet.const (X.objZero c)) :
    objMap (X.compComposite a b c) (pathWitness t p q r hp₀ hp₁ hq₀ hq₁ hr₀ hr₁) =
      SSet.yonedaEquiv (mapSpace.pathPoint X.zeroSlice ((X.zeroSlice.δ 1).app (op ⦋0⦌) t) p r
        (hp₀.trans (congrArg SSet.const (edgeSource_δ X.zeroSlice t 1).symm)) hp₁
        (hr₀.trans (congrArg SSet.const (edgeTarget_δ X.zeroSlice t 1).symm)) hr₁) :=
  (SSet.yonedaEquiv_comp _ _).symm.trans
    (congrArg SSet.yonedaEquiv (compSpace.pathPoint_composite X.zeroSlice t p q r _ _ _ _ _ _))

/-- The vertices of a doubly degenerate triangle. -/
theorem triangleVertex_σ_σ {Y : SimplicialObject SSet.{0}} (y : (Y _⦋0⦌) _⦋0⦌) (j : Fin 3) :
    triangleVertex Y ((Y.σ 0).app (op ⦋0⦌) ((Y.σ 0).app (op ⦋0⦌) y)) j = y := by
  have h : SimplexCategory.const ⦋0⦌ ⦋2⦌ j ≫ SimplexCategory.σ (0 : Fin 2) ≫
      SimplexCategory.σ (0 : Fin 1) = 𝟙 ⦋0⦌ := Subsingleton.elim _ _
  simp only [triangleVertex, SimplicialObject.σ, ← NatTrans.comp_app_apply,
    ← Functor.map_comp, ← op_comp, h, op_id, Y.map_id]
  rfl

/-- Degenerate arrows with paths compose by forgetting the middle path. -/
theorem homMk_degenerateArrow_comp (p q r : Δ[1] ⟶ X.zeroSlice _⦋0⦌)
    (hp₀ : intervalVertex 0 ≫ p = SSet.const (X.objZero x))
    (hp₁ : intervalVertex 1 ≫ p = SSet.const (X.objZero a))
    (hq₀ : intervalVertex 0 ≫ q = SSet.const (X.objZero x))
    (hq₁ : intervalVertex 1 ≫ q = SSet.const (X.objZero b))
    (hr₀ : intervalVertex 0 ≫ r = SSet.const (X.objZero x))
    (hr₁ : intervalVertex 1 ≫ r = SSet.const (X.objZero c)) :
    hoCat.homMk (degenerateArrow p q hp₀ hp₁ hq₀ hq₁) ≫
        hoCat.homMk (degenerateArrow q r hq₀ hq₁ hr₀ hr₁) =
      hoCat.homMk (degenerateArrow p r hp₀ hp₁ hr₀ hr₁) := by
  have hv := triangleVertex_σ_σ (X.objZero x)
  have k := hoCat.homMk_comp (pathWitness _ p q r (hp₀.trans (congrArg SSet.const (hv 0).symm)) hp₁
    (hq₀.trans (congrArg SSet.const (hv 1).symm)) hq₁
    (hr₀.trans (congrArg SSet.const (hv 2).symm)) hr₁)
  rw [compFirst_pathWitness, compSecond_pathWitness, compComposite_pathWitness] at k
  refine Eq.trans (congrArg₂ (· ≫ ·) ?_ ?_) (k.trans ?_)
  · exact congrArg hoCat.homMk (congrArg SSet.yonedaEquiv
      (mapSpace.pathPoint_congr X.zeroSlice (δ_σ_σ (X.objZero x) 2).symm _ _ _ _ _ _ _ _))
  · exact congrArg hoCat.homMk (congrArg SSet.yonedaEquiv
      (mapSpace.pathPoint_congr X.zeroSlice (δ_σ_σ (X.objZero x) 0).symm _ _ _ _ _ _ _ _))
  · exact congrArg hoCat.homMk (congrArg SSet.yonedaEquiv
      (mapSpace.pathPoint_congr X.zeroSlice (δ_σ_σ (X.objZero x) 1) _ _ _ _ _ _ _ _))

/-- With one path on both sides the degenerate arrow is the identity of its end. -/
theorem homMk_degenerateArrow_self (p : Δ[1] ⟶ X.zeroSlice _⦋0⦌)
    (hp₀ : intervalVertex 0 ≫ p = SSet.const (X.objZero x))
    (hp₁ : intervalVertex 1 ≫ p = SSet.const (X.objZero a)) :
    hoCat.homMk (degenerateArrow p p hp₀ hp₁ hp₀ hp₁) = 𝟙 (hoCat.mk a) := by
  rw [← hoCat.homMk_idHom, X.idHom_eq_idPoint]
  refine hoCat.homMk_congr (hoCat.class_eq_of_π₀_mk_eq ?_)
  exact SSet.π₀.sound (edgeOfEndpoints (mapSpace.pathEdge X.zeroSlice p hp₁)
    (mapSpace.vertex_zero_comp_pathEdge X.zeroSlice p hp₀ hp₁)
    (mapSpace.vertex_one_comp_pathEdge X.zeroSlice p hp₁))

/-- The morphism of a path of objects. -/
def pathHom (γ : Δ[1] ⟶ X.obj (op (zeroIndex (n + 1))))
    (h₀ : intervalVertex 0 ≫ γ = SSet.const a) (h₁ : intervalVertex 1 ≫ γ = SSet.const b) :
    hoCat.mk a ⟶ hoCat.mk b :=
  hoCat.homMk (degenerateArrow (x := a) (SSet.const (X.objZero a))
    (γ ≫ X.map (toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))).op)
    (SSet.comp_const _ _) (SSet.comp_const _ _)
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ X.map _) h₀).trans (SSet.const_comp _ _)))
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ X.map _) h₁).trans (SSet.const_comp _ _))))

/-- The morphism of a path of objects is an isomorphism. -/
theorem isIso_pathHom (γ : Δ[1] ⟶ X.obj (op (zeroIndex (n + 1))))
    (h₀ : intervalVertex 0 ≫ γ = SSet.const a) (h₁ : intervalVertex 1 ≫ γ = SSet.const b) :
    IsIso (pathHom γ h₀ h₁) := by
  refine ⟨hoCat.homMk (degenerateArrow (x := a)
    (γ ≫ X.map (toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))).op) (SSet.const (X.objZero a))
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ X.map _) h₀).trans (SSet.const_comp _ _)))
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ X.map _) h₁).trans (SSet.const_comp _ _)))
    (SSet.comp_const _ _) (SSet.comp_const _ _)), ?_, ?_⟩
  · exact (homMk_degenerateArrow_comp _ _ _ _ _ _ _ _ _).trans (homMk_degenerateArrow_self _ _ _)
  · exact (homMk_degenerateArrow_comp _ _ _ _ _ _ _ _ _).trans (homMk_degenerateArrow_self _ _ _)

end FusionFieldTheory
