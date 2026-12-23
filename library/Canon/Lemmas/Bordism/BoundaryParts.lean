/-
Bordisms from a manifold whose oriented boundary is divided into two parts.
-/
import Canon.Bordism.Ends
import Canon.Lemmas.Bordism.OrientedBoundaryCollar
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.Orientation.Prod.Basic
import Canon.Lemmas.Manifold.Surgery.LocalDiffeomorph

/-!
# Bordisms from a division of the boundary

Let `Y` be the oriented boundary of a compact manifold `X`, with a collar, and let closed manifolds
`A` and `B` be identified with complementary parts of `Y`, `A` with the opposite orientation.  Then
`X` is a bordism from `A` to `B`.

## Main definition

* `Manifold.bordismOfParts`: this bordism.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace Manifold

open BordismB (ClosedOrientedManifold)

variable {m : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Y]
  [IsManifold (𝓡 m) ∞ Y] {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) X] [IsManifold (𝓡∂ (m + 1)) ∞ X]
  {oY : Orientation (𝓡 m) Y} {o : Orientation (𝓡∂ (m + 1)) X} {j : Y → X}
  {A B : ClosedOrientedManifold m} {a : A.carrier → Y} {b : B.carrier → Y}

/-- A collar that preserves orientation does so over a part of the boundary. -/
theorem Orientation.preserves_comp_prodMap_id {c : EuclideanHalfSpace 1 × Y → X}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c)
    (h : (BordismB.halfLine.prod oY).Preserves o c) {oA : Orientation (𝓡 m) A.carrier}
    (ha : ContMDiff (𝓡 m) (𝓡 m) ∞ a) (hao : oA.Preserves oY a) :
    (BordismB.halfLine.prod oA).Preserves o (c ∘ Prod.map id a) := fun p =>
  (h _).comp (((Orientation.Preserves.id _).prodMap hao mdifferentiable_id
    (ha.mdifferentiable (by simp))) p) ((hc _).mdifferentiableAt (by simp))
    ((mdifferentiable_id.prodMap (ha.mdifferentiable (by simp))) p)

variable [T2Space X] [CompactSpace X]

/-- A compact manifold with a collar of its boundary that reverses orientation, as a bordism between
two complementary parts of the boundary. -/
@[reducible] def bordismOfParts {c : EuclideanHalfSpace 1 × Y → X}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c) (hci : Injective c)
    (hc0 : ∀ x, c (halfLineMk 0, x) = j x) (hjb : range j = (𝓡∂ (m + 1)).boundary X)
    (hrev : (BordismB.halfLine.prod oY).Reverses o c)
    (ha : ContMDiff (𝓡 m) (𝓡 m) ∞ a) (hai : Injective a) (hao : A.orientation.Reverses oY a)
    (hb : ContMDiff (𝓡 m) (𝓡 m) ∞ b) (hbi : Injective b) (hbo : B.orientation.Preserves oY b)
    (hab : IsCompl (range a) (range b)) : BordismB A B :=
  have hid := (Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph
  { carrier := X
    orientation := o
    inCollar := c ∘ Prod.map id a
    outCollar := c ∘ Prod.map id b
    isLocalDiffeomorph_inCollar := fun p =>
      (IsLocalDiffeomorphAt.prodMap (hid p.1) (hao.isLocalDiffeomorph ha p.2)).comp _ _ (hc _)
    injective_inCollar := hci.comp (injective_id.prodMap hai)
    preserves_inCollar := Orientation.preserves_comp_prodMap_id hc (by
      rw [Orientation.prod_neg, ← Orientation.preserves_neg_neg_iff, Orientation.neg_neg]
      exact hrev) ha hao
    isLocalDiffeomorph_outCollar := fun p =>
      (IsLocalDiffeomorphAt.prodMap (hid p.1) (hbo.isLocalDiffeomorph hb p.2)).comp _ _ (hc _)
    injective_outCollar := hci.comp (injective_id.prodMap hbi)
    reverses_outCollar := Orientation.preserves_comp_prodMap_id hc hrev hb hbo
    disjoint_range := by
      rw [Set.disjoint_left]
      rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
      exact Set.disjoint_left.1 hab.disjoint ⟨p.2, rfl⟩ ⟨q.2, congrArg Prod.snd (hci hq)⟩
    boundary_eq := by
      rw [← hjb]
      refine Subset.antisymm ?_ (union_subset ?_ ?_)
      · rintro _ ⟨x, rfl⟩
        rcases hab.sup_eq_top.ge (mem_univ x) with ⟨y, rfl⟩ | ⟨y, rfl⟩
        exacts [Or.inl ⟨(halfLineMk 0, y), by simp [halfLineMk], hc0 _⟩,
          Or.inr ⟨(halfLineMk 0, y), by simp [halfLineMk], hc0 _⟩]
      all_goals
        rintro _ ⟨⟨t, x⟩, ht, rfl⟩
        have ht' : t = halfLineMk 0 := halfLine_ext (by
          show t.1 0 = _
          rw [show t.1 0 = 0 from ht]
          simp [halfLineCoord, halfLineMk])
        exact ⟨_, by rw [ht', comp_apply, Prod.map_apply, id, hc0]⟩ }

end Manifold
