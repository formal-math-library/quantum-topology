/-
Finitely many copies of a closed oriented 3-manifold.
-/
import Canon.Other.Proofs.Lemmas.Manifold.InjectiveLocalDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.LocalDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.SumOrientation

/-!
# Finitely many copies of a closed oriented manifold side by side

## Main definitions

* `Canon.ClosedOrientedManifold.copies`: the disjoint union of `k` copies;
* `Canon.ClosedOrientedManifold.copiesIncl`: the copies as its parts.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.ClosedOrientedManifold

variable (A : ClosedOrientedManifold 3)

/-- The disjoint union of `k` copies of a manifold. -/
def copies : ℕ → ClosedOrientedManifold 3
  | 0 => .empty 3
  | k + 1 => A.disjointUnion (copies k)

instance : IsEmpty (A.copies 0).carrier :=
  inferInstanceAs (IsEmpty (ClosedOrientedManifold.empty 3).carrier)

/-- The copies as parts of their union. -/
def copiesIncl : {k : ℕ} → Fin k → A.carrier → (A.copies k).carrier
  | 0, i => i.elim0
  | _ + 1, i => Fin.cases Sum.inl (fun j => Sum.inr ∘ copiesIncl j) i

/-- The copies fill their union, and do so once. -/
theorem bijective_copiesIncl :
    ∀ k : ℕ, Bijective fun z : Fin k × A.carrier => A.copiesIncl z.1 z.2
  | 0 => ⟨fun z => z.1.elim0, fun q => isEmptyElim q⟩
  | k + 1 => by
    refine ⟨?_, ?_⟩
    · rintro ⟨i, x⟩ ⟨j, y⟩ e
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => exact Prod.ext rfl (Sum.inl_injective e)
        | succ j => exact absurd e Sum.inl_ne_inr
      | succ i =>
        induction j using Fin.cases with
        | zero => exact absurd e Sum.inr_ne_inl
        | succ j =>
          obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1
            ((bijective_copiesIncl k).1 (a₁ := (i, x)) (a₂ := (j, y)) (Sum.inr_injective e))
          rfl
    · rintro (x | q)
      · exact ⟨(0, x), rfl⟩
      · obtain ⟨⟨i, x⟩, rfl⟩ := (bijective_copiesIncl k).2 q
        exact ⟨(i.succ, x), rfl⟩

theorem copiesIncl_inj {k : ℕ} {i j : Fin k} {x y : A.carrier} :
    A.copiesIncl i x = A.copiesIncl j y ↔ i = j ∧ x = y :=
  ⟨fun e => Prod.ext_iff.1 ((A.bijective_copiesIncl k).1 (a₁ := (i, x)) (a₂ := (j, y)) e),
    fun ⟨hi, hx⟩ => hi ▸ hx ▸ rfl⟩

theorem exists_copiesIncl_eq {k : ℕ} (q : (A.copies k).carrier) :
    ∃ i x, A.copiesIncl i x = q :=
  have ⟨⟨i, x⟩, h⟩ := (A.bijective_copiesIncl k).2 q
  ⟨i, x, h⟩

/-- Each copy is an open part of the union. -/
theorem isLocalDiffeomorph_copiesIncl :
    ∀ {k : ℕ} (i : Fin k), IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (A.copiesIncl i)
  | 0, i => i.elim0
  | k + 1, i => by
    induction i using Fin.cases with
    | zero => exact fun p => isLocalDiffeomorph_inl (M' := (A.copies k).carrier) p
    | succ j =>
      exact fun p => (isLocalDiffeomorph_copiesIncl j p).comp (𝓡 3)
        (A.carrier ⊕ (A.copies k).carrier) (isLocalDiffeomorph_inr (M' := A.carrier) _)

/-- Each copy keeps its orientation. -/
theorem isOrientationPreserving_copiesIncl :
    ∀ {k : ℕ} (i : Fin k),
      IsOrientationPreserving A.orientation (A.copies k).orientation (A.copiesIncl i)
  | 0, i => i.elim0
  | k + 1, i => by
    induction i using Fin.cases with
    | zero => exact A.orientation.isOrientationPreserving_inl (A.copies k).orientation
    | succ j =>
      intro p
      exact PreservesOrientationAt.comp (g := Sum.inr) (f := A.copiesIncl j)
        (o'' := (A.disjointUnion (A.copies k)).orientation)
        (A.orientation.isOrientationPreserving_inr (A.copies k).orientation _)
        (isOrientationPreserving_copiesIncl j p) (mdifferentiableAt_inr _)
        ((isLocalDiffeomorph_copiesIncl A j p).mdifferentiableAt (by simp))

/-- Maps of one manifold, one for each copy, make one map of the union. -/
def copiesDesc {N : Type*} {k : ℕ} (f : Fin k → A.carrier → N) : (A.copies k).carrier → N :=
  fun q => f (surjInv (A.bijective_copiesIncl k).2 q).1 (surjInv (A.bijective_copiesIncl k).2 q).2

@[simp]
theorem copiesDesc_copiesIncl {N : Type*} {k : ℕ} (f : Fin k → A.carrier → N) (i : Fin k)
    (x : A.carrier) : A.copiesDesc f (A.copiesIncl i x) = f i x := by
  unfold copiesDesc
  rw [show surjInv (A.bijective_copiesIncl k).2 (A.copiesIncl i x) = (i, x) from
    leftInverse_surjInv (A.bijective_copiesIncl k) (i, x)]

end Canon.ClosedOrientedManifold

end
