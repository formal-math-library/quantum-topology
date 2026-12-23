/-
Convex families of elements of a cube-shaped diagram in the Burnside category, from closure
under the correspondences of the edges.
-/
import Canon.Lemmas.Burnside.CubeEdgeClosed
import Canon.Lemmas.Burnside.Restrict

/-!
# Convex families on the cube from closure under the edges

A diagram `F` of the shape of the cube `2^n` in the Burnside category can be restricted to a
convex family of subsets of its values (`Burnside.restrict`).  In the cancellation arguments for
such diagrams the families arise as follows: inside a convex family `P` there is a family `Q`
that the correspondences of the edges do not lead out of, forwards or backwards.  Then the
complement of `Q` in `P` is convex, so that `F` can be restricted to it.

## Main results

* `Burnside.Cube.isConvexFamily_diff_of_target_mem_edges`: the complement, in a convex family,
  of a family closed forwards under the edges inside it is convex.
* `Burnside.Cube.isConvexFamily_diff_of_source_mem_edges`: the same for a family closed
  backwards.
-/

universe v₁ u₁ u

open CategoryTheory Function

namespace Burnside

/-- A convex family contains the middle element of a composable pair whose two ends it
contains. -/
theorem IsConvexFamily.target_mem {C : Type u₁} [Category.{v₁} C]
    {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete C) FiniteSet.{u}}
    {P : ∀ c : C, Set (F.obj ⟨c⟩).carrier} (hP : IsConvexFamily F P) {u v w : C} (f : u ⟶ v)
    (g : v ⟶ w) (p : (F.map f.toLoc ≫ F.map g.toLoc).carrier)
    (hs : (F.map f.toLoc).source p.1.2 ∈ P u) (ht : (F.map g.toLoc).target p.1.1 ∈ P w) :
    (F.map f.toLoc).target p.1.2 ∈ P v :=
  hP f g p.1.2 p.1.1 p.2 hs ht

namespace Cube

variable {n : ℕ} {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube n)) FiniteSet.{u}}
  {P Q : ∀ v : Cube n, Set (F.obj ⟨v⟩).carrier}

/-- **The complement of a family closed forwards is convex.**  Let `Q ⊆ P` be families of
elements of a diagram on the cube, `P` convex.  If no element of the correspondence of an edge
leads from `Q` to an element of `P` outside `Q`, then the complement of `Q` in `P` is
convex. -/
theorem isConvexFamily_diff_of_target_mem_edges (hP : IsConvexFamily F P)
    (hQP : ∀ v, Q v ⊆ P v)
    (hedge : ∀ (s : Fin n → Bool) (c : Fin n), s c = false →
      ∀ (f : (⟨⟨update s c true⟩⟩ : LocallyDiscrete (Cube n)) ⟶ ⟨⟨s⟩⟩) (t : (F.map f).carrier),
        (F.map f).source t ∈ Q ⟨update s c true⟩ → (F.map f).target t ∈ P ⟨s⟩ →
          (F.map f).target t ∈ Q ⟨s⟩) :
    IsConvexFamily F fun v => P v \ Q v := by
  intro x y z f g a b hab hs ht
  exact convex_diff_of_target_mem (fun f g p => hP.target_mem f g p)
    (fun f t => target_mem_of_edges hQP (fun f g p => hP.target_mem f g p)
      hedge f t) f g ⟨(b, a), hab⟩ hs ht

/-- **The complement of a family closed backwards is convex.**  Let `Q ⊆ P` be families of
elements of a diagram on the cube, `P` convex.  If no element of the correspondence of an edge
leads to `Q` from an element of `P` outside `Q`, then the complement of `Q` in `P` is
convex. -/
theorem isConvexFamily_diff_of_source_mem_edges (hP : IsConvexFamily F P)
    (hQP : ∀ v, Q v ⊆ P v)
    (hedge : ∀ (s : Fin n → Bool) (c : Fin n), s c = false →
      ∀ (f : (⟨⟨update s c true⟩⟩ : LocallyDiscrete (Cube n)) ⟶ ⟨⟨s⟩⟩) (t : (F.map f).carrier),
        (F.map f).target t ∈ Q ⟨s⟩ → (F.map f).source t ∈ P ⟨update s c true⟩ →
          (F.map f).source t ∈ Q ⟨update s c true⟩) :
    IsConvexFamily F fun v => P v \ Q v := by
  intro x y z f g a b hab hs ht
  exact convex_diff_of_source_mem (fun f g p => hP.target_mem f g p)
    (fun f t => source_mem_of_edges hQP (fun f g p => hP.target_mem f g p)
      hedge f t) f g ⟨(b, a), hab⟩ hs ht

end Cube

end Burnside
