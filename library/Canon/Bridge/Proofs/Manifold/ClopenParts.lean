/-
A closed oriented manifold as the disjoint union of clopen parts.
-/
import Canon.Other.Proofs.Lemmas.Manifold.ComponentInduction
import Canon.Other.Proofs.Lemmas.Manifold.SumOrientedHomeomorph

/-!
# Disjoint unions of clopen parts

A closed oriented three-manifold is orientation-preservingly homeomorphic to the disjoint union
of the members of every finite partition of it into open closed parts, each with the restricted
orientation.  A list of all components is such a partition.

## Main results

* `Canon.ClosedOrientedManifold.areOrientedHomeomorphic_foldr_part`
-/

noncomputable section

open TopologicalSpace
open scoped Manifold ContDiff

namespace Canon.ClosedOrientedManifold

/-- The parts of a finite family map onto their union, injectively if they are disjoint, and
orientations are preserved. -/
theorem exists_map_foldr_part (X : ClosedOrientedManifold 3) : ∀ {n : ℕ}
    (U : Fin n → Opens X.carrier) (hU : ∀ i, IsClosed (U i : Set X.carrier)),
    Pairwise (fun i j => Disjoint (U i : Set X.carrier) (U j)) →
    ∃ g : ((List.ofFn fun i => X.part (U i) (hU i)).foldr ClosedOrientedManifold.disjointUnion
        (ClosedOrientedManifold.empty 3)).carrier → X.carrier,
      Function.Injective g ∧ Set.range g = ⋃ i, (U i : Set X.carrier) ∧
        IsTopologicallyOrientationPreserving
          ((List.ofFn fun i => X.part (U i) (hU i)).foldr ClosedOrientedManifold.disjointUnion
            (ClosedOrientedManifold.empty 3)).orientation X.orientation g := by
  intro n
  induction n with
  | zero =>
    intro U hU _
    have h0 : IsEmpty (ClosedOrientedManifold.empty 3).carrier := inferInstanceAs (IsEmpty Empty)
    have e : (List.ofFn fun i => X.part (U i) (hU i)).foldr ClosedOrientedManifold.disjointUnion
        (ClosedOrientedManifold.empty 3) = ClosedOrientedManifold.empty 3 := by simp
    rw [e]
    refine ⟨h0.elim, fun p => h0.elim p, ?_,
      ⟨continuous_def.2 fun _ _ => ?_, fun p _ => h0.elim p⟩⟩
    swap
    · rw [Set.eq_empty_of_isEmpty (_ ⁻¹' _)]
      exact isOpen_empty
    rw [Set.iUnion_of_empty]
    exact Set.range_eq_empty _
  | succ n ih =>
    intro U hU hd
    obtain ⟨g, hg, hr, hp⟩ := ih (fun i => U i.succ) (fun i => hU i.succ)
      fun i j hij => hd fun h => hij (Fin.succ_injective n h)
    let R := (List.ofFn fun i : Fin n => X.part (U i.succ) (hU i.succ)).foldr
      ClosedOrientedManifold.disjointUnion (ClosedOrientedManifold.empty 3)
    have e : (List.ofFn fun i => X.part (U i) (hU i)).foldr ClosedOrientedManifold.disjointUnion
        (ClosedOrientedManifold.empty 3) = (X.part (U 0) (hU 0)).disjointUnion R := by
      simp [R, List.ofFn_succ]
    rw [e]
    have hval : IsTopologicallyOrientationPreserving (X.part (U 0) (hU 0)).orientation
        X.orientation (Subtype.val : U 0 → X.carrier) :=
      isTopologicallyOrientationPreserving_of_mdifferentiable
        (((U 0).isLocalDiffeomorph_val (I := 𝓡 3) (n := ∞)).mdifferentiable (by simp))
        (X.orientation.isOrientationPreserving_restrict (U 0))
    refine ⟨Sum.elim Subtype.val g, Subtype.val_injective.sumElim hg fun a b h => ?_, ?_,
      isTopologicallyOrientationPreserving_sum_iff.2 ⟨hval, hp⟩⟩
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hr ▸ Set.mem_range_self b)
      exact Set.disjoint_left.1 (hd (Fin.succ_ne_zero i).symm) a.2 (h ▸ hi)
    · rw [Set.Sum.elim_range, hr, Subtype.range_coe]
      ext x
      simp [Fin.exists_fin_succ]

/-- A manifold is the disjoint union of the members of every finite partition into open closed
parts. -/
theorem areOrientedHomeomorphic_foldr_part (X : ClosedOrientedManifold 3) {n : ℕ}
    (U : Fin n → Opens X.carrier) (hU : ∀ i, IsClosed (U i : Set X.carrier))
    (hd : Pairwise fun i j => Disjoint (U i : Set X.carrier) (U j))
    (hc : ∀ x, ∃ i, x ∈ U i) :
    AreOrientedHomeomorphic
      ((List.ofFn fun i => X.part (U i) (hU i)).foldr ClosedOrientedManifold.disjointUnion
        (ClosedOrientedManifold.empty 3)).orientation X.orientation := by
  obtain ⟨g, hg, hr, hp⟩ := X.exists_map_foldr_part U hU hd
  have hs : Function.Surjective g := fun x => by
    obtain ⟨i, hi⟩ := hc x
    exact hr.ge (Set.mem_iUnion.2 ⟨i, hi⟩)
  exact ⟨hp.1.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g ⟨hg, hs⟩), hp⟩

end Canon.ClosedOrientedManifold

end
