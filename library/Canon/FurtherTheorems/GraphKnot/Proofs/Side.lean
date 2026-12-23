/-
Torus cuts of open sets made of parts behind the piece next to a knot.
-/
import Canon.FurtherTheorems.GraphKnot.Proofs.Root

/-!
# Torus cuts away from the piece next to the knot

Tori cut the complement of a knot into Seifert fibred pieces.  An open set that holds or misses
each of the parts behind the piece next to the knot, and that cuts this piece in a Seifert fibred
set, is cut by the tori in it.  If it misses one of the tori, there are fewer of them.

## Main results

* `FurtherTheorems.GraphKnot.IsRoot.exists_isTorusCut`
-/

noncomputable section

open Set Topology Function
open Canon
open Manifold3 (SeifertFibration)

namespace FurtherTheorems.GraphKnot

variable {ι : Type*} {L U B : Set SphereThree} {e : ι → Torus × ℝ → SphereThree}

/-- A connected set that meets a set, but not its frontier, lies in the interior. -/
theorem subset_interior_of_disjoint_frontier {X : Type*} [TopologicalSpace X] {A V : Set X}
    (hA : IsPreconnected A) (hne : (A ∩ V).Nonempty) (hd : Disjoint A (frontier V)) :
    A ⊆ interior V := by
  refine hA.subset_left_of_subset_union isOpen_interior isClosed_closure.isOpen_compl
    (disjoint_compl_right.mono_left interior_subset_closure) (fun x hx => ?_) ?_
  · exact or_iff_not_imp_left.2 fun h h' => disjoint_left.1 hd hx ⟨h', h⟩
  · obtain ⟨x, hx, hxV⟩ := hne
    exact ⟨x, hx, by_contra fun h => disjoint_left.1 hd hx ⟨subset_closure hxV, h⟩⟩

/-- **Torus cuts away from the piece next to the knot.**  Let `U` be the domain next to `L` in the
cut of the complement of `L` along tori.  Let the open set `B` hold or miss the inside of the part
behind each torus about `U`, and hold or miss each of these tori, but not hold all of them.  If `B`
cuts `U ∖ L` in a connected Seifert fibred set, if at all, then `B ∖ L` is cut into Seifert fibred
pieces by fewer tori. -/
theorem IsRoot.exists_isTorusCut (h : IsTorusCut Lᶜ e) (hL : IsClosed L) {R : Set ι}
    {c : R → Torus × ℝ → SphereThree} {V : R → Set SphereThree} (hR : IsRoot L U c V)
    (hS : IsSeifertPiece Lᶜ (tori e) (U \ L)) (hc : ∀ i y, c i (y, 0) = e i (y, 0)) (hB : IsOpen B)
    (hBV : ∀ i, interior (V i) ⊆ B ∨ Disjoint (interior (V i)) B)
    (hBT : ∀ i : R, (∀ y, e i (y, 0) ∈ B) ∨ ∀ y, e i (y, 0) ∉ B)
    (hB0 : ∃ i : R, ∀ y, e i (y, 0) ∉ B)
    (hBU : ((U \ L) ∩ B).Nonempty →
      IsPreconnected ((U \ L) ∩ B) ∧ Nonempty (SeifertFibration ↥((U \ L) ∩ B))) :
    ∃ (ι' : Set ι) (e' : ι' → Torus × ℝ → SphereThree), ι' ≠ univ ∧ IsTorusCut (B \ L) e' := by
  have hfr : ∀ i, frontier (V i) ⊆ range fun y => e i (y, 0) := fun i =>
    (hR.frontier_side_subset i).trans (by simp only [hc]; rfl)
  have hfrT : ∀ i, frontier (V i) ⊆ tori e := fun i =>
    (hfr i).trans (subset_iUnion (fun i => range fun y => e i (y, 0)) i.1)
  -- what is not in the domain is behind one of the tori
  have hV : ∀ x ∉ L, x ∉ U \ L → ∃ i, x ∈ V i := fun x hx hxU => by
    by_contra h'
    refine hxU ⟨?_, hx⟩
    rw [← hR.compl_iUnion_side, mem_compl_iff, mem_iUnion]
    exact h'
  suffices H : ∃ e' : {i // ∀ y, e i (y, 0) ∈ B \ L} → Torus × ℝ → SphereThree,
      IsTorusCut (B \ L) e' by
    obtain ⟨e', he'⟩ := H
    refine ⟨{i | ∀ y, e i (y, 0) ∈ B \ L}, e', fun h' => ?_, he'⟩
    obtain ⟨i, hi⟩ := hB0
    exact hi (1, 1) ((show ∀ y, e i (y, 0) ∈ B \ L from h'.ge (mem_univ (i : ι))) (1, 1)).1
  refine h.restrict (hB.sdiff hL) (fun x hx => hx.2) (fun i => ?_) fun A hA hne => ?_
  · suffices H : (∀ y, e i (y, 0) ∈ B) ∨ ∀ y, e i (y, 0) ∉ B from
      H.imp (fun h' y => ⟨h' y, h.mem i _⟩) fun h' y hy => h' y hy.1
    rcases em (i ∈ R) with hi | hi
    · exact hBT ⟨i, hi⟩
    · obtain ⟨k, hk⟩ := hV (e i ((1, 1), 0)) (h.mem i _) fun h' =>
        (hS.subset h').2 (mem_iUnion.2 ⟨i, _, rfl⟩)
      have hsub : (range fun y => e i (y, 0)) ⊆ interior (V k) := by
        refine subset_interior_of_disjoint_frontier
          (isPreconnected_range ((h.isOpenEmbedding i).continuous.comp (by fun_prop)))
          ⟨_, ⟨_, rfl⟩, hk⟩ (disjoint_left.2 ?_)
        rintro _ ⟨y, rfl⟩ hy
        obtain ⟨y', hy'⟩ := hfr k hy
        exact disjoint_left.1 (h.disjoint fun hik : i = k => hi (hik ▸ k.2)) ⟨_, rfl⟩ ⟨_, hy'⟩
      exact (hBV k).imp (fun h' y => h' (hsub ⟨y, rfl⟩))
        fun h' y => disjoint_left.1 h' (hsub ⟨y, rfl⟩)
  · obtain ⟨x, hxA, hxB, hxL⟩ := hne
    rcases em (A ∩ (U \ L)).Nonempty with hAU | hAU
    · right
      obtain rfl : A = U \ L := (hS.subset_of_nonempty hA.isPreconnected hA.subset hAU).antisymm
        (hA.subset_of_nonempty hS.isPreconnected hS.subset (by rwa [inter_comm]))
      have hBL : (U \ L) ∩ (B \ L) = (U \ L) ∩ B := by
        ext y
        exact ⟨fun hy => ⟨hy.1, hy.2.1⟩, fun hy => ⟨hy.1, hy.2, hy.1.2⟩⟩
      rw [hBL]
      exact hBU ⟨x, hxA, hxB⟩
    · left
      obtain ⟨k, hk⟩ := hV x hxL fun h' => hAU ⟨x, hxA, h'⟩
      have hsub : A ⊆ interior (V k) := subset_interior_of_disjoint_frontier hA.isPreconnected
        ⟨x, hxA, hk⟩ (disjoint_left.2 fun y hy hy' => (hA.subset hy).2 (hfrT k hy'))
      exact fun y hy => ⟨(hBV k).resolve_right (fun h' => disjoint_left.1 h' (hsub hxA) hxB)
        (hsub hy), (hA.subset hy).1⟩

end FurtherTheorems.GraphKnot
