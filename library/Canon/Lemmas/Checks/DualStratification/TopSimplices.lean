/-
The orientation of the dual cells at the top simplices of an ordered triangulation.
-/
import Canon.Lemmas.Checks.DualCellOrientation
import Canon.Lemmas.DefectTQFT.Orbifold.Link

/-!
# Orientations of dual cells in an ordered triangulation

The sign of a dual cell is computed from a flag of simplices.  In an oriented triangulated manifold
with ordered vertices it says whether the dual cell followed by its simplex gives the orientation of
the manifold, at every top simplex of which the flag is a part.

## Main results

* `Checks.DualCellOrientation.dualOrientation_image`: the sign does not depend on the names of the
  vertices.
* `Checks.DualCellOrientation.dualOrientation_mul_det_pos_of_triangulation`: the dual cell followed
  by the simplex gives the orientation.
-/

open Function Module Finset
open DefectTQFT PL

namespace Checks.DualCellOrientation

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The vertices of an increasing list of sets are those of its last member. -/
theorem union_toFinset_flagList {V : Type*} [LinearOrder V] :
    ∀ {l : List (Finset V)} {t : Finset V}, (t :: l).Pairwise (· ⊆ ·) →
      t ∪ (flagList t l).toFinset = l.getLastD t
  | [], _, _ => by simp [flagList]
  | s :: l, t, h => by
    rw [List.getLastD_cons, ← union_toFinset_flagList (List.pairwise_cons.1 h).2, flagList,
      List.toFinset_append, sort_toFinset, ← union_assoc,
      union_sdiff_of_subset ((List.pairwise_cons.1 h).1 s List.mem_cons_self)]

/-- The sign of a dual cell does not depend on the names of the vertices. -/
theorem dualOrientation_image {V W : Type*} [LinearOrder V] [LinearOrder W] (f : W ↪o V)
    (sign : Finset V → ℤˣ) {l : List (Finset W)} (hl : l.Pairwise (· ⊆ ·)) :
    dualOrientation sign (l.map (Finset.image f)) =
      dualOrientation (fun _ => sign ((l.getLastD ∅).image f)) l := by
  have h : flagList ∅ (l.map (Finset.image f)) = (flagList ∅ l).map f := by
    have h := flagList_map (U := l.toFinset.sup id) (f.strictMono.strictMonoOn _) l ∅
      (empty_subset _) fun s hs => le_sup (f := id) (List.mem_toFinset.2 hs)
    rwa [image_empty] at h
  rw [← union_toFinset_flagList (List.pairwise_cons.2 ⟨fun s _ => empty_subset s, hl⟩),
    empty_union]
  cases l with
  | nil => rfl
  | cons s l =>
    rw [List.map_cons] at h
    rw [dualOrientation, dualOrientation, List.map_cons, flagSign, flagSign, h, listingSign,
      listingSign, inversions_map (f.strictMono.strictMonoOn _), List.length_map,
      card_image_of_injective _ f.injective]
    congr 3
    ext x
    simp

/-- **The orientation of the dual cells of an ordered triangulation.**  Let `s 0 ⊂ s 1 ⊂ … ⊂ s k` be
a flag of simplices that gains one vertex at each step up to a top simplex, whose vertices stand at
the points `p` of a real vector space and whose sign says whether their increasing order agrees with
the orientation.  Then the vectors from the barycentre of `s 0` to those of the other members of the
flag, followed by the edges of `s 0`, agree with the orientation exactly when the sign of the dual
cell of `s 0` is `1`. -/
theorem dualOrientation_mul_det_pos_of_triangulation {V : Type*} [LinearOrder V] {k j : ℕ}
    (b : Basis (Fin (k + j)) ℝ E) (p : V → E) (sign : Finset V → ℤˣ) {s : Fin (k + 1) → Finset V}
    (hs : Monotone s) (h0 : (s 0).card = j + 1)
    (hcard : ∀ a : Fin k, (s a.succ).card = (s a.castSucc).card + 1)
    (hk : (s (Fin.last k)).card = k + j + 1)
    (hsign : 0 < sign (s (Fin.last k)) •
      b.det (simplexFrame (p ∘ (s (Fin.last k)).orderEmbOfFin hk))) :
    0 < dualOrientation sign (List.ofFn s) •
      b.det (Fin.append (fun a : Fin k => (s a.succ).centroid ℝ p - (s 0).centroid ℝ p)
        fun r : Fin j => p ((s 0).orderEmbOfFin h0 r.succ) - p ((s 0).orderEmbOfFin h0 0)) := by
  set f := (s (Fin.last k)).orderEmbOfFin hk with hf
  have hex (a) : ∃ t : Finset (Fin (k + j + 1)), t.image f = s a := by
    obtain ⟨t, -, h⟩ := subset_image_iff.1
      (show s a ⊆ univ.image f from image_orderEmbOfFin_univ _ hk ▸ hs (Fin.le_last a))
    exact ⟨t, h⟩
  choose t ht using hex
  have hcardt (a) : (t a).card = (s a).card := by rw [← ht, card_image_of_injective _ f.injective]
  have hmono : Monotone t := fun a a' h =>
    (image_subset_image_iff f.injective).1 (by rw [ht, ht]; exact hs h)
  have hcent (a) : (s a).centroid ℝ p = (t a).centroid ℝ (p ∘ f) := by
    rw [← ht]
    exact (congrArg (fun u => centroid ℝ u p) (map_eq_image f.toEmbedding _)).symm.trans
      (centroid_map ℝ _ f.toEmbedding p)
  have hemb (r) : (s 0).orderEmbOfFin h0 r = f ((t 0).orderEmbOfFin ((hcardt 0).trans h0) r) :=
    (congrFun (orderEmbOfFin_unique h0
      (fun r => (ht 0).subset (mem_image_of_mem f (orderEmbOfFin_mem _ _ r)))
      (f.strictMono.comp (OrderEmbedding.strictMono _))) r).symm
  have hdual : dualOrientation sign (List.ofFn s) =
      dualOrientation (fun _ => sign (s (Fin.last k))) (List.ofFn t) := by
    rw [show List.ofFn s = (List.ofFn t).map (Finset.image f) by
      rw [List.map_ofFn]
      exact congrArg _ (funext fun a => (ht a).symm),
      dualOrientation_image f sign (List.pairwise_ofFn.2 fun a a' h => hmono h.le)]
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_getLast_of_ne_nil (by simp), List.getLast_ofFn]
    exact congrArg (fun u => dualOrientation (fun _ => sign u) (List.ofFn t)) (ht _)
  have h := dualOrientation_mul_det_pos b (p ∘ f) hmono ((hcardt 0).trans h0)
    (fun a => by rw [hcardt, hcardt, hcard]) hsign
  simp only [comp_apply, ← hcent, ← hemb, ← hdual] at h
  exact h

end Checks.DualCellOrientation
