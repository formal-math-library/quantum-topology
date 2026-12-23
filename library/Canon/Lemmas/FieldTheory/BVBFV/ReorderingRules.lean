/-
Rules for the sign of a new order of the factors of a product.
-/
import Canon.Lemmas.FieldTheory.BVBFV.ReorderingSign
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.InteriorFaces.SplitSign

/-!
# Rules for the sign of a new order

## Main results

* `BVBFV.reorderingSign_trans`: **two new orders in turn.**
* `BVBFV.reorderingSign_append`: two products put next to each other.
* `BVBFV.reorderingSign_flatMap`: products of products.
* `BVBFV.wedgeValue_map_perm`: **products of forms.**
-/

noncomputable section

namespace BVBFV

variable {α β : Type} (deg : α → ℤ) {l l' l'' r r' : List α}

/-- The order of a list is no new order. -/
theorem reorderingSign_self (h : l.Nodup) : reorderingSign deg l l = 1 := by
  classical
  rw [reorderingSign_eq_sortingSign deg (pairwise_idxOf h) fun _ => id]
  exact sortingSign_eq_one (List.pairwise_map.2 ((pairwise_idxOf h).imp le_of_lt))

/-- **Two new orders in turn.** -/
theorem reorderingSign_trans (hn : l'.Nodup) (h : l.Perm l') (h' : l'.Perm l'') :
    reorderingSign deg l l'' = reorderingSign deg l l' * reorderingSign deg l' l'' := by
  classical
  have hi := pairwise_idxOf hn
  have hi' := pairwise_idxOf (h'.nodup_iff.1 hn)
  rw [reorderingSign_eq_sortingSign deg hi' fun _ => (h.trans h').mem_iff.1,
    reorderingSign_eq_sortingSign deg hi' fun _ => h'.mem_iff.1,
    reorderingSign_eq_sortingSign deg hi fun _ => h.mem_iff.1]
  exact sortingSign_perm deg h (((h.trans h').map _).nodup_iff.2
    (List.pairwise_map.2 (hi'.imp ne_of_lt))) ((h.map _).nodup_iff.2
      (List.pairwise_map.2 (hi.imp ne_of_lt))) (hi.imp le_of_lt)

/-- The sign of going back. -/
theorem reorderingSign_comm (hn : l'.Nodup) (h : l.Perm l') :
    reorderingSign deg l l' = reorderingSign deg l' l := by
  have h' := (reorderingSign_trans deg hn h h.symm).symm
  rw [reorderingSign_self deg (h.nodup_iff.2 hn)] at h'
  rw [eq_inv_of_mul_eq_one_left h', Int.units_inv_eq_self]

/-- Two products put next to each other. -/
theorem reorderingSign_append (hn : (l' ++ r').Nodup) (h : l.Perm l') (h' : r.Perm r') :
    reorderingSign deg (l ++ r) (l' ++ r') = reorderingSign deg l l' * reorderingSign deg r r' := by
  classical
  have hi := pairwise_idxOf hn
  obtain ⟨h1, h2, h3⟩ := List.pairwise_append.1 hi
  rw [reorderingSign_eq_sortingSign deg hi fun _ => (h.append h').mem_iff.1,
    reorderingSign_eq_sortingSign deg h1 fun _ => h.mem_iff.1,
    reorderingSign_eq_sortingSign deg h2 fun _ => h'.mem_iff.1, keyed, List.map_append,
    sortingSign_append, crossParity_eq_zero, Int.negOnePow_zero, mul_one]
  intro x hx y hy
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
  exact (h3 a (h.mem_iff.1 ha) b (h'.mem_iff.1 hb)).le

/-- Exchanging two neighbours. -/
theorem reorderingSign_swap {x y : α} (hn : (x :: y :: l).Nodup) :
    reorderingSign deg (y :: x :: l) (x :: y :: l) = (deg y * deg x).negOnePow := by
  have hxy : x ≠ y := fun h => (List.nodup_cons.1 hn).1 (h ▸ List.mem_cons_self)
  have h := reorderingSign_append deg (l' := [x, y]) hn (List.Perm.swap x y []) (List.Perm.refl l)
  rw [reorderingSign_self deg (List.nodup_cons.1 (List.nodup_cons.1 hn).2).2, mul_one] at h
  refine h.trans ?_
  simp [reorderingSign, sortingSign, sortingParity, List.idxOf_cons, cond_eq_ite, hxy]

/-- The sign depends on the places of the factors alone. -/
theorem reorderingSign_map {f : β → α} (hf : Function.Injective f) (l l' : List β) :
    reorderingSign deg (l.map f) (l'.map f) = reorderingSign (deg ∘ f) l l' := by
  classical
  have h : ∀ (l' : List β) a, (l'.map f).idxOf (f a) = l'.idxOf a := fun l' a => by
    induction l' with
    | nil => rfl
    | cons b l' ih => rw [List.map_cons, List.idxOf_cons, List.idxOf_cons, ih, hf.beq_eq]
  unfold reorderingSign
  rw [List.map_map]
  exact congrArg sortingSign (List.map_congr_left fun a _ => Prod.ext rfl (h l' a))

/-- A product of products. -/
theorem reorderingSign_flatMap {L L' : List β} (B : β → List α) (h : L.Perm L') (hn : L'.Nodup)
    (hB : (L'.flatMap B).Nodup) : reorderingSign deg (L.flatMap B) (L'.flatMap B) =
      reorderingSign (fun b => ((B b).map deg).sum) L L' := by
  classical
  have hi := pairwise_idxOf hB
  have hj := pairwise_idxOf hn
  rw [reorderingSign_eq_sortingSign deg hi fun _ => (h.flatMap_right B).mem_iff.1,
    reorderingSign_eq_sortingSign _ hj fun _ => h.mem_iff.1, sortingSign_flatMap_perm deg _ _ B h hj
      hB (List.pairwise_map.2 (hi.imp ne_of_lt)),
    sortingSign_eq_one (l := keyed deg (fun a => (L'.flatMap B).idxOf a) (L'.flatMap B))
      (List.pairwise_map.2 (hi.imp le_of_lt)), mul_one]

/-- New orders of some parts of two products. -/
theorem reorderingSign_parts {A A' P P' R C L L' : List α} (hn : (P ++ (C ++ L)).Nodup)
    (h : (A ++ R).Perm (P ++ (C ++ L))) (hA : A'.Perm A) (hP : P'.Perm P) (hL : L'.Perm L) :
    reorderingSign deg (A' ++ R) (P' ++ (C ++ L')) = reorderingSign deg A' A *
      reorderingSign deg L L' * reorderingSign deg P' P *
        reorderingSign deg (A ++ R) (P ++ (C ++ L)) := by
  have h' := hP.symm.append (hL.symm.append_left C)
  have hn' := h'.nodup_iff.1 hn
  have hnA := h.nodup_iff.2 hn
  rw [reorderingSign_trans deg hnA (hA.append_right R) (h.trans h'),
    reorderingSign_trans deg hn h h', reorderingSign_append deg hnA hA (List.Perm.refl R),
    reorderingSign_append deg hn' hP.symm (hL.symm.append_left C),
    reorderingSign_append deg hn'.of_append_right (List.Perm.refl C) hL.symm,
    reorderingSign_self deg hnA.of_append_right,
    reorderingSign_self deg hn'.of_append_right.of_append_left,
    reorderingSign_comm deg hn'.of_append_left hP.symm, mul_one, one_mul]
  simp only [mul_comm, mul_left_comm]

/-- **A product of forms** in a new order. -/
theorem wedgeValue_map_perm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : α → HomForm V} (hF : ∀ a ∈ l, Even (deg a - (F a).1)) (h : l.Perm l') (hn : l'.Nodup)
    {N : ℕ} (w : Fin N → V) :
    wedgeValue (l.map F) w = signValue (reorderingSign deg l l') * wedgeValue (l'.map F) w := by
  classical
  have hi := pairwise_idxOf hn
  have key := wedgeValue_perm F h ((h.map _).nodup_iff.2 (List.pairwise_map.2 (hi.imp ne_of_lt))) w
  have h1 : signValue 1 = 1 := by simp [signValue]
  rw [← sortingSign_congr_degree _ _ hF, sortingSign_eq_one
      (l := keyed (fun a => ((F a).1 : ℤ)) (fun a => l'.idxOf a) l')
      (List.pairwise_map.2 (hi.imp le_of_lt)),
    ← reorderingSign_eq_sortingSign deg hi fun _ => h.mem_iff.1, h1, one_mul] at key
  rw [← key, ← mul_assoc, signValue_mul_self, one_mul]

end BVBFV

end
