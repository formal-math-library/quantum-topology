/-
Series at marked points of a stack of q-tangle diagrams.
-/
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Coherence.Expansion
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.CurledWord
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Stacks

/-!
# Series at marked points of a stack

All points of a piece of a linked stack lie on the component that lists the piece, those of the
middle line included. So series at marked points of one part, multiplied along the components of
a stack, are the series at the same points of the stack.

## Main definitions and results

* `FiniteTypeFoundations.QTangleDecomposition.markSeries`: one series at every marked point.
* `FiniteTypeFoundations.QTangleDecomposition.IsLinkedStack.mem_walk`: the points of a piece.
* `FiniteTypeFoundations.QTangleDecomposition.IsLinkedStack.prod_markSeries`: marked points of a stack.
-/

noncomputable section

namespace FiniteTypeFoundations

open StrandChord

namespace QTangleDecomposition

variable {X Y Z : Type}

/-- The series `v` for every marked point on the component `x`. -/
def markSeries (D : QTangleDecomposition X) (v : CompletedChordAlgebra ℚ (Fin 1)) (L : List (ℕ × ℕ))
    (x : X) : CompletedChordAlgebra ℚ (Fin 1) :=
  (L.map fun q => if q ∈ D.walk x then v else 1).prod

variable {D : QTangleDecomposition X} {A : QTangleDecomposition Y} {B : QTangleDecomposition Z}
  {c : X → List (Y ⊕ Z)}

/-- **The points of a piece are on the component that lists it.** -/
theorem IsLinkedStack.mem_walk (h : D.IsLinkedStack A B c) {x : X} {t : Y ⊕ Z} (ht : t ∈ c x)
    {s : ℕ × ℕ} (hs : s ∈ fullPoints A B t) : s ∈ D.walk x := by
  have hmem : ∀ {t} {s : ℕ × ℕ}, s ∈ fullPoints A B t → s ∈ QTangle.points D.top D.levels := by
    rintro (y | z) s hs
    · exact h.toIsStack.mem_points_left ((A.walk_nodup y).2 _ hs)
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hs
      exact h.toIsStack.mem_points_right ((B.walk_nodup z).2 _ hu)
  let κ : Y ⊕ Z → X := fun t =>
    D.componentOf ⟨_, hmem (List.head_mem (fullPoints_ne_nil A B t))⟩
  have hκ : ∀ t, ∀ s ∈ fullPoints A B t, s ∈ D.walk (κ t) := by
    intro t s hs
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
    induction i with
    | zero =>
      rw [← List.head_eq_getElem (fullPoints_ne_nil A B t)]
      exact (D.componentOf_eq_iff ⟨_, hmem (List.head_mem _)⟩ _).mp rfl
    | succ i ih =>
      have hnext := List.isChain_iff_getElem.mp
        (isChain_fullPoints h.levels h.top h.middle t) i hi
      have hp := ih (by omega) (List.getElem_mem _)
      rw [← D.componentOf_eq_iff ⟨_, hmem hs⟩]
      exact (D.componentOf_next (a := ⟨_, hmem (List.getElem_mem _)⟩) hnext).trans
        ((D.componentOf_eq_iff _ _).mpr hp)
  have hlink : ∀ t t', Link A B t t' → κ t = κ t' := fun t t' hl => by
    have h1 := hκ t _ (List.getLast_mem (fullPoints_ne_nil A B t))
    rw [hl.step.1] at h1
    exact ((D.componentOf_eq_iff ⟨_, hmem (List.head_mem _)⟩ _).mpr h1).symm
  have hconst : ∀ t ∈ c x, ∀ t' ∈ c x, κ t = κ t' := by
    intro t ht t' ht'
    have hc := (List.isChain_iff_getElem.mp (h.linkage.chain x))
    have h0 : ∀ i (hi : i < (c x).length), κ (c x)[i] = κ ((c x)[0]'(by omega)) := by
      intro i hi
      induction i with
      | zero => rfl
      | succ i ih => rw [← hlink _ _ (hc i hi), ih]
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht'
    rw [h0 i hi, h0 j hj]
  obtain ⟨u, hu, hsu⟩ := List.mem_flatMap.mp
    ((h.walk x).perm.mem_iff.mp (D.walk_head_mem x))
  have hfull : (D.walk x).headD (0, 0) ∈ fullPoints A B u := by
    rw [fullPoints_eq]
    exact List.mem_append_left _ (List.mem_append_right _ hsu)
  have hx : κ u = x :=
    (D.covers _ (hmem hfull)).unique (hκ u _ hfull) (D.walk_head_mem x)
  exact hx ▸ hconst t ht u hu ▸ hκ t s hs

theorem markSeries_cons (v : CompletedChordAlgebra ℚ (Fin 1)) (q : ℕ × ℕ) (L : List (ℕ × ℕ))
    (x : X) : markSeries D v (q :: L) x = (if q ∈ D.walk x then v else 1) * markSeries D v L x := by
  simp [markSeries]

/-- **Marked points of a stack**: those of the upper part keep their places, those of the lower
part move down. -/
theorem IsLinkedStack.prod_markSeries (h : D.IsLinkedStack A B c)
    (v : CompletedChordAlgebra ℚ (Fin 1)) {L L' : List (ℕ × ℕ)}
    (hL : ∀ q ∈ L, q ∈ QTangle.points A.top A.levels)
    (hL' : ∀ q ∈ L', q ∈ QTangle.points B.top B.levels) (x : X) :
    ((c x).map (Sum.elim (markSeries A v L) (markSeries B v L'))).prod =
      markSeries D v (L ++ L'.map fun q => (A.levels.length + q.1, q.2)) x := by
  classical
  have hone : ∀ {s : ℕ × ℕ} {t₀ : Y ⊕ Z}, s ∈ QTangle.points D.top D.levels →
      s ∈ fullPoints A B t₀ → ∀ p : Y ⊕ Z → Prop, [DecidablePred p] → (∀ t, p t ↔ t = t₀) →
      ((c x).map fun t => if p t then v else 1).prod = if s ∈ D.walk x then v else 1 := by
    intro s t₀ hs hst p _ hp
    rw [prod_map_ite_unique (h.joining.toIsCutting.nodup x) v
      fun t _ t' _ e e' => ((hp t).mp e).trans ((hp t').mp e').symm]
    refine if_congr ⟨?_, fun hm => ?_⟩ rfl rfl
    · rintro ⟨t, ht, hpt⟩
      exact h.mem_walk ((hp t).mp hpt ▸ ht) hst
    · obtain ⟨x', hx'⟩ := h.joining.toIsCutting.cover t₀
      obtain rfl : x' = x := (D.covers _ hs).unique (h.mem_walk hx' hst) hm
      exact ⟨t₀, hx', (hp t₀).mpr rfl⟩
  have hmul : ∀ (l : List (Y ⊕ Z)) (f g : Y ⊕ Z → CompletedChordAlgebra ℚ (Fin 1)),
      (l.map fun t => f t * g t).prod = (l.map f).prod * (l.map g).prod := by
    intro l f g
    induction l with
    | nil => simp
    | cons t l ih =>
      simp only [List.map_cons, List.prod_cons, ih]
      exact (commute_one_strand (g t) _).mul_mul_mul_comm _ _
  induction L with
  | cons q L ih =>
    obtain ⟨y₀, hy₀, huniq⟩ := A.covers q (hL q (List.mem_cons_self ..))
    rw [show Sum.elim (markSeries A v (q :: L)) (markSeries B v L') = fun t =>
        (if Sum.elim (fun y => q ∈ A.walk y) (fun _ => False) t then v else 1) *
          Sum.elim (markSeries A v L) (markSeries B v L') t from
      funext fun t => by
        rcases t with y | z
        · exact (markSeries_cons v q L y).trans (congrArg (· * _) (if_congr Iff.rfl rfl rfl))
        · exact ((congrArg (· * _) (if_neg id)).trans (one_mul _)).symm,
      hmul, ih fun q hq => hL q (List.mem_cons_of_mem _ hq), List.cons_append, markSeries_cons]
    refine congrArg (· * _) ?_
    refine hone (h.toIsStack.mem_points_left (hL q (List.mem_cons_self ..)))
      (t₀ := .inl y₀) hy₀ _ fun t => ?_
    rcases t with y | z
    · simpa using ⟨fun hy => huniq y hy, fun e => e ▸ hy₀⟩
    · simp
  | nil =>
    induction L' with
    | nil =>
      simp only [List.map_nil, List.append_nil]
      exact List.prod_eq_one fun z hz => by
        obtain ⟨t, -, rfl⟩ := List.mem_map.mp hz
        rcases t with y | z <;> simp [markSeries]
    | cons q L' ih =>
      obtain ⟨z₀, hz₀, huniq⟩ := B.covers q (hL' q (List.mem_cons_self ..))
      rw [show Sum.elim (markSeries A v []) (markSeries B v (q :: L')) = fun t =>
          (if Sum.elim (fun _ => False) (fun z => q ∈ B.walk z) t then v else 1) *
            Sum.elim (markSeries A v []) (markSeries B v L') t from
        funext fun t => by
          rcases t with y | z
          · exact ((congrArg (· * _) (if_neg id)).trans (one_mul _)).symm
          · exact (markSeries_cons v q L' z).trans (congrArg (· * _) (if_congr Iff.rfl rfl rfl)),
        hmul, ih fun q hq => hL' q (List.mem_cons_of_mem _ hq)]
      simp only [List.nil_append, List.map_cons, markSeries_cons]
      refine congrArg (· * _) ?_
      refine hone (h.toIsStack.mem_points_right (hL' q (List.mem_cons_self ..)))
        (t₀ := .inr z₀) (List.mem_map.mpr ⟨q, hz₀, rfl⟩) _ fun t => ?_
      rcases t with y | z
      · simp
      · simpa using ⟨fun hz => huniq z hz, fun e => e ▸ hz₀⟩

end QTangleDecomposition

end FiniteTypeFoundations

end
