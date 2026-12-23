/-
Changing crossings of a plane diagram.
-/
import Canon.Lemmas.Diagram.PlaneSymmetry

/-!
# Changing crossings of a plane diagram

In a plane diagram the branch that passes over is chosen freely and independently at every
crossing: the curves of a diagram with `c` crossings carry exactly `2 ^ c` diagrams, and any two of
them differ by changing the crossings of a unique set of crossings.

## Main definitions and results

* `Diagram.PlaneDiagram.switch D S`: the diagram `D` with the crossings at the points of `S`
  changed.
* `Diagram.PlaneDiagram.switch_eq_switch_iff`: changing the crossings in `S` and in `T` gives the
  same diagram exactly when `S` and `T` contain the same crossings of `D`.
* `Diagram.PlaneDiagram.existsUnique_switch_eq`: a diagram with the curves of `D` is `D.switch S`
  for exactly one set `S` of crossings of `D`.
* `Diagram.PlaneDiagram.ncard_setOf_apply_eq`: the curves of `D` carry `2 ^ D.crossingNumber`
  diagrams.
* `Diagram.PlaneDiagram.localWrithe_switch_of_mem`, `Diagram.PlaneDiagram.writhe_switch`: changing
  a crossing changes its sign.
-/

namespace Diagram

namespace PlaneDiagram

variable {n : ℕ}

/-- A point of a curve is a crossing exactly when another point of the circles has the same
image. -/
theorem apply_mem_crossings_iff (D : PlaneDiagram n) {i : Fin n} {s : ℝ} :
    D i s ∈ D.crossings ↔ ∃ j t, D i s = D j t ∧ ¬ SameParam i j s t := by
  constructor
  · rintro ⟨i', j', s', t', h1, h2, hne⟩
    by_cases h3 : SameParam i i' s s'
    · exact ⟨j', t', h2.symm, fun h4 => hne (h3.symm.trans h4)⟩
    · exact ⟨i', s', h1.symm, h3⟩
  · rintro ⟨j, t, h, hne⟩
    exact D.mem_crossings h hne

/-- The diagram `D` with the crossings at the points of `S` changed: the curves are those of `D`;
at a crossing that lies in `S` the other branch passes over, at a crossing outside `S` the same
branch as in `D`. -/
def switch (D : PlaneDiagram n) (S : Set (EuclideanSpace ℝ (Fin 2))) : PlaneDiagram n where
  toFun := D.toFun
  contDiff' := D.contDiff'
  periodic' := D.periodic'
  deriv_ne_zero' := D.deriv_ne_zero'
  transversal' := D.transversal'
  no_triple' := D.no_triple'
  IsOver i s := D i s ∈ D.crossings ∧ (D.IsOver i s ↔ D i s ∉ S)
  isOver_periodic' i t := by rw [D.isOver_periodic, D.periodic i t]
  isOver_crossing' _ _ h := D.apply_mem_crossings_iff.1 h.1
  isOver_xor' i j s t h hne := by
    have hx := D.isOver_xor h hne
    have hi : D i s ∈ D.crossings := D.mem_crossings h hne
    have h' : D i s = D j t := h
    rw [← h']
    tauto

/-- Changing crossings keeps the curves. -/
theorem switch_apply (D : PlaneDiagram n) (S : Set (EuclideanSpace ℝ (Fin 2))) (i : Fin n)
    (t : ℝ) : D.switch S i t = D i t := rfl

/-- The overcrossings after changing the crossings in `S`. -/
theorem switch_isOver_iff (D : PlaneDiagram n) (S : Set (EuclideanSpace ℝ (Fin 2))) (i : Fin n)
    (s : ℝ) : (D.switch S).IsOver i s ↔ D i s ∈ D.crossings ∧ (D.IsOver i s ↔ D i s ∉ S) :=
  Iff.rfl

/-- Changing crossings keeps the set of crossings. -/
theorem crossings_switch (D : PlaneDiagram n) (S : Set (EuclideanSpace ℝ (Fin 2))) :
    (D.switch S).crossings = D.crossings := rfl

/-- Changing crossings keeps the number of crossings. -/
theorem crossingNumber_switch (D : PlaneDiagram n) (S : Set (EuclideanSpace ℝ (Fin 2))) :
    (D.switch S).crossingNumber = D.crossingNumber := rfl

/-- At a crossing outside `S` the same branch passes over as before. -/
theorem switch_isOver_of_notMem (D : PlaneDiagram n) {S : Set (EuclideanSpace ℝ (Fin 2))}
    {i : Fin n} {s : ℝ} (hS : D i s ∉ S) : (D.switch S).IsOver i s ↔ D.IsOver i s := by
  constructor
  · rintro ⟨-, h⟩
    exact h.2 hS
  · intro ho
    exact ⟨D.apply_mem_crossings_iff.2 (D.isOver_crossing ho), iff_of_true ho hS⟩

/-- At a crossing in `S` the branch that passed under passes over. -/
theorem switch_isOver_of_mem (D : PlaneDiagram n) {S : Set (EuclideanSpace ℝ (Fin 2))}
    {i j : Fin n} {s t : ℝ} (h : D i s = D j t) (hne : ¬ SameParam i j s t) (hS : D i s ∈ S) :
    (D.switch S).IsOver i s ↔ ¬ D.IsOver i s := by
  constructor
  · rintro ⟨-, h1⟩ ho
    exact h1.1 ho hS
  · intro hu
    exact ⟨D.mem_crossings h hne, iff_of_false hu (not_not.2 hS)⟩

/-- Changing no crossing gives the diagram back. -/
theorem switch_empty (D : PlaneDiagram n) : D.switch ∅ = D :=
  ext (fun _ _ => rfl) fun _ _ => D.switch_isOver_of_notMem (Set.notMem_empty _)

/-- Changing the crossings of a set depends only on the crossings in the set. -/
theorem switch_inter_crossings (D : PlaneDiagram n) (S : Set (EuclideanSpace ℝ (Fin 2))) :
    D.switch (S ∩ D.crossings) = D.switch S := by
  refine ext (fun _ _ => rfl) fun i s => ?_
  rw [switch_isOver_iff, switch_isOver_iff]
  refine and_congr_right fun hc => iff_congr Iff.rfl (not_congr ?_)
  exact ⟨fun h => h.1, fun h => ⟨h, hc⟩⟩

/-- Changing all crossings gives the mirror image. -/
theorem switch_crossings (D : PlaneDiagram n) : D.switch D.crossings = D.mirror := by
  refine ext (fun _ _ => rfl) fun i s => ?_
  rw [switch_isOver_iff, mirror_over_iff, ← apply_mem_crossings_iff]
  refine and_congr_right fun hc => ?_
  constructor
  · intro h ho
    exact h.1 ho hc
  · intro hu
    exact iff_of_false hu (not_not.2 hc)

/-- Changing the crossings at all points of the plane gives the mirror image. -/
theorem switch_univ (D : PlaneDiagram n) : D.switch Set.univ = D.mirror := by
  rw [← switch_inter_crossings, Set.univ_inter, switch_crossings]

/-- Changing the crossings in `S` and then those in `T` changes the crossings that lie in exactly
one of the two sets. -/
theorem switch_switch (D : PlaneDiagram n) (S T : Set (EuclideanSpace ℝ (Fin 2))) :
    (D.switch S).switch T = D.switch (symmDiff S T) := by
  refine ext (fun _ _ => rfl) fun i s => ?_
  simp only [switch_isOver_iff, switch_apply, crossings_switch, Set.mem_symmDiff]
  tauto

/-- Changing the same crossings twice gives the diagram back. -/
theorem switch_switch_self (D : PlaneDiagram n) (S : Set (EuclideanSpace ℝ (Fin 2))) :
    (D.switch S).switch S = D := by
  rw [switch_switch, symmDiff_self]
  exact D.switch_empty

/-- Changing the crossings in `S` and in `T` gives the same diagram exactly when `S` and `T`
contain the same crossings of the diagram. -/
theorem switch_eq_switch_iff (D : PlaneDiagram n) {S T : Set (EuclideanSpace ℝ (Fin 2))} :
    D.switch S = D.switch T ↔ S ∩ D.crossings = T ∩ D.crossings := by
  constructor
  · intro h
    have key : ∀ p ∈ D.crossings, (p ∈ S ↔ p ∈ T) := by
      intro p hp
      obtain ⟨i, j, s, t, rfl, -, -, ho, -⟩ := D.exists_over_of_mem_crossings hp
      have h1 : (D.switch S).IsOver i s ↔ (D.switch T).IsOver i s := by rw [h]
      rw [switch_isOver_iff, switch_isOver_iff] at h1
      have h2 := (and_congr_right_iff.1 h1) hp
      rw [iff_true_left ho, iff_true_left ho] at h2
      exact not_iff_not.1 h2
    ext p
    exact ⟨fun hp => ⟨(key p hp.2).1 hp.1, hp.2⟩, fun hp => ⟨(key p hp.2).2 hp.1, hp.2⟩⟩
  · intro h
    rw [← D.switch_inter_crossings S, h, switch_inter_crossings]

/-- On sets of crossings of the diagram, changing crossings is injective. -/
theorem injOn_switch (D : PlaneDiagram n) : Set.InjOn D.switch (𝒫 D.crossings) := by
  intro S hS T hT h
  have h1 := D.switch_eq_switch_iff.1 h
  rwa [Set.inter_eq_left.2 hS, Set.inter_eq_left.2 hT] at h1

/-- A diagram `D'` with the curves of `D` is obtained from `D` by changing the crossings at which
the branch that passes over in `D` passes under in `D'`. -/
theorem switch_setOf_eq {D D' : PlaneDiagram n} (h : ∀ i t, D' i t = D i t) :
    D.switch {p | ∃ i s, D i s = p ∧ D.IsOver i s ∧ ¬ D'.IsOver i s} = D' := by
  refine ext (fun i t => (h i t).symm) fun i s => ?_
  rw [switch_isOver_iff]
  constructor
  · rintro ⟨hc, hiff⟩
    obtain ⟨j, t, hij, hne⟩ := D.apply_mem_crossings_iff.1 hc
    have hx := D.isOver_xor hij hne
    have hx' := D'.isOver_xor ((h i s).trans (hij.trans (h j t).symm)) hne
    by_cases ho : D.IsOver i s
    · by_contra ho'
      exact hiff.1 ho ⟨i, s, rfl, ho, ho'⟩
    · obtain ⟨i', s', h1, h2, h3⟩ := not_not.1 fun hS => ho (hiff.2 hS)
      rcases D.sameParam_or_sameParam hij h1 hne with h4 | h4
      · exact absurd ((D.over_iff_of_sameParam h4).1 h2) ho
      · exact hx'.2 fun h5 => h3 ((D'.over_iff_of_sameParam h4).2 h5)
  · intro ho'
    obtain ⟨j, t, hij', hne⟩ := D'.isOver_crossing ho'
    have hij : D i s = D j t := (h i s).symm.trans (hij'.trans (h j t))
    have hx := D.isOver_xor hij hne
    have hx' := D'.isOver_xor hij' hne
    refine ⟨D.mem_crossings hij hne, ?_, ?_⟩
    · rintro ho ⟨i', s', h1, h2, h3⟩
      rcases D.sameParam_or_sameParam hij h1 hne with h4 | h4
      · exact h3 ((D'.over_iff_of_sameParam h4).2 ho')
      · exact hx.1 ho ((D.over_iff_of_sameParam h4).1 h2)
    · intro hS
      by_contra ho
      have hoj : D.IsOver j t := not_not.1 fun hu => ho (hx.2 hu)
      exact hS ⟨j, t, hij.symm, hoj, hx'.1 ho'⟩

/-- Every diagram with the curves of `D` is obtained from `D` by changing the crossings of exactly
one set of crossings of `D`. -/
theorem existsUnique_switch_eq {D D' : PlaneDiagram n} (h : ∀ i t, D' i t = D i t) :
    ∃! S, S ⊆ D.crossings ∧ D.switch S = D' := by
  refine ⟨{p | ∃ i s, D i s = p ∧ D.IsOver i s ∧ ¬ D'.IsOver i s}, ⟨?_, switch_setOf_eq h⟩, ?_⟩
  · rintro p ⟨i, s, rfl, ho, -⟩
    exact D.apply_mem_crossings_iff.2 (D.isOver_crossing ho)
  · rintro T ⟨hT, hTD⟩
    refine D.injOn_switch hT ?_ (hTD.trans (switch_setOf_eq h).symm)
    rintro p ⟨i, s, rfl, ho, -⟩
    exact D.apply_mem_crossings_iff.2 (D.isOver_crossing ho)

/-- The diagrams with the curves of `D` are the diagrams obtained from `D` by changing the
crossings of a set of crossings. -/
theorem setOf_apply_eq (D : PlaneDiagram n) :
    {D' : PlaneDiagram n | ∀ i t, D' i t = D i t} = D.switch '' 𝒫 D.crossings := by
  ext D'
  constructor
  · intro h
    obtain ⟨S, ⟨hS, hSD⟩, -⟩ := existsUnique_switch_eq h
    exact ⟨S, hS, hSD⟩
  · rintro ⟨S, -, rfl⟩ i t
    rfl

/-- The curves of a diagram with `c` crossings carry exactly `2 ^ c` diagrams. -/
theorem ncard_setOf_apply_eq (D : PlaneDiagram n) :
    {D' : PlaneDiagram n | ∀ i t, D' i t = D i t}.ncard = 2 ^ D.crossingNumber := by
  rw [setOf_apply_eq, D.injOn_switch.ncard_image,
    Set.ncard_powerset _ D.finite_crossings, crossingNumber]

/-- Changing a crossing changes its sign. -/
theorem localWrithe_switch_of_mem (D : PlaneDiagram n) {S : Set (EuclideanSpace ℝ (Fin 2))}
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ S) :
    (D.switch S).localWrithe p = -D.localWrithe p := by
  by_cases hc : p ∈ D.crossings
  · obtain ⟨i, j, s, t, rfl, h2, hne, ho, hu⟩ := D.exists_over_of_mem_crossings hc
    have h : D i s = D j t := h2.symm
    have hne' : ¬ SameParam j i t s := fun h' => hne h'.symm
    have hos : (D.switch S).IsOver j t :=
      (D.switch_isOver_of_mem h2 hne' (h2 ▸ hp)).2 hu
    have h3 : (D.switch S).localWrithe (D.switch S j t) = _ :=
      (D.switch S).localWrithe_of_over (i := j) (j := i) (s := t) (t := s) h2 hne' hos
    have h4 : D.switch S j t = D i s := h2
    rw [h4] at h3
    rw [h3, D.localWrithe_of_over h hne ho]
    have hd := D.planeDet_deriv_ne_zero h hne
    have hsw : planeDet (deriv (D.switch S j) t) (deriv (D.switch S i) s) =
        -planeDet (deriv (D i) s) (deriv (D j) t) := planeDet_swap _ _
    rw [hsw]
    rcases lt_or_gt_of_ne hd with hlt | hgt
    · rw [if_pos (by linarith), if_neg (by linarith)]
      rfl
    · rw [if_neg (by linarith), if_pos hgt]
  · rw [D.localWrithe_eq_zero hc, (D.switch S).localWrithe_eq_zero hc, neg_zero]

/-- A crossing that is not changed keeps its sign. -/
theorem localWrithe_switch_of_notMem (D : PlaneDiagram n) {S : Set (EuclideanSpace ℝ (Fin 2))}
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∉ S) :
    (D.switch S).localWrithe p = D.localWrithe p := by
  by_cases hc : p ∈ D.crossings
  · obtain ⟨i, j, s, t, rfl, h2, hne, ho, -⟩ := D.exists_over_of_mem_crossings hc
    have h : D i s = D j t := h2.symm
    have h3 : (D.switch S).localWrithe (D.switch S i s) = _ :=
      (D.switch S).localWrithe_of_over (i := i) (j := j) (s := s) (t := t) h hne
        ((D.switch_isOver_of_notMem hp).2 ho)
    rw [D.localWrithe_of_over h hne ho]
    exact h3
  · rw [D.localWrithe_eq_zero hc, (D.switch S).localWrithe_eq_zero hc]

/-- Changing the crossings in `S` lowers the writhe by twice the sum of the signs of the crossings
in `S`. -/
theorem writhe_switch (D : PlaneDiagram n) (S : Set (EuclideanSpace ℝ (Fin 2))) :
    (D.switch S).writhe = D.writhe - 2 * ∑ᶠ p ∈ S ∩ D.crossings, D.localWrithe p := by
  classical
  have hfin : (S ∩ D.crossings).Finite := D.finite_crossings.subset Set.inter_subset_right
  have hfin' : (D.crossings \ S).Finite := D.finite_crossings.subset Set.sdiff_subset
  have hsplit : D.crossings = (S ∩ D.crossings) ∪ (D.crossings \ S) := by
    ext p
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]
    tauto
  have hdisj : Disjoint (S ∩ D.crossings) (D.crossings \ S) :=
    Set.disjoint_left.2 fun p hp hp' => hp'.2 hp.1
  have h1 : (D.switch S).writhe = ∑ᶠ p ∈ S ∩ D.crossings, (D.switch S).localWrithe p +
      ∑ᶠ p ∈ D.crossings \ S, (D.switch S).localWrithe p := by
    unfold writhe
    rw [crossings_switch]
    conv_lhs => rw [hsplit]
    exact finsum_mem_union hdisj hfin hfin'
  have h2 : D.writhe = ∑ᶠ p ∈ S ∩ D.crossings, D.localWrithe p +
      ∑ᶠ p ∈ D.crossings \ S, D.localWrithe p := by
    unfold writhe
    conv_lhs => rw [hsplit]
    exact finsum_mem_union hdisj hfin hfin'
  rw [h1, h2, finsum_mem_congr rfl fun p hp => D.localWrithe_switch_of_mem hp.1,
    finsum_mem_congr rfl fun p hp => D.localWrithe_switch_of_notMem hp.2,
    finsum_mem_neg_distrib _ hfin]
  ring

/-- Changing one crossing changes the writhe by two: it lowers it by twice the sign of the
crossing. -/
theorem writhe_switch_singleton (D : PlaneDiagram n) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ D.crossings) : (D.switch {p}).writhe = D.writhe - 2 * D.localWrithe p := by
  rw [writhe_switch, Set.inter_eq_left.2 (Set.singleton_subset_iff.2 hp), finsum_mem_singleton]

end PlaneDiagram

end Diagram
