/-
The direction of the level of a truncation.
-/
import Canon.Lemmas.Combinatorics.FinePattern.StraightOrientation
import Canon.Lemmas.Triangulation.Truncation

/-!
# The level of an oriented truncation

A truncation of an oriented complex is oriented along its straight map.  At the level it runs on
as the old boundary does: in a positive triangle with its first vertex in the set and its third
outside, from the crossing of those two to the crossing on the edge to the second vertex.

## Main results

* `FinePattern.straightPositive_crossing`: the direction of the level.
-/

open AbstractSimplicialComplex (closedFace crossPoint crossPoint_apply weightOn)

namespace FinePattern

variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : AbstractSimplicialComplex ι} {B : Finset ι}
  {r : ℝ} (T : K.Truncation B r)

attribute [local instance] AbstractSimplicialComplex.Truncation.fintype
  AbstractSimplicialComplex.Truncation.decEq

/-- **The level is followed by positive triangles** in the direction of the old boundary. -/
theorem straightPositive_crossing (hr : 0 < r) (hr' : r < 1) (hdim : ∀ s ∈ K.faces, s.card ≤ 3)
    {P : ι → ι → ι → Prop} (hP : IsOrientation (smallFaces K) P) {i j w : ι} (hp : P i j w)
    (hi : i ∈ B) (hw : w ∉ B) {k l m : T.Vertex} (hkl : k ≠ l) (hkm : k ≠ m) (hlm : l ≠ m)
    (hs : ({k, l, m} : Finset T.Vertex) ∈ T.complex.faces)
    (hk : T.pos k = crossPoint r (i, w))
    (hl : (j ∈ B ∧ T.pos l = crossPoint r (j, w)) ∨ (j ∉ B ∧ T.pos l = crossPoint r (i, j))) :
    straightPositive T.map P k l m := by
  obtain ⟨hij, hiw, hjw, hK⟩ := hP.mem hp
  obtain ⟨a, b, c, -, -, -, hK', hin⟩ :=
    exists_triangle_around T.injective T.map_eq hdim hkl hkm hlm hs
  have hq : (1 - r) ≠ 0 := by linarith
  have hsub : ({i, j, w} : Finset ι) ⊆ {a, b, c} := by
    have h₁ : ∀ o, T.pos k o ≠ 0 → o ∈ ({a, b, c} : Finset ι) := fun o ho =>
      AbstractSimplicialComplex.mem_of_mem_closedFace_of_ne_zero (hin k (by simp)) ho
    have h₂ : ∀ o, T.pos l o ≠ 0 → o ∈ ({a, b, c} : Finset ι) := fun o ho =>
      AbstractSimplicialComplex.mem_of_mem_closedFace_of_ne_zero (hin l (by simp)) ho
    refine Finset.insert_subset (h₁ i ?_)
      (Finset.insert_subset ?_ (Finset.singleton_subset_iff.2 (h₁ w ?_)))
    · simp [hk, crossPoint_apply, hiw, hr.ne']
    · rcases hl with ⟨-, h⟩ | ⟨-, h⟩ <;>
        exact h₂ j (by simp [h, crossPoint_apply, hij.symm, hjw, hr.ne', hq])
    · simp [hk, crossPoint_apply, hiw.symm, hq]
  have he : ({i, j, w} : Finset ι) = {a, b, c} := Finset.eq_of_subset_of_card_le hsub
    ((hdim _ hK'.1).trans_eq (Finset.card_eq_three.2 ⟨i, j, w, hij, hiw, hjw, rfl⟩).symm)
  rw [← he] at hin
  change ∀ o ∈ ({k, l, m} : Finset T.Vertex),
    T.pos o ∈ AbstractSimplicialComplex.closedFace ({i, j, w} : Finset ι) at hin
  refine ⟨hs, i, j, w, hp, hin, ?_⟩
  have hne := cornerDet_ne_zero T.injective T.map_eq hkl hkm hlm hs hin
  have hsum : T.pos m i + T.pos m j + T.pos m w = 1 := by
    have h : ∑ o ∈ ({i, j, w} : Finset ι), T.pos m o = 1 := by
      rw [← (hin m (by simp)).1.2]
      exact Finset.sum_subset (Finset.subset_univ _) fun o _ ho => (hin m (by simp)).2 o ho
    rwa [Finset.sum_insert (by simp [hij, hiw]), Finset.sum_pair hjw, ← add_assoc] at h
  have hwt : weightOn B (T.pos m) = T.pos m i + if j ∈ B then T.pos m j else 0 := by
    rw [weightOn, ← Finset.sum_subset (Finset.inter_subset_left (s₂ := ({i, j, w} : Finset ι)))
      fun o ho ho' => (hin m (by simp)).2 o fun h => ho' (Finset.mem_inter.2 ⟨ho, h⟩)]
    by_cases hj : j ∈ B
    · rw [if_pos hj, show B ∩ {i, j, w} = {i, j} by grind, Finset.sum_pair hij]
    · rw [if_neg hj, show B ∩ {i, j, w} = {i} by grind, Finset.sum_singleton, add_zero]
  change cornerDet i j w (T.pos k) (T.pos l) (T.pos m) ≠ 0 at hne
  change 0 < cornerDet i j w (T.pos k) (T.pos l) (T.pos m)
  have hrq : 0 < r * (1 - r) := mul_pos hr (by linarith)
  rcases hl with ⟨hj, hl⟩ | ⟨hj, hl⟩
  · have hd : cornerDet i j w (T.pos k) (T.pos l) (T.pos m) =
        r * (r * T.pos m w - (1 - r) * weightOn B (T.pos m)) := by
      rw [hwt, if_pos hj]
      simp [cornerDet, hk, hl, crossPoint_apply, hij, hij.symm, hiw, hiw.symm, hjw, hjw.symm]
      ring
    rw [hwt, if_pos hj] at hd
    rw [hd] at hne ⊢
    rcases T.weightOn_pos m with h | h <;> rw [hwt, if_pos hj] at h
    · rw [show T.pos m w = 1 by linarith, h]
      nlinarith
    · exact absurd (by rw [show T.pos m w = 1 - r by linarith, h]; ring) hne
  · have hd : cornerDet i j w (T.pos k) (T.pos l) (T.pos m) =
        (1 - r) * (r * (T.pos m w + T.pos m j) - (1 - r) * T.pos m i) := by
      simp [cornerDet, hk, hl, crossPoint_apply, hij, hij.symm, hiw, hiw.symm, hjw, hjw.symm]
      ring
    rw [hd] at hne ⊢
    rcases T.weightOn_pos m with h | h <;> rw [hwt, if_neg hj, add_zero] at h
    · rw [show T.pos m w + T.pos m j = 1 by linarith, h]
      linarith
    · exact absurd (by rw [show T.pos m w + T.pos m j = 1 - r by linarith, h]; ring) hne

end FinePattern
