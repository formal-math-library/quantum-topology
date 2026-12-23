import Canon.Lemmas.CombinatorialMap.EdgeSurgery
import Canon.Lemmas.Perm.SwapCycles
import Mathlib.Logic.Equiv.Bool

/-!
# A second edge beside an edge in a map of genus zero, by face potentials

A finite combinatorial map is a finite type `D` of darts with a rotation `σ` of the darts about
the vertices and a pairing `α` of the darts into edges; it has genus zero when every rational
one-cycle has a face potential (`CombinatorialMapB.HasFacePotentials`).

`CombinatorialMapB.parallelRot σ p q` is the rotation on `D ⊕ Bool` in which the new dart
`false` is placed next after `p` and the new dart `true` next before `q`; the new pairing is `α`
on `D` and the exchange on `Bool`.  For `q` the partner of `p` this is a second edge beside the
edge of `p`, the two edges bound a face with two sides, and the new map has genus zero
(`CombinatorialMapB.HasFacePotentials.parallelEdge`): a one-cycle of the new map, with the flow
of the new edge added to the old edge, is a one-cycle of the old map, and its face potential
extends to the new face.

The file also follows a function on the darts that is constant on the cycles of the rotation
(the vertex of a dart) and the relation of lying on one cycle
(`CombinatorialMapB.sumElim_parallelRot`, `CombinatorialMapB.sameCycle_parallelRot_of_base`).
-/

open Equiv

namespace CombinatorialMapB

variable {D : Type*} [DecidableEq D]

/-- The rotation of a map with a second edge beside an edge: the new darts are `Sum.inr false`,
placed next after `p` in the rotation, and `Sum.inr true`, placed next before `q`. -/
def parallelRot (σ : Perm D) (p q : D) : Perm (D ⊕ Bool) :=
  swap (Sum.inl q) (Sum.inr true) * Perm.sumCongr σ 1 * swap (Sum.inl p) (Sum.inr false)

/-- The new dart `false` is next after `p`. -/
theorem parallelRot_inl_self (σ : Perm D) (p q : D) :
    parallelRot σ p q (Sum.inl p) = Sum.inr false := by
  simp [parallelRot, swap_apply_def]

/-- The dart `q` is next after the new dart `true`. -/
theorem parallelRot_inr_true (σ : Perm D) (p q : D) :
    parallelRot σ p q (Sum.inr true) = Sum.inl q := by
  simp [parallelRot, swap_apply_def]

/-- Next after the new dart `false` comes the dart that followed `p`, or the new dart `true`
when that dart is `q`. -/
theorem parallelRot_inr_false (σ : Perm D) (p q : D) :
    parallelRot σ p q (Sum.inr false) = if σ p = q then Sum.inr true else Sum.inl (σ p) := by
  simp [parallelRot, swap_apply_def]

/-- A dart other than `p` is followed by the same dart as before, or by the new dart `true`
when that dart is `q`. -/
theorem parallelRot_inl_of_ne (σ : Perm D) {p d : D} (q : D) (h : d ≠ p) :
    parallelRot σ p q (Sum.inl d) = if σ d = q then Sum.inr true else Sum.inl (σ d) := by
  simp [parallelRot, swap_apply_def, h]

/-- Darts on one cycle of the rotation stay on one cycle when a second edge is put beside an
edge. -/
theorem sameCycle_parallelRot_inl (σ : Perm D) (p q : D) {d d' : D} (h : σ.SameCycle d d') :
    (parallelRot σ p q).SameCycle (Sum.inl d) (Sum.inl d') := by
  refine Perm.SameCycle.rel_of_forall_rel_apply
    (r := fun a b => (parallelRot σ p q).SameCycle (Sum.inl a) (Sum.inl b))
    ⟨fun _ => Perm.SameCycle.refl _ _, fun h => h.symm, fun h h' => h.trans h'⟩ (fun a => ?_) h
  have hy : (parallelRot σ p q).SameCycle (Sum.inr true) (Sum.inl q) :=
    ⟨1, by rw [zpow_one, parallelRot_inr_true]⟩
  have hx : ∀ b, σ b = σ p → (parallelRot σ p q).SameCycle (Sum.inr false) (Sum.inl (σ b)) := by
    intro b hb
    by_cases hq : σ p = q
    · have h1 : (parallelRot σ p q).SameCycle (Sum.inr false) (Sum.inr true) :=
        ⟨1, by rw [zpow_one, parallelRot_inr_false, if_pos hq]⟩
      rw [hb, hq]
      exact h1.trans hy
    · exact ⟨1, by rw [zpow_one, parallelRot_inr_false, if_neg hq, hb]⟩
  by_cases hap : a = p
  · have h1 : (parallelRot σ p q).SameCycle (Sum.inl a) (Sum.inr false) :=
      ⟨1, by rw [zpow_one, hap, parallelRot_inl_self]⟩
    exact h1.trans (hx a (by rw [hap]))
  · by_cases hq : σ a = q
    · have h1 : (parallelRot σ p q).SameCycle (Sum.inl a) (Sum.inr true) :=
        ⟨1, by rw [zpow_one, parallelRot_inl_of_ne σ q hap, if_pos hq]⟩
      rw [hq]
      exact h1.trans hy
    · exact ⟨1, by rw [zpow_one, parallelRot_inl_of_ne σ q hap, if_neg hq]⟩

/-- A function on the darts that is constant on the cycles of the rotation, extended to the two
darts of a second edge beside an edge by its values at the two darts of the edge, is constant on
the cycles of the new rotation. -/
theorem sumElim_parallelRot {V : Type*} (σ : Perm D) (p q : D) {b : D → V}
    (hb : ∀ d, b (σ d) = b d) (d : D ⊕ Bool) :
    Sum.elim b (fun i => b (bif i then q else p)) (parallelRot σ p q d) =
      Sum.elim b (fun i => b (bif i then q else p)) d := by
  rcases d with a | i
  · by_cases ha : a = p
    · rw [ha, parallelRot_inl_self]
      rfl
    · rw [parallelRot_inl_of_ne σ q ha]
      by_cases hs : σ a = q
      · rw [if_pos hs]
        change b q = b a
        rw [← hs, hb]
      · rw [if_neg hs]
        exact hb a
  · cases i
    · rw [parallelRot_inr_false]
      by_cases hs : σ p = q
      · rw [if_pos hs]
        change b q = b p
        rw [← hs, hb]
      · rw [if_neg hs]
        exact hb p
    · rw [parallelRot_inr_true]
      rfl

/-- If the darts with one value of a function `b` form one cycle of the rotation, then, after a
second edge is put beside an edge, the darts with one value of the extended function form one
cycle of the new rotation. -/
theorem sameCycle_parallelRot_of_base {V : Type*} (σ : Perm D) (p q : D) {b : D → V}
    (hcyc : ∀ d d', b d = b d' → σ.SameCycle d d') {d d' : D ⊕ Bool}
    (h : Sum.elim b (fun i => b (bif i then q else p)) d =
      Sum.elim b (fun i => b (bif i then q else p)) d') :
    (parallelRot σ p q).SameCycle d d' := by
  have key : ∀ d : D ⊕ Bool, ∃ a : D, (parallelRot σ p q).SameCycle d (Sum.inl a) ∧
      Sum.elim b (fun i => b (bif i then q else p)) d = b a := by
    rintro (a | i)
    · exact ⟨a, Perm.SameCycle.refl _ _, rfl⟩
    · cases i
      · exact ⟨p, Perm.SameCycle.symm ⟨1, by rw [zpow_one, parallelRot_inl_self]⟩, rfl⟩
      · exact ⟨q, ⟨1, by rw [zpow_one, parallelRot_inr_true]⟩, rfl⟩
  obtain ⟨a, h1, e1⟩ := key d
  obtain ⟨a', h2, e2⟩ := key d'
  exact (h1.trans (sameCycle_parallelRot_inl σ p q (hcyc a a' (by rw [← e1, h, e2])))).trans
    h2.symm

section

variable [Fintype D]

/-- **A second edge beside an edge.**  In a map of genus zero let `p` be a dart.  The map with a
new edge whose two darts are placed next after `p` and next before the partner of `p` in the
rotation has genus zero: the two edges bound a face with two sides. -/
theorem HasFacePotentials.parallelEdge {σ α : Perm D} (hα : ∀ d, α (α d) = d)
    (hα' : ∀ d, α d ≠ d) (p : D) (h : HasFacePotentials σ α) :
    HasFacePotentials (parallelRot σ p (α p)) (Perm.sumCongr α boolNot) := by
  rintro z' ⟨hz1, hz2⟩
  have hpq : p ≠ α p := fun h => hα' p h.symm
  have hxy : z' (Sum.inr true) = -z' (Sum.inr false) := by simpa using hz1 (Sum.inr false)
  have hzl : ∀ d, z' (Sum.inl (α d)) = -z' (Sum.inl d) := fun d => by simpa using hz1 (Sum.inl d)
  have hcyc : IsOneCycle σ α (fun d => z' (Sum.inl d) +
      (if d = p then z' (Sum.inr false) else 0) + (if d = α p then z' (Sum.inr true) else 0)) := by
    refine ⟨fun d => ?_, fun u hu => ?_⟩
    · change z' (Sum.inl (α d)) + (if α d = p then z' (Sum.inr false) else 0) +
        (if α d = α p then z' (Sum.inr true) else 0) = -(z' (Sum.inl d) +
        (if d = p then z' (Sum.inr false) else 0) + (if d = α p then z' (Sum.inr true) else 0))
      have e1 : α d = p ↔ d = α p := ⟨fun h => by rw [← h, hα], fun h => by rw [h, hα]⟩
      have e2 : α d = α p ↔ d = p := α.injective.eq_iff
      rw [hzl, hxy, if_congr e1 rfl rfl, if_congr e2 rfl rfl]
      by_cases h1 : d = p <;> by_cases h2 : d = α p <;> simp [h1, h2, hpq, hpq.symm] <;> ring
    · have hu' : ∀ d, Sum.elim u (fun b => if b then u (α p) else u p)
          (parallelRot σ p (α p) d) = Sum.elim u (fun b => if b then u (α p) else u p) d := by
        rintro (a | b)
        · by_cases hap : a = p
          · rw [hap, parallelRot_inl_self]
            rfl
          · rw [parallelRot_inl_of_ne σ _ hap]
            by_cases hq : σ a = α p
            · rw [if_pos hq]
              change u (α p) = u a
              rw [← hq, hu]
            · rw [if_neg hq]
              exact hu a
        · cases b
          · rw [parallelRot_inr_false]
            by_cases hq : σ p = α p
            · rw [if_pos hq]
              change u (α p) = u p
              rw [← hq, hu]
            · rw [if_neg hq]
              exact hu p
          · rw [parallelRot_inr_true]
            rfl
      have h1 := hz2 _ hu'
      rw [Fintype.sum_sum_type, Fintype.sum_bool] at h1
      simp only [Sum.elim_inl, Sum.elim_inr, if_true, Bool.false_eq_true, if_false] at h1
      have key : ∀ (c : D) (A : ℚ) (d : D),
          u d * (if d = c then A else 0) = if d = c then u c * A else 0 := fun c A d => by
        split_ifs with h <;> simp [h]
      simp only [mul_add, key, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
        if_true]
      linarith
  obtain ⟨g, hg1, hg2⟩ := h _ hcyc
  have hg2' : ∀ d, z' (Sum.inl d) + (if d = p then z' (Sum.inr false) else 0) +
      (if d = α p then z' (Sum.inr true) else 0) = g d - g (α d) := hg2
  refine ⟨Sum.elim (fun d => if d = α p then g (α p) + z' (Sum.inr false) else g d)
    (fun b => if b then g (α p) else g (α p) + z' (Sum.inr false)), ?_, ?_⟩
  · rintro (d | b)
    · change Sum.elim _ _ (parallelRot σ p (α p) (Sum.inl (α d))) =
        if d = α p then g (α p) + z' (Sum.inr false) else g d
      by_cases hd : d = α p
      · rw [hd, hα, parallelRot_inl_self, if_pos rfl]
        rfl
      · have hd' : α d ≠ p := fun h => hd (by rw [← h, hα])
        rw [parallelRot_inl_of_ne σ _ hd', if_neg hd]
        by_cases hq : σ (α d) = α p
        · rw [if_pos hq]
          change g (α p) = g d
          rw [← hq, hg1]
        · rw [if_neg hq]
          change (if σ (α d) = α p then _ else g (σ (α d))) = g d
          rw [if_neg hq, hg1]
    · cases b
      · change Sum.elim _ _ (parallelRot σ p (α p) (Sum.inr true)) = g (α p) + z' (Sum.inr false)
        rw [parallelRot_inr_true]
        change (if α p = α p then g (α p) + z' (Sum.inr false) else g (α p)) = _
        rw [if_pos rfl]
      · change Sum.elim _ _ (parallelRot σ p (α p) (Sum.inr false)) = g (α p)
        rw [parallelRot_inr_false]
        have h1 : g (σ p) = g (α p) := by
          have h2 := hg1 (α p)
          rwa [hα] at h2
        by_cases hq : σ p = α p
        · rw [if_pos hq]
          rfl
        · rw [if_neg hq]
          change (if σ p = α p then _ else g (σ p)) = g (α p)
          rw [if_neg hq, h1]
  · rintro (d | b)
    · change z' (Sum.inl d) = (if d = α p then g (α p) + z' (Sum.inr false) else g d) -
        if α d = α p then g (α p) + z' (Sum.inr false) else g (α d)
      have h1 := hg2' d
      by_cases hdp : d = p
      · rw [hdp] at h1 ⊢
        rw [if_pos rfl, if_neg hpq] at h1
        rw [if_neg hpq, if_pos rfl]
        linarith
      · have hdp' : α d ≠ α p := fun h => hdp (α.injective h)
        rw [if_neg hdp] at h1
        rw [if_neg hdp']
        by_cases hdq : d = α p
        · rw [if_pos hdq] at h1 ⊢
          rw [hdq, hα] at h1 ⊢
          linarith
        · rw [if_neg hdq] at h1 ⊢
          linarith
    · cases b
      · change z' (Sum.inr false) = g (α p) + z' (Sum.inr false) - g (α p)
        ring
      · change z' (Sum.inr true) = g (α p) - (g (α p) + z' (Sum.inr false))
        rw [hxy]
        ring

end

end CombinatorialMapB
