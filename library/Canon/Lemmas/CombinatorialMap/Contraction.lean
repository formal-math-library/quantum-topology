import Canon.CombinatorialMap.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Contraction of a network of tensors on a combinatorial map

A network puts a tensor at every vertex, with one slot for each dart, and sums over one index for
each edge, which fills the slots of both of its darts. A change of variables at each edge leaves
the sum the same.

## Main results

* `CombinatorialMapB.sum_prod_gauge`: the invariance of a contraction under a change of variables.
-/

namespace CombinatorialMapB

variable {D V E F R β β' : Type*} [Fintype D] [Fintype V] [Fintype E] [DecidableEq D]
  [DecidableEq V] [DecidableEq E] [Fintype β] [Fintype β'] [DecidableEq β'] [CommSemiring R]

omit [Fintype V] [DecidableEq V] in
/-- A product over darts is a product over edges of the factors of tail and head. -/
theorem prod_darts_eq_prod_edges (Γ : CombinatorialMapB D V E F) {dir : E → D}
    (hdir : ∀ e, Γ.edge (dir e) = e) (φ : D → R) :
    ∏ d, φ d = ∏ e, φ (dir e) * φ (Γ.flip (dir e)) := by
  rw [← Finset.prod_fiberwise Finset.univ Γ.edge φ]
  refine Finset.prod_congr rfl fun e _ => ?_
  have : (Finset.univ.filter fun d => Γ.edge d = e) = {dir e, Γ.flip (dir e)} := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    refine Iff.trans ?_ (Γ.edge_eq_iff (dir e) d)
    rw [hdir, eq_comm]
  rw [this, Finset.prod_pair (Γ.flip_ne (dir e)).symm]

/-- **Change of variables in a contraction.** If the tensor at each vertex arises from another
one by a matrix in each slot, and at each edge the two matrices contract to a diagonal matrix
with entries `w`, then the contraction of the first network is the contraction of the second
weighted by `w`. -/
theorem sum_prod_gauge (Γ : CombinatorialMapB D V E F) {dir : E → D}
    (hdir : ∀ e, Γ.edge (dir e) = e) (f : ∀ v, ({d // Γ.vert d = v} → β') → R)
    (N : D → β' → β → R) (w : E → β' → R)
    (hN : ∀ e y y', ∑ x, N (dir e) y x * N (Γ.flip (dir e)) y' x = if y = y' then w e y else 0) :
    ∑ g : E → β, ∏ v, ∑ y : {d // Γ.vert d = v} → β',
        f v y * ∏ d, N d.1 (y d) (g (Γ.edge d.1)) =
      ∑ g : E → β', (∏ e, w e (g e)) * ∏ v, f v fun d => g (Γ.edge d.1) := by
  classical
  have hflip : ∀ e, Γ.edge (Γ.flip (dir e)) = e := fun e =>
    ((Γ.edge_eq_iff _ _).2 (Or.inr rfl)).symm.trans (hdir e)
  simp only [Fintype.prod_sum]
  rw [Finset.sum_comm]
  let Φ : (D → β') ≃ (∀ v, {d // Γ.vert d = v} → β') :=
    { toFun := fun Y v d => Y d.1
      invFun := fun Z d => Z (Γ.vert d) ⟨d, rfl⟩
      left_inv := fun Y => rfl
      right_inv := fun Z => by
        funext v ⟨d, hd⟩
        subst hd
        rfl }
  rw [← Φ.sum_comp]
  have step : ∀ Y : D → β', (∑ g : E → β, ∏ v, f v (Φ Y v) *
        ∏ d : {d // Γ.vert d = v}, N d.1 (Φ Y v d) (g (Γ.edge d.1))) =
      (∏ v, f v fun d => Y d.1) *
        ∏ e, if Y (dir e) = Y (Γ.flip (dir e)) then w e (Y (dir e)) else 0 := by
    intro Y
    have hd : ∀ g : E → β, (∏ v, ∏ d : {d // Γ.vert d = v}, N d.1 (Y d.1) (g (Γ.edge d.1))) =
        ∏ e, N (dir e) (Y (dir e)) (g e) * N (Γ.flip (dir e)) (Y (Γ.flip (dir e))) (g e) := by
      intro g
      have h1 := Fintype.prod_fiberwise Γ.vert fun d => N d (Y d) (g (Γ.edge d))
      refine h1.trans ?_
      rw [Γ.prod_darts_eq_prod_edges hdir fun d => N d (Y d) (g (Γ.edge d))]
      simp only [hdir, hflip]
    simp only [Φ, Equiv.coe_fn_mk, Finset.prod_mul_distrib]
    simp only [hd, ← Finset.mul_sum]
    rw [← Fintype.prod_sum fun e x => N (dir e) (Y (dir e)) x *
      N (Γ.flip (dir e)) (Y (Γ.flip (dir e))) x]
    simp only [hN]
  simp only [step]
  refine Finset.sum_bij_ne_zero (fun Y _ _ => fun e => Y (dir e)) (fun _ _ _ => Finset.mem_univ _)
    ?_ ?_ ?_
  · intro Y _ hY Y' _ hY' h
    funext d
    have hd : ∀ (Z : D → β'), (∏ v, f v fun d => Z d.1) *
        (∏ e, if Z (dir e) = Z (Γ.flip (dir e)) then w e (Z (dir e)) else 0) ≠ 0 →
        Z d = Z (dir (Γ.edge d)) := by
      intro Z hZ
      rcases (Γ.edge_eq_iff (dir (Γ.edge d)) d).1 (hdir _) with e | e
      · exact congrArg Z e
      · by_contra hne
        apply hZ
        rw [Finset.prod_eq_zero (Finset.mem_univ (Γ.edge d))
          (if_neg fun h' => hne ((congrArg Z e).trans h'.symm)), mul_zero]
    rw [hd Y hY, hd Y' hY']
    exact congrFun h _
  · intro g _ hg
    refine ⟨fun d => g (Γ.edge d), Finset.mem_univ _, ?_, funext fun e => congrArg g (hdir e)⟩
    simpa [hdir, hflip, mul_comm] using hg
  · intro Y _ hY
    have he : ∀ e, Y (dir e) = Y (Γ.flip (dir e)) := by
      intro e
      by_contra hne
      apply hY
      rw [Finset.prod_eq_zero (Finset.mem_univ e) (if_neg hne), mul_zero]
    simp only [he, if_true, mul_comm]
    refine congrArg₂ (· * ·) rfl (Finset.prod_congr rfl fun v _ => congrArg (f v) ?_)
    funext d
    rcases (Γ.edge_eq_iff (dir (Γ.edge d.1)) d.1).1 (hdir _) with e | e
    · rw [← he]; exact congrArg Y e
    · exact congrArg Y e

end CombinatorialMapB
