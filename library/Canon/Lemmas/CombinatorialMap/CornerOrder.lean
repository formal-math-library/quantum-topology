/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CombinatorialMap.Trivalent

/-!
# Branchings and orders of the corners

A trivalent map is dual to a triangulation: the vertices are the triangles, a dart is a side of the
triangle of its vertex, and the corners of this triangle lie between successive darts. The corner
of a dart `d` is the one between `d` and the next dart `rot d`. An oriented edge, turned by a
quarter turn, orients the two sides of triangles that are glued along it.

## Main statement

* `CombinatorialMapB.isBranching_iff_existsUnique_cornerOrder`: an orientation of the edges is a
  branching exactly when it comes from an order of the corners of each triangle.
-/

namespace CombinatorialMapB

variable {D V E F : Type*} [Finite D] {M : CombinatorialMapB D V E F}

/-- `CombinatorialMapB.IsBranching` on a trivalent map: the orientations of the edges which, turned
by a quarter turn, direct the sides of every triangle of the dual triangulation from the smaller to
the larger corner, for an order of its three corners. The order is then unique. The triangle of a
vertex has the darts of the vertex as its sides, and the side `rot d` runs between the corner of `d`
and that of `rot d`. -/
theorem isBranching_iff_existsUnique_cornerOrder (hM : M.IsTrivalent) {dir : E → D}
    (hdir : ∀ e, M.edge (dir e) = e) : M.IsBranching dir ↔
      ∃! rank : D → Fin 3, (∀ v, Set.InjOn rank {d | M.vert d = v}) ∧
        ∀ d, dir (M.edge (M.rot d)) = M.rot d ↔ rank d < rank (M.rot d) := by
  classical
  set b : D → Bool := fun d => decide (dir (M.edge d) = d)
  have hbt (d : D) : b d = true ↔ dir (M.edge d) = d := decide_eq_true_iff
  have hvert (d : D) : M.vert (M.rot (M.rot d)) = M.vert d := by simp only [M.vert_rot_apply]
  constructor
  · intro h
    have hne (d : D) : ¬ (b d = b (M.rot d) ∧ b (M.rot d) = b (M.rot (M.rot d))) := by
      rintro ⟨h1, h2⟩
      obtain ⟨⟨p, hp, hp'⟩, q, hq, hq'⟩ := h.2 (M.vert d)
      have hall (x : D) (hx : M.vert x = M.vert d) : b x = b d := by
        rcases hM.eq_or_eq_or_eq_of_vert_eq hx with rfl | rfl | rfl
        exacts [rfl, h1.symm, (h1.trans h2).symm]
      exact hq' ((hbt q).1 (((hall q hq).trans (hall p hp).symm).trans ((hbt p).2 hp')))
    refine ⟨fun d => cond (b d) (cond (b (M.rot d)) 1 2) (cond (b (M.rot d)) 0 1),
      ⟨fun v x hx y hy hxy => ?_, fun d => ?_⟩, fun rank ⟨hinj, hr⟩ => funext fun d => ?_⟩
    · obtain rfl : M.vert y = v := hy
      have key : ∀ a c e : Bool, ¬ (a = c ∧ c = e) →
          cond a (cond c (1 : Fin 3) 2) (cond c 0 1) ≠ cond c (cond e 1 2) (cond e 0 1) ∧
          cond a (cond c (1 : Fin 3) 2) (cond c 0 1) ≠ cond e (cond a 1 2) (cond a 0 1) := by
        decide
      have hk := key _ _ _ (hne y)
      rcases hM.eq_or_eq_or_eq_of_vert_eq hx with rfl | rfl | rfl
      · rfl
      · exact absurd hxy.symm hk.1
      · simp only [hM.rot_rot_rot] at hxy
        exact absurd hxy.symm hk.2
    · have key : ∀ a c e : Bool, ¬ (a = c ∧ c = e) → (c = true ↔
          cond a (cond c (1 : Fin 3) 2) (cond c 0 1) < cond c (cond e 1 2) (cond e 0 1)) := by
        decide
      exact (hbt _).symm.trans (key _ _ _ (hne d))
    · have key : ∀ (a c e : Bool) (x y z : Fin 3), x ≠ y → y ≠ z → z ≠ x → (c = true ↔ x < y) →
          (e = true ↔ y < z) → (a = true ↔ z < x) →
            x = cond a (cond c (1 : Fin 3) 2) (cond c 0 1) := by
        decide
      refine key _ _ (b (M.rot (M.rot d))) _ (rank (M.rot d)) (rank (M.rot (M.rot d)))
        (fun h => ?_) (fun h => ?_) (fun h => ?_) ((hbt _).trans (hr d)) ((hbt _).trans (hr _)) ?_
      · exact hM.rot_ne d (hinj _ rfl (M.vert_rot_apply d) h).symm
      · exact hM.rot_ne _ (hinj _ rfl (M.vert_rot_apply _) h).symm
      · exact hM.rot_rot_ne d (hinj _ (hvert d) rfl h)
      · have := hr (M.rot (M.rot d))
        rw [hM.rot_rot_rot] at this
        exact (hbt _).trans this
  · rintro ⟨rank, ⟨hinj, h⟩, -⟩
    refine ⟨hdir, fun v => ?_⟩
    obtain ⟨d, rfl⟩ := M.vert_surjective v
    have h3 := h (M.rot (M.rot d))
    rw [hM.rot_rot_rot] at h3
    constructor
    · by_contra! hc
      have h1 := mt (h d).2 (hc _ (M.vert_rot_apply d))
      have h2 := mt (h _).2 (hc _ (hvert d))
      have h4 := mt h3.2 (hc d rfl)
      refine hM.rot_ne d (hinj _ (M.vert_rot_apply d) rfl ?_)
      omega
    · by_contra! hc
      have h1 := (h d).1 (hc _ (M.vert_rot_apply d))
      have h2 := (h _).1 (hc _ (hvert d))
      have h4 := h3.1 (hc d rfl)
      omega

end CombinatorialMapB
