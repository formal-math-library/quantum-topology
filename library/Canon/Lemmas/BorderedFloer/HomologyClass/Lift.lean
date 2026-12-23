/-
From chains of the compact surface to homology classes of a bordered diagram.
-/
import Canon.Lemmas.BorderedFloer.HomologyClass.Chains
import Canon.Lemmas.SingularHomology.AffineRelativeMoves
import Canon.Lemmas.SingularHomology.HomotopyBoundary

/-!
# Periodic classes from chains of the surface

A chain of `Σ̄` whose boundary is a cycle in the α-curves and the boundary circle and a cycle in the
β-circles lifts to a class of `π₂(x, x)`: it is put at the level `1` of `[0, 1]`, the β-cycle is
moved down to the level `0`, and the strips over the generator are added.

## Main result

* `BorderedFloer.AnalyticBorderedDiagram.exists_mem_homologyClasses`.
-/

open AlgebraicTopology Finsupp Metric Set SingularSubdivision TupleComplex

noncomputable section

namespace BorderedFloer.AnalyticBorderedDiagram

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}

/-- The square `a × [0, 1] × [-2, 2]`, as a map of the standard tetrahedron, whose vertices go to
the corners. -/
def square (a : H.CompactSurface) : C(Splx 3, H.ThickSurface) :=
  ⟨fun v => ((a, projIcc 0 1 zero_le_one (v 1 + v 2)),
    projIcc (-2) 2 (by norm_num) (4 * (v 2 + v 3) - 2)), by
      have h : ∀ i, Continuous fun v : Splx 3 => v i := fun i =>
        (continuous_apply i).comp continuous_subtype_val
      exact (continuous_const.prodMk (continuous_projIcc.comp ((h 1).add (h 2)))).prodMk
        (continuous_projIcc.comp ((continuous_const.mul ((h 2).add (h 3))).sub continuous_const))⟩

/-- The barycentric coordinates on an edge of the tetrahedron. -/
theorem affine_vertex_pair_apply (i j l : Fin 4) (t : Splx 1) :
    affine ![stdSimplex.vertex i, stdSimplex.vertex j] t l =
      t 0 * (if i = l then 1 else 0) + t 1 * if j = l then 1 else 0 := by
  rw [affine_apply, Fin.sum_univ_two]
  simp [stdSimplex.vertex, Pi.single_apply, eq_comm]

/-- The coordinates of the square on an edge of the tetrahedron. -/
theorem coe_square_affine (a : H.CompactSurface) (i j : Fin 4) (t : Splx 1) :
    ((square a (affine ![stdSimplex.vertex i, stdSimplex.vertex j] t)).1.2 : ℝ) =
        t 0 * (if i = 1 ∨ i = 2 then 1 else 0) + t 1 * (if j = 1 ∨ j = 2 then 1 else 0) ∧
      ((square a (affine ![stdSimplex.vertex i, stdSimplex.vertex j] t)).2 : ℝ) =
        4 * (t 0 * (if i = 2 ∨ i = 3 then 1 else 0) +
          t 1 * (if j = 2 ∨ j = 3 then 1 else 0)) - 2 := by
  have h0 : 0 ≤ t 0 := t.2.1 0
  have h1 : 0 ≤ t 1 := t.2.1 1
  have h01 : t 0 + t 1 = 1 := (Fin.sum_univ_two _).symm.trans t.2.2
  have hmax : ∀ c d x : ℝ, c ≤ x → x ≤ d → max c (min d x) = x := fun c d x h h' => by
    rw [min_eq_right h', max_eq_right h]
  constructor
  · refine (coe_projIcc 0 1 zero_le_one _).trans ?_
    rw [affine_vertex_pair_apply, affine_vertex_pair_apply]
    rw [hmax] <;> fin_cases i <;> fin_cases j <;> simp <;> linarith
  · refine (coe_projIcc (-2) 2 (by norm_num) _).trans ?_
    rw [affine_vertex_pair_apply, affine_vertex_pair_apply]
    rw [hmax] <;> fin_cases i <;> fin_cases j <;> simp <;> linarith

/-- **The square over a crossing**: a chain whose boundary is the lower strip less the upper one, up
to a chain of the sides. -/
theorem exists_square {a : H.CompactSurface} (ha : (a : H.Surface) ∈ H.alphaSet ∩ H.betaSet) :
    ∃ (T : SChain H.ThickSurface 2) (s : SChain H.ThickSurface 1),
      sbdry _ 1 T = single (H.strip a ⟨-2, by norm_num⟩) 1 - single (H.strip a ⟨2, by norm_num⟩) 1 +
        s ∧ (∀ τ ∈ s.support, range τ ⊆ H.sides ×ˢ univ) ∧ ∀ τ ∈ T.support, ∀ t, (τ t).1.1 = a := by
  classical
  let e : Fin 4 → Splx 3 := fun i => stdSimplex.vertex i
  have h01 : ∀ t : Splx 1, t 0 + t 1 = 1 := fun t => (Fin.sum_univ_two _).symm.trans t.2.2
  have hl : (square a).comp (affine ![e 0, e 1]) = H.strip a ⟨-2, by norm_num⟩ := by
    ext1 t
    have h := coe_square_affine a 0 1 t
    exact Prod.ext (Prod.ext rfl (Subtype.ext (h.1.trans (by simp; rfl))))
      (Subtype.ext (h.2.trans (by simp; rfl)))
  have hu : (square a).comp (affine ![e 3, e 2]) = H.strip a ⟨2, by norm_num⟩ := by
    ext1 t
    have h := coe_square_affine a 3 2 t
    have h2 := h01 t
    exact Prod.ext (Prod.ext rfl (Subtype.ext (h.1.trans (by simp; rfl))))
      (Subtype.ext (h.2.trans (by simp; change _ = (2 : ℝ); linarith)))
  refine ⟨real (square a) 2 (tri (e 0) (e 1) (e 2) - tri (e 0) (e 3) (e 2)),
    single ((square a).comp (affine ![e 1, e 2])) 1 -
      single ((square a).comp (affine ![e 0, e 3])) 1,
    ?_, ?_, ?_⟩
  · rw [sbdry_real, map_sub, bdry_tri, bdry_tri]
    simp only [map_sub, map_add, real_single]
    rw [hl, hu]
    abel
  · intro τ hτ
    rcases Finset.mem_union.1 (support_sub hτ) with h | h <;>
      obtain rfl := Finset.mem_singleton.1 (support_single_subset h) <;>
      rintro _ ⟨t, rfl⟩
    · refine ⟨Or.inl ⟨ha.1, Subtype.ext ((coe_square_affine a 1 2 t).1.trans ?_)⟩, mem_univ _⟩
      simpa using h01 t
    · refine ⟨Or.inr (Or.inl ⟨ha.2, Subtype.ext ((coe_square_affine a 0 3 t).1.trans ?_)⟩),
        mem_univ _⟩
      simp
  · intro τ hτ t
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 (mapDomain_support hτ)
    rfl

/-- The copy `Σ̄ × u × 0` of the surface in `Σ̄ × [0, 1] × [-2, 2]`. -/
def level (u : unitInterval) : C(H.CompactSurface, H.ThickSurface) :=
  ⟨fun p => ((p, u), ⟨0, by norm_num⟩), by fun_prop⟩

/-- **The prism over a cycle in the β-circles** between the two levels. -/
theorem exists_prism {b : SChain H.CompactSurface 1} (hb0 : sbdry _ 0 b = 0)
    (hb : ∀ τ ∈ b.support, ∀ t, (τ t : H.Surface) ∈ H.betaSet) :
    ∃ w : SChain H.ThickSurface 2, sbdry _ 1 w = push (level 1) 1 b - push (level 0) 1 b ∧
      ∀ τ ∈ w.support, ∀ t, ((τ t).1.1 : H.Surface) ∈ H.betaSet := by
  let B : Set H.CompactSurface := {p | (p : H.Surface) ∈ H.betaSet}
  obtain ⟨b, rfl⟩ := exists_push_val_eq (S := B) fun τ hτ => range_subset_iff.2 (hb τ hτ)
  have hb1 : sbdry _ 0 b = 0 := push_injective (φ := ⟨Subtype.val, continuous_subtype_val⟩)
    Subtype.val_injective (by rw [push_sbdry, hb0, map_zero])
  let F : C(ℝ × B, (B × unitInterval) × Icc (-2 : ℝ) 2) :=
    ⟨fun p => ((p.2, projIcc 0 1 zero_le_one p.1), ⟨0, by norm_num⟩), by fun_prop⟩
  obtain ⟨w, hw⟩ := exists_sbdry_eq_push_sub_push F hb1
  let j : C((B × unitInterval) × Icc (-2 : ℝ) 2, H.ThickSurface) :=
    ⟨fun p => ((p.1.1, p.1.2), p.2), by fun_prop⟩
  refine ⟨push j 2 w, ?_, fun τ hτ t => ?_⟩
  · rw [← push_sbdry, hw, map_sub, push_push, push_push, push_push, push_push]
    congr 3
    · exact ContinuousMap.ext fun p =>
        congrArg (fun u => (((p : H.CompactSurface), u), (⟨0, by norm_num⟩ : Icc (-2 : ℝ) 2)))
          (projIcc_right (h := zero_le_one))
    · exact ContinuousMap.ext fun p =>
        congrArg (fun u => (((p : H.CompactSurface), u), (⟨0, by norm_num⟩ : Icc (-2 : ℝ) 2)))
          (projIcc_left (h := zero_le_one))
  · classical
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 (mapDomain_support hτ)
    exact (w t).1.1.2

/-- **Periodic classes from chains of the surface.** -/
theorem exists_mem_homologyClasses (x : H.Generator) {d : SChain H.CompactSurface 2}
    {a b : SChain H.CompactSurface 1} (hab : sbdry _ 1 d = a + b) (hb0 : sbdry _ 0 b = 0)
    (ha : ∀ τ ∈ a.support, ∀ t,
      (τ t : H.Surface) ∈ H.alphaSet ∪ H.boundaryCircle \ {H.basepoint})
    (hb : ∀ τ ∈ b.support, ∀ t, (τ t : H.Surface) ∈ H.betaSet) :
    ∃ (c : SChain H.ThickSurface 2) (e : SChain H.CompactSurface 2),
      relativeClass (H.classBoundary x x) c ∈ H.homologyClasses x x ∧
      (∀ τ ∈ (sbdry _ 1 c).support, range τ ⊆ H.classBoundary x x) ∧
      push (ContinuousMap.fst.comp ContinuousMap.fst) 2 c = d + e ∧
      ∀ τ ∈ e.support, ∀ t, (τ t : H.Surface) ∈ H.betaSet := by
  classical
  obtain ⟨w, hw, hwb⟩ := exists_prism hb0 hb
  have hx : ∀ p ∈ x.points, (p : H.Surface) ∈ H.alphaSet ∩ H.betaSet := fun p hp =>
    (x.2.1 (Generator.mem_points.1 hp)).imp_left And.left
  choose! T s hT hs hTp using fun p hp => exists_square (hx p hp)
  let S : Submodule ℤ (SChain H.ThickSurface 1) := supported ℤ ℤ {τ | range τ ⊆ H.sides ×ˢ univ}
  let E : Submodule ℤ (SChain H.CompactSurface 2) :=
    supported ℤ ℤ {τ | ∀ t, (τ t : H.Surface) ∈ H.betaSet}
  have hc : sbdry _ 1 (push (level 1) 2 d - w + ∑ p ∈ x.points, T p) =
      strips x ⟨-2, by norm_num⟩ - strips x ⟨2, by norm_num⟩ +
        (push (level 1) 1 a + push (level 0) 1 b + ∑ p ∈ x.points, s p) := by
    rw [map_add, map_sub, ← push_sbdry, hab, hw, map_sum, Finset.sum_congr rfl hT,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, map_add, strips, strips]
    abel
  have hsS : push (level 1) 1 a + push (level 0) 1 b + ∑ p ∈ x.points, s p ∈ S := by
    refine S.add_mem (S.add_mem (fun τ hτ => ?_) fun τ hτ => ?_) (S.sum_mem hs)
    · obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.1 (mapDomain_support hτ)
      rintro _ ⟨t, rfl⟩
      exact ⟨(ha ρ hρ t).elim (fun h => Or.inl ⟨h, rfl⟩) fun h => Or.inr (Or.inr h), mem_univ _⟩
    · obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.1 (mapDomain_support hτ)
      rintro _ ⟨t, rfl⟩
      exact ⟨Or.inr (Or.inl ⟨hb ρ hρ t, rfl⟩), mem_univ _⟩
  refine ⟨_, ∑ p ∈ x.points, push (ContinuousMap.fst.comp ContinuousMap.fst) 2 (T p) -
    push (ContinuousMap.fst.comp ContinuousMap.fst) 2 w,
    (mem_homologyClasses_iff _).2 ⟨_, _, hc, hsS, rfl⟩, range_subset_classBoundary hc hsS, ?_,
    (E.sub_mem (E.sum_mem fun p hp τ hτ => ?_) fun τ hτ => ?_ : _ ∈ E)⟩
  · rw [map_add, map_sub, push_push, map_sum]
    have h1 : (ContinuousMap.fst.comp ContinuousMap.fst : C(H.ThickSurface, _)).comp (level 1) =
        ContinuousMap.id _ := rfl
    rw [h1, push_id]
    abel
  · obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.1 (mapDomain_support hτ)
    intro t
    change ((ρ t).1.1 : H.Surface) ∈ H.betaSet
    rw [hTp p hp ρ hρ t]
    exact (hx p hp).2
  · obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.1 (mapDomain_support hτ)
    exact hwb ρ hρ

end BorderedFloer.AnalyticBorderedDiagram
