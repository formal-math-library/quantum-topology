/-
The part of flat polygons on one side of a surface of triangles is a polyhedron.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Alexander.Standard
import Canon.Lemmas.LowDimensionalTopology.MoveBound.TowerArith
import Canon.Lemmas.LowDimensionalTopology.Tower.PolyhedralComplex

/-!
# Sides of a surface in a polyhedron

The planes and sides of finitely many polygons of at most three corners and of triangles cut space
into convex cells.  A closed part of the polygons that changes only on the triangles is a union of
such cells, so it is a polyhedron of size bounded in the numbers of polygons and triangles.

## Main results

* `LowDimensionalTopology.Tower.isPolyhedronWith_side`.
-/

open Set Diagram

noncomputable section

namespace LowDimensionalTopology.Tower

/-- The points at which affine functions have given signs form a convex set. -/
theorem convex_setOf_signsAt_eq {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : ι → E →ᵃ[ℝ] ℝ) (σ : ι → SignType) : Convex ℝ {y | signsAt φ y = σ} := by
  have key : ∀ (g : E →ᵃ[ℝ] ℝ) (s : SignType),
      Convex ℝ {y | SignType.sign (g y) = s} := fun g s => by
    rcases s with _ | _ | _
    · exact (Set.ext fun y => sign_eq_zero_iff :
        {y | SignType.sign (g y) = _} = g ⁻¹' {0}) ▸ (convex_singleton (0 : ℝ)).affine_preimage g
    · exact (Set.ext fun y => sign_eq_neg_one_iff :
        {y | SignType.sign (g y) = _} = g ⁻¹' Iio 0) ▸ (convex_Iio (0 : ℝ)).affine_preimage g
    · exact (Set.ext fun y => sign_eq_one_iff :
        {y | SignType.sign (g y) = _} = g ⁻¹' Ioi 0) ▸ (convex_Ioi (0 : ℝ)).affine_preimage g
  rw [show {y | signsAt φ y = σ} = ⋂ i, {y | SignType.sign (φ i y) = σ i} by
    ext y; simp [funext_iff, signsAt]]
  exact convex_iInter fun i => key (φ i) (σ i)

/-- **The side.**  A closed part of finitely many polygons with at most three corners, containing
their points on the triangles and changing only there, is a polyhedron of bounded size. -/
theorem isPolyhedronWith_side {n : ℕ} {S : Fin n → Finset Space3} {T : Finset (Finset Space3)}
    (hS : ∀ j, (S j).card ≤ 3) (hT : ∀ t ∈ T, t.card ≤ 3) {Y : Set Space3}
    (hY : IsClosed Y) (hYX : Y ⊆ ⋃ j, convexHull ℝ (S j : Set Space3))
    (hXY : (⋃ j, convexHull ℝ (S j : Set Space3)) ∩ (⋃ t ∈ T, convexHull ℝ (t : Set Space3)) ⊆ Y)
    (hchange : closure ((⋃ j, convexHull ℝ (S j : Set Space3)) \ Y) ∩ Y ⊆
      ⋃ t ∈ T, convexHull ℝ (t : Set Space3)) :
    IsPolyhedronWith (iteratedExp 2 (n + T.card + 20)) Y := by
  classical
  set X := ⋃ j, convexHull ℝ (S j : Set Space3)
  set U := ⋃ t ∈ T, convexHull ℝ (t : Set Space3)
  choose ψ hψ using fun j => exists_hull_coords (hS j)
  choose χ hχ using fun t : T => exists_hull_coords (hT t t.2)
  let Φ : (Fin n × Fin (2 ^ 3 * (Module.finrank ℝ Space3 + 1))) ⊕
      (T × Fin (2 ^ 3 * (Module.finrank ℝ Space3 + 1))) → Space3 →ᵃ[ℝ] ℝ :=
    Sum.elim (fun q => ψ q.1 q.2) fun q => χ q.1 q.2
  have hX : IsSignClosed Φ X := isSignClosed_iUnion fun j =>
    IsSignClosed.of_comp (e := fun q => Sum.inl (j, q)) (hψ j)
  have hU : IsSignClosed Φ U := isSignClosed_iUnion fun t => isSignClosed_iUnion fun ht =>
    IsSignClosed.of_comp (e := fun q => Sum.inr (⟨t, ht⟩, q)) (hχ ⟨t, ht⟩)
  have hXc : IsClosed X :=
    isClosed_iUnion_of_finite fun j => ((S j).finite_toSet.isCompact_convexHull ℝ).isClosed
  -- each cell lies on one side
  have hcell : ∀ x ∈ Y, ∀ y, signsAt Φ y = signsAt Φ x → y ∈ Y := fun x hx y hy => by
    set C := {z | signsAt Φ z = signsAt Φ x}
    have hCX : C ⊆ X := fun z hz => hX x (hYX hx) z (hz.symm ▸ IsSignFace.refl _)
    by_cases hxU : x ∈ U
    · exact hXY ⟨hCX hy, hU x hxU y (hy.symm ▸ IsSignFace.refl _)⟩
    by_contra hyY
    obtain ⟨z, hzC, hzY, hzcl⟩ := isPreconnected_closed_iff.1
      (convex_setOf_signsAt_eq Φ (signsAt Φ x)).isPreconnected Y (closure (X \ Y)) hY
      isClosed_closure
      (fun z hz => (em (z ∈ Y)).imp_right fun h => subset_closure ⟨hCX hz, h⟩)
      ⟨x, rfl, hx⟩ ⟨y, hy, subset_closure ⟨hCX hy, hyY⟩⟩
    exact hxU (hU z (hchange ⟨hzcl, hzY⟩) x
      ((show signsAt Φ z = signsAt Φ x from hzC) ▸ IsSignFace.refl _))
  have hYs : IsSignClosed Φ Y := hY.closure_eq ▸ isSignClosed_closure hcell
  have hb : Bornology.IsBounded Y :=
    (isCompact_iUnion fun j => (S j).finite_toSet.isCompact_convexHull ℝ).isBounded.subset hYX
  obtain ⟨D, hcard, hD, -, hsub⟩ := exists_sign_triangulation hYs hb
  obtain ⟨hin, hcov⟩ := hsub Y subset_rfl hYs
  have hD4 : ∀ s ∈ D, ∃ P : Fin 4 → Space3, range P = (s : Set Space3) := fun s hs => by
    obtain ⟨hne, hind, -⟩ := hD s hs
    have h4 : s.card ≤ 4 := by
      have := hind.card_le_finrank_succ
      rw [Fintype.card_coe] at this
      exact this.trans (by
        simpa using Nat.add_le_add_right (Submodule.finrank_le (vectorSpan ℝ (range
          ((↑) : s → Space3)))) 1)
    have : Nonempty s := hne.coe_sort
    obtain ⟨g, hg⟩ : ∃ g : Fin 4 → s, Function.Surjective g :=
      (Function.Embedding.nonempty_of_card_le (α := s) (β := Fin 4) (by simpa using h4)).elim
        fun e => ⟨Function.invFun e, Function.invFun_surjective e.injective⟩
    exact ⟨(↑) ∘ g, by rw [hg.range_comp, Subtype.range_coe]⟩
  choose P hP using fun s : D => hD4 s s.2
  refine (IsPolyhedronWith.mono (t := D.card) ⟨_, le_rfl, fun i => P (D.equivFin.symm i), ?_⟩ ?_)
  · refine Subset.antisymm (fun x hx => ?_) (iUnion_subset fun i => ?_)
    · obtain ⟨s, hs, -, hxs⟩ := hcov x hx
      exact mem_iUnion.2 ⟨D.equivFin ⟨s, hs⟩, by dsimp only; rwa [Equiv.symm_apply_apply, hP]⟩
    · rw [hP]
      exact hin _ (D.equivFin.symm i).2 (hD _ (D.equivFin.symm i).2).2.2.2.1
  refine hcard.trans ?_
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe,
    finrank_euclideanSpace_fin]
  set x := n + T.card + 20
  have h64 : 64 * x ≤ 2 ^ x := by
    have key : ∀ m, 64 * (m + 20) ≤ 2 ^ (m + 20) := fun m => by
      induction m with
      | zero => norm_num
      | succ m ih => rw [show m + 1 + 20 = m + 20 + 1 by omega, pow_succ]; omega
    simpa [x, Nat.sub_add_cancel (show 20 ≤ x by omega)] using key (x - 20)
  have h12 : 12 * x ≤ 2 ^ x := le_trans (by omega) h64
  calc ((2 * (n * (2 ^ 3 * (3 + 1)) + T.card * (2 ^ 3 * (3 + 1))) + 1) ^ 3 + 1) ^ (3 + 1)
      ≤ ((64 * x) ^ 3) ^ (3 + 1) := by
        refine Nat.pow_le_pow_left ?_ _
        refine Nat.succ_le_of_lt (Nat.pow_lt_pow_left ?_ (by norm_num))
        omega
    _ ≤ ((2 ^ x) ^ 3) ^ (3 + 1) := Nat.pow_le_pow_left (Nat.pow_le_pow_left h64 3) (3 + 1)
    _ = 2 ^ (12 * x) := by rw [← pow_mul, ← pow_mul, mul_comm]
    _ ≤ 2 ^ 2 ^ x := Nat.pow_le_pow_right (by norm_num) h12
    _ = iteratedExp (0 + 1 + 1) x := by simp only [iteratedExp_succ, iteratedExp_zero]

end LowDimensionalTopology.Tower
