/-
Triangulations adapted to a map between sets of triangles.
-/
import Canon.Lemmas.LowDimensionalTopology.MoveBound.TowerArith
import Canon.Lemmas.LowDimensionalTopology.Tower.PolyhedralComplex

/-!
# Adapted triangles

A continuous map with boundedly many pieces between two unions of triangles has a triangulation of
bounded size of its source that refines the triangles there and on each simplex of which it is
affine with image in one triangle.  The signs that cut out the pieces, and those of the
coordinates of the target triangles after each piece, decide it.

## Main results

* `LowDimensionalTopology.Tower.exists_adapted_triangles`: the triangulation.

This file contains auxiliary lemmas only.
-/

open Set Diagram

noncomputable section

namespace LowDimensionalTopology.Tower

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- On a segment a map that is affine and has pieces is one of the pieces. -/
theorem exists_piece_eq {N : ℕ} {B : V →ᵃ[ℝ] W} {A : Fin N → V →ᵃ[ℝ] W} {a x : V}
    (h : ∀ u ∈ Ico (0 : ℝ) 1, ∃ j, B (AffineMap.lineMap a x u) = A j (AffineMap.lineMap a x u)) :
    ∃ j, B a = A j a ∧ B x = A j x := by
  choose j hj using fun u : Ico (0 : ℝ) 1 => h u u.2
  have : Infinite (Ico (0 : ℝ) 1) := (Ico_infinite zero_lt_one).to_subtype
  obtain ⟨u, u', hne, he⟩ := Finite.exists_ne_map_eq_of_infinite j
  refine ⟨j u, ?_⟩
  have hne' : (u' : ℝ) - u ≠ 0 := sub_ne_zero.2 fun e => hne (Subtype.ext e).symm
  -- the two agree on the whole line
  have key : ∀ r : ℝ, B (AffineMap.lineMap a x r) = A (j u) (AffineMap.lineMap a x r) := fun r => by
    let g : ℝ →ᵃ[ℝ] W := (B - A (j u)).comp (AffineMap.lineMap a x)
    have h1 : g u = 0 := sub_eq_zero.2 (hj u)
    have h2 : g u' = 0 := sub_eq_zero.2 (he ▸ hj u')
    have h3 : g r = 0 := by
      rw [show r = AffineMap.lineMap (u : ℝ) u' ((r - u) / ((u' : ℝ) - u)) by
        rw [AffineMap.lineMap_apply_module', smul_eq_mul, div_mul_cancel₀ _ hne', sub_add_cancel],
        AffineMap.apply_lineMap, h1, h2, AffineMap.lineMap_same_apply]
    exact sub_eq_zero.1 h3
  exact ⟨by simpa using key 0, by simpa using key 1⟩

/-- **Adapted triangles.**  A map with `N` pieces between the unions of two sets of triangles has a
triangulation of bounded size of the source, refining its triangles, with each simplex taken
affinely into one triangle. -/
theorem exists_adapted_triangles [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    {T : Finset (Finset V)} {R : Finset (Finset W)}
    {G : V → W} {N d : ℕ} (hT : ∀ t ∈ T, t.card ≤ 3) (hR : ∀ t ∈ R, t.card ≤ 3)
    (hd : Module.finrank ℝ V ≤ d ∧ Module.finrank ℝ W ≤ d)
    (hG : HasPiecesOn N G (⋃ t ∈ T, convexHull ℝ (t : Set V)))
    (hc : ContinuousOn G (⋃ t ∈ T, convexHull ℝ (t : Set V)))
    (hmaps : MapsTo G (⋃ t ∈ T, convexHull ℝ (t : Set V))
      (⋃ t ∈ R, convexHull ℝ (t : Set W))) :
    ∃ T₂ : Finset (Finset V), T₂.card ≤ iteratedExp 6 (T.card + R.card + N + d + 10) ∧
      (∀ s ∈ T₂, AffineIndependent ℝ ((↑) : s → V)) ∧
      (∀ s ∈ T₂, ∀ u ∈ T₂, convexHull ℝ (s : Set V) ∩ convexHull ℝ (u : Set V) ⊆
        convexHull ℝ ((s : Set V) ∩ u)) ∧
      (⋃ s ∈ T₂, convexHull ℝ (s : Set V)) = ⋃ t ∈ T, convexHull ℝ (t : Set V) ∧
      ∀ s ∈ T₂, ∃ t ∈ T, ∃ r ∈ R, convexHull ℝ (s : Set V) ⊆ convexHull ℝ (t : Set V) ∧
        G '' convexHull ℝ (s : Set V) ⊆ convexHull ℝ (r : Set W) ∧
        ∃ A : V →ᵃ[ℝ] W, EqOn G A (convexHull ℝ (s : Set V)) := by
  classical
  obtain ⟨ψ, hψ⟩ := hG.exists_functions
  obtain ⟨A, hA⟩ := hG
  choose χ hχ using fun r : R => exists_hull_coords (hR r r.2)
  let φ : Fin (Module.finrank ℝ W * N ^ 2) ⊕
      (Fin N × R × Fin (2 ^ 3 * (Module.finrank ℝ W + 1))) → V →ᵃ[ℝ] ℝ :=
    Sum.elim ψ fun q => (χ q.2.1 q.2.2).comp (A q.1)
  obtain ⟨T', hcard, hT', hglue, -, hsub, -⟩ :=
    exists_complex_of_hulls (fun t : T => (t : Finset V)) (fun t => hT t t.2) φ
  refine ⟨T'.filter fun s => ∃ t ∈ T, convexHull ℝ (s : Set V) ⊆ convexHull ℝ (t : Set V),
    ?_, fun s hs => (hT' s (Finset.mem_filter.1 hs).1).2.2.1,
    fun s hs u hu => hglue s (Finset.mem_filter.1 hs).1 u (Finset.mem_filter.1 hu).1, ?_,
    fun s hs => ?_⟩
  · refine (Finset.card_filter_le _ _).trans (hcard.trans ?_)
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
    set x := T.card + R.card + N + d + 10 with hx
    have hV : Module.finrank ℝ V + 1 ≤ x := by omega
    have hW : Module.finrank ℝ W + 1 ≤ x := by omega
    have hTx : T.card ≤ x := by omega
    have hRx : R.card ≤ x := by omega
    have hNx : N ≤ x := by omega
    have hx10 : 10 ≤ x := by omega
    clear_value x
    have hbase : 2 * (T.card * (2 ^ 3 * (Module.finrank ℝ V + 1)) + (Module.finrank ℝ W * N ^ 2 +
        N * (R.card * (2 ^ 3 * (Module.finrank ℝ W + 1))))) + 1 ≤ x ^ 5 := by
      have h1 : T.card * (2 ^ 3 * (Module.finrank ℝ V + 1)) ≤ 8 * x ^ 3 :=
        (Nat.mul_le_mul hTx (Nat.mul_le_mul_left _ hV)).trans
          (by nlinarith [Nat.mul_le_mul_left (x * x) (by omega : 1 ≤ x)])
      have h2 : Module.finrank ℝ W * N ^ 2 ≤ x ^ 3 :=
        (Nat.mul_le_mul (by omega : Module.finrank ℝ W ≤ x)
          (Nat.pow_le_pow_left hNx 2)).trans_eq (by ring)
      have h3 : N * (R.card * (2 ^ 3 * (Module.finrank ℝ W + 1))) ≤ 8 * x ^ 3 :=
        (Nat.mul_le_mul hNx (Nat.mul_le_mul hRx (Nat.mul_le_mul_left _ hW))).trans_eq (by ring)
      have h5 : 10 * 10 * x ^ 3 ≤ x ^ 5 :=
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul hx10 hx10)).trans_eq (by ring)
      have : 1 ≤ x ^ 3 := Nat.one_le_pow _ _ (by omega)
      omega
    have hx5 : 1 ≤ x ^ 5 := Nat.one_le_pow _ _ (by omega)
    have h6 : x ^ 5 * 2 ≤ x ^ 6 := by
      rw [pow_succ x 5]
      exact Nat.mul_le_mul_left _ (by omega)
    refine (Nat.pow_le_pow_left (Nat.add_le_add_right ((Nat.pow_le_pow_left hbase _).trans
      (Nat.pow_le_pow_right hx5 (by omega : Module.finrank ℝ V ≤ x))) 1) _).trans
      ((Nat.pow_le_pow_right (Nat.succ_pos _) hV).trans ?_)
    have hstep : (x ^ 5) ^ x + 1 ≤ (2 ^ (6 * x)) ^ x := by
      calc (x ^ 5) ^ x + 1 ≤ (x ^ 5) ^ x * 2 := by
            have := Nat.one_le_pow x (x ^ 5) hx5
            omega
        _ ≤ (x ^ 5) ^ x * 2 ^ x :=
            Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega) 2)
        _ = (x ^ 5 * 2) ^ x := (mul_pow _ _ _).symm
        _ ≤ ((2 ^ x) ^ 6) ^ x := Nat.pow_le_pow_left
            (h6.trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 6)) x
        _ = (2 ^ (6 * x)) ^ x := by rw [← pow_mul, ← pow_mul, ← pow_mul]; ring_nf
    refine (Nat.pow_le_pow_left hstep x).trans ?_
    rw [← pow_mul, ← pow_mul]
    refine le_trans ?_ (iteratedExp_le_iteratedExp (show 3 ≤ 6 by norm_num) le_rfl)
    rw [iteratedExp_succ, iteratedExp_succ, iteratedExp_succ, iteratedExp_zero]
    refine Nat.pow_le_pow_right (by norm_num) (le_trans ?_ (Nat.pow_le_pow_right (by norm_num)
      (?_ : 3 * x + 3 ≤ 2 ^ x)))
    · rw [← mul_assoc (6 * x)]
      calc 6 * x * x * x ≤ 2 ^ 3 * 2 ^ x * 2 ^ x * 2 ^ x :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) Nat.lt_two_pow_self.le)
              Nat.lt_two_pow_self.le) Nat.lt_two_pow_self.le
        _ = 2 ^ (3 * x + 3) := by rw [← pow_add, ← pow_add, ← pow_add]; ring_nf
    · have h := (Nat.lt_two_pow_self : x - 3 < 2 ^ (x - 3))
      have e : 2 ^ x = 2 ^ (x - 3) * 8 := by
        rw [show (8 : ℕ) = 2 ^ 3 from rfl, ← pow_add, Nat.sub_add_cancel (by omega)]
      omega
  · refine Subset.antisymm (iUnion₂_subset fun s hs => ?_) (iUnion₂_subset fun t ht x hx => ?_)
    · obtain ⟨t, ht, hst⟩ := (Finset.mem_filter.1 hs).2
      exact hst.trans (subset_iUnion₂_of_subset t ht subset_rfl)
    · obtain ⟨s, hs, hst, hxs⟩ := hsub ⟨t, ht⟩ x hx
      exact mem_iUnion₂.2 ⟨s, Finset.mem_filter.2 ⟨hs, t, ht, hst⟩, hxs⟩
  obtain ⟨hs', t, ht, hst⟩ := Finset.mem_filter.1 hs
  obtain ⟨-, -, -, -, a, ha, hsign⟩ := hT' s hs'
  have hsX : convexHull ℝ (s : Set V) ⊆ ⋃ t ∈ T, convexHull ℝ (t : Set V) :=
    hst.trans (subset_iUnion₂_of_subset t ht subset_rfl)
  have haS : a ∈ convexHull ℝ (s : Set V) := subset_convexHull ℝ _ ha
  obtain ⟨B, hGB⟩ := exists_affine_of_signs hψ (convex_convexHull ℝ _) hsX (hc.mono hsX) haS
    fun x hx q => (hsign x hx).1 (.inl q)
  obtain ⟨r, hr, har⟩ := mem_iUnion₂.1 (hmaps (hsX haS))
  refine ⟨t, ht, r, hr, hst, ?_, B, hGB⟩
  rintro _ ⟨x, hx, rfl⟩
  -- one piece gives the values at both ends
  obtain ⟨j, hja, hjx⟩ := exists_piece_eq (B := B) (A := A) (a := a) (x := x) fun u hu => by
    have hux := (convex_convexHull ℝ _).lineMap_mem haS hx ⟨hu.1, hu.2.le⟩
    obtain ⟨j, hj⟩ := hA _ (hsX hux)
    exact ⟨j, (hGB hux).symm.trans hj⟩
  rw [hGB hx, hjx]
  rw [hGB haS, hja] at har
  exact hχ ⟨r, hr⟩ _ har _ fun q => (hsign x hx).1 (.inr (j, ⟨r, hr⟩, q))

end LowDimensionalTopology.Tower
