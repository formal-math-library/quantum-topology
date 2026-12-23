/-
A fine cover on which a map into a listed space is affine.
-/
import Canon.Lemmas.LowDimensionalTopology.MoveBound.TowerArith
import Canon.Lemmas.LowDimensionalTopology.Tower.InversePieces
import Canon.Lemmas.LowDimensionalTopology.Tower.PolyhedralComplex
import Canon.Lemmas.NormalSurfaces.Conjugacy.EdgeImage
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# A fine cover over a listed space

A map of triangles into the space of a list, followed by a linear map that is injective on every
member, is affine on each triangle.  Inverted on the members this gives the map boundedly many
affine pieces.  The triangulation by their signs has boundedly many triangles, on each of which the
map is affine and goes into one member.

## Main results

* `LowDimensionalTopology.Tower.exists_fine_cover`.

This file contains auxiliary lemmas only.
-/

open Set Diagram Manifold3
open NormalSurfaces.Conjugacy (faceSet mem_faceSet convex_faceSet mem_tetrahedraSpace)

noncomputable section

namespace LowDimensionalTopology.Tower

/-- The triangles of a fine cover are boundedly many. -/
theorem fineCover_bound {w n N k c : ℕ} (hn : n ≤ w) (hN : N ≤ w + 1) (hk : k ≤ 2 ^ (w + 1))
    (hc : c ≤ w) :
    ((2 * (c * (2 ^ 3 * (n + 1)) + N * (c * k) ^ 2) + 1) ^ n + 1) ^ (n + 1) ≤
      iteratedExp 8 (w + 10) := by
  set x := w + 10 with hx
  have hxp : x ≤ 2 ^ x := Nat.lt_two_pow_self.le
  have hle : ∀ a, a ≤ x → a ≤ 2 ^ x := fun a ha => ha.trans hxp
  have hbase : 2 * (c * (2 ^ 3 * (n + 1)) + N * (c * k) ^ 2) + 1 ≤ 2 ^ (7 * x + 3) := by
    have h1 : c * (2 ^ 3 * (n + 1)) ≤ 2 ^ (7 * x) := by
      calc c * (2 ^ 3 * (n + 1)) ≤ 2 ^ x * (2 ^ x * 2 ^ x) :=
            Nat.mul_le_mul (hle c (by omega)) (Nat.mul_le_mul
              (Nat.pow_le_pow_right (by norm_num) (by omega)) (hle _ (by omega)))
        _ = 2 ^ (3 * x) := by ring
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : N * (c * k) ^ 2 ≤ 2 ^ (7 * x) := by
      calc N * (c * k) ^ 2 ≤ 2 ^ x * (2 ^ x * 2 ^ x) ^ 2 :=
            Nat.mul_le_mul (hle N (by omega)) (Nat.pow_le_pow_left (Nat.mul_le_mul
              (hle c (by omega))
              (hk.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))) 2)
        _ = 2 ^ (5 * x) := by ring
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_add]
    have := Nat.two_pow_pos (7 * x)
    omega
  have hinner : (2 * (c * (2 ^ 3 * (n + 1)) + N * (c * k) ^ 2) + 1) ^ n + 1 ≤
      2 ^ ((7 * x + 3) * x + 1) := by
    refine le_trans (b := 2 ^ ((7 * x + 3) * x) + 1)
      (Nat.add_le_add_right ((Nat.pow_le_pow_left hbase n).trans ?_) 1) ?_
    · exact (pow_mul 2 (7 * x + 3) n).symm.trans_le
        (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ (by omega)))
    · rw [pow_succ]
      have := Nat.two_pow_pos ((7 * x + 3) * x)
      omega
  refine (Nat.pow_le_pow_left hinner (n + 1)).trans ?_
  rw [← pow_mul, show iteratedExp 8 x = 2 ^ iteratedExp 7 x from iteratedExp_succ 7 x]
  refine Nat.pow_le_pow_right (by norm_num) ?_
  have h1 : (7 * x + 3) * x + 1 ≤ iteratedExp 4 x := by
    have hlin : 7 * x + 3 ≤ iteratedExp 1 x := by
      rw [iteratedExp_succ, iteratedExp_zero, show x = w + 10 from rfl, pow_add]
      have := (Nat.lt_two_pow_self : w < 2 ^ w)
      omega
    exact iteratedExp_linear_le (by omega) hlin (self_le_iteratedExp 1 x)
      (le_trans (by omega) (self_le_iteratedExp 1 x))
  exact (iteratedExp_mul_le (k := 4) (by omega) h1
    (le_trans (by omega) (self_le_iteratedExp 4 x))).trans
      (iteratedExp_le_iteratedExp (by norm_num) le_rfl)

/-- **The fine cover.** -/
theorem exists_fine_cover {w n N : ℕ} {dZ : ℕ × List (List ℕ)} (hZlab : dZ.1 ≤ w) (hn : n ≤ w)
    (Q : (Fin (dZ.1 + 1) → ℝ) →ₗ[ℝ] Fin N → ℝ)
    (hQ : ∀ m ∈ dZ.2, InjOn Q {u | u ∈ stdSimplex ℝ (Fin (dZ.1 + 1)) ∧
      ∀ i : Fin (dZ.1 + 1), (i : ℕ) ∉ m → u i = 0})
    (Tc : Finset (Finset (Fin n → ℝ))) (hTc : Tc.card ≤ w)
    (hind : ∀ C ∈ Tc, C.card ≤ 3 ∧ AffineIndependent ℝ ((↑) : C → Fin n → ℝ))
    (R : (Fin n → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
    (hR : InjOn R (⋃ C ∈ Tc, convexHull ℝ (C : Set (Fin n → ℝ))))
    (h : EuclideanSpace ℝ (Fin 3) → Fin (dZ.1 + 1) → ℝ)
    (hc : ContinuousOn h (R '' ⋃ C ∈ Tc, convexHull ℝ (C : Set (Fin n → ℝ))))
    (hmaps : MapsTo h (R '' ⋃ C ∈ Tc, convexHull ℝ (C : Set (Fin n → ℝ))) (tetrahedraSpace dZ))
    (haff : ∀ C ∈ Tc, ∃ A : (Fin n → ℝ) →ᵃ[ℝ] Fin N → ℝ,
      EqOn (fun v => Q (h (R v))) A (convexHull ℝ (C : Set (Fin n → ℝ)))) :
    ∃ T : Finset (Finset (Fin n → ℝ)), T.card ≤ iteratedExp 8 (w + 10) ∧
      (⋃ t ∈ T, convexHull ℝ (t : Set (Fin n → ℝ))) =
        ⋃ C ∈ Tc, convexHull ℝ (C : Set (Fin n → ℝ)) ∧
      (∀ t ∈ T, t.card ≤ 3 ∧ AffineIndependent ℝ ((↑) : t → Fin n → ℝ) ∧
        (∃ C ∈ Tc, convexHull ℝ (t : Set (Fin n → ℝ)) ⊆ convexHull ℝ (C : Set (Fin n → ℝ))) ∧
        (∃ A : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] Fin (dZ.1 + 1) → ℝ,
          EqOn h A (R '' convexHull ℝ (t : Set (Fin n → ℝ)))) ∧
        ∃ m ∈ dZ.2, ∀ z ∈ t, ∀ i, h (R z) i ≠ 0 → (i : ℕ) ∈ m) := by
  classical
  set X := ⋃ C ∈ Tc, convexHull ℝ (C : Set (Fin n → ℝ))
  -- inverses on the members, one for each set of labels
  let labs : List ℕ → Finset (Fin (dZ.1 + 1)) := fun m => Finset.univ.filter fun i => (i : ℕ) ∈ m
  set 𝓜 := (dZ.2.map labs).toFinset
  have hM : ∀ M : 𝓜, ∃ m ∈ dZ.2, labs m = M.1 := fun M =>
    List.mem_map.1 (List.mem_toFinset.1 M.2)
  choose mem hmem hlabs using hM
  have hB := fun M : 𝓜 => exists_affine_leftInverse (convex_faceSet dZ.1 (mem M))
    Q.toAffineMap fun u hu v hv => hQ _ (hmem M) (mem_faceSet.1 hu) (mem_faceSet.1 hv)
  choose B hB using hB
  choose A hA using fun C : Tc => haff C.1 C.2
  -- the pieces
  have hcont : ContinuousOn (fun v => h (R v)) X :=
    hc.comp R.continuous_of_finiteDimensional.continuousOn (mapsTo_image _ _)
  have hpieces : HasPiecesOn (Tc.card * 𝓜.card) (fun v => h (R v)) X := by
    let e : Fin (Tc.card * 𝓜.card) ≃ Tc × 𝓜 :=
      (Fintype.equivFinOfCardEq (by simp)).symm
    refine ⟨fun i => (B (e i).2).comp (A (e i).1), fun v hv => ?_⟩
    obtain ⟨C, hC, hvC⟩ := mem_iUnion₂.1 hv
    obtain ⟨m, hm, hu, hz⟩ := mem_tetrahedraSpace.1 (hmaps (mem_image_of_mem R hv))
    let M : 𝓜 := ⟨labs m, List.mem_toFinset.2 (List.mem_map_of_mem hm)⟩
    refine ⟨e.symm (⟨C, hC⟩, M), ?_⟩
    have hface : h (R v) ∈ faceSet dZ.1 (mem M) := mem_faceSet.2 ⟨hu, fun i hi => hz i fun h' =>
      hi (by simpa [labs] using (Finset.ext_iff.1 (hlabs M) i).2 (by simpa [M, labs] using h'))⟩
    simp only [Equiv.apply_symm_apply, AffineMap.comp_apply]
    rw [← hA ⟨C, hC⟩ hvC]
    exact (hB M _ hface).symm
  obtain ⟨φ, hφ⟩ := hpieces.exists_functions
  obtain ⟨T, hcard, hT, -, hun, hsub, -⟩ :=
    exists_complex_of_hulls (fun C : Tc => C.1) (d := 3) (fun C => (hind C.1 C.2).1) φ
  refine ⟨T.filter fun t => ∃ C ∈ Tc, convexHull ℝ (t : Set (Fin n → ℝ)) ⊆
    convexHull ℝ (C : Set (Fin n → ℝ)), ?_, Subset.antisymm ?_ fun x hx => ?_, fun t ht => ?_⟩
  · refine (Finset.card_filter_le _ _).trans (hcard.trans ?_)
    simp only [Fintype.card_coe, Fintype.card_fin, Module.finrank_fin_fun]
    refine fineCover_bound hn (Nat.add_le_add_right hZlab 1) ?_ hTc
    refine (Finset.card_le_univ _).trans ?_
    rw [Fintype.card_finset, Fintype.card_fin]
    exact Nat.pow_le_pow_right (by norm_num) (Nat.add_le_add_right hZlab 1)
  · refine iUnion₂_subset fun t ht => ?_
    obtain ⟨C, hC, htC⟩ := (Finset.mem_filter.1 ht).2
    exact htC.trans (subset_biUnion_of_mem (u := fun C : Finset (Fin n → ℝ) =>
      convexHull ℝ (C : Set (Fin n → ℝ))) hC)
  · obtain ⟨C, hC, hxC⟩ := mem_iUnion₂.1 hx
    obtain ⟨t, ht, htC, hxt⟩ := hsub ⟨C, hC⟩ x hxC
    exact mem_iUnion₂.2 ⟨t, Finset.mem_filter.2 ⟨ht, C, hC, htC⟩, hxt⟩
  · obtain ⟨htT, C, hC, htC⟩ := Finset.mem_filter.1 ht
    obtain ⟨hne, -, hti, -, a, ha, hsign⟩ := hT t htT
    have htX : convexHull ℝ (t : Set (Fin n → ℝ)) ⊆ X :=
      htC.trans (subset_biUnion_of_mem (u := fun C : Finset (Fin n → ℝ) =>
        convexHull ℝ (C : Set (Fin n → ℝ))) hC)
    obtain ⟨A₀, hA₀⟩ := exists_affine_of_signs hφ (convex_convexHull ℝ _) htX (hcont.mono htX)
      (subset_convexHull ℝ _ ha) fun x hx => (hsign x hx).1
    obtain ⟨L, hL⟩ := exists_affine_leftInverse (convex_convexHull ℝ (t : Set (Fin n → ℝ)))
      R.toAffineMap (hR.mono htX)
    refine ⟨?_, hti, ⟨C, hC, htC⟩, ⟨A₀.comp L, ?_⟩, ?_⟩
    · exact (hti.card_le_card_of_subset_affineSpan fun z hz =>
        convexHull_subset_affineSpan (C : Set (Fin n → ℝ))
          (htC (subset_convexHull ℝ _ hz))).trans (hind C hC).1
    · rintro _ ⟨v, hv, rfl⟩
      simp only [AffineMap.comp_apply]
      rw [← LinearMap.coe_toAffineMap, hL v hv]
      exact hA₀ hv
    · -- the member of the middle point holds the supports of all vertices
      set r : ℝ := (t.card : ℝ)⁻¹
      have hr : 0 < r := inv_pos.2 (by exact_mod_cast hne.card_pos)
      have hv : r • ∑ z ∈ t, z ∈ convexHull ℝ (t : Set (Fin n → ℝ)) := by
        rw [Finset.smul_sum]
        refine (convex_convexHull ℝ _).sum_mem (fun z _ => hr.le) ?_
          fun z hz => subset_convexHull ℝ _ hz
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_inv_cancel₀ (by exact_mod_cast hne.card_pos.ne')
      have hAv : A₀ (r • ∑ z ∈ t, z) = r • ∑ z ∈ t, A₀ z := by
        have key : ∀ z, A₀ z = A₀.linear z + A₀ 0 := fun z => congrFun A₀.decomp z
        rw [key, Finset.sum_congr rfl fun z _ => key z, Finset.sum_add_distrib, smul_add,
          map_smul, map_sum, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
          inv_mul_cancel₀ (by exact_mod_cast hne.card_pos.ne' : (t.card : ℝ) ≠ 0), one_smul]
      obtain ⟨m, hm, -, hz⟩ := mem_tetrahedraSpace.1 (hmaps (mem_image_of_mem R (htX hv)))
      refine ⟨m, hm, fun z hzt i hi => by_contra fun him => hi ?_⟩
      have hsum := hz i him
      rw [show h (R (r • ∑ z ∈ t, z)) = A₀ (r • ∑ z ∈ t, z) from hA₀ hv, hAv,
        Pi.smul_apply, smul_eq_zero, or_iff_right hr.ne', Finset.sum_apply] at hsum
      have hmem : ∀ u ∈ t, u ∈ convexHull ℝ (t : Set (Fin n → ℝ)) :=
        fun u hu => subset_convexHull ℝ _ hu
      have := (Finset.sum_eq_zero_iff_of_nonneg fun u hu => ?_).1 hsum z hzt
      · rwa [← hA₀ (hmem z hzt)] at this
      · rw [← hA₀ (hmem u hu)]
        obtain ⟨-, -, ⟨h0, -⟩, -⟩ :=
          mem_tetrahedraSpace.1 (hmaps (mem_image_of_mem R (htX (hmem u hu))))
        exact h0 i

end LowDimensionalTopology.Tower
