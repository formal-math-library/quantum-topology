import Canon.AlgebraicTopology.ConfigurationSpaceIntegral.Correction
import Canon.Lemmas.ComplementaryLemmas.Manifold.Pi
import Mathlib.Geometry.Manifold.Instances.Icc

/-!
# Slabs of a cube

The embedding of the cube as one of `N` slabs is smooth, a slab of a slab is a slab, and a point of
a slab lies on the boundary of the cube only if it comes from a point of the boundary.

## Main results

* `ComplementaryLemmas.contMDiff_cubeSlab`: the embedding of a slab is smooth.
* `ComplementaryLemmas.cubeSlab_cubeSlab`: a slab of a slab is a slab.
-/

open Set Function Manifold
open scoped Manifold ContDiff Topology unitInterval

noncomputable section

namespace ComplementaryLemmas

variable {k : ℕ} [NeZero k] {N : ℕ} (j : Fin N) (t : I^(Fin k))

/-- The position of a point of the `j`-th slab in the first direction. -/
theorem cubeSlab_zero : (DiskBundle.cubeSlab N j t 0 : ℝ) = ((j : ℕ) + t 0) / N := by
  have hN : (0 : ℝ) < N := by exact_mod_cast j.pos
  have hj : ((j : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast j.isLt
  have h0 := (t 0).2.1
  have h1 := (t 0).2.2
  rw [DiskBundle.cubeSlab, update_self, projIcc_of_mem zero_le_one]
  exact ⟨by positivity, by rw [div_le_one hN]; linarith⟩

/-- The embedding of a slab keeps all coordinates but the first. -/
theorem cubeSlab_of_ne {i : Fin k} (hi : i ≠ 0) : DiskBundle.cubeSlab N j t i = t i :=
  update_of_ne hi _ _

/-- The embedding of a slab is smooth. -/
theorem contMDiff_cubeSlab {n : WithTop ℕ∞} :
    ContMDiff (ModelWithCorners.pi fun _ : Fin k ↦ 𝓡∂ 1) (ModelWithCorners.pi fun _ : Fin k ↦ 𝓡∂ 1)
      n (DiskBundle.cubeSlab (k := k) N j) := by
  refine contMDiff_pi.2 fun i ↦ ?_
  rcases eq_or_ne i 0 with rfl | hi
  · rw [contMDiff_iff_comp_subtypeVal_Icc]
    have h : ContMDiff (ModelWithCorners.pi fun _ : Fin k ↦ 𝓡∂ 1) 𝓘(ℝ) n
        fun t : I^(Fin k) ↦ (t 0 : ℝ) := contMDiff_subtypeVal_Icc.comp (contMDiff_eval 0)
    have h' : ContDiff ℝ n fun x : ℝ ↦ (((j : ℕ) : ℝ) + x) / N :=
      (contDiff_const.add contDiff_id).div_const _
    have h'' := (h'.contMDiff.comp h).congr fun t ↦ cubeSlab_zero j t
    exact ⟨continuous_induced_rng.2 h''.continuous, h''⟩
  · exact (contMDiff_eval i).congr fun t ↦ cubeSlab_of_ne j t hi

/-- A point of a slab on the boundary of the cube comes from a point of the boundary. -/
theorem mem_boundary_of_cubeSlab (h : DiskBundle.cubeSlab N j t ∈ Cube.boundary (Fin k)) :
    t ∈ Cube.boundary (Fin k) := by
  obtain ⟨i, hi⟩ := h
  rcases eq_or_ne i 0 with rfl | hi0
  · have hN : (0 : ℝ) < N := by exact_mod_cast j.pos
    have hj : ((j : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast j.isLt
    have h0 := (t 0).2.1
    have h1 := (t 0).2.2
    have hc := cubeSlab_zero j t
    refine ⟨0, hi.imp (fun h ↦ Subtype.ext ?_) fun h ↦ Subtype.ext ?_⟩
    · rw [h, eq_div_iff hN.ne'] at hc
      simp only [Set.Icc.coe_zero, zero_mul] at hc ⊢
      have : (0 : ℝ) ≤ (j : ℕ) := by positivity
      linarith
    · rw [h, eq_div_iff hN.ne'] at hc
      simp only [Set.Icc.coe_one, one_mul] at hc ⊢
      linarith
  · exact ⟨i, by rwa [cubeSlab_of_ne j t hi0] at hi⟩

/-- The `j`-th of `N` slabs of the `i`-th of `M` slabs is the slab number `i N + j` of `M N`. -/
theorem cubeSlab_cubeSlab {M : ℕ} (i : Fin M) :
    DiskBundle.cubeSlab M i (DiskBundle.cubeSlab N j t) =
      DiskBundle.cubeSlab (M * N) (finProdFinEquiv (i, j)) t := by
  funext l
  rcases eq_or_ne l 0 with rfl | hl
  · have hN : (N : ℝ) ≠ 0 := by exact_mod_cast j.pos.ne'
    have hM : (M : ℝ) ≠ 0 := by exact_mod_cast i.pos.ne'
    refine Subtype.ext ?_
    rw [cubeSlab_zero, cubeSlab_zero, cubeSlab_zero]
    simp only [finProdFinEquiv_apply_val]
    push_cast
    field_simp
    ring
  · rw [cubeSlab_of_ne _ _ hl, cubeSlab_of_ne _ _ hl, cubeSlab_of_ne _ _ hl]

/-- Two neighbouring slabs meet in a wall. -/
theorem cubeSlab_eq_cubeSlab {j' : Fin N} (hj : (j' : ℕ) = j + 1) {t' : I^(Fin k)} (ht : t 0 = 1)
    (ht' : t' 0 = 0) (h : ∀ i, i ≠ 0 → t i = t' i) :
    DiskBundle.cubeSlab N j t = DiskBundle.cubeSlab N j' t' := by
  funext i
  rcases eq_or_ne i 0 with rfl | hi
  · refine Subtype.ext ?_
    rw [cubeSlab_zero, cubeSlab_zero, ht, ht', hj, Set.Icc.coe_one, Set.Icc.coe_zero]
    push_cast
    ring
  · rw [cubeSlab_of_ne _ _ hi, cubeSlab_of_ne _ _ hi, h i hi]

/-- The slabs cover the cube. -/
theorem exists_cubeSlab_eq (hN : 0 < N) : ∃ (j : Fin N) (s : I^(Fin k)),
    DiskBundle.cubeSlab N j s = t := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h0 := (t 0).2.1
  have h1 := (t 0).2.2
  obtain ⟨j, hj, hj'⟩ : ∃ j : Fin N, ((j : ℕ) : ℝ) ≤ N * t 0 ∧ N * (t 0 : ℝ) ≤ (j : ℕ) + 1 := by
    rcases h1.eq_or_lt with h1 | h1
    · refine ⟨⟨N - 1, Nat.sub_lt hN one_pos⟩, ?_⟩
      rw [h1, mul_one, Nat.cast_pred hN]
      constructor <;> linarith
    · have h2 : 0 ≤ (N : ℝ) * t 0 := by positivity
      refine ⟨⟨⌊(N : ℝ) * t 0⌋₊, (Nat.floor_lt h2).2 (by nlinarith)⟩, Nat.floor_le h2,
        (Nat.lt_floor_add_one _).le⟩
  refine ⟨j, update t 0 ⟨N * t 0 - (j : ℕ), by linarith, by linarith⟩, ?_⟩
  funext i
  rcases eq_or_ne i 0 with rfl | hi
  · refine Subtype.ext ?_
    rw [cubeSlab_zero, update_self]
    field_simp
    ring
  · rw [cubeSlab_of_ne _ _ hi, update_of_ne hi]

end ComplementaryLemmas
