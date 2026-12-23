/-
A finite family of blocks placed in one block, with a spare hole at either end.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Front.JoinList

/-!
# Families of blocks in one block

A block is the germ of one with a spare column on the left.  Finitely many blocks with disjoint
rectangles in a connected manifold are germs of one block, at separated offsets which leave a
hole free at either end.

## Main results

* `FieldTheoryResults.Orbifold.IsBlock.exists_extend_left`: a spare column on the left.
* `FieldTheoryResults.Orbifold.exists_block_of_family`: **the block of a family**.
-/

open Set Filter Function Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M}

/-- **A spare column on the left.** -/
theorem IsBlock.exists_extend_left {g : ℕ} {e : EuclideanSpace ℝ (Fin 3) → M} (he : IsBlock o g e) :
    ∃ e' : EuclideanSpace ℝ (Fin 3) → M, IsBlock o (0 + 1 + g) e' ∧
      ∀ x ∈ holedRect g, (fun y => e' (y + EuclideanSpace.single 0 1)) =ᶠ[𝓝 x] e := by
  obtain ⟨δ, V, Q, hδ, -, -, hRV, hslab, hQi, hQ, hQe⟩ := he.exists_stretch isOpen_univ
    (mapsTo_univ _ _) (A := -3 / 2) (B := g - 1 / 2) (by norm_num) le_rfl
  obtain ⟨-, -, hTl⟩ := blockShear_spec (φ := fun t => t - 1) (α := fun _ => (0 : ℝ))
    (β := fun _ => (0 : ℝ)) (μ := fun _ => (1 : ℝ)) (contDiff_id.sub contDiff_const)
    contDiff_const contDiff_const contDiff_const (fun t => by simp) fun _ => one_pos
  set T := blockShear (fun t => t - 1) (fun _ => (0 : ℝ)) (fun _ => 0) fun _ => (1 : ℝ) with hT
  have hTx : ∀ x, T x = x - EuclideanSpace.single 0 1 := fun x => by
    ext j
    fin_cases j <;> simp [hT, blockShear]
  have hmaps : ∀ x ∈ holedRect (0 + 1 + g), T x ∈ V := fun x hx => by
    rw [hTx]
    rcases le_or_gt (x 0) (1 / 2) with h | h
    · refine hslab _ ?_ ?_ ?_ ?_
      · simp only [PiLp.sub_apply, PiLp.single_apply, if_true, mem_Icc]
        constructor <;> linarith [hx.2.1.1, (Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
      · simp only [PiLp.sub_apply, PiLp.single_apply, if_true, mem_Ioo]
        intro h'
        linarith [h'.1]
      · simp [hx.1, hδ.le]
      · have h2 := hx.2.2.1
        simp
        exact abs_le.2 ⟨by linarith [h2.1], by linarith [h2.2]⟩
    · exact hRV (by simpa using sub_single_mem_holedRect (g₁ := 0) hx (by simpa using h.le))
  refine ⟨Q ∘ T, isBlock_of_injOn (fun x hx y hy h => ?_) (fun x hx => ?_), fun x hx => ?_⟩
  · have h' := hQi (hmaps x hx) (hmaps y hy) h
    rwa [hTx, hTx, sub_left_inj] at h'
  · obtain ⟨-, hl, hp⟩ := hQ _ (hmaps x hx)
    exact ⟨IsLocalDiffeomorphAt.comp (hf := (hTl x).1) (hg := hl),
      hp.comp (hTl x).2 (hl.mdifferentiableAt (by simp))
        ((hTl x).1.mdifferentiableAt (by simp))⟩
  · filter_upwards [hQe x hx] with y hy
    rw [comp_apply, hTx, add_sub_cancel_right, hy]

variable [BoundarylessManifold I M] [ConnectedSpace M]

/-- **The block of a family**: finitely many blocks with disjoint rectangles are germs of one
block, at separated offsets, with a hole free at either end. -/
theorem exists_block_of_family {J : Type*} [Finite J] [Nonempty J] (g : J → ℕ)
    (e : J → EuclideanSpace ℝ (Fin 3) → M) (he : ∀ j, IsBlock o (g j) (e j))
    (hd : Pairwise (Disjoint on fun j => e j '' holedRect (g j))) :
    ∃ (G : ℕ) (E : EuclideanSpace ℝ (Fin 3) → M) (off : J → ℕ), IsBlock o G E ∧
      (∀ j, 1 ≤ off j ∧ off j + g j < G) ∧
      (∀ i j, i ≠ j → off i + g i < off j ∨ off j + g j < off i) ∧
      ∀ j, ∀ᶠ x in 𝓝ˢ (holedRect (g j)),
        e j x = E (EuclideanSpace.single 0 (off j : ℝ) + x) := by
  obtain ⟨n, ⟨f⟩⟩ := Finite.exists_equiv_fin J
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := Nat.exists_eq_succ_of_ne_zero fun h => by
    subst h
    exact (f (Classical.arbitrary J)).elim0
  obtain ⟨G, E, -, hE, -, hgerm⟩ := exists_joined_blocks (fun i => g (f.symm i))
    (fun i => e (f.symm i)) (fun i => he _) (fun i j hij => hd fun h => hij (f.symm.injective h))
    isCompact_empty (by simpa using isPreconnected_univ (α := M)) fun i => disjoint_empty _
  obtain ⟨E₁, hE₁, -, hgerm₁⟩ := hE.exists_extend 1 isOpen_univ (mapsTo_univ _ _)
  obtain ⟨E₂, hE₂, hgerm₂⟩ := hE₁.exists_extend_left
  set off : Fin (k + 1) → ℕ := fun i => ∑ j ∈ Finset.Iio i, (g (f.symm j) + 1)
  have hlt : ∀ i j, i < j → off i + g (f.symm i) < off j := fun i j hij => by
    have h : ∑ l ∈ Finset.Iic i, (g (f.symm l) + 1) ≤ off j :=
      Finset.sum_le_sum_of_subset fun l hl =>
        Finset.mem_Iio.2 ((Finset.mem_Iic.1 hl).trans_lt hij)
    have e : (∑ l ∈ Finset.Iic i, (g (f.symm l) + 1)) = g (f.symm i) + 1 + off i := by
      rw [← Finset.Iio_insert, Finset.sum_insert (by simp)]
    omega
  refine ⟨0 + 1 + (G + 1), E₂, fun j => 1 + off (f j), hE₂, fun j => ?_, fun i j hij => ?_,
    fun j => eventually_nhdsSet_iff_forall.2 fun x hx => ?_⟩
  · obtain ⟨hle, -⟩ := hgerm (f j)
    rw [f.symm_apply_apply] at hle
    have : off (f j) + g j ≤ G := hle
    show 1 ≤ 1 + off (f j) ∧ 1 + off (f j) + g j < 0 + 1 + (G + 1)
    omega
  · have hij' : f i ≠ f j := fun h => hij (f.injective h)
    rcases lt_or_gt_of_ne hij' with h | h <;> have h' := hlt _ _ h <;>
      rw [f.symm_apply_apply] at h' <;>
      show 1 + off (f i) + g i < 1 + off (f j) ∨ 1 + off (f j) + g j < 1 + off (f i) <;> omega
  · obtain ⟨hle, hgj⟩ := hgerm (f j)
    rw [f.symm_apply_apply] at hle hgj
    have hmem := add_single_mem_holedRect (G := G) hle hx
    have ht : Tendsto
        (fun y : EuclideanSpace ℝ (Fin 3) => y + EuclideanSpace.single 0 (off (f j) : ℝ)) (𝓝 x)
        (𝓝 (x + EuclideanSpace.single 0 (off (f j) : ℝ))) :=
      (continuous_add_const _).tendsto x
    have hmem₁ : x + EuclideanSpace.single 0 (off (f j) : ℝ) ∈ holedRect (G + 1) :=
      add_single_mem_holedRect (by
        have : off (f j) + g j ≤ G := hle
        omega) hx
    filter_upwards [hgj x hx, ht.eventually (hgerm₁ _ hmem), ht.eventually (hgerm₂ _ hmem₁)]
      with y h₀ h₁ h₂
    rw [← h₀, ← h₁, ← h₂]
    congr 1
    ext l
    fin_cases l <;> simp [off]; ring

end FieldTheoryResults.Orbifold

end
