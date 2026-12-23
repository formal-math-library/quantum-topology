import Canon.CobordismProgram.CobordismCategory.Proofs.Delooping.Height
import Canon.CobordismProgram.CobordismCategory.Proofs.Delooping.Joined
import Canon.CobordismProgram.CobordismCategory.Proofs.Emptying.Deformation

/-!
# Members joined to the empty one have empty windows up to weak equivalence

For a height `i > 0` of `ℝ^N` the families confined from `i + 1` on whose members are joined to
the empty one and each have a height with no point over the unit ball of the first `i`
coordinates model all families confined from `i + 1` on of members joined to the empty one.

## Main results

* `CobordismProgram.Delooping.isWeakEquivalence_inclHom_windowClass`
-/

open Set Filter CobordismProgram.Submanifolds
open Canon (TopologicalSimplex)
open scoped Topology InnerProductSpace

noncomputable section

namespace CobordismProgram.Delooping

open Emptying

variable {N : ℕ} {D : FieldKind (EuclideanSpace ℝ (Fin N))} {d : ℕ} (i : Fin N) {P : Type}
  [TopologicalSpace P] {v : P → Member D}

/-- The coordinates up to `i`. -/
def upToHeight : Submodule ℝ (EuclideanSpace ℝ (Fin N)) where
  carrier := {e | ∀ j, i < j → e j = 0}
  add_mem' ha hb j hj := by simp [ha j hj, hb j hj]
  zero_mem' _ _ := by simp
  smul_mem' c _ ha j hj := by simp [ha j hj]

/-- The projection onto the coordinates up to the height. -/
theorem starProjection_upToHeight (e : EuclideanSpace ℝ (Fin N)) (j : Fin N) :
    (upToHeight i).starProjection e j = if j ≤ i then e j else 0 := by
  set t : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 fun j ↦ if j ≤ i then e j else 0
  have h : (upToHeight i).starProjection e = t := by
    refine Submodule.eq_starProjection_of_mem_orthogonal (fun j hj ↦ ?_)
      fun u hu ↦ ?_
    · simp [t, not_le.2 hj]
    · rw [PiLp.inner_apply]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rcases le_or_gt j i with hj | hj
      · simp [t, hj]
      · simp [hu j hj]
  rw [h]

/-- A coordinate is at most the norm. -/
theorem abs_apply_le_norm (e : EuclideanSpace ℝ (Fin N)) (j : Fin N) : |e j| ≤ ‖e‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le e j

/-- A bound on the coordinates bounds the norm. -/
theorem norm_le_of_abs_apply_le {B : ℝ} (hB : 0 ≤ B) {e : EuclideanSpace ℝ (Fin N)}
    (h : ∀ j, |e j| ≤ B) : ‖e‖ ≤ (N + 1) * B := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
  refine ⟨by positivity, (Finset.sum_le_sum (g := fun _ ↦ B ^ 2) fun j _ ↦ ?_).trans ?_⟩
  · rw [Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h j) 2
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (by nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]) (sq_nonneg B)

/-- Confinement from `i + 1` on is confinement along the coordinates up to `i`. -/
theorem isSliced_iff : IsSliced D d (upToHeight i) v ↔
    (confinedClass D d ((i : ℕ) + 1)).IsMember v := by
  refine ⟨fun h ↦ ⟨h.isFamily, fun s₀ R ↦ ?_⟩, fun h ↦ ⟨h.1, fun s₀ R ↦ ?_⟩⟩
  · obtain ⟨C, hC⟩ := h.bounded s₀ ((N + 1) * |R|)
    refine ⟨C, hC.mono fun s hs e he hR j _ ↦ (abs_apply_le_norm e j).trans (hs e he ?_)⟩
    refine norm_le_of_abs_apply_le (abs_nonneg R) fun j ↦ ?_
    rw [starProjection_upToHeight]
    split_ifs with hj
    · exact (hR j (Nat.lt_succ_of_le hj)).trans (le_abs_self R)
    · simp
  · obtain ⟨C, hC⟩ := h.2 s₀ R
    refine ⟨(N + 1) * (|R| + |C|), hC.mono fun s hs e he hR ↦
      norm_le_of_abs_apply_le (by positivity) fun j ↦ ?_⟩
    have hwin : InWindow ((i : ℕ) + 1) R e := fun l hl ↦ by
      refine le_trans ?_ hR
      have h := abs_apply_le_norm ((upToHeight i).starProjection e) l
      rwa [starProjection_upToHeight, if_pos (show l ≤ i from Nat.le_of_lt_succ hl)] at h
    rcases le_or_gt ((i : ℕ) + 1) j with hj | hj
    · linarith [hs e he hwin j hj, le_abs_self C, abs_nonneg R]
    · linarith [hwin j hj, le_abs_self R, abs_nonneg C]

/-- Over a height the distance to the axis is the norm of the first coordinates. -/
theorem norm_starProjection_sub {e : EuclideanSpace ℝ (Fin N)} {a : ℝ} (he : e i = a) :
    ‖(upToHeight i).starProjection e - a • EuclideanSpace.single i (1 : ℝ)‖ =
      ‖horizontal i e‖ := by
  simp only [EuclideanSpace.norm_eq]
  congr 1
  have hmap : (Finset.univ : Finset (Fin (i : ℕ))).map (Fin.castLEEmb i.2.le) =
      Finset.univ.filter (· < i) := by
    ext j
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Fin.castLEEmb_apply, Finset.mem_filter]
    exact ⟨fun ⟨l, hl⟩ ↦ hl ▸ l.2, fun hj ↦ ⟨⟨j, hj⟩, rfl⟩⟩
  rw [show ∑ j : Fin (i : ℕ), ‖horizontal i e j‖ ^ 2 =
      ∑ j ∈ Finset.univ.filter (· < i), ‖e j‖ ^ 2 by rw [← hmap, Finset.sum_map]; rfl,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases lt_trichotomy j i with h | rfl | h
  · simp [starProjection_upToHeight, h, h.le, h.ne]
  · simp [starProjection_upToHeight, he]
  · simp [starProjection_upToHeight, h.not_ge, h.ne', h.not_gt]

/-- Levels empty over the ball are heights with empty windows. -/
theorem isEmptyOver_iff {a : ℝ} {μ : Member D} :
    IsEmptyOver (upToHeight i) (EuclideanSpace.single i (1 : ℝ)) a μ ↔
      WindowEmptyAt D i a μ := by
  have hτ : ∀ e : EuclideanSpace ℝ (Fin N), ⟪EuclideanSpace.single i (1 : ℝ), e⟫_ℝ = e i :=
    fun e ↦ by simp [EuclideanSpace.inner_single_left]
  refine ⟨fun h e he hh hi ↦ ?_, fun h e he hi ↦ ?_⟩
  · have := h e he (by rw [hτ, hi])
    rw [norm_starProjection_sub i hi] at this
    exact this.not_ge hh
  · rw [hτ] at hi
    rw [norm_starProjection_sub i hi]
    exact not_le.1 fun hle ↦ h e he hle hi

variable (D d)

/-- Members joined to the empty one have, up to weak equivalence of the spaces of families, a
height with an empty window. -/
theorem isWeakEquivalence_inclHom_windowClass (hi : 0 < (i : ℕ)) :
    Canon.IsWeakEquivalence (FamilyClass.inclHom (F := windowClass D i d) (G := nullClass D i d)
      fun _ hv ↦ hv.1) := by
  refine FamilyClass.isWeakEquivalence_inclHom_of_deformation _ fun l v hv hbdry ↦ ?_
  set τ : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single i (1 : ℝ)
  let o : Fin N := ⟨0, hi.trans i.2⟩
  have ho : o < i := hi
  set η : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single o (1 : ℝ)
  have hηY : η ∈ upToHeight i := fun j hj ↦ by simp [η, (ho.trans hj).ne']
  have hτY : τ ∈ upToHeight i := fun j hj ↦ by simp [τ, hj.ne']
  have hτη : ⟪τ, η⟫_ℝ = 0 := by simp [τ, η, EuclideanSpace.inner_single_left, ho.ne']
  let B : Set (TopologicalSimplex l) := {s | ∃ j, s.1 j = 0}
  have hB : IsClosed B := by
    rw [show B = ⋃ j, {s : TopologicalSimplex l | s.1 j = 0} by ext s; simp [B]]
    exact isClosed_iUnion_of_finite fun j ↦
      isClosed_eq ((continuous_apply j).comp continuous_subtype_val) continuous_const
  obtain ⟨W, hW, hW₀, hW₁, hWB⟩ :=
    ((isSliced_iff i).2 hv.1).exists_deformation (C := stdSimplex ℝ (Fin (l + 1)))
      (convex_stdSimplex ℝ (Fin (l + 1))) (isCompact_stdSimplex ℝ (Fin (l + 1))) hηY (by simp [η])
      hτY (by simp [τ]) hτη
      (fun s ↦ by
        obtain ⟨w, hw, hw₀, hw₁⟩ := hv.2 s
        exact ⟨w, (isSliced_iff i).2 hw, hw₀, hw₁⟩)
      hB fun s hs ↦ by
        obtain ⟨a, ha⟩ := hbdry.2 ⟨s, hs⟩
        exact ⟨a, (isEmptyOver_iff i).2 ha⟩
  have hmem : (confinedClass D d ((i : ℕ) + 1)).IsMember W := (isSliced_iff i).1 hW
  have hnull : (nullClass D i d).IsMember W := ⟨hmem, fun q ↦ by
    refine IsJoined.trans (IsJoined.symm ⟨fun t ↦ W (q.1, q.2 * t), ?_, by simp [hW₀], by simp⟩)
      (hv.2 q.1)
    exact FamilyClass.comp _ hmem (⟨fun t : unitInterval ↦ (q.1, q.2 * t), by fun_prop⟩ :
      C(unitInterval, TopologicalSimplex l × unitInterval))⟩
  refine ⟨W, hnull, hW₀, ⟨FamilyClass.comp _ hnull (⟨fun s ↦ (s, 1), by fun_prop⟩ :
    C(TopologicalSimplex l, TopologicalSimplex l × unitInterval)), fun s ↦ ?_⟩,
    ⟨FamilyClass.comp _ hnull (⟨fun z ↦ (z.1.1, z.2), by fun_prop⟩ :
      C({s : TopologicalSimplex l // ∃ j, s.1 j = 0} × unitInterval,
        TopologicalSimplex l × unitInterval)), fun z ↦ ?_⟩⟩
  · obtain ⟨a, ha⟩ := hW₁ s
    exact ⟨a, (isEmptyOver_iff i).1 ha⟩
  · obtain ⟨a, ha⟩ := hWB z.1.1 z.1.2 z.2
    exact ⟨a, (isEmptyOver_iff i).1 ha⟩

end CobordismProgram.Delooping
