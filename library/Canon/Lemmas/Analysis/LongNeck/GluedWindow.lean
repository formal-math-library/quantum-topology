/-
The eigenvalues of a glued operator in a window.
-/
import Canon.Lemmas.SpectralFlow.SpectralGap.Window
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# A window of a glued operator

A self-adjoint operator with discrete spectrum in a gap, on a manifold with a long neck, is
compared with windows of operators of the pieces and with itself on the middle of the neck,
where it is bounded below beyond the window.  Glueing the windows and cutting off show that for
small
errors the glued operator has as many eigenvalues in the window as the pieces together and none
at its two ends.

## Main definitions and results

* `LongNeck.IsGluedWindow`: the comparison with the glued operator.
* `LongNeck.IsGluedWindow.eigenCount_eq`: the count.
* `LongNeck.IsGluedWindow.injective_sub_smul`: no eigenvalue at the ends.
* `LongNeck.sum_norm_sub_smul_sq_le`: the cut-off estimate at every midpoint from one commutator.
-/

open Module Set Filter Topology
open scoped RealInnerProductSpace

noncomputable section

namespace LongNeck

open SpectralFlow (HasWindow GapResolvent eigenCount)
open SpectralFlow.CompactResolvent (toPMap)

variable {X 𝓗 : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗] {j T : X →L[ℝ] 𝓗}
  {ι : Type*} [Fintype ι] {Z M : ι → Type*} [∀ i, AddCommGroup (Z i)] [∀ i, Module ℝ (Z i)]
  [∀ i, NormedAddCommGroup (M i)] [∀ i, InnerProductSpace ℝ (M i)]
  {k t : ∀ i, Z i →ₗ[ℝ] M i} {c r η ε g : ℝ}
  {W : ∀ i, Submodule ℝ (Z i)}

/-- The glued space of a window is a test space. -/
private theorem sum_finrank_le_window (hT : GapResolvent j T g) (hgr : |c| + r < g)
    (hW : ∀ i, HasWindow (k i) (t i) c r η (W i)) (glue : ∀ i, Z i →ₗ[ℝ] X)
    (hη : 0 ≤ η) (hηr : η ≤ r) (hε0 : 0 ≤ ε) (hε : ε < 1) (hεr : ε * (2 * r ^ 2 + 1) < η * r)
    (hnorm : ∀ w : ∀ i, W i, (1 - ε) ^ 2 * ∑ i, ‖k i (w i)‖ ^ 2 ≤ ‖j (∑ i, glue i (w i))‖ ^ 2)
    (hop : ∀ w : ∀ i, W i, ‖T (∑ i, glue i (w i)) - c • j (∑ i, glue i (w i))‖ ^ 2 ≤
      ∑ i, ‖t i (w i) - c • k i (w i)‖ ^ 2 + ε * ∑ i, ‖k i (w i)‖ ^ 2) :
    ∃ r₀ < r, ∑ i, finrank ℝ (W i) ≤
      eigenCount (toPMap j T) (Icc (c - r₀) (c + r₀)) := by
  have := fun i => (hW i).finite
  set A := max (((r - η) ^ 2 + ε) / (1 - ε) ^ 2) 0 with hA
  set ρ := Real.sqrt A with hρ
  have h1ε : 0 < (1 - ε) ^ 2 := by
    have : 0 < 1 - ε := sub_pos.2 hε
    positivity
  have hr : 0 < r := by
    by_contra h0
    obtain rfl : r = 0 := le_antisymm (not_lt.1 h0) (hη.trans hηr)
    obtain rfl : η = 0 := le_antisymm hηr hη
    linarith
  have hρr : ρ < r := by
    refine (Real.sqrt_lt' hr).2 (max_lt ?_ (by positivity))
    rw [div_lt_iff₀ h1ε]
    nlinarith [mul_le_mul_of_nonneg_left hηr hη, sq_nonneg (r * ε)]
  obtain ⟨r₀, hr₀, hr₀r⟩ := exists_between hρr
  refine ⟨r₀, hr₀r, ?_⟩
  let Φ : (∀ i, W i) →ₗ[ℝ] X := ∑ i, glue i ∘ₗ (W i).subtype ∘ₗ LinearMap.proj i
  have hΦ : ∀ w, Φ w = ∑ i, glue i (w i) := fun w => by simp [Φ]
  have hinj : Function.Injective Φ := (injective_iff_map_eq_zero _).2 fun w hw => by
    have h := hnorm w
    rw [← hΦ, hw, map_zero, norm_zero, zero_pow two_ne_zero] at h
    have h0 : ∑ i, ‖k i (w i)‖ ^ 2 = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right h h1ε) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    refine funext fun i => Subtype.ext ((hW i).injOn _ (w i).2 ?_)
    simpa using (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 h0 i (Finset.mem_univ i)
  refine le_of_eq_of_le ?_ (hT.finrank_le_eigenCount hr₀ (by linarith) (U := LinearMap.range Φ) ?_)
  · rw [LinearMap.finrank_range_of_inj hinj, finrank_pi_fintype]
  rintro _ ⟨w, rfl⟩
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [mul_pow, hρ, Real.sq_sqrt (le_max_right _ _), hΦ]
  have hin : ∑ i, ‖t i (w i) - c • k i (w i)‖ ^ 2 ≤ (r - η) ^ 2 * ∑ i, ‖k i (w i)‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((hW i).inner_le _ (w i).2) 2
  have hS : 0 ≤ ∑ i, ‖k i (w i)‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc ‖T (∑ i, glue i (w i)) - c • j (∑ i, glue i (w i))‖ ^ 2
      ≤ ((r - η) ^ 2 + ε) / (1 - ε) ^ 2 * ((1 - ε) ^ 2 * ∑ i, ‖k i (w i)‖ ^ 2) := by
        rw [← mul_assoc, div_mul_cancel₀ _ h1ε.ne', add_mul]
        linarith [hop w]
    _ ≤ A * ((1 - ε) ^ 2 * ∑ i, ‖k i (w i)‖ ^ 2) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg h1ε.le hS)
    _ ≤ A * ‖j (∑ i, glue i (w i))‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (hnorm w) (le_max_right _ _)

omit [CompleteSpace X] [CompleteSpace 𝓗] in
/-- Cutting off detects the window. -/
private theorem window_le_sum_finrank (hT : GapResolvent j T g)
    (hW : ∀ i, HasWindow (k i) (t i) c r η (W i)) (cut : ∀ i, X →ₗ[ℝ] Z i)
    (hε0 : 0 ≤ ε) (hε : ε < 1) (hr : 0 ≤ r) (hη : 0 ≤ η) (hεη : ε * (2 * r + η + 1) < η)
    (neck : X →ₗ[ℝ] X)
    (hneck : ∀ a, (r + η) * ‖j (neck a)‖ ≤ ‖T (neck a) - c • j (neck a)‖)
    (hcut : ∀ a, ((1 - ε) * ‖j a‖) ^ 2 ≤ (∑ i, ‖k i (cut i a)‖ ^ 2) + ‖j (neck a)‖ ^ 2)
    (hcutT : ∀ a, (∑ i, ‖t i (cut i a) - c • k i (cut i a)‖ ^ 2) +
      ‖T (neck a) - c • j (neck a)‖ ^ 2 ≤ ((1 + ε) * ‖T a - c • j a‖ + ε * ‖j a‖) ^ 2) :
    eigenCount (toPMap j T) (Icc (c - r) (c + r)) ≤
      ∑ i, finrank ℝ (W i) := by
  have := fun i => (hW i).finite
  let P : X →ₗ[ℝ] ∀ i, (W i).map (k i) :=
    LinearMap.pi fun i => (((W i).map (k i)).orthogonalProjectionOnto : M i →ₗ[ℝ] (W i).map (k i)) ∘ₗ
      k i ∘ₗ cut i
  refine (hT.eigenCount_le_finrank P hr fun a ha ha0 => ?_).trans ?_
  · have hrη : 0 ≤ r + η := by linarith
    have hja : 0 < ‖j a‖ := norm_pos_iff.2 fun h0 => ha0 (hT.injective (h0.trans (map_zero j).symm))
    have horth : ∀ i, k i (cut i a) ∈ ((W i).map (k i))ᗮ := fun i =>
      Submodule.orthogonalProjectionOnto_eq_zero_iff.1 (congrFun ha i)
    have h1 : ((r + η) * ((1 - ε) * ‖j a‖)) ^ 2 ≤
        ((1 + ε) * ‖T a - c • j a‖ + ε * ‖j a‖) ^ 2 :=
      calc ((r + η) * ((1 - ε) * ‖j a‖)) ^ 2
          ≤ (r + η) ^ 2 * ((∑ i, ‖k i (cut i a)‖ ^ 2) + ‖j (neck a)‖ ^ 2) := by
            rw [mul_pow]
            exact mul_le_mul_of_nonneg_left (hcut a) (sq_nonneg _)
        _ ≤ (∑ i, ‖t i (cut i a) - c • k i (cut i a)‖ ^ 2) +
            ‖T (neck a) - c • j (neck a)‖ ^ 2 := by
            rw [mul_add, Finset.mul_sum, ← mul_pow]
            refine add_le_add (Finset.sum_le_sum fun i _ => ?_)
              (pow_le_pow_left₀ (by positivity) (hneck a) 2)
            rw [← mul_pow]
            exact pow_le_pow_left₀ (by positivity) ((hW i).le_outer _ (horth i)) 2
        _ ≤ _ := hcutT a
    have h2 := (sq_le_sq₀
      (mul_nonneg hrη (mul_nonneg (sub_pos.2 hε).le hja.le)) (by positivity)).1 h1
    nlinarith
  · rw [finrank_pi_fintype]
    exact Finset.sum_le_sum fun i _ => Submodule.finrank_map_le _ _

/-- The maps `glue` and `cut` compare the operator with windows of the pieces up to `ε`, with `ε`
small for the margin `η`, and the operator is beyond the window on what `neck` cuts off. -/
structure IsGluedWindow (j T : X →L[ℝ] 𝓗) (k t : ∀ i, Z i →ₗ[ℝ] M i) (glue : ∀ i, Z i →ₗ[ℝ] X)
    (cut : ∀ i, X →ₗ[ℝ] Z i) (neck : X →ₗ[ℝ] X) (c r η ε : ℝ) (W : ∀ i, Submodule ℝ (Z i)) :
    Prop where
  /-- The windows of the pieces. -/
  window : ∀ i, HasWindow (k i) (t i) c r η (W i)
  /-- The margin is non-negative. -/
  margin_nonneg : 0 ≤ η
  /-- The margin is at most the radius. -/
  margin_le : η ≤ r
  /-- The error is non-negative. -/
  error_nonneg : 0 ≤ ε
  /-- The error is less than one. -/
  error_lt_one : ε < 1
  /-- The error is small for cutting off. -/
  error_lt_margin : ε * (2 * r + η + 1) < η
  /-- The error is small for glueing. -/
  error_lt_radius : ε * (2 * r ^ 2 + 1) < η * r
  /-- Glueing almost keeps norms on the windows. -/
  glue_norm : ∀ w : ∀ i, W i,
    (1 - ε) ^ 2 * ∑ i, ‖k i (w i)‖ ^ 2 ≤ ‖j (∑ i, glue i (w i))‖ ^ 2
  /-- Glueing almost commutes with the operators on the windows. -/
  glue_op : ∀ w : ∀ i, W i, ‖T (∑ i, glue i (w i)) - c • j (∑ i, glue i (w i))‖ ^ 2 ≤
    ∑ i, ‖t i (w i) - c • k i (w i)‖ ^ 2 + ε * ∑ i, ‖k i (w i)‖ ^ 2
  /-- On the neck the operator is beyond the window. -/
  neck_gap : ∀ a, (r + η) * ‖j (neck a)‖ ≤ ‖T (neck a) - c • j (neck a)‖
  /-- Cutting off almost keeps norms. -/
  cut_norm : ∀ a, ((1 - ε) * ‖j a‖) ^ 2 ≤ (∑ i, ‖k i (cut i a)‖ ^ 2) + ‖j (neck a)‖ ^ 2
  /-- Cutting off almost commutes with the operators. -/
  cut_op : ∀ a, (∑ i, ‖t i (cut i a) - c • k i (cut i a)‖ ^ 2) +
    ‖T (neck a) - c • j (neck a)‖ ^ 2 ≤ ((1 + ε) * ‖T a - c • j a‖ + ε * ‖j a‖) ^ 2

variable {glue : ∀ i, Z i →ₗ[ℝ] X} {cut : ∀ i, X →ₗ[ℝ] Z i} {neck : X →ₗ[ℝ] X}

/-- **A window of a glued operator** holds as many eigenvalues as the windows of the pieces
together. -/
theorem IsGluedWindow.eigenCount_eq (h : IsGluedWindow j T k t glue cut neck c r η ε W)
    (hT : GapResolvent j T g) (hgr : |c| + r < g) :
    eigenCount (toPMap j T) (Icc (c - r) (c + r)) =
      ∑ i, finrank ℝ (W i) := by
  obtain ⟨r₀, hr₀, hlow⟩ := sum_finrank_le_window hT hgr h.window glue h.margin_nonneg h.margin_le
    h.error_nonneg h.error_lt_one h.error_lt_radius h.glue_norm h.glue_op
  have := hT.finiteDimensional_spectralSubspace (x := c - r) (y := c + r)
    (by linarith [neg_abs_le c]) (by linarith [le_abs_self c])
  exact le_antisymm
    (window_le_sum_finrank hT h.window cut h.error_nonneg h.error_lt_one
      (h.margin_nonneg.trans h.margin_le) h.margin_nonneg h.error_lt_margin neck h.neck_gap
      h.cut_norm h.cut_op)
    (hlow.trans (Submodule.finrank_mono
      (SpectralFlow.spectralSubspace_mono _ (Icc_subset_Icc (by linarith) (by linarith)))))

/-- **The ends of a window of a glued operator** are no eigenvalues. -/
theorem IsGluedWindow.injective_sub_smul (h : IsGluedWindow j T k t glue cut neck c r η ε W)
    (hT : GapResolvent j T g) (hgr : |c| + r < g) :
    Function.Injective (T - (c - r) • j) ∧ Function.Injective (T - (c + r) • j) := by
  obtain ⟨r₀, hr₀, hlow⟩ := sum_finrank_le_window hT hgr h.window glue h.margin_nonneg h.margin_le
    h.error_nonneg h.error_lt_one h.error_lt_radius h.glue_norm h.glue_op
  have hr := h.margin_nonneg.trans h.margin_le
  have hup := window_le_sum_finrank hT h.window cut h.error_nonneg h.error_lt_one hr
    h.margin_nonneg h.error_lt_margin neck h.neck_gap h.cut_norm h.cut_op
  suffices key : ∀ μ ∈ Icc (c - r) (c + r), μ ∉ Icc (c - r₀) (c + r₀) →
      Function.Injective (T - μ • j) from
    ⟨key _ ⟨le_rfl, by linarith⟩ fun hm => by linarith [hm.1],
      key _ ⟨by linarith, le_rfl⟩ fun hm => by linarith [hm.2]⟩
  intro μ hμ hμ₀
  rw [← SpectralFlow.CompactResolvent.eigenspace_toPMap_eq_bot_iff hT.injective]
  have := hT.finiteDimensional_spectralSubspace (x := c - r) (y := c + r)
    (by linarith [neg_abs_le c]) (by linarith [le_abs_self c])
  have heq := Submodule.eq_of_le_of_finrank_le
    (SpectralFlow.spectralSubspace_mono (toPMap j T)
      (Icc_subset_Icc (by linarith) (by linarith) : Icc (c - r₀) (c + r₀) ⊆ Icc (c - r) (c + r)))
    (hup.trans hlow)
  have hd := SpectralFlow.disjoint_spectralSubspace (toPMap j T)
    (s := {μ}) (s' := Icc (c - r₀) (c + r₀)) (disjoint_singleton_left.2 hμ₀)
  refine eq_bot_iff.2 fun v hv => hd.le_bot ⟨?_, heq ▸ ?_⟩
  · exact SpectralFlow.eigenspace_le_spectralSubspace _ (mem_singleton μ) hv
  · exact SpectralFlow.eigenspace_le_spectralSubspace _ hμ hv

omit [CompleteSpace X] [CompleteSpace 𝓗] in
/-- **The cut-off estimate at every midpoint** from the norms of the cut-off maps of the targets
and one commutator. -/
theorem sum_norm_sub_smul_sq_le (cutH : ∀ i, 𝓗 →ₗ[ℝ] M i) (neckH : 𝓗 →ₗ[ℝ] 𝓗)
    (hkc : ∀ i a, k i (cut i a) = cutH i (j a)) (hnc : ∀ a, j (neck a) = neckH (j a))
    (hH : ∀ f, (∑ i, ‖cutH i f‖ ^ 2) + ‖neckH f‖ ^ 2 ≤ ((1 + ε) * ‖f‖) ^ 2)
    (hcomm : ∀ a, (∑ i, ‖t i (cut i a) - cutH i (T a)‖ ^ 2) + ‖T (neck a) - neckH (T a)‖ ^ 2 ≤
      (ε * (‖T a‖ + ‖j a‖)) ^ 2)
    (hε0 : 0 ≤ ε) (c : ℝ) (a : X) :
    (∑ i, ‖t i (cut i a) - c • k i (cut i a)‖ ^ 2) + ‖T (neck a) - c • j (neck a)‖ ^ 2 ≤
      ((1 + (2 + |c|) * ε) * ‖T a - c • j a‖ + (2 + |c|) * ε * ‖j a‖) ^ 2 := by
  set u : Option ι → ℝ := fun o =>
    o.elim ‖T (neck a) - neckH (T a)‖ fun i => ‖t i (cut i a) - cutH i (T a)‖ with hu
  set v : Option ι → ℝ := fun o =>
    o.elim ‖neckH (T a - c • j a)‖ fun i => ‖cutH i (T a - c • j a)‖ with hv
  set w : Option ι → ℝ := fun o =>
    o.elim ‖T (neck a) - c • j (neck a)‖ fun i => ‖t i (cut i a) - c • k i (cut i a)‖ with hw
  have hle : ∀ o, 0 ≤ w o ∧ w o ≤ u o + v o := by
    rintro (_ | i) <;> refine ⟨norm_nonneg _, le_trans (le_of_eq ?_) (norm_add_le _ _)⟩
    · show ‖T (neck a) - c • j (neck a)‖ = _
      rw [map_sub, map_smul, hnc]
      congr 1
      abel
    · show ‖t i (cut i a) - c • k i (cut i a)‖ = _
      rw [map_sub, map_smul, hkc]
      congr 1
      abel
  set U := ε * (‖T a‖ + ‖j a‖)
  set V := (1 + ε) * ‖T a - c • j a‖
  have hU : (0 : ℝ) ≤ U := by positivity
  have hV : (0 : ℝ) ≤ V := by positivity
  have hu2 : ∑ o, u o ^ 2 ≤ U ^ 2 := by
    rw [Fintype.sum_option, add_comm]
    exact hcomm a
  have hv2 : ∑ o, v o ^ 2 ≤ V ^ 2 := by
    rw [Fintype.sum_option, add_comm]
    exact hH _
  have huv : (∑ o, u o * v o) ≤ U * V :=
    le_trans (Real.sum_mul_le_sqrt_mul_sqrt _ u v) <| mul_le_mul
      ((Real.sqrt_le_left hU).2 hu2) ((Real.sqrt_le_left hV).2 hv2) (Real.sqrt_nonneg _) hU
  have hsum : ∑ o, w o ^ 2 ≤ (U + V) ^ 2 :=
    calc ∑ o, w o ^ 2 ≤ ∑ o, (u o ^ 2 + 2 * (u o * v o) + v o ^ 2) :=
          Finset.sum_le_sum fun o _ =>
            (pow_le_pow_left₀ (hle o).1 (hle o).2 2).trans_eq (by ring)
      _ = (∑ o, u o ^ 2) + 2 * (∑ o, u o * v o) + ∑ o, v o ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ (U + V) ^ 2 := by nlinarith
  rw [Fintype.sum_option, add_comm] at hsum
  refine hsum.trans (pow_le_pow_left₀ (add_nonneg hU hV) ?_ 2)
  have hTa : ‖T a‖ ≤ ‖T a - c • j a‖ + |c| * ‖j a‖ := by
    have := norm_add_le (T a - c • j a) (c • j a)
    rwa [sub_add_cancel, norm_smul, Real.norm_eq_abs] at this
  simp only [U, V]
  nlinarith [mul_le_mul_of_nonneg_left hTa hε0, norm_nonneg (j a), norm_nonneg (T a - c • j a),
    mul_nonneg (mul_nonneg hε0 (abs_nonneg c)) (norm_nonneg (T a - c • j a))]

end LongNeck

end
