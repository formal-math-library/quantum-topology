/-
The spectral flow of glued families on long necks.
-/
import Canon.Lemmas.Analysis.LongNeck.GluedFlow
import Mathlib.Algebra.Order.Chebyshev

/-!
# The flow on long necks

On manifolds with longer and longer necks cutting off and glueing intertwine a family of operators
with fixed families on the pieces, up to errors tending to zero, glueing is almost isometric on
finite-dimensional spaces, and on the middle of the neck the operators are bounded below.  If the
families of the pieces have windows below that bound along a partition, then for long necks the
flow is the sum of those of the pieces.

## Main definitions and results

* `LongNeck.IsNeckComparison`: the comparison of one operator.
* `LongNeck.IsNeckComparison.isGluedWindow`: its windows.
* `LongNeck.IsGluedWindow.segmentFlow_eq_of_near`: constancy near a glued zero.
* `LongNeck.eventually_segmentFlow_glued`: the flow on long necks.
-/

open Module Set Filter Topology AffineMap
open scoped RealInnerProductSpace

noncomputable section

namespace LongNeck

open SpectralFlow (GapResolvent HasWindow)

section Comparison

variable {X 𝓗 : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] {j T : X →L[ℝ] 𝓗}
  {ι : Type*} [Fintype ι] {Z M : ι → Type*} [∀ i, AddCommGroup (Z i)] [∀ i, Module ℝ (Z i)]
  [∀ i, NormedAddCommGroup (M i)] [∀ i, InnerProductSpace ℝ (M i)]
  {k t : ∀ i, Z i →ₗ[ℝ] M i}

/-- Glueing with disjoint supports and cutting off to the pieces and the neck by squares summing to
one intertwine the inclusions, and the operators up to `e`. -/
structure IsNeckComparison (j T : X →L[ℝ] 𝓗) (k t : ∀ i, Z i →ₗ[ℝ] M i)
    (glue : ∀ i, Z i →ₗ[ℝ] X) (cut : ∀ i, X →ₗ[ℝ] Z i) (glueH : ∀ i, M i →ₗ[ℝ] 𝓗)
    (cutH : ∀ i, 𝓗 →ₗ[ℝ] M i) (neck : X →ₗ[ℝ] X) (neckH : 𝓗 →ₗ[ℝ] 𝓗) (e : ℝ) : Prop where
  /-- Glueing commutes with the inclusions. -/
  glue_incl : ∀ i z, j (glue i z) = glueH i (k i z)
  /-- Cutting off commutes with the inclusions. -/
  cut_incl : ∀ i a, k i (cut i a) = cutH i (j a)
  /-- Glued vectors of different pieces are orthogonal. -/
  glue_orth : ∀ f : ∀ i, M i, ‖∑ i, glueH i (f i)‖ ^ 2 = ∑ i, ‖glueH i (f i)‖ ^ 2
  /-- Glueing does not increase norms. -/
  glue_le : ∀ i f, ‖glueH i f‖ ≤ ‖f‖
  /-- Cutting off to the neck commutes with the inclusion. -/
  neck_incl : ∀ a, j (neck a) = neckH (j a)
  /-- The cut-off parts have the norm of the whole. -/
  cut_sq : ∀ f, (∑ i, ‖cutH i f‖ ^ 2) + ‖neckH f‖ ^ 2 = ‖f‖ ^ 2
  /-- Cutting off to the neck almost commutes with the operator. -/
  neck_comm : ∀ a, ‖T (neck a) - neckH (T a)‖ ≤ e * ‖j a‖
  /-- Glueing almost commutes with the operators. -/
  glue_comm : ∀ i z, ‖T (glue i z) - glueH i (t i z)‖ ≤ e * ‖k i z‖
  /-- Cutting off almost commutes with the operators. -/
  cut_comm : ∀ i a, ‖t i (cut i a) - cutH i (T a)‖ ≤ e * ‖j a‖

variable {glue : ∀ i, Z i →ₗ[ℝ] X} {cut : ∀ i, X →ₗ[ℝ] Z i} {glueH : ∀ i, M i →ₗ[ℝ] 𝓗}
  {cutH : ∀ i, 𝓗 →ₗ[ℝ] M i} {neck : X →ₗ[ℝ] X} {neckH : 𝓗 →ₗ[ℝ] 𝓗} {e c r η ε : ℝ}
  {W : ∀ i, Submodule ℝ (Z i)}

/-- **A comparison gives the windows of the glued operator.** -/
theorem IsNeckComparison.isGluedWindow
    (h : IsNeckComparison j T k t glue cut glueH cutH neck neckH e)
    (hW : ∀ i, HasWindow (k i) (t i) c r η (W i))
    (hgap : ∀ a, (|c| + r + η) * ‖j (neck a)‖ ≤ ‖T (neck a)‖)
    (hη : 0 ≤ η) (hηr : η ≤ r) (he : 0 ≤ e) (hε : ε < 1) (hεη : ε * (2 * r + η + 1) < η)
    (hεr : ε * (2 * r ^ 2 + 1) < η * r)
    (hsmall₁ : 2 * r * ((Fintype.card ι + 1) * e) + ((Fintype.card ι + 1) * e) ^ 2 ≤ ε)
    (hsmall₂ : (2 + |c|) * ((Fintype.card ι + 1) * e) ≤ ε)
    (hiso : ∀ i, ∀ z ∈ W i, (1 - ε) * ‖k i z‖ ≤ ‖glueH i (k i z)‖) :
    IsGluedWindow j T k t glue cut neck c r η ε W := by
  set κ := (Fintype.card ι + 1) * e with hκ
  have hκ0 : 0 ≤ κ := mul_nonneg (by positivity) he
  have hε0 : 0 ≤ ε := le_trans (mul_nonneg (by positivity) hκ0) hsmall₂
  have hr : 0 ≤ r := hη.trans hηr
  have hsq : ∀ g : ι → ℝ, (∑ i, g i) ^ 2 ≤ (Fintype.card ι + 1 : ℝ) * ∑ i, g i ^ 2 := fun g =>
    (sq_sum_le_card_mul_sum_sq (s := Finset.univ)).trans
      (mul_le_mul_of_nonneg_right (by simp [Finset.card_univ]) (by positivity))
  have hN : (1 : ℝ) ≤ Fintype.card ι + 1 := by simp
  refine ⟨hW, hη, hηr, hε0, hε, hεη, hεr, fun w => ?_, fun w => ?_, fun a => ?_, fun a => ?_,
    fun a => ?_⟩
  · rw [map_sum]
    simp only [h.glue_incl]
    rw [h.glue_orth, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (by linarith) (norm_nonneg _)) (hiso i _ (w i).2) 2
  · set f : ∀ i, M i := fun i => t i (w i) - c • k i (w i) with hf
    set S₁ := ∑ i, ‖f i‖ ^ 2
    set S := ∑ i, ‖k i (w i)‖ ^ 2
    have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hS₁ : 0 ≤ S₁ := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsplit : T (∑ i, glue i (w i)) - c • j (∑ i, glue i (w i)) =
        (∑ i, glueH i (f i)) + ∑ i, (T (glue i (w i)) - glueH i (t i (w i))) := by
      simp only [hf, map_sum, map_sub, map_smul, h.glue_incl, Finset.smul_sum,
        Finset.sum_sub_distrib]
      abel
    have hA : ‖∑ i, glueH i (f i)‖ ^ 2 ≤ S₁ := by
      rw [h.glue_orth]
      exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h.glue_le i _) 2
    have hB : ‖∑ i, (T (glue i (w i)) - glueH i (t i (w i)))‖ ^ 2 ≤ κ ^ 2 * S :=
      calc ‖∑ i, (T (glue i (w i)) - glueH i (t i (w i)))‖ ^ 2
          ≤ (∑ i, e * ‖k i (w i)‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _)
            ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => h.glue_comm i _)) 2
        _ ≤ (Fintype.card ι + 1 : ℝ) * ∑ i, (e * ‖k i (w i)‖) ^ 2 := hsq _
        _ ≤ κ ^ 2 * S := by
          simp only [mul_pow, ← Finset.mul_sum, hκ, S]
          rw [← mul_assoc]
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) hS
          exact le_self_pow₀ hN two_ne_zero
    have hS₁S : S₁ ≤ r ^ 2 * S := by
      simp only [S₁, S, Finset.mul_sum, ← mul_pow]
      refine Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _)
        (((hW i).inner_le _ (w i).2).trans ?_) 2
      exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    set A := ‖∑ i, glueH i (f i)‖
    set B := ‖∑ i, (T (glue i (w i)) - glueH i (t i (w i)))‖
    have hAB : A * B ≤ r * κ * S := by
      refine (sq_le_sq₀ (by positivity) (by positivity)).1 ?_
      calc (A * B) ^ 2 = A ^ 2 * B ^ 2 := by ring
        _ ≤ (r ^ 2 * S) * (κ ^ 2 * S) :=
          mul_le_mul (hA.trans hS₁S) hB (sq_nonneg _) (by positivity)
        _ = (r * κ * S) ^ 2 := by ring
    rw [hsplit]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
    have h3 : (2 * r * κ + κ ^ 2) * S ≤ ε * S := mul_le_mul_of_nonneg_right hsmall₁ hS
    show (A + B) ^ 2 ≤ S₁ + ε * S
    nlinarith [hA, hB, hAB]
  · have h1 := norm_sub_norm_le (T (neck a)) (c • j (neck a))
    rw [norm_smul, Real.norm_eq_abs] at h1
    linarith [hgap a]
  · simp only [h.cut_incl, h.neck_incl]
    rw [h.cut_sq]
    exact pow_le_pow_left₀ (mul_nonneg (sub_nonneg.2 hε.le) (norm_nonneg _))
      (mul_le_of_le_one_left (norm_nonneg _) (by linarith)) 2
  · refine (sum_norm_sub_smul_sq_le (T := T) cutH neckH h.cut_incl h.neck_incl (fun f => ?_)
      (fun a => ?_) hκ0 c a).trans ?_
    · rw [h.cut_sq]
      exact pow_le_pow_left₀ (norm_nonneg _)
        (le_mul_of_one_le_left (norm_nonneg _) (by linarith)) 2
    · calc (∑ i, ‖t i (cut i a) - cutH i (T a)‖ ^ 2) + ‖T (neck a) - neckH (T a)‖ ^ 2
          ≤ (∑ _i : ι, (e * ‖j a‖) ^ 2) + (e * ‖j a‖) ^ 2 := add_le_add
            (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h.cut_comm i a) 2)
            (pow_le_pow_left₀ (norm_nonneg _) (h.neck_comm a) 2)
        _ ≤ (Fintype.card ι + 1 : ℝ) ^ 2 * (e * ‖j a‖) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← add_one_mul]
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          nlinarith
        _ ≤ (κ * (‖T a‖ + ‖j a‖)) ^ 2 := by
          rw [hκ, ← mul_pow, ← mul_assoc]
          exact pow_le_pow_left₀ (by positivity)
            (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) hκ0) 2
    · refine pow_le_pow_left₀ (by positivity) ?_ 2
      gcongr

end Comparison

section Near

variable {X 𝓗 Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {j : X →L[ℝ] 𝓗} {S : Y → X →L[ℝ] 𝓗} {C : Set Y}
  {ι : Type*} [Fintype ι] {Z M : ι → Type*} [∀ i, AddCommGroup (Z i)] [∀ i, Module ℝ (Z i)]
  [∀ i, NormedAddCommGroup (M i)] [∀ i, InnerProductSpace ℝ (M i)]
  {k t : ∀ i, Z i →ₗ[ℝ] M i} {glue : ∀ i, Z i →ₗ[ℝ] X} {cut : ∀ i, X →ₗ[ℝ] Z i}
  {neck : X →ₗ[ℝ] X} {δ η ε κ g : ℝ}

/-- **The flow is constant near a glued operator without small eigenvalues**, near in the sense of
a relative bound. -/
theorem IsGluedWindow.segmentFlow_eq_of_near (hC : Convex ℝ C) (hS : ContinuousOn S C)
    (hcr : ∀ p ∈ C, GapResolvent j (S p) g) (hg : 0 < g) (hδg : δ < g) {z y y' : Y} (hz : z ∈ C) (hy : y ∈ C)
    (hy' : y' ∈ C) (h : IsGluedWindow j (S y) k t glue cut neck 0 δ η ε fun _ => ⊥)
    (hκ : κ * (δ + 1) < δ)
    (hnear : ∀ s ∈ Icc (0 : ℝ) 1, ∀ a,
      ‖S (lineMap y y' s) a - S y a‖ ≤ κ * (‖S y a‖ + ‖j a‖)) :
    SpectralFlow.segmentFlow j S z y' = SpectralFlow.segmentFlow j S z y := by
  have hT := hcr y hy
  have hgap : ∀ a, δ * ‖j a‖ ≤ ‖S y a‖ := fun a => by
    have hcount := h.eigenCount_eq hT (by simpa using hδg)
    simp only [finrank_bot, Finset.sum_const_zero] at hcount
    have := hT.finiteDimensional_spectralSubspace (x := 0 - δ) (y := 0 + δ) (by linarith)
      (by linarith)
    have h0 := hT.le_norm_sub_smul_of_orthogonal (c := 0) (r := δ) (by simpa using hδg.le) (a := a)
      (by rw [Submodule.finrank_eq_zero.1 hcount, Submodule.bot_orthogonal_eq_top]; trivial)
    simpa using h0
  have hker : ∀ s ∈ Icc (0 : ℝ) 1,
      SpectralFlow.eigenCount (SpectralFlow.CompactResolvent.toPMap j (S (lineMap y y' s))) {0} =
        0 := fun s hs => by
    refine SpectralFlow.CompactResolvent.eigenCount_singleton_zero hT.injective
      ((injective_iff_map_eq_zero _).2 fun a ha => hT.injective ?_)
    have h1 := hnear s hs a
    rw [ha, zero_sub, norm_neg] at h1
    have hja := norm_nonneg (j a)
    have h2 := hgap a
    have : ‖j a‖ ≤ 0 := by
      have hκ1 : κ < 1 := by nlinarith [h.margin_nonneg, h.margin_le]
      nlinarith [mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 hκ1.le)]
    rw [map_zero, ← norm_le_zero_iff]
    exact this
  have hzero : SpectralFlow.segmentFlow j S y y' = 0 :=
    SpectralFlow.GapResolvent.segmentFlow_eq_zero hC hS hg hcr hy hy' fun s hs => by
      have h0 := hker 0 ⟨le_rfl, zero_le_one⟩
      rw [lineMap_apply_zero] at h0
      rw [hker s hs, h0]
  rw [← SpectralFlow.GapResolvent.segmentFlow_add hC hS hg hcr hz hy hy', hzero, add_zero]

end Near

section Limit

variable {α : Type*} {l : Filter α} {X 𝓗 Y : α → Type*}
  [∀ n, NormedAddCommGroup (X n)] [∀ n, NormedSpace ℝ (X n)] [∀ n, CompleteSpace (X n)]
  [∀ n, NormedAddCommGroup (𝓗 n)] [∀ n, InnerProductSpace ℝ (𝓗 n)] [∀ n, CompleteSpace (𝓗 n)]
  [∀ n, NormedAddCommGroup (Y n)] [∀ n, NormedSpace ℝ (Y n)]
  {j : ∀ n, X n →L[ℝ] 𝓗 n} {S : ∀ n, Y n → X n →L[ℝ] 𝓗 n} {x y : ∀ n, Y n}
  {ι : Type*} [Fintype ι] {Z M : ι → Type*} [∀ i, AddCommGroup (Z i)] [∀ i, Module ℝ (Z i)]
  [∀ i, NormedAddCommGroup (M i)] [∀ i, InnerProductSpace ℝ (M i)]
  {k : ∀ i, Z i →ₗ[ℝ] M i} {t : ℝ → ∀ i, Z i →ₗ[ℝ] M i}
  {glue : ∀ n i, Z i →ₗ[ℝ] X n} {cut : ∀ n i, X n →ₗ[ℝ] Z i}
  {glueH : ∀ n i, M i →ₗ[ℝ] 𝓗 n} {cutH : ∀ n i, 𝓗 n →ₗ[ℝ] M i}
  {neck : ∀ n, X n →ₗ[ℝ] X n} {neckH : ∀ n, 𝓗 n →ₗ[ℝ] 𝓗 n} {e : α → ℝ} {g : ℝ}
  {N : ℕ} {u a : ℕ → ℝ} {δ η : ℝ} {W W₀ W₁ : ℕ → ∀ i, Submodule ℝ (Z i)}

/-- **The flow on long necks** is the sum of the flows of the pieces. -/
theorem eventually_segmentFlow_glued (hS : ∀ n, Continuous (S n))
    (hcr : ∀ n p, GapResolvent (j n) (S n p) g)
    (he : ∀ n, 0 ≤ e n) (he0 : Tendsto e l (𝓝 0))
    (hcomp : ∀ᶠ n in l, ∀ s ∈ Icc (0 : ℝ) 1,
      IsNeckComparison (j n) (S n (lineMap (x n) (y n) s)) k (t s) (glue n) (cut n) (glueH n)
        (cutH n) (neck n) (neckH n) (e n))
    (hgap : ∀ᶠ n in l, ∀ s ∈ Icc (0 : ℝ) 1, ∀ b,
      g * ‖j n (neck n b)‖ ≤ ‖S n (lineMap (x n) (y n) s) (neck n b)‖)
    (hiso : ∀ i (V : Submodule ℝ (Z i)), FiniteDimensional ℝ V → ∀ θ > 0,
      ∀ᶠ n in l, ∀ z ∈ V, (1 - θ) * ‖k i z‖ ≤ ‖glueH n i (k i z)‖)
    (hδg : δ + η ≤ g) (hag : ∀ m < N, a m + η ≤ g)
    (hu0 : u 0 = 0) (huN : u N = 1) (hmono : ∀ m < N, u m ≤ u (m + 1))
    (hη : 0 < η) (hηδ : η ≤ δ) (hηa : ∀ m < N, η ≤ a m)
    (hpiece : ∀ m < N, ∀ s ∈ Icc (u m) (u (m + 1)), ∀ i,
      HasWindow (k i) (t s i) 0 (a m) η (W m i))
    (hleft : ∀ m < N, ∀ i,
      HasWindow (k i) (t (u m) i) ((a m - δ) / 2) ((a m + δ) / 2) η (W₀ m i))
    (hright : ∀ m < N, ∀ i,
      HasWindow (k i) (t (u (m + 1)) i) ((a m - δ) / 2) ((a m + δ) / 2) η (W₁ m i))
    (hends : ∀ i, HasWindow (k i) (t 0 i) 0 δ η ⊥ ∧ HasWindow (k i) (t 1 i) 0 δ η ⊥) :
    ∀ᶠ n in l, SpectralFlow.segmentFlow (j n) (S n) (x n) (y n) =
      ∑ i, pieceFlow N (fun m => W₀ m i) fun m => W₁ m i := by
  have hδ : 0 < δ := hη.trans_le hηδ
  set R := δ + ∑ m ∈ Finset.range N, |a m| with hR
  have hR0 : 0 ≤ R := add_nonneg hδ.le (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have haR : ∀ m < N, |a m| ≤ R - δ := fun m hm => by
    rw [hR, add_sub_cancel_left]
    exact Finset.single_le_sum (fun i _ => abs_nonneg (a i)) (Finset.mem_range.2 hm)
  set ε := min (min (η / (2 * (2 * R + η + 1))) (η * η / (2 * (2 * R ^ 2 + 1)))) (1 / 2) with hεd
  have hε : 0 < ε := lt_min (lt_min (by positivity) (by positivity)) one_half_pos
  have hε1 : ε < 1 := (min_le_right _ _).trans_lt one_half_lt_one
  have hεr : ∀ r, η ≤ r → r ≤ R →
      ε * (2 * r + η + 1) < η ∧ ε * (2 * r ^ 2 + 1) < η * r := fun r hr hrR => by
    have h1 : ε * (2 * (2 * R + η + 1)) ≤ η :=
      (le_div_iff₀ (by positivity)).1 ((min_le_left _ _).trans (min_le_left _ _))
    have h2 : ε * (2 * (2 * R ^ 2 + 1)) ≤ η * η :=
      (le_div_iff₀ (by positivity)).1 ((min_le_left _ _).trans (min_le_right _ _))
    have h3 : r ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (hη.le.trans hr) hrR 2
    constructor
    · nlinarith
    · nlinarith [mul_le_mul_of_nonneg_left hr hη.le, mul_le_mul_of_nonneg_left h3 hε.le]
  have hκ : Tendsto (fun n => (Fintype.card ι + 1 : ℝ) * e n) l (𝓝 0) := by
    simpa using he0.const_mul (Fintype.card ι + 1 : ℝ)
  have hsmall : ∀ᶠ n in l, 2 * R * ((Fintype.card ι + 1) * e n) +
      ((Fintype.card ι + 1) * e n) ^ 2 ≤ ε ∧ (2 + R) * ((Fintype.card ι + 1) * e n) ≤ ε := by
    have h1 := (hκ.const_mul (2 * R)).add (hκ.pow 2)
    have h2 := hκ.const_mul (2 + R)
    simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at h1 h2
    exact (h1.eventually (ge_mem_nhds hε)).and (h2.eventually (ge_mem_nhds hε))
  have hnorm : ∀ᶠ n in l, ∀ m < N, ∀ i, (∀ z ∈ W m i, (1 - ε) * ‖k i z‖ ≤ ‖glueH n i (k i z)‖) ∧
      (∀ z ∈ W₀ m i, (1 - ε) * ‖k i z‖ ≤ ‖glueH n i (k i z)‖) ∧
        ∀ z ∈ W₁ m i, (1 - ε) * ‖k i z‖ ≤ ‖glueH n i (k i z)‖ :=
    (finite_lt_nat N).eventually_all.2 fun m hm => eventually_all.2 fun i =>
      (hiso i _ (hpiece m hm _ ⟨le_rfl, hmono m hm⟩ i).finite ε hε).and
        ((hiso i _ (hleft m hm i).finite ε hε).and (hiso i _ (hright m hm i).finite ε hε))
  filter_upwards [hcomp, hgap, hsmall, hnorm] with n hc hg ⟨hs1, hs2⟩ hn
  have hκ0 : 0 ≤ (Fintype.card ι + 1 : ℝ) * e n := mul_nonneg (by positivity) (he n)
  have mk : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → ∀ {c r : ℝ}, η ≤ r → r ≤ R → |c| ≤ R → |c| + r + η ≤ g →
      ∀ {V : ∀ i, Submodule ℝ (Z i)}, (∀ i, HasWindow (k i) (t s i) c r η (V i)) →
      (∀ i, ∀ z ∈ V i, (1 - ε) * ‖k i z‖ ≤ ‖glueH n i (k i z)‖) →
      IsGluedWindow (j n) (S n (lineMap (x n) (y n) s)) k (t s) (glue n) (cut n) (neck n) c r η ε V :=
    fun {s} hs {c r} hr hrR hcR hcg {V} hV hV' => (hc _ hs).isGluedWindow hV
      (fun b => (mul_le_mul_of_nonneg_right hcg (norm_nonneg _)).trans (hg _ hs b)) hη.le hr (he n) hε1
      (hεr r hr hrR).1 (hεr r hr hrR).2
      ((add_le_add (mul_le_mul_of_nonneg_right (by linarith) hκ0) le_rfl).trans hs1)
      ((mul_le_mul_of_nonneg_right (by linarith) hκ0).trans hs2) hV'
  have hle : ∀ m ≤ N, ∀ i ≤ m, u i ≤ u m := by
    intro m
    induction m with
    | zero =>
      intro _ i hi
      rw [Nat.le_zero.1 hi]
    | succ m ih =>
      intro hm i hi
      rcases Nat.lt_or_eq_of_le hi with h | h
      · exact (ih (Nat.le_of_succ_le hm) i (Nat.le_of_lt_succ h)).trans (hmono m hm)
      · rw [h]
  have hu : ∀ m ≤ N, u m ∈ Icc (0 : ℝ) 1 := fun m hm =>
    ⟨hu0 ▸ hle m hm 0 m.zero_le, huN ▸ hle N le_rfl m hm⟩
  have ha : ∀ m < N, 0 < a m := fun m hm => hη.trans_le (hηa m hm)
  have hc2 : ∀ m < N, η ≤ (a m + δ) / 2 ∧ (a m + δ) / 2 ≤ R ∧ |(a m - δ) / 2| ≤ R ∧
      |(a m - δ) / 2| + (a m + δ) / 2 + η ≤ g := fun m hm => by
    have h1 := hηa m hm
    have h2 := (le_abs_self (a m)).trans (haR m hm)
    refine ⟨by linarith, by linarith, abs_le.2 ⟨by linarith, by linarith⟩, ?_⟩
    rcases abs_cases ((a m - δ) / 2) with ⟨h3, -⟩ | ⟨h3, -⟩ <;> rw [h3] <;> linarith [hag m hm]
  have hδR : δ ≤ R := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hbot : ∀ i, ∀ z ∈ (⊥ : Submodule ℝ (Z i)), (1 - ε) * ‖k i z‖ ≤ ‖glueH n i (k i z)‖ :=
    fun i z hz => by simp [(Submodule.mem_bot ℝ).1 hz]
  have h0 := mk (s := 0) (c := 0) (r := δ) (V := fun _ => ⊥) ⟨le_rfl, zero_le_one⟩ hηδ hδR
    (by rw [abs_zero]; exact hR0) (by rw [abs_zero, zero_add]; exact hδg) (fun i => (hends i).1) hbot
  have h1 := mk (s := 1) (c := 0) (r := δ) (V := fun _ => ⊥) ⟨zero_le_one, le_rfl⟩ hηδ hδR
    (by rw [abs_zero]; exact hR0) (by rw [abs_zero, zero_add]; exact hδg) (fun i => (hends i).2) hbot
  rw [lineMap_apply_zero] at h0
  rw [lineMap_apply_one] at h1
  refine segmentFlow_glued convex_univ (hS n).continuousOn (fun p _ => hcr n p) trivial trivial hδ
    (by linarith) (fun m hm => by linarith [hag m hm])
    hu0 huN hmono ha (fun m hm s hs => ⟨W m, ?_⟩) (fun m hm => ?_) (fun m hm => ?_) h0 h1
  · exact mk ⟨(hu m hm.le).1.trans hs.1, hs.2.trans (hu (m + 1) hm).2⟩ (hηa m hm)
      (((le_abs_self _).trans (haR m hm)).trans (by linarith)) (by rw [abs_zero]; exact hR0)
      (by rw [abs_zero, zero_add]; exact hag m hm)
      (hpiece m hm s hs) fun i => (hn m hm i).1
  · exact mk (hu m hm.le) (hc2 m hm).1 (hc2 m hm).2.1 (hc2 m hm).2.2.1 (hc2 m hm).2.2.2
      (hleft m hm)
      fun i => (hn m hm i).2.1
  · exact mk (hu (m + 1) hm) (hc2 m hm).1 (hc2 m hm).2.1 (hc2 m hm).2.2.1 (hc2 m hm).2.2.2
      (hright m hm)
      fun i => (hn m hm i).2.2

/-- **The parity on long necks from another base**: the factor of the bases times the signs of the
pieces. -/
theorem eventually_negOnePow_segmentFlow_glued (hS : ∀ n, Continuous (S n))
    (hcr : ∀ n p, GapResolvent (j n) (S n p) g)
    (he : ∀ n, 0 ≤ e n) (he0 : Tendsto e l (𝓝 0))
    (hcomp : ∀ᶠ n in l, ∀ s ∈ Icc (0 : ℝ) 1,
      IsNeckComparison (j n) (S n (lineMap (x n) (y n) s)) k (t s) (glue n) (cut n) (glueH n)
        (cutH n) (neck n) (neckH n) (e n))
    (hgap : ∀ᶠ n in l, ∀ s ∈ Icc (0 : ℝ) 1, ∀ b,
      g * ‖j n (neck n b)‖ ≤ ‖S n (lineMap (x n) (y n) s) (neck n b)‖)
    (hiso : ∀ i (V : Submodule ℝ (Z i)), FiniteDimensional ℝ V → ∀ θ > 0,
      ∀ᶠ n in l, ∀ z ∈ V, (1 - θ) * ‖k i z‖ ≤ ‖glueH n i (k i z)‖)
    (hδg : δ + η ≤ g) (hag : ∀ m < N, a m + η ≤ g)
    (hu0 : u 0 = 0) (huN : u N = 1) (hmono : ∀ m < N, u m ≤ u (m + 1))
    (hη : 0 < η) (hηδ : η ≤ δ) (hηa : ∀ m < N, η ≤ a m)
    (hpiece : ∀ m < N, ∀ s ∈ Icc (u m) (u (m + 1)), ∀ i,
      HasWindow (k i) (t s i) 0 (a m) η (W m i))
    (hleft : ∀ m < N, ∀ i,
      HasWindow (k i) (t (u m) i) ((a m - δ) / 2) ((a m + δ) / 2) η (W₀ m i))
    (hright : ∀ m < N, ∀ i,
      HasWindow (k i) (t (u (m + 1)) i) ((a m - δ) / 2) ((a m + δ) / 2) η (W₁ m i))
    (hends : ∀ i, HasWindow (k i) (t 0 i) 0 δ η ⊥ ∧ HasWindow (k i) (t 1 i) 0 δ η ⊥)
    (z : ∀ n, Y n) :
    ∀ᶠ n in l, (SpectralFlow.segmentFlow (j n) (S n) (z n) (y n)).negOnePow =
      (SpectralFlow.segmentFlow (j n) (S n) (z n) (x n)).negOnePow *
        ∏ i, (pieceFlow N (fun m => W₀ m i) fun m => W₁ m i).negOnePow := by
  filter_upwards [eventually_segmentFlow_glued hS hcr he he0 hcomp hgap hiso hδg hag hu0 huN hmono hη hηδ
    hηa hpiece hleft hright hends] with n hn
  rw [← negOnePow_sum, ← hn, ← Int.negOnePow_add,
    SpectralFlow.GapResolvent.segmentFlow_add convex_univ (hS n).continuousOn
      ((hη.trans_le hηδ).trans (by linarith)) (fun p _ => hcr n p) trivial trivial trivial]

end Limit

end LongNeck

end
