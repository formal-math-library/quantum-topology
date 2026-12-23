/-
Where smoothings of a braided polygon cross a compact piece of the first page.
-/
import Canon.Lemmas.Braid.Braided
import Canon.Lemmas.Knot.Mollify
import Canon.Lemmas.Knot.Polygon.Realises
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Marked.Section

/-!
# The crossings of the first page

Let the edges of a realised polygonal link run counterclockwise and let it meet a rectangle of
the first page in one point near each of some marked points.  A fine smoothing is braided and
meets the rectangle in exactly one point near each of them.

## Main results

* `FieldTheoryResults.Orbifold.exists_pageCrossings`: the crossings.
-/

open Set Function
open Braid Braid.ClosedBraid Knot PolyLink

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {n g : ℕ}

/-- The first two coordinates of a point are at most its norm. -/
theorem abs_apply_le_norm (v : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) : |v i| ≤ ‖v‖ := by
  simpa using PiLp.norm_apply_le v i

/-- **The crossings.**  The smoothings of `q` by small bumps are braided and meet the rectangle in
points within `1/8` of the marked ones, one for each. -/
theorem exists_pageCrossings {P : PolyLink n} {Bk : Fin n → Set ℝ} {γ : ℝ}
    {q : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)} (h : Realises P Bk γ q) (hP : P.Embedded)
    (hpos : ∀ e ∈ P.edges, 0 < cross2 e.1 e.2) {lo hi : ℝ} (hlo : 1 / 4 < lo)
    (x : Fin g → ℝ) (X : Fin g → EuclideanSpace ℝ (Fin 3))
    (hX : ∀ j, X j ∈ pageSet (Icc lo hi ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2)) ∧
      ‖X j - cyl (x j, 0) 0‖ < 1 / 16)
    (hXq : ∀ j, ∃ i t, q i t = X j)
    (hcar : ∀ i t, q i t ∈ pageSet (Icc lo hi ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2)) → ∃ j, q i t = X j) :
    ∃ η, 0 < η ∧ ∀ φ : ContDiffBump (0 : ℝ), φ.rOut < η →
      ∀ K : Knot.Link (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 3)))
        (EuclideanSpace ℝ (Fin 3)) n, (∀ i t, K i t = mollify φ (q i) t) →
      IsBraided K ∧ ∃ p : Fin g → ℝ × ℝ,
        (∀ j, |(p j).1 - x j| ≤ 1 / 8 ∧ |(p j).2| ≤ 1 / 8 ∧
          ∃ i t, (∃ t', q i t' = X j) ∧ K i t = cyl (p j) 0) ∧
        ∀ i t, K i t ∈ pageSet (Icc lo hi ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2)) →
          ∃ j, K i t = cyl (p j) 0 := by
  classical
  set Q := pageSet (Icc lo hi ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2)) with hQdef
  have hQ : IsCompact Q :=
    (isCompact_Icc.prod isCompact_Icc).image (contDiff_cyl contDiff_id contDiff_const).continuous
  choose iX tX hqX using hXq
  obtain ⟨ρ₁, hρ₁, ε₁, hε₁, hang⟩ := h.exists_pos_angular hpos
  obtain ⟨ρ₂, hρ₂, ε₂, hε₂, hmono⟩ := h.exists_monoRate_quarterTurn hpos
  -- the coordinates of the points on the page
  have hX0 : ∀ j, X j 1 = 0 ∧ lo ≤ X j 0 := fun j => by
    obtain ⟨p, hp, e⟩ := (hX j).1
    exact ⟨by rw [← e, cyl_apply_one]; simp, by rw [← e, cyl_apply_zero]; simpa using hp.1.1⟩
  have hinner : ∀ j (v : EuclideanSpace ℝ (Fin 3)),
      inner ℝ v (quarterTurn (X j)) = X j 0 * v 1 := fun j v => by
    rw [inner_quarterTurn, (hX0 j).1]; ring
  -- a window about each crossing
  have hwin : ∀ j, ∃ δ > 0, δ ≤ ρ₂ / 2 ∧ ∀ s, |s - tX j| ≤ δ →
      ‖q (iX j) s - X j‖ ≤ min ε₂ (1 / 32) := fun j => by
    obtain ⟨δ, hδ, hδ'⟩ := Metric.continuous_iff.1 (h.continuous (iX j)) (tX j) (min ε₂ (1 / 32))
      (lt_min hε₂ (by norm_num))
    refine ⟨min (δ / 2) (ρ₂ / 2), lt_min (half_pos hδ) (half_pos hρ₂), min_le_right _ _,
      fun s hs => ?_⟩
    have := hδ' s (by rw [Real.dist_eq]; linarith [min_le_left (δ / 2) (ρ₂ / 2)])
    rw [dist_eq_norm, hqX] at this
    exact this.le
  choose δ hδ hδρ hδq using hwin
  -- before a crossing the link is on one side of the page, after it on the other
  have hside : ∀ j, 0 < q (iX j) (tX j + δ j) 1 ∧ q (iX j) (tX j - δ j) 1 < 0 := fun j => by
    obtain ⟨μ, hμ, hm⟩ := hmono (iX j) (tX j) (X j) (by rw [hqX, sub_self, norm_zero]; exact hε₂.le)
    have h1 := hm (tX j) (tX j + δ j) (by linarith) (by linarith [hδ j])
      (by linarith [hδρ j])
    have h2 := hm (tX j - δ j) (tX j) (by linarith [hδρ j]) (by linarith [hδ j]) (by linarith)
    rw [hinner, PiLp.sub_apply, hqX, (hX0 j).1] at h1 h2
    have hc : 0 < X j 0 := by linarith [(hX0 j).2]
    have hp : 0 < μ * δ j := mul_pos hμ (hδ j)
    constructor <;> nlinarith
  obtain ⟨σ, hσ, hσle⟩ := exists_pos_forall_le_of_finite
    (fun j => min (q (iX j) (tX j + δ j) 1) (-q (iX j) (tX j - δ j) 1))
    fun j => lt_min (hside j).1 (neg_pos.2 (hside j).2)
  -- away from the windows the link is away from the rectangle
  let bad : Fin n → Set ℝ := fun i => Icc 0 (2 * Real.pi) ∩
    {t | ∀ j, iX j = i → ∀ k : ℤ, δ j ≤ |t - tX j - k * (2 * Real.pi)|}
  have hbad : ∀ i, IsCompact (bad i) := fun i => by
    refine isCompact_Icc.inter_right ?_
    simp only [ofPred_forall]
    exact isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_iInter fun k =>
      isClosed_le continuous_const (by fun_prop)
  have hinj := h.injective hP
  obtain ⟨d, hd, hdQ⟩ :=
    (isCompact_iUnion fun i => (hbad i).image (h.continuous i)).exists_cthickening_subset_open
      hQ.isClosed.isOpen_compl (iUnion_subset fun i => by
        rintro _ ⟨t, ⟨-, ht⟩, rfl⟩ hmem
        obtain ⟨j, hj⟩ := hcar i t hmem
        rw [← hqX] at hj
        obtain ⟨rfl, k, hk⟩ := hinj _ _ _ _ hj
        have := ht j rfl k
        rw [hk, sub_self, abs_zero] at this
        exact absurd this (not_le.2 (hδ j)))
  obtain ⟨τ, hτ, hτε₁, hτd, hτσ, hτw⟩ :
      ∃ τ > 0, τ ≤ ε₁ ∧ τ ≤ d ∧ τ ≤ σ / 2 ∧ τ ≤ 1 / 32 :=
    ⟨min ε₁ (min d (min (σ / 2) (1 / 32))), by positivity, min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  obtain ⟨η₀, hη₀, Hη⟩ := exists_forall_norm_mollify_sub_le (fun i => h.continuous i) h.periodic hτ
  refine ⟨min η₀ (min ρ₁ (ρ₂ / 2)), by positivity, fun φ hφ K hK => ?_⟩
  simp only [lt_min_iff] at hφ
  obtain ⟨hφ₀, hφ₁, hφ₂⟩ := hφ
  have hKfun : ∀ i, (K i : ℝ → EuclideanSpace ℝ (Fin 3)) = mollify φ (q i) :=
    fun i => funext (hK i)
  have hnear : ∀ i t, ‖K i t - q i t‖ ≤ τ := fun i t => by rw [hK]; exact Hη φ hφ₀.le i t
  have hbr : IsBraided K := hang (fun i => K i)
    ⟨fun i t => (hnear i t).trans hτε₁, fun i => by
      show DirNear (q i) (K i) ρ₁
      rw [hKfun]; exact dirNear_mollify φ (h.continuous i) hφ₁⟩
  -- in a window the side grows
  have hcoord : ∀ (i : Fin n) (j : Fin 3) t,
      HasDerivAt (fun t => K i t j) (deriv (K i) t j) t := fun i j t =>
    ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt).comp_hasDerivAt t
      (((K.contDiff i).differentiable (by simp)) t).hasDerivAt
  have hgrow : ∀ j, StrictMonoOn (fun t => K (iX j) t 1)
      (Icc (tX j - δ j) (tX j + δ j)) := fun j => by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t _ => (hcoord _ _ t).continuousAt.continuousWithinAt) fun t ht => ?_
    rw [interior_Icc] at ht
    rw [(hcoord _ _ t).deriv]
    have hta : |t - tX j| ≤ δ j := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    obtain ⟨μ, hμ, hm⟩ := hmono (iX j) t (X j)
      (by rw [norm_sub_rev]; exact (hδq j t hta).trans (min_le_left _ _))
    have hD := dirNear_mollify φ (h.continuous (iX j)) (show φ.rOut < ρ₂ / 2 from hφ₂) t
      (quarterTurn (X j)) μ hμ (hm.mono (by linarith) (by linarith))
    rw [← hKfun, hinner] at hD
    exact pos_of_mul_pos_right hD (by linarith [(hX0 j).2])
  have hzero : ∀ j, ∃ s ∈ Ioo (tX j - δ j) (tX j + δ j), K (iX j) s 1 = 0 := fun j => by
    refine intermediate_value_Ioo (by linarith [hδ j])
      (fun t _ => (hcoord _ _ t).continuousAt.continuousWithinAt) ⟨?_, ?_⟩
    · have h1 := (abs_apply_le_norm (K (iX j) (tX j - δ j) - q (iX j) (tX j - δ j)) 1).trans
        (hnear _ _)
      rw [PiLp.sub_apply] at h1
      linarith [(abs_le.1 h1).2, (hσle j).trans (min_le_right _ _)]
    · have h1 := (abs_apply_le_norm (K (iX j) (tX j + δ j) - q (iX j) (tX j + δ j)) 1).trans
        (hnear _ _)
      rw [PiLp.sub_apply] at h1
      linarith [(abs_le.1 h1).1, (hσle j).trans (min_le_left _ _)]
  choose s hs hs0 using hzero
  let p : Fin g → ℝ × ℝ := fun j => (K (iX j) (s j) 0, K (iX j) (s j) 2)
  have hp : ∀ j, K (iX j) (s j) = cyl (p j) 0 := fun j => by
    ext i
    fin_cases i <;> simp [p, hs0 j, cyl_apply_zero, cyl_apply_one, cyl_apply_two]
  refine ⟨hbr, p, fun j => ?_, fun i t hit => ?_⟩
  · have hc : ‖K (iX j) (s j) - cyl (x j, 0) 0‖ ≤ 1 / 8 := by
      have h2 := (hδq j (s j) (abs_le.2 ⟨by linarith [(hs j).1], by linarith [(hs j).2]⟩)).trans
        (min_le_right _ _)
      calc ‖K (iX j) (s j) - cyl (x j, 0) 0‖
          = ‖(K (iX j) (s j) - q (iX j) (s j)) + (q (iX j) (s j) - X j) +
              (X j - cyl (x j, 0) 0)‖ := by congr 1; abel
        _ ≤ ‖K (iX j) (s j) - q (iX j) (s j)‖ + ‖q (iX j) (s j) - X j‖ +
              ‖X j - cyl (x j, 0) 0‖ := norm_add₃_le
        _ ≤ 1 / 8 := by linarith [hnear (iX j) (s j), (hX j).2]
    have h0 := (abs_apply_le_norm (K (iX j) (s j) - cyl (x j, 0) 0) 0).trans hc
    have h2 := (abs_apply_le_norm (K (iX j) (s j) - cyl (x j, 0) 0) 2).trans hc
    simp only [PiLp.sub_apply, cyl_apply_zero, cyl_apply_two, Real.cos_zero, mul_one,
      sub_zero] at h0 h2
    exact ⟨h0, h2, iX j, s j, ⟨tX j, hqX j⟩, hp j⟩
  · obtain ⟨k, t₀, ht₀, rfl⟩ := exists_int_mul_add_mem_Ico t
    rw [(K.periodic i).int_mul k t₀] at hit ⊢
    have hnot : t₀ ∉ bad i := fun hb => by
      refine hdQ ?_ hit
      exact Metric.mem_cthickening_of_dist_le _ (q i t₀) _ _
        (mem_iUnion.2 ⟨i, mem_image_of_mem _ hb⟩) (by rw [dist_eq_norm]; exact (hnear _ _).trans hτd)
    simp only [bad, mem_inter_iff, mem_ofPred_eq, not_and, not_forall, not_le] at hnot
    obtain ⟨j, rfl, l, hl⟩ := hnot ⟨ht₀.1, ht₀.2.le⟩
    set u := t₀ - l * (2 * Real.pi) with hu
    have hKu : K (iX j) u = K (iX j) t₀ := (K.periodic (iX j)).sub_int_mul_eq l
    have humem : u ∈ Icc (tX j - δ j) (tX j + δ j) := by
      rw [abs_lt] at hl
      constructor <;> rw [hu] <;> linarith
    have hu0 : K (iX j) u 1 = 0 := by
      rw [hKu]
      obtain ⟨p', -, e⟩ := hit
      rw [← e, cyl_apply_one, Real.sin_zero, mul_zero]
    have := (hgrow j).injOn humem (Ioo_subset_Icc_self (hs j)) (hu0.trans (hs0 j).symm)
    exact ⟨j, by rw [← hKu, this, hp j]⟩

end FieldTheoryResults.Orbifold

end
