/-
Flat cobordisms in Morse position cut into stages.
-/
import Canon.FoamCategories.Ball.Proofs.RoundFlat.Shadows
import Canon.FoamCategories.Ball.Proofs.RoundFlat.Staged.Cells
import Canon.FoamCategories.Ball.Proofs.RoundFlat.Staged.Cut
import Canon.FoamCategories.Ball.Proofs.RoundFlat.Staged.NormalForm
import Canon.FoamCategories.Ball.Proofs.RoundFlat.Staged.Retimed

/-!
# Stages of flat cobordisms

A flat cobordism in Morse position, brought into normal form at its critical points and retimed
over a fine dyadic grid, is still at all points of the grid: it is isotopic to the stack of the
cells, each without critical points or with one in normal form.  Its shadow stays homeomorphic
fixing what only rests.

## Main results

* `FloerLinks.EventValues.IsFlatMorse.exists_staged`: **the stages.**
-/

noncomputable section

open FoamCat Set GlFoam Canon Canon.LinkCobordism
open scoped Manifold ContDiff

namespace FloerLinks.EventValues

open FlatMap MorseFlat

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {X Y : DrawnLink} {E S : Knot.LinkCobordism X.link Y.link} {V : Set (ℝ × ℝ)} {z₀ δ : ℝ}
  {N : ℕ} {P : Finset SpaceTime} {idx : SpaceTime → ℕ} {w Φ : ℝ → ℝ}

/-- Times two thirds into cells of a dyadic grid are so in all finer grids of even exponents. -/
private theorem exists_index {τ : ℝ} {k : ℕ} (h : ∃ i : ℕ, τ = (i + 2 / 3) / 2 ^ k) (m : ℕ) :
    ∃ i : ℕ, τ * ((2 ^ (k + 2 * m) : ℕ) : ℝ) = i + 2 / 3 := by
  induction m with
  | zero =>
    obtain ⟨i, rfl⟩ := h
    exact ⟨i, by push_cast; field_simp; ring_nf⟩
  | succ m ih =>
    obtain ⟨i, hi⟩ := ih
    refine ⟨4 * i + 2, ?_⟩
    push_cast at hi ⊢
    rw [show k + 2 * (m + 1) = k + 2 * m + 2 by ring, pow_add]
    linear_combination 4 * hi

/-- Which cell the index of a marked point is. -/
private theorem index_eq {i j : ℕ} (h : ((i : ℝ) + 2 / 3) ∈ Icc (j : ℝ) (j + 1)) : i = j := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h' | h'
  · linarith [h.1, (by exact_mod_cast h' : (i : ℝ) + 1 ≤ j)]
  · linarith [h.2, (by exact_mod_cast h' : (j : ℝ) + 1 ≤ i)]

/-- **The points of the grid are seams.** -/
private theorem exists_seam (hV : IsClosed V) (hS : IsFlatOver S V z₀)
    (hlev : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x, τ + Φ τ * (gridLevel N P idx w x τ - τ) ∈ Icc (0 : ℝ) 1 ∧
      ((x, τ) ∈ S.carrier ↔ (x, τ + Φ τ * (gridLevel N P idx w x τ - τ)) ∈ E.carrier))
    (hcrit : ∀ p, S.toSlab.IsCriticalPoint p → p ∈ P)
    (hidx : ∀ p ∈ P, p.2 * N = idx p + 2 / 3) {η : ℝ}
    (hΦ01 : ∀ τ, Φ τ ∈ Icc (0 : ℝ) 1) (hΦ1 : ∀ τ ∈ Icc (η / 2) (1 - η / 2), Φ τ = 1)
    (hlow : ∀ τ < η, ∀ x, (x, τ) ∈ E.carrier ↔ x ∈ X.link.carrier)
    (hhigh : ∀ τ > 1 - η, ∀ x, (x, τ) ∈ E.carrier ↔ x ∈ Y.link.carrier)
    (hw01 : ∀ a, w a ∈ Icc (0 : ℝ) 1) (hNη : (P.card + 4 : ℝ) / N ≤ η / 8) {j : ℕ} (hj0 : 0 < j)
    (hjN : j < N) :
    ∃ (l : ℕ) (M : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l),
      S.toSlab.IsStillAt ((j : ℝ) / N) M.toPeriodOne ∧
        ∃ D : Diagram.PlaneDiagram l, D.IsProjectionOf M := by
  have hN : 0 < N := hj0.trans hjN
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hc : (j : ℝ) / N ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos (Nat.cast_pos.2 hj0) hN', (div_lt_one hN').2 (Nat.cast_lt.2 hjN)⟩
  refine hS.exists_isStillAt hV X.draws.2.1 hc (η := 1 / (8 * N)) (by positivity)
    (fun p hp hpc => ?_) fun τ hτ hτc x => ?_
  · have h := hidx p (hcrit p hpc)
    rw [hp, div_mul_cancel₀ _ hN'.ne'] at h
    obtain rfl := index_eq (i := idx p) (j := j) ⟨h.le, by linarith⟩
    linarith
  have hnear : ∀ σ : ℝ, |σ - j / N| < 1 / (8 * N) → |σ * N - j| ≤ 1 / 8 := fun σ hσ => by
    rw [show σ * N - j = (σ - j / N) * N by field_simp, abs_mul, abs_of_pos hN']
    exact (mul_le_mul_of_nonneg_right hσ.le hN'.le).trans_eq (by field_simp)
  have hcI : (j : ℝ) / N ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hc
  rw [(hlev τ hτ x).2, (hlev _ hcI x).2]
  have h8 : 1 / (8 * N : ℝ) ≤ η / 8 := le_trans (by
    rw [div_le_div_iff₀ (by positivity) hN']
    nlinarith [(P.card.cast_nonneg : (0 : ℝ) ≤ P.card)]) hNη
  have hclose : ∀ σ ∈ Icc (0 : ℝ) 1, |Φ σ * (gridLevel N P idx w x σ - σ)| ≤ η / 8 := fun σ hσ => by
    rw [abs_mul, abs_of_nonneg (hΦ01 σ).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hΦ01 σ).2).trans
      ((abs_gridLevel_sub_le hN hw01 x hσ).trans
        ((div_le_div_of_nonneg_right (by linarith) hN'.le).trans hNη))
  obtain ⟨h₁, h₂⟩ := abs_le.1 (hclose τ hτ)
  obtain ⟨h₃, h₄⟩ := abs_le.1 (hclose _ hcI)
  obtain ⟨h₅, h₆⟩ := abs_lt.1 hτc
  by_cases hl : (j : ℝ) / N ≤ 3 / 4 * η
  · rw [hlow _ (by linarith), hlow _ (by linarith)]
  by_cases hh : 1 - 3 / 4 * η ≤ (j : ℝ) / N
  · rw [hhigh _ (by linarith), hhigh _ (by linarith)]
  rw [hΦ1 τ ⟨by linarith, by linarith⟩, hΦ1 _ ⟨by linarith, by linarith⟩, one_mul, one_mul,
    add_sub_cancel, add_sub_cancel]
  suffices gridLevel N P idx w x τ = gridLevel N P idx w x (j / N) by rw [this]
  have hz : |(j : ℝ) / N - j / N| < 1 / (8 * N) := by simpa using hN
  simp only [gridLevel, stair_of_near hjN.le (hnear τ hτc), stair_of_near hjN.le (hnear _ hz),
    tent_of_near (hnear τ hτc), tent_of_near (hnear _ hz)]

/-- **The cells of the grid are stages.** -/
private theorem isStaged_gridCell (hV : IsClosed V) (hE : IsFlatMorse E V z₀)
    (hS : IsFlatOver S V z₀)
    (hlev : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x, τ + Φ τ * (gridLevel N P idx w x τ - τ) ∈ Icc (0 : ℝ) 1 ∧
      ((x, τ) ∈ S.carrier ↔ (x, τ + Φ τ * (gridLevel N P idx w x τ - τ)) ∈ E.carrier))
    (hP : ∀ p, p ∈ P ↔ E.toSlab.IsCriticalPoint p)
    (hcrit : ∀ p, S.toSlab.IsCriticalPoint p → p ∈ P)
    (hnd : ∀ p ∈ P, S.toSlab.IsNondegenerateCriticalPoint p)
    (hidx : ∀ p ∈ P, p.2 * N = idx p + 2 / 3) {η r Λ : ℝ}
    (hΦ1 : ∀ τ ∈ Icc (η / 2) (1 - η / 2), Φ τ = 1)
    (hηp : ∀ p ∈ P, p.2 ∈ Icc η (1 - η)) (hsep : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → 2 * δ < |p.2 - q.2|)
    (hr : 0 < r) (hform : ∀ p ∈ P, Canon.roundDisc (planeProj p.1) r ⊆ interior V ∧
      ∃ σ σ' : ℝ, (σ = 1 ∧ σ' = 1 ∨ σ = -1 ∧ σ' = -1 ∨ σ = 1 ∧ σ' = -1) ∧
        (translated E (centring (planeProj p.1) z₀)).toSlab.HasMorseForm p.2 σ σ' r δ fun _ => 0)
    (hw01 : ∀ a, w a ∈ Icc (0 : ℝ) 1) (hw1 : ∀ a, 0 ≤ a → a ≤ r ^ 2 / 4 → w a = 1)
    (hw0 : ∀ a, r ^ 2 / 2 ≤ a → w a = 0) (hΛ : 0 ≤ Λ) (hwΛ : ∀ a b, |w a - w b| ≤ Λ * |a - b|)
    (hN1 : 1 / (N : ℝ) ≤ η / 8) (hN2 : 4 / (N : ℝ) ≤ δ) (hN3 : 8 / (N : ℝ) ≤ r ^ 2)
    (hN4 : 2 * Λ / (N : ℝ) < 1) {j : ℕ} (hjN : j < N) {p q : ℕ}
    {A : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) p}
    {B : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) q} {Q : Knot.LinkCobordism A B}
    (hQ : Q.toSlab.IsPart S.toSlab ((j : ℝ) / N) ((j + 1) / N)) : IsStaged V z₀ Q := by
  have hN : 0 < N := (Nat.zero_le j).trans_lt hjN
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hab : (j : ℝ) / N < (j + 1) / N := (div_lt_div_iff_of_pos_right hN').2 (by linarith)
  have hsub : Icc ((j : ℝ) / N) ((j + 1) / N) ⊆ Icc 0 1 :=
    Icc_subset_Icc (by positivity) ((div_le_one hN').2 (by exact_mod_cast hjN))
  have hcell : ∀ z, S.toSlab.IsCriticalPoint z → z.2 ∈ Icc ((j : ℝ) / N) ((j + 1) / N) →
      idx z = j := fun z hz hzt => by
    refine index_eq ?_
    rw [← hidx z (hcrit z hz)]
    exact ⟨(div_le_iff₀ hN').1 hzt.1, (le_div_iff₀ hN').1 hzt.2⟩
  by_cases hp : ∃ z ∈ P, idx z = j
  swap
  · refine .still (hS.part hab hsub hQ) fun z hz => hp ?_
    have hs := snd_mem_Ioo_of_isCriticalPoint hz
    have h' := (isCriticalPoint_part_iff hQ hab hs).1 hz
    exact ⟨_, hcrit _ h', hcell _ h' (IsPart.mem_Icc_of_mem_Icc hab.le (Ioo_subset_Icc_self hs))⟩
  obtain ⟨z, hzP, rfl⟩ := hp
  set a : ℝ := (idx z : ℝ) / N with ha
  set h : ℝ := 1 / (N : ℝ) with hh
  have hb : ((idx z : ℝ) + 1) / N = a + h := add_div _ _ _
  rw [hb] at hQ hcell hsub
  have htime : z.2 = a + 2 / 3 * h := by
    rw [ha, hh]
    field_simp
    linear_combination 3 * hidx z hzP
  have hzE := (hP z).1 hzP
  have hlift : z.1 = !₂[(planeProj z.1).1, (planeProj z.1).2, z₀] := by
    have h2 := hE.height z.2 hzE.1.2 z.1 (interior_subset (hE.critical z hzE).1) hzE.1.1
    ext i
    fin_cases i <;> simp [planeProj, h2]
  have hone : (!₂[(planeProj z.1).1, (planeProj z.1).2, z₀], a + 2 / 3 * h) = z :=
    Prod.ext hlift.symm htime.symm
  obtain ⟨hdisc, σ, σ', hσ, hmf⟩ := hform z hzP
  have hN4' : 4 / (N : ℝ) = 4 * h := by rw [hh]; ring
  have hN8 : 8 / (N : ℝ) = 8 * h := by rw [hh]; ring
  have hh0 : 0 < h := by positivity
  refine hS.isStaged_cell hV X.draws.2.1 (E := E) hh0 hsub hr hdisc (by linarith) hw01 hw1 hw0 hΛ
    ?_ hwΛ (fun u hu x => ?_) hσ (htime ▸ hmf) (by linarith : h ≤ δ) (fun y hy hyt => ?_)
    (hone.symm ▸ hnd z hzP) hQ
  · refine lt_of_le_of_lt ?_ hN4
    rw [show 2 * Λ / (N : ℝ) = 2 * h * Λ by rw [hh]; ring]
    exact mul_le_mul_of_nonneg_right (by linarith) hΛ
  · set τ := a + u * h with hτdef
    have hτN : τ * N - idx z = u := by rw [hτdef, ha, hh]; field_simp; ring
    have hτI : τ ∈ Icc (0 : ℝ) 1 := hsub ⟨le_add_of_nonneg_right (mul_nonneg hu.1 hh0.le),
      by linarith [mul_le_of_le_one_left hh0.le hu.2]⟩
    have hτz : |τ - z.2| ≤ h := by
      rw [htime, hτdef, abs_le]
      constructor <;> nlinarith [hu.1, hu.2]
    obtain ⟨h₁, h₂⟩ := abs_le.1 hτz
    have hrest : ∀ y ∈ P, y ≠ z → tent N (idx y) τ = 0 := fun y hy hyz =>
      tent_eq_zero_of_far hN (hidx y hy) (by
        have h3 : 3 / (N : ℝ) = 3 * h := by rw [hh]; ring
        linarith [hsep y hy z hzP hyz, abs_sub_le y.2 τ z.2, abs_sub_comm y.2 τ])
    have hgl : gridLevel N P idx w x τ =
        a + w (distSq (planeProj z.1) x) * (h * gridStep u) := by
      rw [gridLevel, Finset.sum_eq_single_of_mem z hzP fun y hy hyz => by
          rw [hrest y hy hyz, mul_zero],
        stair_of_cell hjN (by rw [hτN]; exact hu), tent_of_first (by rw [hτN]; exact hu.2), hτN,
        ha, hh]
      ring
    rw [(hlev τ hτI x).2, hΦ1 τ ⟨by linarith [(hηp z hzP).1], by linarith [(hηp z hzP).2]⟩,
      one_mul, add_sub_cancel, hgl]
  · have hyP := hcrit y hy
    have e : y.2 = z.2 := mul_right_cancel₀ hN'.ne'
      (((hidx y hyP).trans (by rw [hcell y hy hyt])).trans (hidx z hzP).symm)
    rw [hone]
    exact hE.eq_of_time y z ((hP y).1 hyP) hzE e

/-- A weight that is one in half the radius and nought from the root of half its square on. -/
private theorem exists_weight {r : ℝ} (hr : 0 < r) :
    ∃ (w : ℝ → ℝ) (Λ : ℝ), ContDiff ℝ ∞ w ∧ 0 ≤ Λ ∧ (∀ a, w a ∈ Icc (0 : ℝ) 1) ∧
      (∀ a, 0 ≤ a → a ≤ r ^ 2 / 4 → w a = 1) ∧ (∀ a, r ^ 2 / 2 ≤ a → w a = 0) ∧
      ∀ a b, |w a - w b| ≤ Λ * |a - b| := by
  let β : ContDiffBump (0 : ℝ) :=
    ⟨r ^ 2 / 4, r ^ 2 / 2, by positivity, by linarith [pow_pos hr 2]⟩
  obtain ⟨C, hC⟩ := (β.contDiff : ContDiff ℝ 1 β).lipschitzWith_of_hasCompactSupport
    β.hasCompactSupport one_ne_zero
  refine ⟨β, C, β.contDiff, C.coe_nonneg, fun a => ⟨β.nonneg, β.le_one⟩,
    fun a ha ha' => β.one_of_mem_closedBall ?_, fun a ha => β.zero_of_le_dist ?_,
    fun a b => by simpa [Real.dist_eq] using hC.dist_le_mul a b⟩
  · simpa [Real.dist_eq, abs_of_nonneg ha] using ha'
  · simpa [Real.dist_eq] using ha.trans (le_abs_self a)

/-- A cutoff of times, one away from the ends and nought near them. -/
private theorem exists_timeCutoff {η : ℝ} (hη : 0 < η) :
    ∃ Φ : ℝ → ℝ, ContDiff ℝ ∞ Φ ∧ (∀ τ, Φ τ ∈ Icc (0 : ℝ) 1) ∧
      (∀ τ ∈ Icc (η / 2) (1 - η / 2), Φ τ = 1) ∧
      ∀ τ ∉ Ioo (η / 4) (1 - η / 4), Φ τ = 0 := by
  refine ⟨fun τ => Real.smoothTransition ((τ - η / 4) / (η / 4)) *
      Real.smoothTransition ((1 - η / 4 - τ) / (η / 4)),
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)),
    fun τ => ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
      mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.le_one _)⟩, fun τ hτ => ?_, fun τ hτ => ?_⟩
  · beta_reduce
    rw [Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith [hτ.1])),
      Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith [hτ.2])),
      one_mul]
  · beta_reduce
    rcases not_and_or.1 hτ with h | h <;> rw [not_lt] at h
    · rw [Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), zero_mul]
    · rw [Real.smoothTransition.zero_of_nonpos (x := (1 - η / 4 - τ) / (η / 4))
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), mul_zero]

/-- **A flat cobordism in Morse position is isotopic to a stack of stages**, by moves that keep the
rim of its shadow. -/
theorem IsFlatMorse.exists_staged (hV : IsCompact V) (hE : IsFlatMorse E V z₀) :
    ∃ S : Knot.LinkCobordism X.link Y.link, E.IsotopicB S ∧ IsStaged V z₀ S ∧
      IsFlatOver S V z₀ ∧ ∀ Z : Set (ℝ × ℝ), Disjoint Z (interior V) →
        Z ∩ V ⊆ closure (planeProj '' X.link.carrier \ V) → ∃ f g,
          IsRelHomeomorph (pieceRim Z) (flatShadow S V) (flatShadow E V) f g := by
  obtain ⟨S₀, r, δ, k₀, hiso₀, hS₀, hr, hδ, ⟨Ψ, hΨfix, hΨ⟩, hsep, hnormal⟩ := hE.exists_normalForm
  set P := hS₀.finite_critical.toFinset
  have hP : ∀ p, p ∈ P ↔ S₀.toSlab.IsCriticalPoint p := fun p => by simp [P]
  -- the ends rest
  obtain ⟨ε₀, hε₀, hbot⟩ := S₀.exists_isCollarOn_bottom
  obtain ⟨ε₁, hε₁, htop⟩ := S₀.exists_isCollarOn_top
  set η := min δ (min ε₀ ε₁) with hηdef
  have hη : 0 < η := lt_min hδ (lt_min hε₀ hε₁)
  have hηδ : η ≤ δ := min_le_left _ _
  have hηp : ∀ p ∈ P, p.2 ∈ Icc η (1 - η) := fun p hp => by
    have h := (hnormal p ((hP p).1 hp)).1
    obtain ⟨h₀, -⟩ := h (left_mem_Icc.2 (by linarith))
    obtain ⟨-, h₁⟩ := h (right_mem_Icc.2 (by linarith))
    exact ⟨by linarith, by linarith⟩
  obtain ⟨w, Λ, hw, hΛ, hw01, hw1, hw0, hwΛ⟩ := exists_weight hr
  obtain ⟨Φ, hΦ, hΦ01, hΦ1, hΦ0⟩ := exists_timeCutoff hη
  obtain ⟨N₀, hret⟩ := hS₀.exists_gridRetimed hr hδ hη hΦ hΦ01 hΦ0 hw hw01 hw1 hP
    fun p hp q hq => hsep p q ((hP p).1 hp) ((hP q).1 hq)
  -- the grid
  obtain ⟨b, hb⟩ := exists_nat_gt
    ((P.card + 4) * (8 / η) + 4 / δ + 8 / r ^ 2 + 2 * Λ + N₀)
  set k := k₀ + 2 * b
  set N := 2 ^ k with hNdef
  have hbN : b ≤ N := le_trans (by omega) Nat.lt_two_pow_self.le
  have hNR : (P.card + 4) * (8 / η) + 4 / δ + 8 / r ^ 2 + 2 * Λ + (N₀ : ℝ) < N :=
    hb.trans_le (Nat.cast_le.2 hbN)
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.two_pow_pos k)
  have h₁ : (0 : ℝ) ≤ (P.card + 4) * (8 / η) := by positivity
  have h₂ : (0 : ℝ) ≤ 4 / δ := by positivity
  have h₃ : (0 : ℝ) ≤ 8 / r ^ 2 := by positivity
  have h₄ : (0 : ℝ) ≤ N₀ := Nat.cast_nonneg _
  have hNη : (P.card + 4 : ℝ) / N ≤ η / 8 := by
    rw [div_le_iff₀ hN']
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left
      (show (P.card + 4 : ℝ) * (8 / η) ≤ N by linarith) (by positivity : 0 ≤ η / 8))
    field_simp
  have hN1 : 1 / (N : ℝ) ≤ η / 8 :=
    (div_le_div_of_nonneg_right (by linarith [(P.card.cast_nonneg : (0 : ℝ) ≤ P.card)])
      hN'.le).trans hNη
  have hN2 : 4 / (N : ℝ) ≤ δ := (div_le_iff₀' hN').2 ((div_le_iff₀ hδ).1 (by linarith))
  have hN3 : 8 / (N : ℝ) ≤ r ^ 2 :=
    (div_le_iff₀' hN').2 ((div_le_iff₀ (pow_pos hr 2)).1 (by linarith))
  have hN4 : 2 * Λ / (N : ℝ) < 1 := (div_lt_one hN').2 (by linarith)
  have hN0 : N₀ ≤ N := by exact_mod_cast (show (N₀ : ℝ) ≤ N by linarith)
  choose! idx hidx using fun p (hp : p ∈ P) => exists_index (hnormal p ((hP p).1 hp)).2.1 b
  obtain ⟨S, hiso, hS, hlev, hcrit, hnd, hshadow⟩ := hret N hN0 idx hidx
  have hcrit' : ∀ p, S.toSlab.IsCriticalPoint p → p ∈ P := fun p hp => (hP p).2 (hcrit p hp)
  have hcast : ((2 : ℝ) ^ k) = (N : ℝ) := by rw [hNdef]; push_cast; rfl
  obtain ⟨S', hiso', hstaged, hcar⟩ := exists_isStaged_of_cells (V := V) (z₀ := z₀) k S
    (fun j hj hjk => by
      rw [hcast]
      exact exists_seam hV.isClosed hS hlev hcrit' hidx hΦ01 hΦ1
        (fun τ hτ => (hbot τ (hτ.trans_le ((min_le_right _ _).trans (min_le_left _ _)))).1)
        (fun τ hτ => (htop τ (show 1 - ε₁ < τ by
          linarith [(min_le_right δ (min ε₀ ε₁)).trans (min_le_right ε₀ ε₁)])).1)
        hw01 hNη hj hjk)
    fun j hj _ _ A B Q hQ => by
      rw [hcast] at hQ
      exact isStaged_gridCell hV.isClosed hS₀ hS hlev hP hcrit' hnd hidx hΦ1 hηp
        (fun p hp q hq => hsep p q ((hP p).1 hp) ((hP q).1 hq)) hr
        (fun p hp => (hnormal p ((hP p).1 hp)).2.2) hw01 hw1 hw0 hΛ hwΛ hN1 hN2 hN3 hN4 hj hQ
  refine ⟨S', (hiso₀.comp hiso).comp hiso', hstaged,
    ⟨fun t ht x hx => (hcar t ht x).trans (hS.rest t ht x hx),
      fun t ht x hx h => hS.height t ht x hx ((hcar t ht x).1 h)⟩, fun Z hZ hZV => ?_⟩
  have hsh : flatShadow S' V = flatShadow S V := Set.ext fun x => and_congr_right fun hx =>
    and_congr_right fun _ => exists_congr fun y => and_congr_right fun _ => hcar x.2 hx y
  obtain ⟨f, g, hfg⟩ := hshadow Z hZV
  have hfix : ∀ x ∈ pieceRim Z, Ψ x = x := fun x hx => hΨfix x fun hm => by
    rcases hx with hx | hx | hx
    exacts [disjoint_left.1 hZ hx hm.1, hm.2.1.ne' hx, hm.2.2.ne hx]
  refine hsh.symm ▸ ⟨_, _, hfg.trans (f' := Ψ.symm) (g' := Ψ) ⟨Ψ.symm.continuous.continuousOn,
    Ψ.continuous.continuousOn, fun x hx => ?_, fun x hx => hΨ ▸ mem_image_of_mem _ hx,
    fun x _ => Ψ.apply_symm_apply x, fun x _ => Ψ.symm_apply_apply x,
    fun x hx => Ψ.symm_apply_eq.2 (hfix x hx.2).symm, fun x hx => hfix x hx.2⟩⟩
  obtain ⟨y, hy, rfl⟩ := hΨ.symm ▸ hx
  rw [Ψ.symm_apply_apply]
  exact hy

end FloerLinks.EventValues

end
