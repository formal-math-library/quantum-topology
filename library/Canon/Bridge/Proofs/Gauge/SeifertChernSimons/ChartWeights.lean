import Canon.Bridge.Proofs.Gauge.SeifertChernSimons.BlocksForm
import Canon.Bridge.Proofs.Gauge.SeifertChernSimons.CircleWeight

/-!
# Weights on the charts of Seifert blocks

Weights on the pants, one outside the ends, and on the shells, one on the radii from `1/4` to
`1/2`, each split by the circle weights.  Pants weights vanish on shell points of radius at most
`1/2` and shell weights on pants points off the ends.

## Main results

* `Gauge.exists_pantsWeight`, `Gauge.exists_shellWeight`.
-/

noncomputable section

open Set Filter Function Manifold3 Manifold3.SeifertBlocks
open scoped Manifold ContDiff Topology

namespace Gauge

/-- One on the pants off the ends, zero near the ends. -/
def pantsCutoff (z : ℂ) : ℝ :=
  max 0 (min 1 (20 * ‖z + 2‖ - 19)) * max 0 (min 1 (20 * ‖z - 2‖ - 19)) *
    max 0 (min 1 (8 - ‖z‖))

/-- One on the radii from `1/4` to `1/2`. -/
def shellCutoff (r : ℝ) : ℝ := max 0 (min 1 (min (8 * r - 1) (3 - 4 * r)))

/-- Where the pants weights live. -/
def pantsZone : Set ℂ := {z | 19 / 20 ≤ ‖z + 2‖ ∧ 19 / 20 ≤ ‖z - 2‖ ∧ ‖z‖ ≤ 8}

theorem continuous_pantsCutoff : Continuous pantsCutoff := by
  unfold pantsCutoff
  fun_prop

theorem continuous_shellCutoff : Continuous shellCutoff := by
  unfold shellCutoff
  fun_prop

theorem pantsCutoff_eq_one {z : ℂ} (h : ∀ i, z ∉ pantsEnd i) : pantsCutoff z = 1 := by
  have h0 : ‖z‖ ≤ 6 := not_lt.1 (h 0)
  have h1 : 1 ≤ ‖z + 2‖ := not_lt.1 (h 1)
  have h2 : 1 ≤ ‖z - 2‖ := not_lt.1 (h 2)
  simp [pantsCutoff, min_eq_left (show 1 ≤ 20 * ‖z + 2‖ - 19 by linarith),
    min_eq_left (show 1 ≤ 20 * ‖z - 2‖ - 19 by linarith),
    min_eq_left (show 1 ≤ 8 - ‖z‖ by linarith)]

theorem mem_pantsZone_of_ne_zero {z : ℂ} (h : pantsCutoff z ≠ 0) : z ∈ pantsZone := by
  simp only [pantsCutoff, mul_ne_zero_iff] at h
  have key : ∀ x : ℝ, max 0 (min 1 x) ≠ 0 → 0 < x := fun x hx => by
    by_contra hn
    exact hx (max_eq_left ((min_le_right _ _).trans (not_lt.1 hn)))
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  exact ⟨by linarith [key _ h1], by linarith [key _ h2], by linarith [key _ h3]⟩

theorem shellCutoff_eq_one {r : ℝ} (h : r ∈ Icc (1 / 4 : ℝ) (1 / 2)) : shellCutoff r = 1 := by
  rw [shellCutoff, min_eq_left (le_min (by linarith [h.1]) (by linarith [h.2])),
    max_eq_right zero_le_one]

theorem mem_of_shellCutoff_ne_zero {r : ℝ} (h : shellCutoff r ≠ 0) :
    r ∈ Icc (1 / 8 : ℝ) (3 / 4) := by
  by_contra hn
  refine h (max_eq_left ((min_le_right _ _).trans ?_))
  rw [mem_Icc, not_and_or, not_le, not_le] at hn
  rcases hn with hn | hn
  · exact (min_le_left _ _).trans (by linarith)
  · exact (min_le_right _ _).trans (by linarith)

theorem notMem_endRegion_of_mem_pantsZone {z : ℂ} (h : z ∈ pantsZone) (i : Fin 3) :
    z ∉ endRegion i := by
  obtain ⟨h1, h2, h3⟩ := h
  have := norm_add_le z (2 : ℂ)
  norm_num at this
  fin_cases i <;> simp [endRegion] <;> linarith

theorem mem_domain_of_mem_pantsZone {t : Fin 3 → ℝ} (h : planeProj t ∈ pantsZone) :
    (blockChart (3 / 16) (3 / 8) t).2 ∈ domain := by
  obtain ⟨h1, h2, h3⟩ := h
  set z := planeProj t
  refine ⟨?_, ?_⟩
  · rw [Metric.mem_ball, dist_zero_right]
    have := norm_add_le ((3 / 16 : ℝ) • z) (3 / 8 : ℂ)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (show (0 : ℝ) < 3 / 16 by norm_num),
      show ‖(3 / 8 : ℂ)‖ = 3 / 8 by norm_num] at this
    show ‖(3 / 16 : ℝ) • z + 3 / 8‖ < 4
    linarith
  · intro hz
    simp only [blockChart, mem_insert_iff, mem_singleton_iff] at hz
    rcases hz with hz | hz
    · have : z + 2 = 0 := by
        rw [Complex.real_smul] at hz
        push_cast at hz
        linear_combination (16 / 3 : ℂ) * hz
      simp [this] at h1
      linarith
    · have : z - 2 = 0 := by
        rw [Complex.real_smul] at hz
        push_cast at hz
        linear_combination (16 / 3 : ℂ) * hz
      simp [this] at h2
      linarith

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : Canon.ManifoldOrientation (𝓡 3) N} {α β a b : Fin 3 → ℤ}
  (B : SeifertBlocks (Manifold.Orientation.ofOther o) α β a b)

theorem mem_pantsDomain_of_mem_pantsZone {t : Fin 3 → ℝ} (h : planeProj t ∈ pantsZone) :
    t ∈ pantsDomain B := by
  refine ⟨mem_domain_of_mem_pantsZone h, fun hK => ?_⟩
  obtain ⟨i, s, hs, hst⟩ := mem_iUnion.1 hK
  rcases eq_or_ne (planeProj s) 0 with h0 | h0
  · refine B.torus_zero_ne i (2 * Real.pi * s 2) (blockChart (3 / 16) (3 / 8) t).1 _
      (mem_domain_of_mem_pantsZone h) ?_
    rw [coreChart, blockChart, h0, smul_zero, add_zero] at hst
    exact hst
  · obtain ⟨p, hp, hps⟩ := exists_polarChart_eq h0
    have hp2 : p 0 < 2 := by
      have : ‖planeProj s‖ ≤ 1 / 2 := hs
      rw [← hps, norm_planeProj_polarChart, abs_of_pos hp] at this
      linarith
    have e : shellChart B i p = pantsChart B t := by rw [shellChart, hps]; exact hst
    obtain ⟨n, hn⟩ := (pantsChart_eq_iff B (mem_domain_of_mem_pantsZone h)
      (shellTransition_mem_domain i p)).1 (e.symm.trans (shellChart_eq B i hp))
    refine notMem_endRegion_of_mem_pantsZone h i ?_
    rw [hn, map_add, show planeProj (Pi.single 2 (n : ℝ)) = 0 by simp [planeProj], add_zero]
    exact shellTransition_mem_end i hp hp2

/-- The weights on the pants. -/
theorem exists_pantsWeight [T2Space N] (j : Fin 2) :
    ∃ ρ : C(N, ℝ), (∀ t ∈ pantsDomain B,
        ρ (pantsChart B t) = pantsCutoff (planeProj t) * circleWeight j (t 2)) ∧
      tsupport ρ ⊆ pantsChart B '' (pantsDomain B ∩ strip 2 j) ∧
      ∀ x, ρ x ≠ 0 → ∀ i, ∀ p ∈ shellDomain, shellChart B i p ≠ x := by
  set K : Set (Fin 3 → ℝ) :=
    {t | planeProj t ∈ pantsZone ∧ t 2 ∈ Icc (stripStart j + 1 / 6) (stripStart j + 5 / 6)}
  have hclosed : IsClosed pantsZone :=
    (isClosed_le continuous_const (continuous_id.add continuous_const).norm).inter
      ((isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
        (isClosed_le continuous_norm continuous_const))
  have hK : IsCompact K := by
    refine Metric.isCompact_of_isClosed_isBounded ((hclosed.preimage planeProj.continuous).inter
      (isClosed_Icc.preimage (continuous_apply 2)))
      ((Metric.isBounded_closedBall (x := (0 : Fin 3 → ℝ)) (r := 8)).subset fun t ht => ?_)
    obtain ⟨⟨-, -, hz⟩, h2, h3⟩ := ht
    have hr := (Complex.abs_re_le_norm _).trans hz
    have hi := (Complex.abs_im_le_norm _).trans hz
    have hs : stripStart j ∈ Icc (0 : ℝ) (1 / 2) := by
      fin_cases j <;> norm_num [stripStart]
    simp [planeProj] at hr hi
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by norm_num)]
    intro l
    fin_cases l <;> simp [Real.norm_eq_abs, abs_le] at hr hi ⊢ <;>
      constructor <;> linarith [hs.1, hs.2]
  have hKW : K ⊆ pantsDomain B ∩ strip 2 j := fun t ht =>
    ⟨mem_pantsDomain_of_mem_pantsZone B ht.1,
      by linarith [ht.2.1], by linarith [ht.2.2]⟩
  obtain ⟨ρ, hρ, hsupp, hne⟩ := exists_weight (I := 𝓡 3) (g := pantsChart B)
    (isOpen_pantsDomain B) (fun t ht => (contMDiffAt_pantsChart B ht.1).contMDiffWithinAt)
    (fun t ht => (positive_pantsChart B ht.1).2) hK (hKW.trans inter_subset_left)
    (F := fun t => pantsCutoff (planeProj t) * circleWeight j (t 2))
    (((continuous_pantsCutoff.comp planeProj.continuous).mul
      ((continuous_circleWeight j).comp (continuous_apply 2))).continuousOn)
    (fun s hs t ht he => by
      obtain ⟨n, rfl⟩ := (pantsChart_eq_iff B hs.1 ht.1).1 he
      simp [planeProj, circleWeight_add_int])
    (fun t ht hne => by
      obtain ⟨hc, hw⟩ := mul_ne_zero_iff.1 hne
      obtain ⟨n, hn⟩ := exists_add_mem_of_circleWeight_ne_zero hw
      have hz : planeProj (t + Pi.single 2 (n : ℝ)) ∈ pantsZone := by
        simpa [planeProj] using mem_pantsZone_of_ne_zero hc
      refine ⟨_, ⟨hz, by simpa using hn⟩, ?_⟩
      exact (pantsChart_eq_iff B (mem_domain_of_mem_pantsZone hz) ht.1).2 ⟨n, rfl⟩)
  refine ⟨ρ, hρ, hsupp.trans (image_mono hKW), fun x hx i p hp he => ?_⟩
  obtain ⟨t, ht, rfl, -⟩ := hne x hx
  exact notMem_endRegion_of_mem_pantsZone ht.1 i
    (pants_shell_meet B (hKW ht).1 hp he.symm).2.1

/-- The weights on the shells. -/
theorem exists_shellWeight [T2Space N] (i : Fin 3) (j j' : Fin 2) :
    ∃ ρ : C(N, ℝ), (∀ p ∈ shellDomain, ρ (shellChart B i p) =
        shellCutoff (p 0) * (circleWeight j (p 1) * circleWeight j' (p 2))) ∧
      tsupport ρ ⊆ shellChart B i '' (shellDomain ∩ (strip 1 j ∩ strip 2 j')) ∧
      (∀ x, ρ x ≠ 0 → ∀ i', ∀ p ∈ shellDomain, shellChart B i' p = x → i' = i) ∧
      ∀ x, ρ x ≠ 0 → ∀ t ∈ pantsDomain B, pantsChart B t = x →
        planeProj t ∈ endRegion i := by
  set K : Set (Fin 3 → ℝ) := Set.univ.pi ![Icc (1 / 8 : ℝ) (3 / 4),
    Icc (stripStart j + 1 / 6) (stripStart j + 5 / 6),
    Icc (stripStart j' + 1 / 6) (stripStart j' + 5 / 6)]
  have hK : IsCompact K := isCompact_univ_pi fun l => by fin_cases l <;> exact isCompact_Icc
  have hKmem : ∀ p, p ∈ K ↔ p 0 ∈ Icc (1 / 8 : ℝ) (3 / 4) ∧
      p 1 ∈ Icc (stripStart j + 1 / 6) (stripStart j + 5 / 6) ∧
      p 2 ∈ Icc (stripStart j' + 1 / 6) (stripStart j' + 5 / 6) := fun p => by
    simp [K, Fin.forall_fin_succ]
  have hKW : K ⊆ shellDomain ∩ (strip 1 j ∩ strip 2 j') := fun p hp => by
    obtain ⟨h0, h1, h2⟩ := (hKmem p).1 hp
    exact ⟨⟨by linarith [h0.1], by linarith [h0.2]⟩,
      ⟨by linarith [h1.1], by linarith [h1.2]⟩, by linarith [h2.1], by linarith [h2.2]⟩
  obtain ⟨ρ, hρ, hsupp, hne⟩ := exists_weight (I := 𝓡 3) (g := shellChart B i)
    isOpen_shellDomain (contMDiff_shellChart B i).contMDiffOn
    (fun p hp => (positive_shellChart B i hp.1).2) hK (hKW.trans inter_subset_left)
    (F := fun p => shellCutoff (p 0) * (circleWeight j (p 1) * circleWeight j' (p 2)))
    (((continuous_shellCutoff.comp (continuous_apply 0)).mul
      (((continuous_circleWeight j).comp (continuous_apply 1)).mul
        ((continuous_circleWeight j').comp (continuous_apply 2)))).continuousOn)
    (fun p hp q hq he => by
      obtain ⟨-, n₁, n₂, rfl⟩ := (shellChart_eq_iff B hp.1 hq.1).1 he
      simp [circleWeight_add_int])
    (fun p hp hne => by
      obtain ⟨hc, hw⟩ := mul_ne_zero_iff.1 hne
      obtain ⟨hw1, hw2⟩ := mul_ne_zero_iff.1 hw
      obtain ⟨n₁, h₁⟩ := exists_add_mem_of_circleWeight_ne_zero hw1
      obtain ⟨n₂, h₂⟩ := exists_add_mem_of_circleWeight_ne_zero hw2
      refine ⟨p + Pi.single 1 (n₁ : ℝ) + Pi.single 2 (n₂ : ℝ), (hKmem _).2 ⟨?_, ?_, ?_⟩,
        (shellChart_eq_iff B ?_ hp.1).2 ⟨rfl, n₁, n₂, rfl⟩⟩
      · simpa using mem_of_shellCutoff_ne_zero hc
      · simpa using h₁
      · simpa using h₂
      · simpa using hp.1)
  refine ⟨ρ, hρ, hsupp.trans (image_mono hKW), fun x hx i' p hp he => ?_,
    fun x hx t ht he => ?_⟩
  · obtain ⟨q, hq, rfl, -⟩ := hne x hx
    exact ((shellChart_eq_iff B hp.1 (hKW hq).1.1).1 he).1
  · obtain ⟨q, hq, rfl, -⟩ := hne x hx
    exact (pants_shell_meet B ht (hKW hq).1 he).2.1

end Gauge

end
