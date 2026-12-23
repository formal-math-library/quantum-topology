/-
Braids with tails.
-/
import Canon.Lasagna.SphereProduct.Proofs.Shapes.Cup.Layer

/-!
# Braids with tails

Paths of the strands that keep off the window make, with the two tails, a braid of the cable with
a further pair.  The tails retract along the arc to constant paths within the window, so the class
of this braid is that of the paths with the new strands standing still.

## Main results

* `Lasagna.Cup.exists_window`: a window off a closed set that misses the arc.
* `Lasagna.Cup.mk_extendPaths_eq`: braids with tails and braids with still new strands have equal
  classes.
-/

open scoped Manifold ContDiff Topology
open Metric Set

noncomputable section

namespace Lasagna.Cup

variable {m : ℕ} {k : (Fin m → ℕ) × (Fin m → ℕ)} (P : Strand k)

/-- A closed set that misses the arc misses a window around it. -/
theorem exists_window {G : Set ℂ} (hG : IsClosed G)
    (h : ∀ t ∈ Icc (0 : ℝ) Real.pi, strandPoint P t ∉ G) {β : ℝ} (hβ : 0 < β) :
    ∃ δ > 0, δ ≤ β / 4 ∧ ∀ z ∈ window P δ, z ∉ G := by
  obtain ⟨ε, hε, hsub⟩ := isCompact_Icc.exists_cthickening_subset_open
    (hG.isOpen_compl.preimage (contDiff_point.continuous : Continuous (strandPoint P))) h
  refine ⟨min (ε / 2) (β / 4), lt_min (by linarith) (by linarith), min_le_right _ _, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  have h2 := min_le_left (ε / 2) (β / 4)
  refine hsub (mem_cthickening_of_dist_le t (max 0 (min t Real.pi)) ε _
    ⟨le_max_left _ _, max_le Real.pi_pos.le (min_le_right _ _)⟩ ?_)
  rw [Real.dist_eq, abs_le]
  rcases max_cases (0 : ℝ) (min t Real.pi) with ⟨e, h'⟩ | ⟨e, h'⟩ <;>
    rcases min_cases t Real.pi with ⟨e', h''⟩ | ⟨e', h''⟩ <;>
    constructor <;> linarith [ht.1, ht.2, Real.pi_pos]

/-- The tail at the stage `τ` of its retraction along the arc. -/
def tailAt (δ τ a c ρ : ℝ) : ℂ :=
  strandPoint P (c + τ * excursion δ (6 * Real.pi * (ρ - 1 / 2) / a))

theorem tailAt_one (δ : ℝ) : tailAt P δ 1 = tail P δ := by
  funext a c ρ
  rw [tailAt, one_mul, tail]

theorem tailAt_zero (δ a c ρ : ℝ) : tailAt P δ 0 a c ρ = strandPoint P c := by
  rw [tailAt, zero_mul, add_zero]

theorem contDiff_tailAt (δ τ a c : ℝ) : ContDiff ℝ ∞ (tailAt P δ τ a c) :=
  contDiff_point.comp (contDiff_const.add (contDiff_const.mul ((contDiff_excursion δ).comp
    ((contDiff_const.mul (contDiff_id.sub contDiff_const)).div_const a))))

variable {δ : ℝ} (hδ : 0 < δ)

include hδ in
/-- The retracted tails stay in the window and apart. -/
theorem mem_strandConfigurations_extendPaths (hδ' : δ ≤ 1 / 64) {β : ℝ} {w : Strand k → ℝ → ℂ}
    {r τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (hw : (fun a => w a r) ∈ strandConfigurations k)
    (hoff : ∀ a, a.1 = P.1 → w a r ∉ window P δ) :
    (fun b => extendPaths P w (tailAt P δ τ (startSlope β) 0) (tailAt P δ τ 1 Real.pi) b r) ∈
      strandConfigurations (addPair k P.1) := by
  have hπ := Real.pi_gt_three
  obtain ⟨s0, s1, s2⟩ := extendPaths_spec P w (tailAt P δ τ (startSlope β) 0)
    (tailAt P δ τ 1 Real.pi)
  have hang : ∀ a, τ * excursion δ (6 * Real.pi * (r - 1 / 2) / a) ∈ Icc (-(2 * δ)) (2 * δ) :=
    fun a => by
      obtain ⟨⟨g1, g2⟩, -, -⟩ := excursion_mem hδ (6 * Real.pi * (r - 1 / 2) / a)
      constructor <;> nlinarith [hτ.1, hτ.2]
  have hwin : ∀ b, b = startEnd P ∨ b = lastEnd P →
      extendPaths P w (tailAt P δ τ (startSlope β) 0) (tailAt P δ τ 1 Real.pi) b r ∈
        window P δ := by
    rintro b (rfl | rfl)
    · rw [s1]
      exact ⟨_, ⟨by linarith [(hang (startSlope β)).1], by linarith [(hang (startSlope β)).2]⟩,
        rfl⟩
    · rw [s2]
      exact ⟨_, ⟨by linarith [(hang 1).1], by linarith [(hang 1).2]⟩, rfl⟩
  have hapart : tailAt P δ τ (startSlope β) 0 r ≠ tailAt P δ τ 1 Real.pi r := fun e => by
    have := point_injective (startRadius_mem P) (endRadius_mem P) P.direction_eq
      (s := 0 + τ * excursion δ (6 * Real.pi * (r - 1 / 2) / startSlope β))
      (t := Real.pi + τ * excursion δ (6 * Real.pi * (r - 1 / 2) / 1))
      ⟨by linarith [(hang (startSlope β)).1], by linarith [(hang (startSlope β)).2]⟩
      ⟨by linarith [(hang 1).1], by linarith [(hang 1).2]⟩ e
    linarith [(hang (startSlope β)).2, (hang 1).1]
  refine ⟨fun b => ?_, fun b b' hb e => ?_⟩
  · beta_reduce
    rcases Strand.old_or_new k P.1 b with ⟨a, rfl⟩ | h
    · rw [s0]
      exact hw.1 a
    · obtain ⟨t, -, e⟩ := hwin b ((ends_new P b).2 h)
      rw [← e, strandPoint, norm_point P.direction_eq,
        abs_of_pos (modulus_pos (startRadius_mem P) (endRadius_mem P) t)]
      have hm := (modulus_mem (startRadius_mem P) (endRadius_mem P) t).2
      have := max_lt (startRadius_mem P).2 (endRadius_mem P).2
      unfold margin at hm
      linarith
  · beta_reduce at e
    rcases Strand.old_or_new k P.1 b with ⟨a, rfl⟩ | h <;>
      rcases Strand.old_or_new k P.1 b' with ⟨a', rfl⟩ | h'
    · simp only [s0] at e
      exact congrArg _ (hw.2 a a' (by simpa using hb) e)
    · have hmem := hwin b' ((ends_new P b').2 h')
      simp only [s0] at e
      rw [← e] at hmem
      refine absurd hmem (hoff a ?_)
      rcases h' with rfl | rfl <;> simpa using hb
    · have hmem := hwin b ((ends_new P b).2 h)
      simp only [s0] at e
      rw [e] at hmem
      refine absurd hmem (hoff a' ?_)
      rcases h with rfl | rfl <;> simpa using hb.symm
    · rcases (ends_new P b).2 h with rfl | rfl <;>
        rcases (ends_new P b').2 h' with rfl | rfl <;> simp only [s1, s2] at e
      exacts [rfl, absurd e hapart, absurd e.symm hapart, rfl]

variable {β : ℝ} (hβ : β ∈ Ioc (0 : ℝ) (1 / 16)) (hδβ : δ ≤ β / 4)

include hδ hβ hδβ in
/-- Paths off the window make a braid with the retracted tails. -/
theorem isBraidPath_extendPaths {w : Strand k → ℝ → ℂ} (h : IsBraidPath (1 : CablePerm k) w)
    (hoff : ∀ a, a.1 = P.1 → ∀ r ∈ Icc (1 / 2 : ℝ) 1, w a r ∉ window P δ) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) :
    IsBraidPath (1 : CablePerm (addPair k P.1))
      (extendPaths P w (tailAt P δ τ (startSlope β) 0) (tailAt P δ τ 1 Real.pi)) := by
  obtain ⟨e1, e2⟩ := strandPoint_ends P
  obtain ⟨s0, s1, s2⟩ := extendPaths_spec P w (tailAt P δ τ (startSlope β) 0)
    (tailAt P δ τ 1 Real.pi)
  refine isBraidPath_of_mem (fun b => ?_) (fun b => ?_) fun r hr =>
    mem_strandConfigurations_extendPaths P hδ (by linarith [hβ.2]) hτ
      (h.mem_strandConfigurations hr) fun a ha => hoff a ha r hr
  · rcases Strand.old_or_new k P.1 b with ⟨a, rfl⟩ | hb
    · rw [s0]
      exact h.1 a
    · rcases (ends_new P b).2 hb with rfl | rfl
      · rw [s1]
        exact contDiff_tailAt P _ _ _ _
      · rw [s2]
        exact contDiff_tailAt P _ _ _ _
  · rw [CablePerm.onStrands_one]
    rcases Strand.old_or_new k P.1 b with ⟨a, rfl⟩ | hb
    · rw [s0, (h.2.1 a).1, (h.2.1 a).2, CablePerm.onStrands_one, (Strand.old_spec k _ a).2.1]
      exact ⟨rfl, rfl⟩
    · rcases (ends_new P b).2 hb with rfl | rfl
      · obtain ⟨g0, g1⟩ := excursion_ends hδ hβ hδβ (.inl rfl)
        simp only [s1, tailAt, g0, g1, mul_zero, add_zero, e1, and_self]
      · obtain ⟨g0, g1⟩ := excursion_ends hδ hβ hδβ (.inr rfl)
        simp only [s2, tailAt, g0, g1, mul_zero, add_zero, e2, and_self]

include hδ hβ hδβ in
/-- **The tails retract**: the class is that of still new strands. -/
theorem mk_extendPaths_eq {w : Strand k → ℝ → ℂ} (h : IsBraidPath (1 : CablePerm k) w)
    (hoff : ∀ a, a.1 = P.1 → ∀ r ∈ Icc (1 / 2 : ℝ) 1, w a r ∉ window P δ) :
    Path.Homotopic.Quotient.mk (isBraidPath_extendPaths P hδ hβ hδβ h hoff (τ := 1)
        ⟨zero_le_one, le_rfl⟩).toPath =
      Path.Homotopic.Quotient.mk (isBraidPath_extendPaths P hδ hβ hδβ h hoff (τ := 0)
        ⟨le_rfl, zero_le_one⟩).toPath := by
  let W : ℝ → Strand (addPair k P.1) → ℝ → ℂ := fun τ =>
    extendPaths P w (tailAt P δ τ (startSlope β) 0) (tailAt P δ τ 1 Real.pi)
  have hW : ∀ τ ∈ Icc (0 : ℝ) 1, IsBraidPath (1 : CablePerm (addPair k P.1)) (W τ) :=
    fun τ hτ => isBraidPath_extendPaths P hδ hβ hδβ h hoff hτ
  have hmem : ∀ q : unitInterval × unitInterval,
      (fun b => W (1 - q.1) b ((1 + q.2) / 2)) ∈ strandConfigurations (addPair k P.1) := fun q =>
    (hW _ ⟨by linarith [q.1.2.2], by linarith [q.1.2.1]⟩).mem_strandConfigurations
      ⟨by linarith [q.2.2.1], by linarith [q.2.2.2]⟩
  have hc : Continuous fun q : unitInterval × unitInterval =>
      (fun b => W (1 - q.1) b ((1 + q.2) / 2)) := by
    refine continuous_pi fun b => ?_
    have hr : Continuous fun q : unitInterval × unitInterval => ((1 : ℝ) + q.2) / 2 :=
      (continuous_const.add (continuous_subtype_val.comp continuous_snd)).div_const 2
    rcases Strand.old_or_new k P.1 b with ⟨a, rfl⟩ | hb
    · simp only [W, (extendPaths_spec P w _ _).1]
      exact (h.1 a).continuous.comp hr
    · have ht : ∀ a c, Continuous fun q : unitInterval × unitInterval =>
          tailAt P δ (1 - q.1) a c ((1 + q.2) / 2) := fun a c =>
        (contDiff_point.continuous : Continuous (strandPoint P)).comp (continuous_const.add
          ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
            ((contDiff_excursion δ).continuous.comp
              ((continuous_const.mul (hr.sub continuous_const)).div_const a))))
      rcases (ends_new P b).2 hb with rfl | rfl
      · simp only [W, (extendPaths_spec P w _ _).2.1]
        exact ht _ _
      · simp only [W, (extendPaths_spec P w _ _).2.2]
        exact ht _ _
  refine Path.Homotopic.Quotient.eq.2 ⟨⟨⟨⟨fun q => ⟨_, hmem q⟩, hc.subtype_mk hmem⟩,
    fun u => ?_, fun u => ?_⟩, fun t u hu => ?_⟩⟩
  · exact Subtype.ext (funext fun b => by simp [W, IsBraidPath.toPath])
  · exact Subtype.ext (funext fun b => by simp [W, IsBraidPath.toPath])
  · refine Subtype.ext (funext fun b => ?_)
    have hw' := hW (1 - t) ⟨by linarith [t.2.2], by linarith [t.2.1]⟩
    have h1 := (hW 1 ⟨zero_le_one, le_rfl⟩).2.1 b
    rcases hu with rfl | rfl
    · show W (1 - t) b ((1 + (0 : ℝ)) / 2) = W 1 b ((1 + (0 : ℝ)) / 2)
      rw [add_zero, (hw'.2.1 b).1, h1.1]
    · show W (1 - t) b ((1 + (1 : ℝ)) / 2) = W 1 b ((1 + (1 : ℝ)) / 2)
      rw [show ((1 : ℝ) + 1) / 2 = 1 by norm_num, (hw'.2.1 b).2, h1.2]

end Lasagna.Cup

end
