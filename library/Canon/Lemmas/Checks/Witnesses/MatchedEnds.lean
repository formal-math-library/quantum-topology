/-
Tangles with matched ends and tangles with the standard ends.
-/
import Canon.Knot.BalancedTangle.Sanity

/-!
# Matched ends and standard ends

An `(n, n)` tangle in `D × I` is often required to have the boundary `P_n × ∂I` for a fixed set
`P_n` of `n` evenly spaced points of the real axis.  `Knot.BalancedTangle.HasMatchedEnds` asks for
such a set, but not for this one.  The two give the same tangles up to isotopy: a tangle with
matched ends is deformed to one with the standard ends through tangles with matched ends, so that
all of them can be closed up.

## Main results

* `Checks.MatchedEnds.hasMatchedEnds_of_standard`: the standard ends are matched.
* `Checks.MatchedEnds.exists_family_to_standard`: the deformation.
-/

open Set Metric
open scoped ContDiff

namespace Checks.MatchedEnds

open Knot BalancedTangle BalancedTangleSanity

variable {n c : ℕ}

/-- The boundary of the tangle is `P_n × ∂I`, where `P_n` consists of `n` evenly spaced points of
the real axis in the open disc. -/
def HasStandardEnds (T : BalancedTangle n c) : Prop :=
  ∀ z : ℂ, ∀ v : ℝ, v = 0 ∨ v = 1 → ((z, v) ∈ T.carrier ↔ z ∈ stdEnds n)

/-- The standard ends are matched. -/
theorem hasMatchedEnds_of_standard {T : BalancedTangle n c} (h : HasStandardEnds T) :
    T.HasMatchedEnds :=
  fun z => (h z 0 (.inl rfl)).trans (h z 1 (.inr rfl)).symm

/-- **Matched ends are standard ends up to isotopy.**  A tangle with matched ends is the first
member of a smooth family of tangles with matched ends whose last member has the standard ends. -/
theorem exists_family_to_standard (T : BalancedTangle n c) (hT : T.HasMatchedEnds) :
    ∃ F : ℝ → BalancedTangle n c, (∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => (F p.1).arc i p.2) ∧
      (∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ => (F p.1).circle j p.2) ∧ (F 0).carrier = T.carrier ∧
      (∀ s, (F s).HasMatchedEnds) ∧ HasStandardEnds (F 1) := by
  obtain ⟨θ, hθ, hord⟩ := exists_rotation_ordered (F := fun _ => T)
    (fun i => (T.arc_contDiff i).comp contDiff_snd) fun _ _ _ _ _ _ _ _ _ h => h
  have hsep : Separates θ T := separates_of_ordered (hord θ ⟨le_rfl, hθ⟩ 0 (by simp))
  obtain ⟨g, hg, hg', hgr, hgi⟩ := exists_level_fit T hsep (Or.inl rfl : (0 : ℝ) = 0 ∨ _)
  obtain ⟨B, hB, hmax⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_isMaxOn
    ⟨0, by norm_num⟩ hg.continuous.abs.continuousOn
  have hb1 : |g B| < 1 := hgr B hB
  have hσ : ∀ s, 4 * turnSize s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨by linarith [(turnSize_mem s).1], by linarith [(turnSize_mem s).2]⟩
  have hjoint := contDiff_standardise θ (1 - |g B|) hg hg
  let F : ℝ → BalancedTangle n c := fun s =>
    pushBy T (standardise θ (1 - |g B|) g g (4 * turnSize s))
      (hjoint.comp (contDiff_const.prodMk contDiff_id)) (fun _ => rfl)
      (standardise_injOn T (sub_pos.2 hb1) (hσ s) (fun t ht => moveRe_strictMono
        (hg.differentiable (by simp)) (hg.differentiable (by simp)) hg' hg' (hσ s) ht) hsep)
      (fun p hp => norm_standardise_lt T hb1 (hσ s) (fun x hx => ⟨hmax hx, hmax hx⟩) hp)
      (fun f hf t _ hne hor =>
        deriv_standardise_ne_zero hg hg hg' hg' (sub_pos.2 hb1) (hσ s) hf hne hor)
  -- at both ends of the cylinder the disc is moved in the same way
  have hend : ∀ (s : ℝ) (z : ℂ) (v : ℝ), v = 0 ∨ v = 1 →
      standardise θ (1 - |g B|) g g (4 * turnSize s) (z, v) =
        ((standardise θ (1 - |g B|) g g (4 * turnSize s) (z, 0)).1, v) := by
    rintro s z v (rfl | rfl) <;> simp [standardise, moveRe, moveIm]
  have hlev : ∀ (s : ℝ) (z : ℂ) (v : ℝ), v = 0 ∨ v = 1 → ((z, v) ∈ (F s).carrier ↔
      ∃ w, (w, (0 : ℝ)) ∈ T.carrier ∧
        (standardise θ (1 - |g B|) g g (4 * turnSize s) (w, 0)).1 = z) := by
    intro s z v hv
    rw [show (F s).carrier = _ from carrier_pushBy ..]
    have hv' : ∀ w, (w, v) ∈ T.carrier ↔ (w, (0 : ℝ)) ∈ T.carrier := by
      rcases hv with rfl | rfl
      · exact fun _ => Iff.rfl
      · exact fun w => (hT w).symm
    constructor
    · rintro ⟨⟨w, u⟩, hw, h⟩
      obtain rfl : u = v := congrArg Prod.snd h
      rw [hend s w u hv] at h
      exact ⟨w, (hv' w).1 hw, congrArg Prod.fst h⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨(w, v), (hv' w).2 hw, hend s w v hv⟩
  have hsmooth : ∀ f : ℝ → ℂ × ℝ, ContDiff ℝ ∞ f → ContDiff ℝ ∞ fun q : ℝ × ℝ =>
      standardise θ (1 - |g B|) g g (4 * turnSize q.1) (f q.2) := fun f hf =>
    hjoint.comp (((show ContDiff ℝ ∞ fun s : ℝ => 4 * turnSize s by unfold turnSize; fun_prop).comp
      contDiff_fst).prodMk (hf.comp contDiff_snd))
  refine ⟨F, fun i => hsmooth _ (T.arc_contDiff i), fun j => hsmooth _ (T.circle_contDiff j), ?_,
    fun s z => (hlev s z 0 (.inl rfl)).trans (hlev s z 1 (.inr rfl)).symm, fun z v hv => ?_⟩
  · rw [show (F 0).carrier = _ from carrier_pushBy ..]
    refine (image_congr fun p _ => ?_).trans (image_id _)
    exact Prod.ext (Complex.ext (by simp [standardise, moveRe, turnSize, rotBy])
      (by simp [standardise, moveIm, turnSize, rotBy])) rfl
  · have hσ1 : 4 * turnSize 1 = 1 := by simp [turnSize]
    have hval : ∀ w : ℂ, (standardise θ (1 - |g B|) g g (4 * turnSize 1) (w, 0)).1 =
        (g (rotBy θ w).re : ℂ) := fun w => by simp [standardise, hσ1, moveRe, moveIm]
    rw [hlev 1 z v hv]
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨k, hk⟩ := hgi.subset ⟨(w, 0), ⟨hw, rfl⟩, rfl⟩
      exact ⟨k, (congrArg ((↑) : ℝ → ℂ) hk).trans (hval w).symm⟩
    · rintro ⟨k, rfl⟩
      obtain ⟨⟨w, u⟩, ⟨hw, rfl⟩, h⟩ := hgi.superset ⟨k, rfl⟩
      exact ⟨w, hw, (hval w).trans (congrArg ((↑) : ℝ → ℂ) h)⟩

end Checks.MatchedEnds
