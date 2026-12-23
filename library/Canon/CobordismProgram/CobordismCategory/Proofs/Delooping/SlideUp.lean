import Canon.CobordismProgram.CobordismCategory.Proofs.Delooping.Height
import Canon.CobordismProgram.Submanifolds.Proofs.Translate

/-!
# Sliding members away to infinity

Members bounded below in a coordinate `x` are translated along it by `u / (1 - u)` at the time
`u < 1` and are empty at the time one.  For a confined family bounded below in `x` this is a
confined family.

## Main definitions

* `CobordismProgram.Delooping.slideUp`: the translated member.

## Main results

* `CobordismProgram.Delooping.isMember_slideUp`, `isBoundedBelow_slideUp`.
-/

open Set Filter CobordismProgram.Submanifolds
open scoped Topology unitInterval

noncomputable section

namespace CobordismProgram.Delooping

/-- The distance slid at the time `u`. -/
def slideDistance (u : I) : ℝ := (u : ℝ) / (1 - u)

/-- The distance slid is not negative. -/
theorem slideDistance_nonneg {u : I} (hu : (u : ℝ) < 1) : 0 ≤ slideDistance u :=
  div_nonneg u.2.1 (sub_nonneg.2 hu.le)

variable {N : ℕ} {D : FieldKind (EuclideanSpace ℝ (Fin N))} (x : Fin N)

open Classical in
/-- The member slid up along the coordinate `x` at the time `u`. -/
def slideUp (u : I) (μ : Member D) : Member D :=
  if (u : ℝ) < 1 then translate (slideDistance u • EuclideanSpace.single x 1) μ else emptyMember D

/-- At the start sliding up changes nothing. -/
theorem slideUp_zero (μ : Member D) : slideUp x 0 μ = μ := by
  simp [slideUp, slideDistance, translate_zero]

/-- At the end all has been slid away. -/
theorem slideUp_one (μ : Member D) : slideUp x 1 μ = emptyMember D := by
  simp [slideUp]

/-- The empty member slides up to itself. -/
theorem slideUp_emptyMember (u : I) : slideUp x u (emptyMember D) = emptyMember D := by
  unfold slideUp
  split_ifs
  exacts [translate_emptyMember _, rfl]

variable {x}

/-- A point of the slid member lies below one of the member, over the same other coordinates. -/
theorem exists_of_mem_slideUp {u : I} {μ : Member D} {e : EuclideanSpace ℝ (Fin N)}
    (he : e ∈ carrier (slideUp x u μ)) :
    (u : ℝ) < 1 ∧ ∃ z ∈ carrier μ, z x = e x - slideDistance u ∧ ∀ j ≠ x, z j = e j := by
  unfold slideUp at he
  split_ifs at he with hu
  · exact ⟨hu, _, he, by simp, fun j hj => by simp [hj]⟩
  · simp [carrier_emptyMember] at he

variable {P : Type} [TopologicalSpace P] {v : P → Member D} {d k : ℕ}

/-- A confined family bounded below along `x` slides away to a confined family. -/
theorem isMember_slideUp (hx : (x : ℕ) < k) (hv : (confinedClass D d k).IsMember v)
    (hb : IsBoundedBelow x v) :
    (confinedClass D d k).IsMember fun p : P × I => slideUp x p.2 (v p.1) := by
  let O : Set (P × I) := {p | (p.2 : ℝ) < 1}
  refine ⟨hv.1.translate_extend (f := fun p : P × I => p.1) continuous_fst (O := O)
    (c := fun p => slideDistance p.2 • EuclideanSpace.single x 1)
    (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const) ?_
    (fun p hp => if_pos hp) (fun p hp => if_neg hp) fun e p hp => ?_, fun p₀ R => ?_⟩
  · refine ((continuous_subtype_val.comp continuous_snd).continuousOn.div
      (continuous_const.sub (continuous_subtype_val.comp continuous_snd)).continuousOn
      fun (p : P × I) hp => ?_).smul continuousOn_const
    exact (sub_pos.2 (show (p.2 : ℝ) < 1 from hp)).ne'
  · obtain ⟨c, hc⟩ := hb p.1 (‖e‖ + 1)
    let M : ℝ := ‖e‖ + 1 + |c| + 1
    have hp1 : (p.2 : ℝ) = 1 := le_antisymm p.2.2.2 (not_lt.1 hp)
    have hM : M / (M + 1) < (p.2 : ℝ) := by
      rw [hp1, div_lt_one (by positivity)]
      linarith
    filter_upwards [((continuous_fst.comp continuous_snd).tendsto (e, p)).eventually hc,
      ((continuous_subtype_val.comp (continuous_snd.comp continuous_snd)).tendsto (e, p)).eventually
        (eventually_gt_nhds hM),
      (continuous_fst.norm.tendsto (e, p)).eventually (eventually_lt_nhds (lt_add_one ‖e‖))]
      with q hqc hqM hqe hqO hmem
    have hlt : M < slideDistance q.2.2 := by
      rw [slideDistance, lt_div_iff₀ (sub_pos.2 hqO)]
      have h : M / (M + 1) < (q.2.2 : ℝ) := hqM
      rw [div_lt_iff₀ (by positivity)] at h
      linarith
    have hco : ∀ j, |q.1 j| ≤ ‖e‖ + 1 := fun j =>
      ((Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le q.1 j)).trans (le_of_lt hqe)
    have h : c ≤ q.1 x - slideDistance q.2.2 := by
      simpa using hqc _ hmem fun j hj => by
        simpa [show j ≠ x from fun h => (h ▸ hj).false] using hco j
    linarith [(abs_le.1 (hco x)).2, neg_abs_le c]
  · obtain ⟨c, hc⟩ := hb p₀.1 |R|
    obtain ⟨C, hC⟩ := hv.2 p₀.1 (|R| + |c|)
    refine ⟨C, ((continuous_fst.tendsto p₀).eventually (hc.and hC)).mono
      fun p hp e he hR j hj => ?_⟩
    obtain ⟨hu, z, hz, hzx, hzj⟩ := exists_of_mem_slideUp he
    have hjx : j ≠ x := fun h => (h ▸ hj).not_gt hx
    have hRa : ∀ l : Fin N, (l : ℕ) < k → |e l| ≤ |R| := fun l hl => (hR l hl).trans (le_abs_self R)
    have hzc : c ≤ z x := hp.1 z hz fun l hl => by
      rw [hzj l fun h => (h ▸ hl).false]
      exact hRa l (hl.trans hx)
    refine (hzj j hjx).symm ▸ hp.2 z hz (fun l hl => ?_) j hj
    rcases eq_or_ne l x with rfl | hlx
    · exact abs_le.2 ⟨by linarith [neg_abs_le c, abs_nonneg R],
        by linarith [(abs_le.1 (hRa l hl)).2, slideDistance_nonneg hu, abs_nonneg c]⟩
    · rw [hzj l hlx]
      linarith [hRa l hl, abs_nonneg c]

/-- The slid family is still bounded below. -/
theorem isBoundedBelow_slideUp (hb : IsBoundedBelow x v) :
    IsBoundedBelow x fun p : P × I => slideUp x p.2 (v p.1) := fun p₀ R => by
  obtain ⟨c, hc⟩ := hb p₀.1 R
  refine ⟨c, ((continuous_fst.tendsto p₀).eventually hc).mono fun p hp e he hR => ?_⟩
  obtain ⟨hu, z, hz, hzx, hzj⟩ := exists_of_mem_slideUp he
  have := hp z hz fun l hl => by
    rw [hzj l fun h => (h ▸ hl).false]
    exact hR l hl
  linarith [slideDistance_nonneg hu]

end CobordismProgram.Delooping
