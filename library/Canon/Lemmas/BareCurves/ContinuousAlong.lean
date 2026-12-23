/-
Functions that are continuous along filters, with given values on a compact space.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Section.Approximation
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Functions that are continuous along filters

A set has no topology, but some filters that tend to points of it.  A continuous function on a
compact space in the set extends to a function that is continuous along these filters if it is equal
at points that such functions do not separate.

## Main definition

* `BareCurves.IsContinuousAlong`: functions that are continuous along filters.

## Main results

* `BareCurves.exists_isContinuousAlong_eq`: Tietze's theorem for them.
* `BareCurves.exists_isContinuousAlong_mem`: functions whose restrictions lie in an algebra.
-/

open Filter Topology

namespace BareCurves

variable {Y κ : Type*} (l : κ → Filter Y) (y₀ : κ → Y)

/-- The function `G` is **continuous along the filters** `l k`, which tend to the points `y₀ k`. -/
def IsContinuousAlong {Z : Type*} [TopologicalSpace Z] (G : Y → Z) : Prop :=
  ∀ k, Tendsto G (l k) (𝓝 (G (y₀ k)))

variable {l y₀}

/-- A function that is continuous along the filters, cut off at a bound. -/
theorem IsContinuousAlong.exists_le {G : Y → ℝ} (hG : IsContinuousAlong l y₀ G) {r : ℝ}
    (hr : 0 ≤ r) : ∃ G' : Y → ℝ, IsContinuousAlong l y₀ G' ∧ (∀ y, |G y| ≤ r → G' y = G y) ∧
      ∀ y, |G' y| ≤ r := by
  refine ⟨fun y ↦ max (-r) (min r (G y)), fun k ↦ ?_, fun y hy ↦ ?_, fun y ↦ ?_⟩
  · exact tendsto_const_nhds.max (tendsto_const_nhds.min (hG k))
  · exact (congrArg _ (min_eq_right (abs_le.1 hy).2)).trans (max_eq_right (abs_le.1 hy).1)
  · exact abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] {c : K → Y}

/-- **Tietze's theorem along filters.**  A continuous function on `K` is the restriction of a
function on `Y` that is continuous along the filters, with the same bound, if it is equal at points
that these functions do not separate. -/
theorem exists_isContinuousAlong_eq
    (hc : ∀ G : Y → ℝ, IsContinuousAlong l y₀ G → Continuous (G ∘ c)) {f : K → ℝ}
    (hf : Continuous f)
    (h : ∀ x x', (∀ G : Y → ℝ, IsContinuousAlong l y₀ G → G (c x) = G (c x')) → f x = f x')
    {r : ℝ} (hr : 0 ≤ r) (hfr : ∀ x, |f x| ≤ r) :
    ∃ G : Y → ℝ, IsContinuousAlong l y₀ G ∧ (∀ x, G (c x) = f x) ∧ ∀ y, |G y| ≤ r := by
  let A : Subalgebra ℝ C(K, ℝ) :=
    { carrier := {s | ∃ G : Y → ℝ, IsContinuousAlong l y₀ G ∧ ∀ x, G (c x) = s x}
      mul_mem' := fun ⟨G, hG, h⟩ ⟨G', hG', h'⟩ ↦
        ⟨fun y ↦ G y * G' y, fun k ↦ (hG k).mul (hG' k), fun x ↦ congrArg₂ _ (h x) (h' x)⟩
      add_mem' := fun ⟨G, hG, h⟩ ⟨G', hG', h'⟩ ↦
        ⟨fun y ↦ G y + G' y, fun k ↦ (hG k).add (hG' k), fun x ↦ congrArg₂ _ (h x) (h' x)⟩
      algebraMap_mem' := fun a ↦ ⟨fun _ ↦ a, fun _ ↦ tendsto_const_nhds, fun _ ↦ rfl⟩ }
  have hA : (⟨f, hf⟩ : C(K, ℝ)) ∈ closure (A : Set C(K, ℝ)) :=
    FurtherProofs.MonopoleKnot.mem_closure_of_forall A fun x x' e ↦ h x x' fun G hG ↦
      e ⟨_, hc G hG⟩ ⟨G, hG, fun _ ↦ rfl⟩
  obtain ⟨v, hv, hvA, -, hv'⟩ := controlled_sum_of_mem_closure (s := A.toSubmodule.toAddSubgroup) hA
    (b := fun n ↦ (1 / 2) ^ n) fun n ↦ by positivity
  have hs : Summable fun n ↦ ‖v n‖ :=
    .of_norm_bounded_eventually_nat summable_geometric_two
      ((eventually_gt_atTop 0).mono fun n hn ↦ by simpa using (hv' n hn).le)
  choose G₀ hG₀ hG₀v using hvA
  choose G hG hGG hGv using fun n ↦ (hG₀ n).exists_le (norm_nonneg (v n))
  have hGc (n x) : G n (c x) = v n x :=
    (hGG n _ (hG₀v n x ▸ (v n).norm_coe_le_norm x)).trans (hG₀v n x)
  obtain ⟨G', hG', hGG', hG'r⟩ := IsContinuousAlong.exists_le (l := l) (y₀ := y₀)
    (G := fun y ↦ ∑' n, G n y) (fun k ↦ tendsto_tsum_of_dominated_convergence hs
      (fun n ↦ hG n k) (.of_forall fun y n ↦ hGv n y)) hr
  have hfx (x : K) : ∑' n, G n (c x) = f x := by
    have h₁ : Summable fun n ↦ v n x := .of_norm_bounded hs fun n ↦ (v n).norm_coe_le_norm x
    simp only [hGc]
    refine tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).2 h₁.hasSum.tendsto_sum_nat) ?_
    simpa [Function.comp_def] using
      ((continuous_eval_const x : Continuous fun s : C(K, ℝ) ↦ s x).tendsto _).comp hv
  exact ⟨G', hG', fun x ↦ (hGG' _ (by rw [hfx]; exact hfr x)).trans (hfx x), hG'r⟩

/-- **Functions in an algebra.**  A function that is continuous along the filters is near one whose
restriction to `K` lies in the algebra `A`, if `A` separates the same points of `K` as these
functions do. -/
theorem exists_isContinuousAlong_mem
    (hc : ∀ G : Y → ℝ, IsContinuousAlong l y₀ G → Continuous (G ∘ c)) {A : Subalgebra ℝ C(K, ℝ)}
    (hA : ∀ x x', (∀ s ∈ A, s x = s x') ↔
      ∀ G : Y → ℝ, IsContinuousAlong l y₀ G → G (c x) = G (c x'))
    {G : Y → ℝ} (hG : IsContinuousAlong l y₀ G) {ε : ℝ} (hε : 0 < ε) :
    ∃ G' : Y → ℝ, IsContinuousAlong l y₀ G' ∧ (∀ y, |G' y - G y| ≤ ε) ∧
      ∃ s ∈ A, ∀ x, G' (c x) = s x := by
  obtain ⟨s, hs, h₁⟩ := Metric.mem_closure_iff.1
    (FurtherProofs.MonopoleKnot.mem_closure_of_forall A (g := ⟨G ∘ c, hc G hG⟩) fun x x' h ↦
      (hA x x').1 h G hG) ε hε
  obtain ⟨H, hH, h₂, h₃⟩ := exists_isContinuousAlong_eq hc (f := fun x ↦ s x - G (c x))
    (s.continuous.sub (hc G hG)) (fun x x' h ↦ by rw [(hA x x').2 h s hs, h G hG]) hε.le
    fun x ↦ (ContinuousMap.dist_apply_le_dist x).trans (dist_comm s _ ▸ h₁.le)
  exact ⟨fun y ↦ G y + H y, fun k ↦ (hG k).add (hH k), fun y ↦ by simpa using h₃ y, s, hs,
    fun x ↦ by simp [h₂]⟩

end BareCurves
