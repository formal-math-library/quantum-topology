/-
The closed curves made of two arcs.
-/
import Canon.Other.Proofs.Lemmas.Topology.CircleMapLoop
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.BeltUnique.Visits
import Mathlib.Analysis.Convex.Contractible

/-!
# Closed curves of two arcs

Two arcs which meet in their ends alone make an embedded circle.  Loops in the image of an
embedded disc are null-homotopic, and the two arcs of a circle between two of its points are
homotopic relative to their ends only if the circle is null-homotopic.

## Main results

* `BordismPresentation.Handle.isEmbedding_circleCurve_trans`: the embedded circle.
* `BordismPresentation.Handle.nullhomotopic_circleCurve_of_subset`: loops in a disc.
* `BordismPresentation.Handle.arcPath_trans_homotopic`: arcs in succession.
-/

open scoped unitInterval Topology Real
open Set Function Topology Metric

noncomputable section

namespace BordismPresentation.Handle

variable {X : Type*} [TopologicalSpace X]

/-- **The circle of two arcs.** -/
theorem isEmbedding_circleCurve_trans [T2Space X] {x y : X} {P : Path x y} {Q : Path y x}
    (hP : Injective P) (hQ : Injective Q)
    (hPQ : ∀ s t, P s = Q t → s = 0 ∧ t = 1 ∨ s = 1 ∧ t = 0) :
    IsEmbedding (P.trans Q).circleCurve := by
  refine ((P.trans Q).circleCurve.continuous.isClosedEmbedding fun z w hzw => ?_).isEmbedding
  obtain ⟨u, rfl⟩ := Canon.surjective_exp_two_pi z
  obtain ⟨v, rfl⟩ := Canon.surjective_exp_two_pi w
  simp only [Path.circleCurve_exp, Path.trans_apply] at hzw
  suffices h : (u : ℝ) = v ∨ (u : ℝ) = 0 ∧ (v : ℝ) = 1 ∨ (u : ℝ) = 1 ∧ (v : ℝ) = 0 by
    rcases h with h | ⟨h, h'⟩ | ⟨h, h'⟩
    · rw [Subtype.ext h]
    all_goals simp [h, h']
  split_ifs at hzw with hu hv hv
  · have := congrArg Subtype.val (hP hzw)
    simp only at this
    exact .inl (by linarith)
  · rcases hPQ _ _ hzw with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
      rw [Subtype.ext_iff] at h₁ h₂ <;> simp only [Icc.coe_zero, Icc.coe_one] at h₁ h₂
    · exact .inr (.inl ⟨by linarith, by linarith⟩)
    · exact .inl (by linarith)
  · rcases hPQ _ _ hzw.symm with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
      rw [Subtype.ext_iff] at h₁ h₂ <;> simp only [Icc.coe_zero, Icc.coe_one] at h₁ h₂
    · exact .inr (.inr ⟨by linarith, by linarith⟩)
    · exact .inl (by linarith)
  · have := congrArg Subtype.val (hQ hzw)
    simp only at this
    exact .inl (by linarith)

/-- The points of the circle of two arcs. -/
theorem range_circleCurve_trans {x y : X} (P : Path x y) (Q : Path y x) :
    range (P.trans Q).circleCurve = range P ∪ range Q := by
  rw [← Path.trans_range]
  refine Subset.antisymm (range_subset_iff.2 fun z => ?_)
    (range_subset_iff.2 fun t => ⟨_, Path.circleCurve_exp _ t⟩)
  obtain ⟨t, rfl⟩ := Canon.surjective_exp_two_pi z
  exact ⟨t, ((P.trans Q).circleCurve_exp t).symm⟩

/-- The closed curve of a loop pushed forward. -/
theorem comp_circleCurve {Y : Type*} [TopologicalSpace Y] (f : C(X, Y)) {x : X} (p : Path x x) :
    f.comp p.circleCurve = (p.map f.continuous).circleCurve :=
  ContinuousMap.ext fun z => by
    obtain ⟨t, rfl⟩ := Canon.surjective_exp_two_pi z
    simp [Path.circleCurve_exp]

/-- **Loops in a disc.**  A loop in the image of an embedded closed disc is null-homotopic. -/
theorem nullhomotopic_circleCurve_of_subset [T2Space X]
    {f : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → X} (hf : Continuous f) (hfi : Injective f)
    {x : X} (p : Path x x) (hp : range p ⊆ range f) : p.circleCurve.Nullhomotopic := by
  have : ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, by simp⟩
  let o := (hf.isClosedEmbedding hfi).isEmbedding.toHomeomorph
  have hmem : ∀ z, p.circleCurve z ∈ range f := fun z => by
    obtain ⟨t, rfl⟩ := Canon.surjective_exp_two_pi z
    exact hp ⟨t, (p.circleCurve_exp t).symm⟩
  let q : C(Circle, closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    ⟨fun z => o.symm ⟨p.circleCurve z, hmem z⟩,
      o.symm.continuous.comp (p.circleCurve.continuous.subtype_mk _)⟩
  rw [show p.circleCurve = (⟨f, hf⟩ : C(_, X)).comp q from
    ContinuousMap.ext fun z =>
      (congrArg Subtype.val (o.apply_symm_apply ⟨p.circleCurve z, hmem z⟩)).symm]
  exact (Canon.nullhomotopic_of_simplyConnectedSpace q).comp_right _

/-- **Arcs in succession.** -/
theorem arcPath_trans_homotopic (A : C(ℝ, X)) (s t u : ℝ) :
    ((arcPath A s t).trans (arcPath A t u)).Homotopic (arcPath A s u) := by
  have h := (SimplyConnectedSpace.paths_homotopic
    ((arcPath (ContinuousMap.id ℝ) s t).trans (arcPath (ContinuousMap.id ℝ) t u))
    (arcPath (ContinuousMap.id ℝ) s u)).map A
  rwa [Path.map_trans] at h

/-- An arc read backwards. -/
theorem arcPath_symm (A : C(ℝ, X)) (s t : ℝ) : (arcPath A s t).symm = arcPath A t s :=
  Path.ext (funext fun u => congrArg A (by simp [unitInterval.coe_symm_eq]; ring))

/-- An arc shorter than a period of a curve which repeats only by periods is injective. -/
theorem injective_arcPath {A : C(ℝ, X)} {s t : ℝ} (hst : s ≠ t) (hlen : |t - s| < 1)
    (hA : ∀ u v, A u = A v → ∃ n : ℤ, v = u + n) : Injective (arcPath A s t) := fun u v huv => by
  obtain ⟨n, hn⟩ := hA _ _ huv
  have h1 : |((v : ℝ) - u)| ≤ 1 :=
    abs_sub_le_iff.2 ⟨by linarith [v.2.2, u.2.1], by linarith [u.2.2, v.2.1]⟩
  have h2 : |(n : ℝ)| < 1 := by
    rw [show (n : ℝ) = ((v : ℝ) - u) * (t - s) by linarith, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans_lt hlen
  have h3 : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h2)
  rw [h3, Int.cast_zero, add_zero, add_right_inj] at hn
  exact Subtype.ext (mul_right_cancel₀ (sub_ne_zero.2 (Ne.symm hst)) hn).symm

end BordismPresentation.Handle
