import Canon.Export.Skein.DiscDeletion
import Canon.Lemmas.Skein.CircleBand
import Canon.Lemmas.Topology.DisjointConnectedFamilies
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Tests of the deletion of circles over discs

* Unit discs with centres far apart form a family; circles, and repeated discs, do not.
* Discs are compact with nonempty interior.
* A circle lies over the disc it bounds, not over one that it only meets.
* A circle is crossing free; a doubled circle, two equal and two intersecting circles are not.
* Of two circles, the one over the disc is deleted and the other is left.
* From a diagram without crossings the circles over the discs can be deleted; what is left are the
  other circles, each once.
-/

noncomputable section

namespace Export.DiscDeletionSanity

open scoped Manifold ContDiff
open Metric Set Skein.CircleBand

/-- The unit circle around `c`, run through once in unit time. -/
private def circle (c : ℂ) (t : ℝ) : ℂ :=
  c + curve t

private theorem range_circle (c : ℂ) : range (circle c) = sphere c 1 := by
  rw [show circle c = (fun z => c + z) ∘ curve from rfl, range_comp, range_curve]
  ext z
  simp only [mem_image, mem_ofPred_eq, mem_sphere_iff_norm]
  exact ⟨fun ⟨w, hw, e⟩ => by rw [← e, add_sub_cancel_left, hw],
    fun h => ⟨z - c, h, add_sub_cancel c z⟩⟩

/-- A unit disc of the complex plane is a disc. -/
private theorem exists_chart_closedBall (c : ℂ) :
    ∃ e : OpenPartialHomeomorph ℂ (EuclideanSpace ℝ (Fin 2)),
      ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ e e.source ∧ ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ e.symm e.target ∧
      closedBall 0 1 ⊆ e.target ∧ closedBall c 1 = e.symm '' closedBall 0 1 := by
  set L := Complex.orthonormalBasisOneI.repr
  refine ⟨((Homeomorph.addRight (-c)).trans L.toHomeomorph).toOpenPartialHomeomorph, ?_, ?_,
    subset_univ _, ?_⟩
  · exact ((L.toContinuousLinearEquiv.contDiff.comp
      (contDiff_id.add contDiff_const)).contMDiff).contMDiffOn
  · exact ((L.symm.toContinuousLinearEquiv.contDiff.add contDiff_const).contMDiff).contMDiffOn
  · ext z
    simp only [mem_image, mem_closedBall_iff_norm, sub_zero]
    constructor
    · intro h
      refine ⟨L (z - c), by rw [LinearIsometryEquiv.norm_map]; exact h, ?_⟩
      simp [Homeomorph.addRight]
    · rintro ⟨y, hy, rfl⟩
      simpa [Homeomorph.addRight] using hy

/-- Unit discs with centres at distance more than `2` form a family. -/
theorem isDiscFamily_closedBall {d : ℕ} (c : Fin d → ℂ)
    (hc : Pairwise fun i j => 2 < dist (c i) (c j)) :
    IsDiscFamily 𝓘(ℝ, ℂ) fun j => closedBall (c j) 1 :=
  ⟨fun j => exists_chart_closedBall (c j), fun i j hij =>
    closedBall_disjoint_closedBall (by have := hc hij; linarith)⟩

/-- The discs of a family are compact. -/
theorem isCompact_of_isDiscFamily {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
    {J : ModelWithCorners ℝ E H} {d : ℕ} {D : Fin d → Set F} (h : IsDiscFamily J D) (j : Fin d) :
    IsCompact (D j) := by
  obtain ⟨e, -, -, hball, he⟩ := h.1 j
  rw [he]
  exact (isCompact_closedBall 0 1).image_of_continuousOn (e.continuousOn_symm.mono hball)

/-- The discs of a family have nonempty interior. -/
theorem interior_nonempty_of_isDiscFamily {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
    {J : ModelWithCorners ℝ E H} {d : ℕ} {D : Fin d → Set F} (h : IsDiscFamily J D) (j : Fin d) :
    (interior (D j)).Nonempty := by
  obtain ⟨e, -, -, hball, he⟩ := h.1 j
  have hopen : IsOpen (e.symm '' ball 0 1) :=
    e.symm.isOpen_image_of_subset_source isOpen_ball (ball_subset_closedBall.trans hball)
  refine ⟨e.symm 0, interior_maximal ?_ hopen ⟨0, mem_ball_self one_pos, rfl⟩⟩
  rw [he]
  exact image_mono ball_subset_closedBall

/-- A circle is not a disc. -/
theorem not_isDiscFamily_sphere :
    ¬ IsDiscFamily 𝓘(ℝ, ℂ) fun _ : Fin 1 => sphere (0 : ℂ) 1 := fun h => by
  have h1 := interior_nonempty_of_isDiscFamily h 0
  rw [interior_sphere _ one_ne_zero] at h1
  exact not_nonempty_empty h1

/-- The same disc twice is not a family of disjoint discs. -/
theorem not_isDiscFamily_repeat :
    ¬ IsDiscFamily 𝓘(ℝ, ℂ) fun _ : Fin 2 => closedBall (0 : ℂ) 1 := fun h =>
  disjoint_left.1 (h.2 (show (0 : Fin 2) ≠ 1 by decide)) (mem_closedBall_self zero_le_one)
    (mem_closedBall_self zero_le_one)

private theorem not_sphere_five_subset : ¬ sphere (5 : ℂ) 1 ⊆ closedBall 0 1 := fun h => by
  have := h (show (6 : ℂ) ∈ sphere (5 : ℂ) 1 by rw [mem_sphere_iff_norm]; norm_num)
  rw [mem_closedBall_iff_norm] at this
  norm_num at this

/-- The two circles around `0` and `5`: the first lies over the unit disc at `0`. -/
theorem circlesOver_two :
    circlesOver ![circle 0, circle 5] ![closedBall (0 : ℂ) 1] = {0} := by
  ext i
  fin_cases i
  · simp [circlesOver, range_circle, sphere_subset_closedBall]
  · simp [circlesOver, range_circle, not_sphere_five_subset]

/-- A circle that only passes through a disc does not lie over it. -/
theorem circlesOver_partial :
    circlesOver ![circle 1] ![closedBall (0 : ℂ) 1] = ∅ := by
  ext i
  fin_cases i
  simp only [circlesOver, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists]
  intro j h
  fin_cases j
  have := h (show (2 : ℂ) ∈ range (![circle 1] 0) by
    rw [Matrix.cons_val_zero, range_circle, mem_sphere_iff_norm]; norm_num)
  simp at this

/-- A circle has no crossing. -/
theorem isCrossingFree_circle (c : ℂ) : IsCrossingFree ![circle c] := fun i i' t t' h => by
  fin_cases i; fin_cases i'
  exact ⟨rfl, curve_eq_imp (add_left_cancel h)⟩

/-- Two copies of a circle are not crossing free. -/
theorem not_isCrossingFree_repeat : ¬ IsCrossingFree ![circle 0, circle 0] := fun h =>
  absurd (h 0 1 0 0 rfl).1 (by decide)

/-- A circle run through twice is not crossing free. -/
theorem not_isCrossingFree_double : ¬ IsCrossingFree ![fun t => circle 0 (2 * t)] := fun h => by
  obtain ⟨-, k, hk⟩ := h 0 0 0 (1 / 2) (by
    simpa [circle] using ((periodic_curve 0).symm.trans (by norm_num)))
  have h2 : ((2 * k : ℤ) : ℝ) = 1 := by push_cast; linarith
  have h3 : 2 * k = 1 := by exact_mod_cast h2
  omega

/-- Two circles that meet are not crossing free. -/
theorem not_isCrossingFree_meeting : ¬ IsCrossingFree ![circle 1, circle (-1)] := by
  intro h
  have h1 : (0 : ℂ) ∈ range (circle 1) := by rw [range_circle, mem_sphere_iff_norm]; norm_num
  have h2 : (0 : ℂ) ∈ range (circle (-1)) := by rw [range_circle, mem_sphere_iff_norm]; norm_num
  obtain ⟨s, hs⟩ := h1
  obtain ⟨t, ht⟩ := h2
  exact absurd (h 0 1 s t (hs.trans ht.symm)).1 (by decide)

/-- Of two circles the one over the disc is deleted, and one circle is deleted in all. -/
theorem isDiscDeletion_two :
    IsDiscDeletion 𝓘(ℝ, ℂ) ![circle 0, circle 5] ![circle 5] ![closedBall (0 : ℂ) 1] ∧
      (circlesOver ![circle 0, circle 5] ![closedBall (0 : ℂ) 1]).ncard = 1 := by
  refine ⟨⟨⟨fun j => ?_, fun i j hij => absurd (Subsingleton.elim i j) hij⟩,
    isCrossingFree_circle 5, ?_⟩, by rw [circlesOver_two, ncard_singleton]⟩
  · fin_cases j
    exact exists_chart_closedBall 0
  · rw [circlesOver_two]
    ext z
    simp

/-- The circle that is not over the disc must stay. -/
theorem not_isDiscDeletion_wrong :
    ¬ IsDiscDeletion 𝓘(ℝ, ℂ) ![circle 0, circle 5] ![circle 0] ![closedBall (0 : ℂ) 1] := by
  rintro ⟨-, -, h⟩
  have h6 : (6 : ℂ) ∈ range (circle 5) := by rw [range_circle, mem_sphere_iff_norm]; norm_num
  have : (6 : ℂ) ∈ ⋃ i, range (![circle 0] i) := by
    rw [h, circlesOver_two]
    exact mem_iUnion₂.2 ⟨1, by simp, h6⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 this
  fin_cases i
  rw [show ![circle 0] ⟨0, by norm_num⟩ = circle 0 from rfl, range_circle,
    mem_sphere_iff_norm] at hi
  norm_num at hi

/-- What is left is a diagram: the remaining circle run through twice is not one. -/
theorem not_isDiscDeletion_double :
    ¬ IsDiscDeletion 𝓘(ℝ, ℂ) ![circle 0] ![fun t => circle 0 (2 * t)] ![] :=
  fun h => not_isCrossingFree_double h.2.1

/-- With no disc the diagram is left as it is. -/
theorem isDiscDeletion_self {n : ℕ} {γ : Fin n → ℝ → ℂ} (hγ : IsCrossingFree γ) :
    IsDiscDeletion 𝓘(ℝ, ℂ) γ γ ![] :=
  ⟨⟨fun j => j.elim0, fun i => i.elim0⟩, hγ, by simp [circlesOver]⟩

section Crossingless

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] {J : ModelWithCorners ℝ E H} {n n' d : ℕ}
  {γ : Fin n → ℝ → F} {γ' : Fin n' → ℝ → F} {D : Fin d → Set F}

/-- From a diagram without crossings the circles over disjoint discs can be deleted. -/
theorem exists_isDiscDeletion (hγ : IsCrossingFree γ) (hD : IsDiscFamily J D) :
    ∃ δ : Fin (circlesOver γ D)ᶜ.ncard → ℝ → F, IsDiscDeletion J γ δ D := by
  have e : Fin (circlesOver γ D)ᶜ.ncard ≃ ↥(circlesOver γ D)ᶜ :=
    (Finite.equivFinOfCardEq rfl).symm
  refine ⟨fun i => γ (e i), hD, fun i i' t t' h => ?_, ?_⟩
  · obtain ⟨h, k, hk⟩ := hγ _ _ t t' h
    exact ⟨e.injective (Subtype.ext h), k, hk⟩
  · rw [biUnion_eq_iUnion]
    exact e.surjective.iUnion_comp fun i => range (γ i)

omit [TopologicalSpace F] in
private theorem pairwise_disjoint_range (hγ : IsCrossingFree γ) :
    Pairwise (Function.onFun Disjoint fun i => range (γ i)) := fun i i' hne =>
  disjoint_left.2 fun _ ⟨t, ht⟩ ⟨t', ht'⟩ => hne (hγ i i' t t' (ht.trans ht'.symm)).1

/-- Deleting circles from a diagram without crossings leaves the other circles, each once. -/
theorem exists_equiv_of_isDiscDeletion [T2Space F] (hγ : IsCrossingFree γ)
    (hc : ∀ i, Continuous (γ i)) (hp : ∀ i, (γ i).Periodic 1) (hc' : ∀ i, Continuous (γ' i))
    (hp' : ∀ i, (γ' i).Periodic 1) (h : IsDiscDeletion J γ γ' D) :
    ∃ e : Fin n' ≃ ↥(circlesOver γ D)ᶜ, ∀ i, range (γ' i) = range (γ (e i)) := by
  have hcl : ∀ i, IsClosed (range (γ i)) := fun i =>
    ((hp i).compact_of_continuous one_ne_zero (hc i)).isClosed
  have hcl' : ∀ i, IsClosed (range (γ' i)) := fun i =>
    ((hp' i).compact_of_continuous one_ne_zero (hc' i)).isClosed
  have hd : Pairwise (Function.onFun Disjoint fun i : ↥(circlesOver γ D)ᶜ => range (γ i)) :=
    fun i i' hne => pairwise_disjoint_range hγ fun e => hne (Subtype.ext e)
  have hd' := pairwise_disjoint_range h.2.1
  have hU : (⋃ i, range (γ' i)) = ⋃ i : ↥(circlesOver γ D)ᶜ, range (γ i) :=
    h.2.2.trans (biUnion_eq_iUnion _ _)
  choose φ hφ using fun i => (isConnected_range (hc' i)).exists_subset_of_subset_iUnion
    (fun i : ↥(circlesOver γ D)ᶜ => hcl i) hd ((subset_iUnion _ i).trans hU.subset)
  choose ψ hψ using fun i : ↥(circlesOver γ D)ᶜ =>
    (isConnected_range (hc i)).exists_subset_of_subset_iUnion hcl' hd'
      ((subset_iUnion (fun i : ↥(circlesOver γ D)ᶜ => range (γ i)) i).trans hU.superset)
  have hψφ : ∀ i, ψ (φ i) = i := fun i => by
    by_contra hne
    exact disjoint_left.1 (hd' hne) (hψ _ (hφ i (mem_range_self 0))) (mem_range_self 0)
  have hφψ : ∀ i, φ (ψ i) = i := fun i => by
    by_contra hne
    exact disjoint_left.1 (hd hne) (hφ _ (hψ i (mem_range_self 0))) (mem_range_self 0)
  exact ⟨⟨φ, ψ, hψφ, hφψ⟩, fun i => (hφ i).antisymm ((hψ (φ i)).trans_eq (by rw [hψφ]))⟩

/-- Deleting circles from a diagram without crossings lowers the number of circles by the number of
those over the discs. -/
theorem add_ncard_circlesOver [T2Space F] (hγ : IsCrossingFree γ)
    (hc : ∀ i, Continuous (γ i)) (hp : ∀ i, (γ i).Periodic 1) (hc' : ∀ i, Continuous (γ' i))
    (hp' : ∀ i, (γ' i).Periodic 1) (h : IsDiscDeletion J γ γ' D) :
    n' + (circlesOver γ D).ncard = n := by
  obtain ⟨e, -⟩ := exists_equiv_of_isDiscDeletion hγ hc hp hc' hp' h
  have h1 := Nat.card_congr e
  rw [Nat.card_fin, Nat.card_coe_set_eq] at h1
  rw [h1, add_comm, ncard_add_ncard_compl, Nat.card_fin]

end Crossingless

/-- A deletion does not change the diagram outside the discs. -/
theorem diff_iUnion_eq {n n' d : ℕ} {γ : Fin n → ℝ → ℂ} {γ' : Fin n' → ℝ → ℂ}
    {D : Fin d → Set ℂ} (h : IsDiscDeletion 𝓘(ℝ, ℂ) γ γ' D) :
    (⋃ i, Set.range (γ' i)) \ ⋃ j, D j = (⋃ i, Set.range (γ i)) \ ⋃ j, D j := by
  rw [h.2.2]
  ext z
  simp only [Set.mem_sdiff, Set.mem_iUnion, Set.mem_compl_iff, exists_prop]
  refine ⟨fun ⟨⟨i, _, hz⟩, hD⟩ => ⟨⟨i, hz⟩, hD⟩, fun ⟨⟨i, hz⟩, hD⟩ => ⟨⟨i, ?_, hz⟩, hD⟩⟩
  rintro ⟨j, hj⟩
  exact hD ⟨j, hj hz⟩

end Export.DiscDeletionSanity

end
