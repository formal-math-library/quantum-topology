/-
The boundary of the projection of a homology class of a bordered diagram.
-/
import Canon.Lemmas.BorderedFloer.HomologyClass.Chains
import Canon.Lemmas.BorderedFloer.HomologyClass.SlitChain
import Canon.Lemmas.Manifold.DeRhamPeriods.Chains

/-!
# The projection of a periodic class

The projection to the compact surface of a chain in a class of `π₂(x, x)` has for boundary a chain
in the α-curves and the boundary circle and a cycle in the β-circles.

## Main result

* `BorderedFloer.AnalyticBorderedDiagram.exists_boundary_split`.
-/

open AlgebraicTopology Finsupp Manifold.DeRhamPeriods Metric Set SingularSubdivision

noncomputable section

/-- A chain of maps into the union of two disjoint closed sets is the sum of a chain of maps into
the first and a chain of maps into the second. -/
theorem SingularSubdivision.exists_add_of_isClosed {Y : Type*} [TopologicalSpace Y] {n : ℕ}
    {A B : Set Y} (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B) (s : SChain Y n)
    (hs : ∀ τ ∈ s.support, range τ ⊆ A ∪ B) :
    ∃ a b : SChain Y n, s = a + b ∧ (∀ τ ∈ a.support, τ ∈ s.support ∧ range τ ⊆ A) ∧
      ∀ τ ∈ b.support, τ ∈ s.support ∧ range τ ⊆ B := by
  classical
  refine ⟨s.filter (range · ⊆ A), s.filter (¬ range · ⊆ A), (s.filter_add_filter_not _).symm,
    fun τ hτ => ?_, fun τ hτ => ?_⟩ <;>
    rw [support_filter, Finset.mem_filter] at hτ
  · exact hτ
  · have : PreconnectedSpace (Splx n) :=
      isPreconnected_iff_preconnectedSpace.1 (convex_stdSimplex ℝ (Fin (n + 1))).isPreconnected
    exact ⟨hτ.1, (isPreconnected_iff_subset_of_disjoint_closed.1 (isPreconnected_range τ.continuous)
      A B hA hB (hs τ hτ.1) (by rw [hAB.inter_eq, inter_empty])).resolve_left hτ.2⟩

namespace BorderedFloer.AnalyticBorderedDiagram

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}

/-- The ends of the strips over the points of a generator: the upper ends for `i = 0`, the lower
ends for `i = 1`. -/
def ends (x : H.Generator) (t : Icc (-2 : ℝ) 2) (i : Fin 2) : SChain H.ThickSurface 0 :=
  ∑ a ∈ x.points, single ((H.strip a t).comp (face 0 i)) 1

theorem sbdry_strips (x : H.Generator) (t : Icc (-2 : ℝ) 2) :
    sbdry _ 0 (strips x t) = ends x t 0 - ends x t 1 := by
  rw [strips, map_sum, ends, ends, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sbdry_single, Fin.sum_univ_two]
  simp [sub_eq_add_neg]

theorem ends_zero_mem (x : H.Generator) (t : Icc (-2 : ℝ) 2) :
    ends x t 0 ∈ chainsIn {v | v.1.2 = 1} 0 :=
  Submodule.sum_mem _ fun _ _ => single_mem_chainsIn (range_subset_iff.2 fun v =>
    (congrArg stdSimplexHomeomorphUnitInterval (stdFace_zero_apply 0 v)).trans
      stdSimplexHomeomorphUnitInterval_one) 1

theorem ends_one_mem (x : H.Generator) (t : Icc (-2 : ℝ) 2) :
    ends x t 1 ∈ chainsIn {v | v.1.2 = 0 ∧ (v.1.1 : H.Surface) ∈ H.betaSet} 0 := by
  refine Submodule.sum_mem _ fun a ha => single_mem_chainsIn (range_subset_iff.2 fun v => ?_) 1
  exact ⟨(congrArg stdSimplexHomeomorphUnitInterval (stdFace_zero_apply 1 v)).trans
    stdSimplexHomeomorphUnitInterval_zero, (x.2.1 (Generator.mem_points.1 ha)).2⟩

/-- **The boundary of the projection of a periodic class.** -/
theorem exists_boundary_split {x : H.Generator} {c : SChain H.ThickSurface 2}
    {s : SChain H.ThickSurface 1}
    (h : sbdry _ 1 c = strips x ⟨-2, by norm_num⟩ - strips x ⟨2, by norm_num⟩ + s)
    (hs : ∀ τ ∈ s.support, range τ ⊆ H.sides ×ˢ univ) :
    ∃ a b : SChain H.CompactSurface 1,
      sbdry _ 1 (push (ContinuousMap.fst.comp ContinuousMap.fst) 2 c) = a + b ∧ sbdry _ 0 b = 0 ∧
      (∀ τ ∈ a.support, ∀ t,
        (τ t : H.Surface) ∈ H.alphaSet ∪ H.boundaryCircle \ {H.basepoint}) ∧
      ∀ τ ∈ b.support, ∀ t, (τ t : H.Surface) ∈ H.betaSet := by
  classical
  let π : C(H.ThickSurface, H.CompactSurface) := ContinuousMap.fst.comp ContinuousMap.fst
  let A : Set H.ThickSurface := {v | v.1.2 = 1 ∨ (v.1.1 : H.Surface) ∈ H.boundaryCircle}
  let B : Set H.ThickSurface := {v | v.1.2 = 0 ∧ (v.1.1 : H.Surface) ∈ H.betaSet}
  have hβ : ∀ {p : H.Surface}, p ∈ H.betaSet → p ∉ H.boundaryCircle := by
    rintro _ hp ⟨z, hz, rfl⟩
    exact disjoint_left.1 disjoint_betaSet_source hp
      (H.endChart.map_target (H.mem_endChart_target (mem_sphere_zero_iff_norm.1 hz).le))
  have hAB : Disjoint A B := disjoint_left.2 fun v hA hB =>
    hA.elim (fun h => zero_ne_one (hB.1.symm.trans h)) (hβ hB.2)
  have hcl : IsClosed H.boundaryCircle :=
    ((isCompact_sphere (0 : ℂ) (1 / 2)).image_of_continuousOn (H.endChart.continuousOn_symm.mono
      fun z hz => H.mem_endChart_target (mem_sphere_zero_iff_norm.1 hz).le)).isClosed
  have hval : Continuous fun v : H.ThickSurface => (v.1.1 : H.Surface) := by fun_prop
  have hlev : Continuous fun v : H.ThickSurface => v.1.2 := by fun_prop
  have hA : IsClosed A := (isClosed_singleton.preimage hlev).union (hcl.preimage hval)
  have hB : IsClosed B := (isClosed_singleton.preimage hlev).inter
    ((DomainFiniteness.isClosed_betaSet H).preimage hval)
  obtain ⟨s₁, s₂, rfl, h₁, h₂⟩ := exists_add_of_isClosed hA hB hAB s fun τ hτ v hv => by
    rcases (hs τ hτ hv).1 with h | h | h
    exacts [Or.inl (Or.inl h.2), Or.inr ⟨h.2, h.1⟩, Or.inl (Or.inr h.1)]
  have key : sbdry _ 0 s₂ = ends x ⟨-2, by norm_num⟩ 1 - ends x ⟨2, by norm_num⟩ 1 := by
    have h0 := congrArg (sbdry _ 0) h
    rw [sbdry_sbdry, map_add, map_sub, sbdry_strips, sbdry_strips, map_add] at h0
    have hd : Disjoint (chainsIn A 0) (chainsIn B 0) := disjoint_supported_supported
      (disjoint_left.2 fun τ hA hB => disjoint_left.1 hAB (hA (mem_range_self default))
        (hB (mem_range_self _)))
    have e : sbdry _ 0 s₂ - (ends x ⟨-2, by norm_num⟩ 1 - ends x ⟨2, by norm_num⟩ 1) =
        ends x ⟨2, by norm_num⟩ 0 - ends x ⟨-2, by norm_num⟩ 0 - sbdry _ 0 s₁ := by
      refine sub_eq_zero.1 (Eq.trans ?_ h0.symm)
      abel
    have hA0 : ∀ t, ends x t 0 ∈ chainsIn A 0 := fun t =>
      chainsIn_mono (fun _ => Or.inl) (ends_zero_mem x t)
    exact sub_eq_zero.1 (Submodule.disjoint_def.1 hd _ (e ▸ sub_mem (sub_mem (hA0 _) (hA0 _))
      (sbdry_mem_chainsIn fun τ hτ => (h₁ τ hτ).2)) (sub_mem (sbdry_mem_chainsIn fun τ hτ =>
        (h₂ τ hτ).2) (sub_mem (ends_one_mem x _) (ends_one_mem x _))))
  refine ⟨push π 1 s₁, push π 1 s₂, ?_, ?_, fun τ hτ t => ?_, fun τ hτ t => ?_⟩
  · rw [← push_sbdry, h, map_add, map_sub, strips, strips, map_sum, map_sum, map_add]
    simp only [push_single]
    exact add_eq_right.2 (sub_eq_zero.2 rfl)
  · rw [← push_sbdry, key, map_sub, ends, ends, map_sum, map_sum, sub_eq_zero]
    simp only [push_single]
    rfl
  · obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 (mapDomain_support hτ)
    obtain ⟨hσ, hσA⟩ := h₁ σ hσ
    rcases (hs σ hσ (mem_range_self t)).1 with h | h | h
    · exact Or.inl h.1
    · exact (disjoint_left.1 hAB (hσA (mem_range_self t)) ⟨h.2, h.1⟩).elim
    · exact Or.inr h
  · obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 (mapDomain_support hτ)
    exact ((h₂ σ hσ).2 (mem_range_self t)).2

end BorderedFloer.AnalyticBorderedDiagram
