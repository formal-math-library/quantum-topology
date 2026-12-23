/-
Spinor fields of four-manifolds without zeros off finitely many points.
-/
import Canon.Lemmas.FloerAnalysis.SpinCFour.Spinors.Extension
import Canon.Lemmas.FloerAnalysis.SpinCFour.Spinors.Fields

/-!
# Spinor fields exist

On a compact four-manifold the bundle of positive spinors of a `Spin^c` structure has a section
without zeros off finitely many interior points.

## Main results

* `FloerAnalysis.SpinCLift.exists_isSpinorField`: a spinor field without zeros off finitely many
  interior points.
* `FloerAnalysis.SpinCLift.exists_hasPair`: every `Spin^c` structure has a pair `(J, P)`.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Bundle Set Module

noncomputable section

namespace FloerAnalysis.SpinCLift

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
  {g : ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : X => TangentSpace (𝓡∂ 4) x)}
  {oX : Manifold.Orientation (𝓡∂ 4) X}

/-- A spinor field without zeros near a closed set is extended over a closed part of one frame, off
finitely many interior points. -/
theorem IsSpinorField.exists_extension {T : SpinCLift g oX} {U E K : Set X} (hU : IsOpen U)
    (hE : IsClosed E) (hEU : E ⊆ U) {P : Finset X} (hP : ∀ p ∈ P, (𝓡∂ 4).IsInteriorPoint p)
    {ψ : T.Index → X → ℍ[ℝ]} (hψ : T.IsSpinorField (U \ P) ψ) {i : T.Index} (hK : IsClosed K)
    (hKi : K ⊆ T.baseSet i) :
    ∃ (V : Set X) (Q : Finset X) (φ : T.Index → X → ℍ[ℝ]), IsOpen V ∧ E ∪ K ⊆ V ∧
      (∀ q ∈ Q, (𝓡∂ 4).IsInteriorPoint q) ∧ T.IsSpinorField (V \ Q) φ := by
  classical
  obtain ⟨V, hV, hEV, hVU⟩ := normal_exists_closure_subset hE hU hEU
  obtain ⟨W, hW, hKW, hWi⟩ := normal_exists_closure_subset hK (T.isOpen_baseSet i) hKi
  have hsub : closure V ∩ closure W ⊆ T.baseSet i ∩ U := fun x hx => ⟨hWi hx.2, hVU hx.1⟩
  obtain ⟨Q, f, hQ, hf, hf0, hfψ⟩ := exists_extension_off_finite
    (isClosed_closure.inter isClosed_closure) ((T.isOpen_baseSet i).inter hU) hsub hP
    ((hψ.continuousOn i).mono fun x hx => ⟨hx.1.1, hx.1.2, hx.2⟩)
    fun x hx => hψ.ne_zero i x ⟨hx.1.1, hx.1.2, hx.2⟩
  set φ : T.Index → X → ℍ[ℝ] := fun j x => if x ∈ W then T.plus j i x (f x) else ψ j x with hφ
  have hφW : ∀ j, ∀ x ∈ W, φ j x = T.plus j i x (f x) := fun j x hx => if_pos hx
  have hφV : ∀ j, ∀ x ∈ T.baseSet j ∩ (V \ ((P ∪ Q : Finset X) : Set X)), φ j x = ψ j x := by
    rintro j x ⟨hj, hxV, hxP⟩
    rw [Finset.coe_union, mem_union, not_or] at hxP
    by_cases hxW : x ∈ W
    · rw [hφW j x hxW, hfψ x ⟨subset_closure hxV, subset_closure hxW⟩ hxP.1]
      exact hψ.plus_apply j i x ⟨⟨hj, hWi (subset_closure hxW)⟩, hVU (subset_closure hxV), hxP.1⟩
    · exact if_neg hxW
  have hPQ : ∀ x ∉ ((P ∪ Q : Finset X) : Set X), x ∉ (P : Set X) ∧ x ∉ (Q : Set X) := fun x hx => by
    rwa [Finset.coe_union, mem_union, not_or] at hx
  refine ⟨V ∪ W, P ∪ Q, φ, hV.union hW, union_subset_union hEV hKW, fun q hq =>
    (Finset.mem_union.1 hq).elim (hP q) (hQ q), fun j => ?_, fun j k x hx => ?_, fun j x hx => ?_⟩
  · rintro x ⟨hj, hxVW, hxP⟩
    rcases hxVW with hxV | hxW
    · have h : ContinuousWithinAt (φ j) (T.baseSet j ∩ (V \ ((P ∪ Q : Finset X) : Set X))) x :=
        ((hψ.continuousOn j).mono fun y hy => ⟨hy.1, hVU (subset_closure hy.2.1),
          (hPQ y hy.2.2).1⟩).congr (hφV j) x ⟨hj, hxV, hxP⟩
      refine h.mono_of_mem_nhdsWithin ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hxV)] with y hy h
      exact ⟨hy.1, h, hy.2.2⟩
    · have h : ContinuousWithinAt (φ j) (T.baseSet j ∩ (W \ ((P ∪ Q : Finset X) : Set X))) x := by
        refine ContinuousOn.congr (f := fun y => T.plus j i y (f y)) ?_
          (fun y hy => hφW j y hy.2.1) x ⟨hj, hxW, hxP⟩
        exact ((T.continuousOn_plus j i).mono fun y hy =>
          ⟨hy.1, hWi (subset_closure hy.2.1)⟩).clm_apply (hf.mono fun y hy => (hPQ y hy.2.2).2)
      refine h.mono_of_mem_nhdsWithin ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hW.mem_nhds hxW)] with y hy h
      exact ⟨hy.1, h, hy.2.2⟩
  · obtain ⟨⟨hj, hk⟩, hxVW, hxP⟩ := hx
    by_cases hxW : x ∈ W
    · rw [hφW j x hxW, hφW k x hxW]
      exact T.plus_plus j k i x ⟨⟨hj, hk⟩, hWi (subset_closure hxW)⟩ _
    · have hxV := hxVW.resolve_right hxW
      rw [hφV j x ⟨hj, hxV, hxP⟩, hφV k x ⟨hk, hxV, hxP⟩]
      exact hψ.plus_apply j k x ⟨⟨hj, hk⟩, hVU (subset_closure hxV), (hPQ x hxP).1⟩
  · obtain ⟨hj, hxVW, hxP⟩ := hx
    by_cases hxW : x ∈ W
    · rw [hφW j x hxW, ← norm_ne_zero_iff,
        (T.isSpinCMap j i x ⟨hj, hWi (subset_closure hxW)⟩).norm_apply, norm_ne_zero_iff]
      exact hf0 x (hPQ x hxP).2
    · have hxV := hxVW.resolve_right hxW
      rw [hφV j x ⟨hj, hxV, hxP⟩]
      exact hψ.ne_zero j x ⟨hj, hVU (subset_closure hxV), (hPQ x hxP).1⟩

/-- **Spinor fields exist**: the bundle of positive spinors has a section without zeros off finitely
many interior points. -/
theorem exists_isSpinorField (T : SpinCLift g oX) : ∃ (P : Finset X) (ψ : T.Index → X → ℍ[ℝ]),
    (∀ p ∈ P, (𝓡∂ 4).IsInteriorPoint p) ∧ T.IsSpinorField (P : Set X)ᶜ ψ := by
  classical
  have hK : ∀ x : X, ∃ (i : T.Index) (K : Set X), K ∈ 𝓝 x ∧ IsClosed K ∧ K ⊆ T.baseSet i := by
    intro x
    obtain ⟨i, hi⟩ := T.exists_mem_baseSet x
    obtain ⟨K, hK, hKc, hKi⟩ :=
      exists_mem_nhds_isClosed_subset ((T.isOpen_baseSet i).mem_nhds hi)
    exact ⟨i, K, hK, hKc, hKi⟩
  choose i K hKx hKc hKi using hK
  have step (t : Finset X) : ∃ (V : Set X) (P : Finset X) (ψ : T.Index → X → ℍ[ℝ]), IsOpen V ∧
      ⋃ x ∈ t, K x ⊆ V ∧ (∀ p ∈ P, (𝓡∂ 4).IsInteriorPoint p) ∧ T.IsSpinorField (V \ P) ψ := by
    induction t using Finset.induction_on with
    | empty =>
      refine ⟨∅, ∅, fun _ _ => 0, isOpen_empty, by simp, by simp, fun _ => ?_, ?_, ?_⟩ <;> simp
    | insert x t hx ih =>
      obtain ⟨V, P, ψ, hV, htV, hP, hψ⟩ := ih
      obtain ⟨V', Q, φ, hV', hsub, hQ, hφ⟩ := hψ.exists_extension hV
        (t.finite_toSet.isClosed_biUnion fun y _ => hKc y) htV hP (hKc x) (hKi x)
      refine ⟨V', Q, φ, hV', ?_, hQ, hφ⟩
      rw [Finset.set_biUnion_insert, union_comm]
      exact hsub
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover K hKx
  obtain ⟨V, P, ψ, -, htV, hP, hψ⟩ := step t
  refine ⟨P, ψ, hP, ?_⟩
  rw [ht, top_eq_univ, univ_subset_iff] at htV
  rwa [htV, ← compl_eq_univ_sdiff] at hψ

/-- **Every `Spin^c` structure has a pair `(J, P)`.** -/
theorem exists_hasPair (T : SpinCLift g oX) : ∃ S : AlmostComplexPair oX, T.HasPair S := by
  obtain ⟨P, ψ, hP, hψ⟩ := T.exists_isSpinorField
  obtain ⟨S, -, hS⟩ := hψ.exists_pair hP
  exact ⟨S, ψ, hS⟩

end FloerAnalysis.SpinCLift
