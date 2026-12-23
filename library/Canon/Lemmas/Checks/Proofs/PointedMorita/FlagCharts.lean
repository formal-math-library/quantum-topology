import Canon.Topology.Stratified.Filtered

/-!
# The strata of a filtered space with basic neighbourhoods

In a basic neighbourhood `ℝ^p × C(L)` centred at a point of the stratum `p` this stratum is
`ℝ^p` times the cone point.  So a stratum all of whose points have basic neighbourhoods is a
topological manifold.

## Main results

* `Topology.nonempty_chartedSpace_of_isBasicNbhd`: the stratum `p` has charts in `ℝ^p`.
-/

universe u

namespace Topology

/-- Only the cone point lies in the stratum `p` of `ℝ^p × C(L)`. -/
theorem eq_apex_of_coneLevel_eq {L : Type u} {p : ℕ} {sL : L → ℕ} {c : OpenCone L}
    (h : coneLevel p sL c = p) : c = OpenCone.apex := by
  obtain rfl | ⟨t, l, ht, rfl⟩ := OpenCone.eq_apex_or_eq_mk c
  · rfl
  · exact absurd ((if_neg ht.ne').symm.trans h) (by omega)

/-- If every point of a filtered space has a basic neighbourhood, then the stratum `p` has charts in
`ℝ^p`. -/
theorem nonempty_chartedSpace_of_isBasicNbhd {X : Type u} [TopologicalSpace X] {s : X → ℕ}
    {P : ℕ → ∀ (L : Type u) [TopologicalSpace L], (L → ℕ) → Prop}
    (h : ∀ x, ∃ U, IsBasicNbhd P s U x) (p : ℕ) :
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin p)) {x // s x = p}) := by
  have hc (x : {x // s x = p}) :
      ∃ c : OpenPartialHomeomorph {x // s x = p} (EuclideanSpace ℝ (Fin p)), x ∈ c.source := by
    obtain ⟨x, rfl⟩ := x
    obtain ⟨U, hx, L, _, _, sL, e, _, hs, he⟩ := h x
    let f (v : EuclideanSpace ℝ (Fin (s x))) : {y // s y = s x} :=
      ⟨e.symm (v, OpenCone.apex), by rw [hs, e.apply_symm_apply]; rfl⟩
    have hf : IsOpenEmbedding f := by
      have hv : IsEmbedding (Subtype.val ∘ e.symm ∘ fun v => (v, OpenCone.apex)) :=
        IsEmbedding.subtypeVal.comp (e.symm.isEmbedding.comp (isEmbedding_prodMkLeft _))
      refine ⟨.of_comp (by fun_prop) continuous_subtype_val hv, ?_⟩
      convert U.isOpen.preimage continuous_subtype_val using 1
      ext y
      refine ⟨?_, fun hy => ?_⟩
      · rintro ⟨v, rfl⟩
        exact (e.symm _).2
      · have := eq_apex_of_coneLevel_eq ((hs ⟨y, hy⟩).symm.trans y.2)
        exact ⟨(e ⟨y, hy⟩).1, Subtype.ext (by simp [f, ← this])⟩
    exact ⟨(hf.toOpenPartialHomeomorph f).symm, 0, trivial, Subtype.ext (by simp [f, ← he])⟩
  choose c hc using hc
  exact ⟨⟨Set.range c, c, hc, fun x => ⟨x, rfl⟩⟩⟩

end Topology
