/-
A section of index zero at a regular fibre extends over it.
-/
import Canon.Lemmas.Manifold3.SeifertFibred.FibreHomeomorph

/-!
# Extending a section over a regular fibre

## Main results

* `Export.exists_isSectionOn_erase`: a section of index zero at the centre of a tube of
  multiplicity one is changed near the centre into one that is defined there, with the other
  indices kept.
-/

open Set Filter Topology Metric Manifold3
open scoped Manifold

namespace Export

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] [T2Space M] {o : Manifold.Orientation (𝓡 3) M} {S : SeifertFibration M}
  {p : ℤ} {φ : ℂ × Circle → M} {j : ℂ → Quotient S.fibres} {E : Set (Quotient S.fibres)}
  {s : Quotient S.fibres → M}

/-- **Index zero at a regular fibre.** -/
theorem exists_isSectionOn_erase (h : S.IsTubeChart p 1 φ j) (hpos : IsPositiveAt o φ (0, 1))
    (hs : S.IsSectionOn univ E s) (hd : S.HasIndex o s (j 0) 0) :
    ∃ s', S.IsSectionOn univ (E \ {j 0}) s' ∧
      ∀ b ∈ E, b ≠ j 0 → ∀ d, S.HasIndex o s b d → S.HasIndex o s' b d := by
  classical
  have := S.t2Space_fibreSpace
  have hj := h.isOpenEmbedding
  obtain ⟨δ, c', hδ, hsub, hc', hcs', hci⟩ := h.exists_hasIndex hpos hs univ_mem
  have hw' : Circle.winding (fun v => (c' v).2) 0 δ = 0 := hci.unique hd
  obtain ⟨δ', hδ', hδE⟩ := nhds_basis_closedBall.mem_iff.1 (Filter.inter_mem
    (hj.continuous.continuousAt.preimage_mem_nhds
      (((hs.finite.sdiff : (E \ {j 0}).Finite).isClosed).isOpen_compl.mem_nhds
        fun h0 => h0.2 rfl))
    (closedBall_mem_nhds (0 : ℂ) hδ))
  let ej := hj.toOpenPartialHomeomorph j
  have hej : ∀ v, ej.symm (j v) = v := fun v => hj.toOpenPartialHomeomorph_left_inv
  let s₀ : Quotient S.fibres → M := fun b => φ (ej.symm b, 1)
  have hproj : ∀ v : ℂ, tubeProj p 1 (v, (1 : Circle)) = v := fun v => by simp [tubeProj]
  have hδsub : closedBall (0 : ℂ) δ' \ {0} ⊆ closedBall 0 δ \ {0} :=
    fun v hv => ⟨(hδE hv.1).2, hv.2⟩
  obtain ⟨r, hr, hrδ⟩ : ∃ r : ℝ, 0 < r ∧ 2 * r < δ' := ⟨δ' / 4, by linarith, by linarith⟩
  have hrδ' : r ≤ δ := by
    have h0 : ((r : ℝ) : ℂ) ∈ closedBall (0 : ℂ) δ' := by
      simp [abs_of_pos hr]
      linarith
    simpa [abs_of_pos hr] using (hδE h0).2
  obtain ⟨s'', hs'', hnear, hout⟩ := S.exists_eqOn_of_winding_eq h hs (s := s₀)
    (c := fun v => (v, 1)) (c' := c') hr hrδ (by fun_prop) (hc'.mono (hδsub.trans hsub))
    (fun v hv => ⟨hproj v, by simp [s₀, hej]⟩) (fun v hv => hcs' v (hsub (hδsub hv)))
    (by
      rw [winding_snd_eq hr hrδ' (hc'.mono hsub), hw']
      exact Circle.winding_eq_zero hr.le continuousOn_const)
  let s' := Function.update s'' (j 0) (s₀ (j 0))
  have hK : IsClosed (j '' closedBall 0 (2 * r)) :=
    ((isCompact_closedBall _ _).image hj.continuous).isClosed
  have hs₀ : ContinuousAt s₀ (j 0) := by
    rw [← hj.continuousAt_iff]
    have : s₀ ∘ j = fun v => φ (v, 1) := funext fun v => by simp [s₀, hej]
    rw [this]
    exact (h.isTube.isOpenEmbedding.continuous.comp (by fun_prop)).continuousAt
  refine ⟨s', ⟨hs.finite.sdiff, fun b hb => ?_, fun b hb => ?_⟩, fun b hbE hb d hbd => ?_⟩
  · refine ContinuousAt.continuousWithinAt ?_
    rcases eq_or_ne b (j 0) with rfl | hne
    · refine hs₀.congr ?_
      filter_upwards [eventually_nhdsWithin_iff.1 hnear] with x hx
      rcases eq_or_ne x (j 0) with rfl | hx0
      · simp [s']
      · simp [s', hx0, hx hx0]
    · have hb' : b ∈ univ \ insert (j 0) E :=
        ⟨trivial, fun hm => hm.elim hne fun hm => hb.2 ⟨hm, hne⟩⟩
      refine (hs''.continuousOn.continuousAt
        ((isOpen_univ.sdiff hs''.finite.isClosed).mem_nhds hb')).congr ?_
      filter_upwards [isOpen_compl_singleton.mem_nhds hne] with x hx
      simp [s', Function.update_of_ne hx]
  · rcases eq_or_ne b (j 0) with rfl | hne
    · simp [s', s₀, hej, ← h.fibreMk_eq, hproj]
    · simp only [s', Function.update_of_ne hne]
      exact hs''.fibreMk_eq b ⟨trivial, fun hm => hm.elim hne fun hm => hb.2 ⟨hm, hne⟩⟩
  · refine hbd.congr ?_
    have hbK : b ∉ j '' closedBall 0 (2 * r) := by
      rintro ⟨v, hv, rfl⟩
      exact (hδE (closedBall_subset_closedBall hrδ.le hv)).1 ⟨hbE, hb⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hK.isOpen_compl.mem_nhds hbK)] with x hx
    have hx0 : x ≠ j 0 := fun e =>
      hx (e ▸ mem_image_of_mem j (mem_closedBall_self (by linarith)))
    simp only [s', Function.update_of_ne hx0]
    exact hout hx

end Export
