import Mathlib.Analysis.Complex.Circle

/-!
# Turnings of the pages of an open book

A turning of the pages of an open book is a family of homeomorphisms that starts at the identity,
fixes the binding and turns the angle of the pages at unit speed. Two turnings differ by an isotopy
that fixes the binding and carries every page to itself. So the monodromy that a turning gives on a
page is well defined up to isotopy.

## Main results

* `ComplementaryLemmas.PageTurn.exists_isotopy`
-/

open Filter Topology

namespace ComplementaryLemmas.PageTurn

variable {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M]

/-- The inverses of a continuous family of homeomorphisms of a compact space depend continuously on
the parameter. -/
theorem continuous_symm {T : Type*} [TopologicalSpace T] {H : T → M ≃ₜ M}
    (h : Continuous fun p : T × M => H p.1 p.2) :
    Continuous fun p : T × M => (H p.1).symm p.2 := by
  refine continuous_iff_continuousAt.2 fun p => le_nhds_of_unique_clusterPt fun x hx => ?_
  obtain ⟨u, hu, hx⟩ := mapClusterPt_iff_ultrafilter.1 hx
  have h1 : Tendsto (fun q : T × M => H q.1 ((H q.1).symm q.2)) u (𝓝 (H p.1 x)) :=
    (h.tendsto (p.1, x)).comp (((continuous_fst.tendsto p).mono_left hu).prodMk_nhds hx)
  simp only [Homeomorph.apply_symm_apply] at h1
  exact (H p.1).eq_symm_apply.2
    (tendsto_nhds_unique h1 ((continuous_snd.tendsto p).mono_left hu))

/-- **Two turnings of the pages differ by an isotopy** that fixes the binding `B` and leaves the
angle `π` of the pages as it is. -/
theorem exists_isotopy {B : Set M} {π : M → ℂ} {H H' : ℝ → M ≃ₜ M}
    (h : Continuous (fun p : ℝ × M => H p.1 p.2) ∧ (∀ q, H 0 q = q) ∧
      (∀ t, ∀ q ∈ B, H t q = q) ∧ ∀ t, ∀ q ∉ B, π (H t q) = Circle.exp t * π q)
    (h' : Continuous (fun p : ℝ × M => H' p.1 p.2) ∧ (∀ q, H' 0 q = q) ∧
      (∀ t, ∀ q ∈ B, H' t q = q) ∧ ∀ t, ∀ q ∉ B, π (H' t q) = Circle.exp t * π q) :
    ∃ G : ℝ → M ≃ₜ M, Continuous (fun p : ℝ × M => G p.1 p.2) ∧ (∀ q, G 0 q = q) ∧
      (∀ t, ∀ q ∈ B, G t q = q) ∧ (∀ t, ∀ q ∉ B, π (G t q) = π q) ∧
      ∀ t q, H' t q = H t (G t q) := by
  obtain ⟨hc, h0, hB, hπ⟩ := h
  obtain ⟨hc', h0', hB', hπ'⟩ := h'
  have h1 (t : ℝ) (q : M) (hq : q ∉ B) : (H t).symm (H' t q) ∉ B := fun h2 => by
    have h3 := (H t).apply_symm_apply (H' t q)
    rw [hB t _ h2] at h3
    rw [h3] at h2
    exact hq ((H' t).injective (hB' t _ h2) ▸ h2)
  refine ⟨fun t => (H' t).trans (H t).symm, (continuous_symm hc).comp (continuous_fst.prodMk hc'),
    fun q => ?_, fun t q hq => ?_, fun t q hq => ?_, fun t q => ((H t).apply_symm_apply _).symm⟩
  · exact (H 0).symm_apply_eq.2 ((h0' q).trans (h0 q).symm)
  · exact (H t).symm_apply_eq.2 ((hB' t q hq).trans (hB t q hq).symm)
  · have h2 := hπ t _ (h1 t q hq)
    rw [(H t).apply_symm_apply, hπ' t q hq] at h2
    exact (mul_left_cancel₀ (Circle.coe_ne_zero _) h2).symm

end ComplementaryLemmas.PageTurn
