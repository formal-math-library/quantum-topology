import Canon.CobordismGeneral.FramedFunctions.Proofs.Euclidean.GraphBox.Basic
import Canon.CobordismGeneral.FramedFunctions.Proofs.Euclidean.UniformlyRegular

/-!
# Graph boxes on convex sets with uniformly regular block

Over a convex set of variables on which the block of the first coordinates is uniformly regular
the zeros of the first partial derivatives are the graph of one section, whatever the family.

## Main results

* `CobordismGeneral.FramedFunctions.Euclidean.IsUniformlyRegular.exists_isGraphBox`.
-/

open Set Filter Canon.Bordism
open scoped Topology

noncomputable section

namespace CobordismGeneral.FramedFunctions.Euclidean

variable {m r l : ℕ} {f : Point (m + r) l → ℝ} {U : Set (Point (m + r) l)}

/-- **A convex set with uniformly regular block is a graph box.** -/
theorem IsUniformlyRegular.exists_isGraphBox (hU : IsOpen U) (hf : IsSmoothAlongFibres f U)
    {C : Set (Fin (m + r) → ℝ)} (hC : IsOpen C) (hconv : Convex ℝ C)
    {B : Set (stdSimplex ℝ (Fin (l + 1)))} (hB : IsOpen B) (hCU : C ×ˢ B ⊆ U)
    (hreg : IsUniformlyRegular f m (C ×ˢ B)) :
    ∃ (D : Set (Point r l)) (σ : Point r l → Fin (m + r) → ℝ),
      IsGraphBox f (C ×ˢ B) D σ := by
  classical
  let D : Set (Point r l) := {v | v.2 ∈ B ∧ ∃ x ∈ C, tailCoord m r x = v.1 ∧
    ∀ u ∈ flag (m + r) m, fibreDeriv f (x, v.2) u = 0}
  let σ : Point r l → Fin (m + r) → ℝ := fun v ↦ if h : v ∈ D then h.2.choose else 0
  have hσ : ∀ v ∈ D, σ v ∈ C ∧ tailCoord m r (σ v) = v.1 ∧
      ∀ u ∈ flag (m + r) m, fibreDeriv f (σ v, v.2) u = 0 := fun v hv ↦ by
    simpa only [σ, dif_pos hv] using hv.2.choose_spec
  have huniq : ∀ v ∈ D, ∀ x ∈ C, tailCoord m r x = v.1 →
      (∀ u ∈ flag (m + r) m, fibreDeriv f (x, v.2) u = 0) → x = σ v := by
    intro v hv x hx ht hd
    refine IsUniformlyRegular.eq_of_sub_mem_flag hU hf hconv (p := v.2)
      (fun y hy ↦ hCU ⟨hy, hv.1⟩) (hreg.mono fun q hq ↦ ⟨hq.1, hq.2.symm ▸ hv.1⟩) hx (hσ v hv).1
      (mem_flag_iff_tailCoord.2 (by rw [map_sub, ht, (hσ v hv).2.1, sub_self])) hd (hσ v hv).2.2
  have hloc : ∀ v ∈ D, ∃ W, IsOpen W ∧ v ∈ W ∧ W ⊆ D ∧ IsSmoothAlongFibres σ W := fun v hv ↦ by
    obtain ⟨V₁, D₁, σ₁, hbox, hqV, hV₁⟩ := Euclidean.exists_isGraphBox (hC.prod hB)
      (hf.mono hCU) (q₀ := (σ v, v.2)) ⟨(hσ v hv).1, hv.1⟩ (hσ v hv).2.2
      (hreg.regular ⟨(hσ v hv).1, hv.1⟩)
    have hvD : v ∈ D₁ := by simpa [(hσ v hv).2.1] using ((hbox.zero_iff _ hqV).1 (hσ v hv).2.2).1
    have hin : ∀ w ∈ D₁, σ₁ w ∈ C ∧ w ∈ D := fun w hw ↦ by
      have h := hV₁ (hbox.section_mem w hw)
      exact ⟨h.1, h.2, σ₁ w, h.1, hbox.tail_section w hw,
        (hbox.isBlockGraph.fibreDeriv_apply_eq_zero w hw :)⟩
    refine ⟨D₁, hbox.isOpen_domain, hvD, fun w hw ↦ (hin w hw).2,
      hbox.smooth_section.congr hbox.isOpen_domain fun w hw ↦ (huniq w (hin w hw).2 _ (hin w hw).1
        (hbox.tail_section w hw) (hbox.isBlockGraph.fibreDeriv_apply_eq_zero w hw)).symm⟩
  refine ⟨D, σ, hC.prod hB, isOpen_iff_forall_mem_open.2 fun v hv ↦ ?_, hf.mono hCU,
    IsSmoothAlongFibres.of_local fun v hv ↦ ?_, fun v hv ↦ (hσ v hv).2.1,
    fun v hv ↦ ⟨(hσ v hv).1, hv.1⟩, fun q hq ↦ ?_, fun q hq ↦ hreg.regular hq⟩
  · obtain ⟨W, hW, hvW, hWD, -⟩ := hloc v hv
    exact ⟨W, hWD, hW, hvW⟩
  · obtain ⟨W, hW, hvW, -, hWs⟩ := hloc v hv
    exact ⟨W, hW, hvW, hWs⟩
  · refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hD : (tailCoord m r q.1, q.2) ∈ D := ⟨hq.2, q.1, hq.1, rfl, h⟩
      exact ⟨hD, huniq _ hD q.1 hq.1 rfl h⟩
    · have h' := (hσ _ h.1).2.2
      rwa [← h.2] at h'

end CobordismGeneral.FramedFunctions.Euclidean
