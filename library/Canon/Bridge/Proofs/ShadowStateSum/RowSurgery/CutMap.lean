import Canon.Trisection.Proofs.ChainMail.Picture.Rings

/-!
# The cut of the arches as a cut map

The explicit cut of the arches, equal to the gluing map off them, is a cut map: its fibres and
one inclusion of its image are those found for the picture of a trisection.  Where orientations are
compared the value off the arches is needed.

## Main results

* `Canon.CraneYetter.ArchSystem.isCutMap_cutMap`
-/

open Set Metric Function Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace Canon.CraneYetter.ArchSystem

open Link Link.IsOpenTubeFamily
open Canon.Manifold.CollaredDisc (direction coe_direction contMDiffOn_direction)

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {L : Link} {κ : Type} {A : ArchSystem L κ} {M : Type} [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M}
  {ψ : SphereThree → M} {σ : Fin L.numComponents → ℝ × ℂ → M}

/-- The explicit cut of the arches in a result of surgery is a cut map. -/
theorem isCutMap_cutMap [T2Space M] [Finite κ] (g : L.IsSurgeryGluing o A.tube ψ σ) :
    IsCutMap A (A.cutMap ψ σ) ψ σ := by
  have hout : ∀ q, q ∈ (⋃ i, sphereTube A.tube i '' {p | ‖p.2‖ < 1})ᶜ ↔
      ¬∃ i, ∃ p : Circle × ℂ, ‖p.2‖ < 1 ∧ sphereTube A.tube i p = q := fun q => by
    simp only [mem_compl_iff, mem_iUnion, mem_image, mem_ofPred_eq]
  have hcase := fun q hq => cases_of_mem_cutExterior A (q := q) hq
  have hwin : ∀ {t x}, x ∈ windowOutside → A.cutMap ψ σ (A.archMap t x) = A.windowMap ψ σ t x :=
    fun hx => cutMap_archMap hx.1
  refine ⟨continuousOn_cutMap g,
    Subset.antisymm ?_ (HandleCalculus.ChainMail.cutImage_subset_image A g),
    fun q hq q' hq' => HandleCalculus.ChainMail.cutMap_eq_iff A g hq hq', fun j hj q hq => ?_⟩
  · rintro _ ⟨q, hq, rfl⟩
    rcases hcase q hq with ⟨t, x, hx, hh, rfl⟩ | ⟨hw, hn⟩
    · rw [hwin hx, windowMap]
      split_ifs with hd
      · exact .inl ⟨_, (hout _).2 (cutPoint_notMem_openTubes hx hh hd), rfl⟩
      · refine .inr (mem_iUnion.2 ⟨t, _, ?_, rfl⟩)
        show ‖_ * _‖ ≤ 1
        rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_real, norm_norm, Real.norm_eq_abs,
          abs_of_nonneg (by linarith [one_sixth_le_norm_cutOffset hx])]
        nlinarith [div_self_le_one ‖x.1‖, norm_nonneg x.1, one_sixth_le_norm_cutOffset hx]
    · exact .inl ⟨q, (hout q).2 hn, (cutMap_of_notMem_window A hw).symm⟩
  · intro b a e hm
    rcases hcase q hq with ⟨t, x, hx, hh, rfl⟩ | ⟨hw, -⟩
    · have hu : 1 ≤ |x.2| := not_lt.1 fun h => hm (mem_iUnion.2 ⟨t, x, ⟨hx.1.1, h⟩, rfl⟩)
      obtain ⟨hz, hvert⟩ := A.mem_strandBoundary t x hx.1 j hj b a e.symm
      obtain ⟨b', hb'⟩ := hvert (cutPlane x).2
        (ArchModel.cut_mem (mem_outside_of_mem_windowOutside hx)).2.1
      refine ⟨b', ?_⟩
      have h1 : (cutPlane x).1 = ‖x.1‖ := ArchModel.cut_fst hu
      have hd : 1 / 3 ≤ ‖cutOffset x‖ := by
        have := Complex.abs_re_le_norm (cutOffset x)
        simp only [cutOffset, h1] at this ⊢
        linarith [neg_le_abs (‖x.1‖ - 1)]
      rw [hwin hx, windowMap, if_pos hd, hb']
      exact congrArg (fun y => ψ (A.archMap t y)) (Prod.ext (fst_cutPoint_of_one_le hu) rfl)
    · exact ⟨b, by rw [cutMap_of_notMem_window A hw, e]⟩

end Canon.CraneYetter.ArchSystem

end
