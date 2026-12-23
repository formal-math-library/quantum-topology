/-
Generic paths of heights that agree with a given one near the boundary.
-/
import Canon.Bridge.Proofs.Sutured.Moves.CompactPath
import Canon.Bridge.Proofs.Sutured.Moves.RelativeFunction

/-!
# Generic paths of heights relative to the boundary

Two heights with the same germ at the boundary are joined by a family of heights with this germ
on one neighbourhood of the boundary, strictly between the ends in the interior, and Morse there
but for finitely many times of one birth or death each.

## Main results

* `Sutured.Moves.exists_rel_generic_path`: the family.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Sutured.Moves

open Canon EndFlow

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M] {P : Type u} [TopologicalSpace P]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] [IsManifold (𝓡 3) ∞ P] {ι : P → M}
  {v₀ : M → EuclideanSpace ℝ (Fin 3)} {g f₀ f₁ : M → ℝ}

/-- **Heights with one germ are joined by a generic path.** The family is `g` on one neighbourhood
of the boundary at all times, is strictly between the ends in the interior, and is a Morse height
except at finitely many times, at each of which there is one birth or death. -/
theorem exists_rel_generic_path (hB : IsBoundaryPair ι v₀ g) (h₀ : IsRelFunction ι g f₀)
    (h₁ : IsRelFunction ι g f₁) :
    ∃ F : ℝ → M → ℝ, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => F q.1 q.2) ∧
      F 0 = f₀ ∧ F 1 = f₁ ∧
      (∃ O, IsOpen O ∧ (𝓡∂ 3).boundary M ⊆ O ∧ ∀ t, EqOn (F t) g O) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ y, |F t (ι y)| < 1) ∧
      ∃ T : Finset ℝ, (T : Set ℝ) ⊆ Ioo 0 1 ∧
        (∀ t ∈ Icc (0 : ℝ) 1, t ∉ T → IsRelFunction ι g (F t)) ∧
        ∀ t ∈ T, ∃ z, IsBirthPoint 3 (fun s y => F s (ι y)) t z ∧ ∀ x, x ≠ z →
          IsCriticalPoint (𝓡 3) (F t ∘ ι) x →
            IsNondegenerateCriticalPoint (𝓡 3) (F t ∘ ι) x := by
  have hι := hB.isInteriorModel
  have hinj := hι.isOpenEmbedding.injective
  have : T2Space P := hι.isOpenEmbedding.isEmbedding.t2Space
  obtain ⟨K, hK, hKc⟩ := mem_cocompact.1 <|
    (eventually_cocompact_of_boundary hι (h₀.eventuallyEq.and h₁.eventuallyEq)).and
      (hB.eventually_not_critical h₀.eventuallyEq)
  have hg : ∀ y ∉ K, f₀ (ι y) = g (ι y) ∧ f₁ (ι y) = g (ι y) := fun y hy => (hKc hy).1
  obtain ⟨F, hF, hF0, hF1, ⟨L, hL, hKL, hFL⟩, hFlt, T, hT, hmorse, hbirth⟩ :=
    exists_generic_path_of_compact h₀.isMorse h₁.isMorse hK
      (fun y hy => (hg y hy).2.trans (hg y hy).1.symm) (fun y hy => (hKc hy).2) h₀.abs_lt h₁.abs_lt
  set G : ℝ → M → ℝ := fun t => Function.extend ι (F t) g
  have hGi : ∀ t y, G t (ι y) = F t y := fun t y => hinj.extend_apply _ _ y
  have hout : ∀ t, ∀ q ∈ (ι '' L)ᶜ, G t q = g q := fun t q hq => by
    by_cases h : q ∈ range ι
    · obtain ⟨y, rfl⟩ := h
      have hyL : y ∉ L := fun hy => hq (mem_image_of_mem ι hy)
      rw [hGi, hFL t y hyL]
      exact (hg y fun hy => hyL (hKL hy)).1
    · exact Function.extend_apply' _ _ _ fun ⟨y, hy⟩ => h ⟨y, hy⟩
  have hO : IsOpen (ι '' L)ᶜ := (hL.image hι.contMDiff.continuous).isClosed.isOpen_compl
  have hbd : (𝓡∂ 3).boundary M ⊆ (ι '' L)ᶜ := by
    rintro q hq ⟨y, -, rfl⟩
    rw [← ModelWithCorners.compl_interior] at hq
    exact hq (hι.mem_interior y)
  have hGs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × M => G q.1 q.2 := by
    rintro ⟨t, q⟩
    by_cases hq : q ∈ ι '' L
    · obtain ⟨y, -, rfl⟩ := hq
      have hl := hι.isLocalDiffeomorph y
      refine ((hF _).comp (t, ι y) (contMDiffAt_fst.prodMk
        (hl.localInverse_contMDiffAt.comp (t, ι y) contMDiffAt_snd))).congr_of_eventuallyEq ?_
      filter_upwards [continuousAt_snd.eventually
        (hl.localInverse.open_source.mem_nhds hl.localInverse_mem_source)] with z hz
      show G z.1 z.2 = F z.1 (hl.localInverse z.2)
      rw [← hGi]
      exact congrArg (G z.1) (hl.localInverse_right_inv hz).symm
    · exact ((hB.contMDiff_height.comp contMDiff_snd) (t, q)).congr_of_eventuallyEq
        (mem_of_superset ((hO.preimage continuous_snd).mem_nhds hq) fun z hz => hout z.1 z.2 hz)
  have hGcomp : ∀ t, G t ∘ ι = F t := fun t => funext (hGi t)
  have hends : ∀ {f : M → ℝ} {t : ℝ}, IsRelFunction ι g f → F t = f ∘ ι → G t = f :=
      fun {f t} hf h => funext fun q => by
    by_cases hq : q ∈ range ι
    · obtain ⟨y, rfl⟩ := hq
      rw [hGi, h, comp_apply]
    · have hqb : q ∈ (𝓡∂ 3).boundary M := by
        rwa [← ModelWithCorners.compl_interior, mem_compl_iff, ← hι.range_eq]
      rw [hout t q (hbd hqb), hf.eventuallyEq.self_of_nhdsSet hqb]
  refine ⟨G, hGs, hends h₀ hF0, hends h₁ hF1, ⟨_, hO, hbd, fun t q hq => hout t q hq⟩,
    fun t ht y => by rw [hGi]; exact hFlt t ht y, T, hT, fun t ht htT => ?_, fun t ht => ?_⟩
  · exact ⟨hGs.comp (contMDiff_const.prodMk contMDiff_id),
      eventually_of_mem (hO.mem_nhdsSet.2 hbd) fun q hq => hout t q hq,
      fun y => by rw [hGi]; exact hFlt t ht y, hGcomp t ▸ hmorse t ht htT⟩
  · obtain ⟨z, hz, hzu⟩ := hbirth t ht
    refine ⟨z, ?_, by simpa only [hGcomp] using hzu⟩
    rwa [show (fun s y => G s (ι y)) = F from funext hGcomp]

end Sutured.Moves

end
