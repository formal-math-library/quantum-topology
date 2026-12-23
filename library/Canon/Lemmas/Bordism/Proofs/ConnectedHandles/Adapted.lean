/-
Adapted Morse functions without extrema on connected bordisms.
-/
import Canon.Bordism.Morse
import Canon.Lemmas.Bordism.Proofs.ConnectedHandles.BandCopy
import Canon.Lemmas.Bordism.Proofs.ConnectedHandles.Height
import Canon.Lemmas.Bordism.Proofs.ConnectedHandles.NoExtremum
import Canon.Lemmas.Bordism.Proofs.ConnectedHandles.Ordered
import Canon.Lemmas.Manifold.FiberwiseCritical
import Canon.Lemmas.Manifold.MorseInvariance

/-!
# Adapted Morse functions without extrema

A connected bordism of dimension at least three with both ends non-empty has an adapted Morse
function all of whose indices lie strictly between zero and the dimension: so it has a handle
decomposition without zero-handles and without top handles.  The function is made on the closed
double, where the part of the bordism between two levels inside the collars is a connected band,
and brought back.

## Main results

* `BordismB.exists_adaptedMorseFunction_no_extremum`: the function.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace BordismB

open Canon HandleCalculus

variable {m : ℕ} {M N : ClosedOrientedManifold m}

/-- **No extrema.**  A connected bordism of dimension at least three with non-empty ends has an
adapted Morse function, the collar coordinates near the ends, whose critical points all have
index strictly between zero and the dimension, with a Morse chart at each and with values
separated by levels according to the index. -/
theorem exists_adaptedMorseFunction_no_extremum (hm : 2 ≤ m) (W : BordismB M N)
    [ConnectedSpace W.carrier] [Nonempty M.carrier] [Nonempty N.carrier] :
    ∃ (F : AdaptedMorseFunction W) (δ : ℝ) (t : ℕ → ℝ), IsCollaredHeight W F.toFun δ ∧
      StrictMono t ∧ δ < t 1 ∧ t (m + 1) < 1 - δ ∧
      ∀ x, Manifold.IsCriticalPoint (𝓡∂ (m + 1)) F.toFun x →
        ∃ i, 1 ≤ i ∧ i ≤ m ∧ F.toFun x ∈ Ioo (t i) (t (i + 1)) ∧
          ∃ φ : OpenPartialHomeomorph W.carrier (EuclideanSpace ℝ (Fin (m + 1))),
            x ∈ φ.source ∧ φ x = 0 ∧
              ContMDiffOn (𝓡∂ (m + 1)) (𝓡 (m + 1)) ∞ φ φ.source ∧
              ContMDiffOn (𝓡 (m + 1)) (𝓡∂ (m + 1)) ∞ φ.symm φ.target ∧
              ∀ y ∈ φ.source, F.toFun y = F.toFun x + morseForm i (φ y) := by
  classical
  obtain ⟨f, δ, hfa, hh, hreg⟩ := exists_isCollaredHeight W
  obtain ⟨X, _, _, _, _, _, j, g₃, O, hB⟩ :=
    hh.exists_isBandCopy hfa.isMorse.1 hfa.isMorse.2 hreg
  have hband₃ := hB.isBand
  have hinj₃ : ∀ u ∈ {z | Canon.IsCriticalPoint (𝓡 (m + 1)) g₃ z} ∩ O,
      ∃ w, j w = u ∧ Canon.IsCriticalPoint (𝓡∂ (m + 1)) f w := by
    rintro u ⟨hu, hu'⟩
    obtain ⟨w, hw, rfl⟩ := hB.eq_image.subset hu'
    exact ⟨w, rfl, (hB.isCriticalPoint_iff w hw).1 hu⟩
  obtain ⟨g₄, hg₄, hband₄, hg₄out, hg₄cr, hg₄idx⟩ :=
    hband₃.exists_no_extremum hm hB.isMorse (fun u hu v hv e => by
      obtain ⟨u, rfl, hu'⟩ := hinj₃ u hu
      obtain ⟨v, rfl, hv'⟩ := hinj₃ v hv
      rw [hB.apply_eq u hu', hB.apply_eq v hv'] at e
      rw [hfa.injOn_criticalPoints hu' hv' e]) hB.exists_index
  -- in the order of the indices
  obtain ⟨g, t, hg, hband, hgord, hgcr, hgidx, hginj, htmono, ht0, htm, hgval⟩ :=
    hband₄.exists_ordered hg₄ (by
      rintro u ⟨hu, huO⟩ v ⟨hv, hvO⟩ e
      obtain ⟨hu₃, heu⟩ := hg₄cr _ hu
      obtain ⟨hv₃, hev⟩ := hg₄cr _ hv
      obtain ⟨u, rfl, hu'⟩ := hinj₃ u ⟨hu₃, huO⟩
      obtain ⟨v, rfl, hv'⟩ := hinj₃ v ⟨hv₃, hvO⟩
      rw [heu.eq_of_nhds, hev.eq_of_nhds, hB.apply_eq u hu', hB.apply_eq v hv'] at e
      rw [hfa.injOn_criticalPoints hu' hv' e])
      fun p hp => let ⟨i, hi⟩ := hB.exists_index p (hg₄cr p hp).1
        ⟨i, (Cerf.hasMorseIndex_congr (hg₄cr p hp).2).2 hi⟩
  -- back on the bordism
  have hδ := hh.pos
  obtain ⟨F, hFh, hFin, -, -, hFcr⟩ := hB.exists_adapted hh hfa.isMorse.1 (half_pos hδ)
    (half_lt_self hδ) hg hband (fun z hz => (hgord z hz).trans (hg₄out z hz)) hginj
  refine ⟨F, δ / 2, t, hFh, htmono, ht0.trans (htmono zero_lt_one),
    lt_of_le_of_lt (htmono.monotone (Nat.le_succ _)) htm, fun x hx => ?_⟩
  obtain ⟨hxb, hxg, -⟩ := hFcr x hx
  have hx₄ := (hgcr _).1 hxg
  obtain ⟨i, hi₄, hi1, him⟩ := hg₄idx _ (hB.eq_image ▸ ⟨x, hxb, rfl⟩) hx₄
  obtain ⟨-, χ, hχ⟩ := hgidx _ i hx₄ hi₄
  have hl := hB.isLocalDiffeomorphAt x (hh.isInteriorPoint
    ⟨(half_pos hδ).trans hxb.1, by linarith [hxb.2]⟩)
  set e := hl.localInverse.symm.toOpenPartialHomeomorph
  have hej : ∀ y ∈ e.source, e y = j y := fun y hy => by
    have h1 := hl.localInverse_right_inv (e.map_source hy)
    rwa [show hl.localInverse (e y) = y from e.left_inv hy, eq_comm] at h1
  set φ := (e.trans χ).restrOpen {w | f w ∈ Ioo (δ / 2) (1 - δ / 2)}
    (isOpen_Ioo.preimage hfa.isMorse.1.continuous)
  refine ⟨i, hi1, him, ?_, φ, ⟨⟨hl.localInverse_mem_target, ?_⟩, hxb⟩, ?_, ?_, ?_, fun y hy => ?_⟩
  · show F.toFun x ∈ _
    rw [(hFin x hxb).eq_of_nhds]
    exact hgval _ (hB.eq_image ▸ ⟨x, hxb, rfl⟩) i hx₄ hi₄
  · show e x ∈ χ.source
    rw [hej x hl.localInverse_mem_target]
    exact hχ.2.1
  · show χ (e x) = 0
    rw [hej x hl.localInverse_mem_target]
    exact hχ.2.2.1
  · exact (contMDiffOn_of_mem_maximalAtlas hχ.1).comp
      (hl.localInverse.contMDiffOn_invFun.mono fun y hy => hy.1.1) fun y hy => hy.1.2
  · exact hl.localInverse.contMDiffOn_toFun.comp
      ((contMDiffOn_symm_of_mem_maximalAtlas hχ.1).mono fun y hy => hy.1.1) fun y hy => hy.1.2
  · show F.toFun y = F.toFun x + morseForm i (χ (e y))
    rw [(hFin y hy.2).eq_of_nhds, (hFin x hxb).eq_of_nhds]
    simp only [Function.comp_apply]
    rw [← hej y hy.1.1]
    exact hχ.2.2.2 _ hy.1.2

end BordismB
