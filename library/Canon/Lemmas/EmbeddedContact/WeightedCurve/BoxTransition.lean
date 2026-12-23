/-
Changes between coordinates of the product of the line with a three-manifold.
-/
import Canon.Lemmas.EmbeddedContact.WeightedCurve.BoxChart

/-!
# Changes of coordinates

Coordinates of the product of the line with a three-manifold may be translated along the line.  The
changes between two systems of coordinates, on compact sets and for all translations, have a common
Lipschitz constant.

## Main result

* `EmbeddedContact.IsBox.exists_mem_ball_raise_eq`
-/

open Metric Set FarFloer.Taubes
open scoped ContDiff Manifold Topology

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {X X' : M → ℝ × Space →L[ℝ] ℝ × Space}
  {Φ Φ' : ℂ × ℂ → ℝ × M} {J J' : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {K K' V V' : Set (ℂ × ℂ)}

/-- **Changes of coordinates** have a common Lipschitz constant for all translations. -/
theorem IsBox.exists_mem_ball_raise_eq (hΦ : IsBox X V Φ J) (hΦ' : IsBox X' V' Φ' J')
    (hV : IsOpen V) (hV' : IsOpen V') (hK : IsCompact K) (hKV : K ⊆ V) (hK' : IsCompact K')
    (hKV' : K' ⊆ V') : ∃ L δ : ℝ, 0 < L ∧ 0 < δ ∧ ∀ s s', ∀ x ∈ K, ∀ x' ∈ K',
      raise s (Φ x) = raise s' (Φ' x') → ∀ ρ ≤ δ, ∀ y ∈ ball x ρ,
        ∃ y' ∈ ball x' (L * ρ), raise s (Φ y) = raise s' (Φ' y') := by
  obtain ⟨Θ, hΘs, hΘt, -, hΘΦ, hΘ, -⟩ := hΦ'.exists_openPartialHomeomorph hV'
  -- the change of coordinates
  have h1 : ContMDiffOn 𝓘(ℝ, ℝ × ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      (fun q : ℝ × ℂ × ℂ => raise q.1 (Φ q.2)) (univ ×ˢ V) := by
    have h2 : ContMDiffOn 𝓘(ℝ, ℝ × ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
        (fun q : ℝ × ℂ × ℂ => Φ q.2) (univ ×ˢ V) :=
      hΦ.contMDiffOn.comp contDiff_snd.contMDiff.contMDiffOn fun q hq => hq.2
    exact ((contMDiff_fst.comp_contMDiffOn h2).add contDiff_fst.contMDiff.contMDiffOn).prodMk
      (contMDiff_snd.comp_contMDiffOn h2)
  set W : Set (ℝ × ℂ × ℂ) := univ ×ˢ V ∩ (fun q => raise q.1 (Φ q.2)) ⁻¹' Θ.source
  have hW : IsOpen W := h1.continuousOn.isOpen_inter_preimage (isOpen_univ.prod hV) Θ.open_source
  have h2 : ContDiffOn ℝ ∞ (fun q : ℝ × ℂ × ℂ => Θ (raise q.1 (Φ q.2))) W :=
    contMDiffOn_iff_contDiffOn.1 (hΘ.comp (h1.mono inter_subset_left) inter_subset_right)
  -- the compact set of the translations and the points with coordinates in both sets
  have h3 : IsCompact {q ∈ K ×ˢ K' | (Φ q.1).2 = (Φ' q.2).2} :=
    (hK.prod hK').of_isClosed_subset ((hK.isClosed.prod hK'.isClosed).isClosed_eq
      (continuous_snd.comp_continuousOn (hΦ.contMDiffOn.continuousOn.comp continuousOn_fst
        fun q hq => hKV hq.1))
      (continuous_snd.comp_continuousOn (hΦ'.contMDiffOn.continuousOn.comp continuousOn_snd
        fun q hq => hKV' hq.2))) (sep_subset _ _)
  have h4 : IsCompact ((fun q : (ℂ × ℂ) × ℂ × ℂ => ((Φ' q.2).1 - (Φ q.1).1, q.1)) ''
      {q ∈ K ×ˢ K' | (Φ q.1).2 = (Φ' q.2).2}) := by
    refine h3.image_of_continuousOn (ContinuousOn.prodMk (ContinuousOn.sub ?_ ?_) continuousOn_fst)
    · exact continuous_fst.comp_continuousOn (hΦ'.contMDiffOn.continuousOn.comp continuousOn_snd
        fun q hq => hKV' hq.1.2)
    · exact continuous_fst.comp_continuousOn (hΦ.contMDiffOn.continuousOn.comp continuousOn_fst
        fun q hq => hKV hq.1.1)
  set T := (fun q : (ℂ × ℂ) × ℂ × ℂ => ((Φ' q.2).1 - (Φ q.1).1, q.1)) ''
    {q ∈ K ×ˢ K' | (Φ q.1).2 = (Φ' q.2).2}
  have hT : T ⊆ W := by
    rintro _ ⟨⟨x, x'⟩, ⟨⟨hx, hx'⟩, h5⟩, rfl⟩
    refine ⟨⟨mem_univ _, hKV hx⟩, hΘs ▸ ⟨x', hKV' hx', Prod.ext ?_ h5.symm⟩⟩
    simp [raise]
  obtain ⟨δ, hδ, hδW⟩ := h4.exists_cthickening_subset_open hW hT
  obtain ⟨L, hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact (h4.cthickening (r := δ))
    fun q hq => by
      obtain ⟨L, t, ht, h5⟩ := ContDiffAt.exists_lipschitzOnWith
        ((h2.contDiffAt (hW.mem_nhds (hδW hq))).of_le (by simp))
      exact ⟨L, t, mem_nhdsWithin_of_mem_nhds ht, h5⟩
  refine ⟨L + 1, δ, by positivity, hδ, fun s s' x hx x' hx' h ρ hρ y hy => ?_⟩
  have h5 : (Φ x).1 + s = (Φ' x').1 + s' := congrArg Prod.fst h
  have h6 : (Φ x).2 = (Φ' x').2 := (congrArg Prod.snd h :)
  have h7 : (s - s', x) ∈ T := ⟨(x, x'), ⟨⟨hx, hx'⟩, h6⟩, Prod.ext (by simp; linarith) rfl⟩
  have h8 : (s - s', y) ∈ cthickening δ T := by
    refine closedBall_subset_cthickening h7 δ (mem_closedBall.2 ?_)
    rw [Prod.dist_eq, dist_self]
    exact max_le hδ.le ((mem_ball.1 hy).le.trans hρ)
  have h9 : Θ (raise (s - s') (Φ x)) = x' := by
    rw [show raise (s - s') (Φ x) = Θ.symm x' from hΘΦ ▸ Prod.ext (by simp [raise]; linarith) h6]
    exact Θ.right_inv (hΘt ▸ hKV' hx')
  have h10 : dist (s - s', y) (s - s', x) = dist y x := by
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
  refine ⟨Θ (raise (s - s') (Φ y)), mem_ball.2 ?_, ?_⟩
  · have h11 := hL.dist_le_mul _ h8 _ (self_subset_cthickening T h7)
    rw [h9, h10] at h11
    have h12 := mul_lt_mul_of_pos_left (mem_ball.1 hy) (show (0 : ℝ) < L + 1 by positivity)
    linarith [dist_nonneg (x := y) (y := x)]
  · rw [← hΘΦ, Θ.left_inv (hδW h8).2]
    exact Prod.ext (by simp [raise]; ring) rfl

end EmbeddedContact
