/-
A node whose collar is twisted by an isotopy above the middle surface, with a map onto it.
-/
import Canon.Bridge.Proofs.Heegaard.KnotFlowDisc
import Canon.Bridge.Proofs.Heegaard.Stable.Joined
import Canon.Bridge.Proofs.Surface.MappingClass
import Canon.Lemmas.Manifold.SmoothIsotopyRefl

/-!
# The node twisted above its middle surface

An end `Ψ` of an isotopy of the middle surface of a flow gives a node with the same side below
whose collar is the old one up to height one half and is moved by `Ψ` from height one on.  A
diffeomorphism of the manifold which fixes the upper graph carries the old collar, from height
minus one on, to the new one over `Ψ` and keeps the side below.

This is bookkeeping of the proof.

## Main results

* `FloerAnalysis.MOV.exists_twistedNode`.
-/

noncomputable section

open Set Function Real Canon Canon.HeegaardFlow.MiddleSurface
open scoped Manifold ContDiff

namespace FloerAnalysis.MOV

variable {M : ClosedOrientedManifold 3}

/-- The smooth transition is at most one half up to one half. -/
private theorem smoothTransition_le_half {t : ℝ} (ht : t ≤ 1 / 2) :
    smoothTransition t ≤ 1 / 2 := by
  refine (smoothTransition.monotone ht).trans (le_of_eq ?_)
  have h : expNegInvGlue (1 / 2) ≠ 0 := (expNegInvGlue.pos_of_pos (by norm_num)).ne'
  rw [smoothTransition, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
  field_simp
  norm_num

/-- A node twisted by an isotopy above height one half, and the diffeomorphism onto it. -/
theorem exists_twistedNode {H : HeegaardFlow M} (m : H.MiddleSurface)
    {Ψ : m.surface.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ m.surface.carrier}
    (hΨ : Manifold.IsSmoothlyIsotopicRefl Ψ) :
    ∃ (N : SplittingNode M) (c : m.surface.carrier × ℝ → M.carrier)
      (S : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier),
      N.flow.zeros = H.zeros ∧ N.middle.lowSide = m.lowSide ∧
      (∀ p s t, N.flow.flow t (c (p, s)) = c (p, t + s)) ∧
      (∀ p t, t ≤ 1 / 2 → c (p, t) = m.collar (p, t)) ∧
      (∀ p t, 1 ≤ t → c (p, t) = m.collar (Ψ.symm p, t)) ∧
      (∀ q t, -1 ≤ t → S (m.collar (q, t)) = c (Ψ q, t)) ∧
      (∀ x ∈ H.highGraph, S x = x) ∧ S '' m.lowSide = m.lowSide ∧
      Manifold.IsSmoothlyIsotopicRefl S := by
  have := m.connectedSpace
  obtain ⟨F, hF, hF0, hF1⟩ := hΨ.exists_family
  set Φ : ℝ → m.surface.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ m.surface.carrier :=
    fun s => F (smoothTransition (2 * s - 1)) with hΦd
  have hΦ : ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞ fun p : ℝ × m.surface.carrier => Φ p.1 p.2 :=
    hF.comp (((smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)).contMDiff.comp
        contMDiff_fst).prodMk contMDiff_snd)
  have hΦ' := Canon.contMDiff_symm_family Φ hΦ
  have hz : ∀ {s : ℝ}, s ≤ 1 / 2 → ∀ q, Φ s q = q := fun {s} hs q => by
    simp only [hΦd, smoothTransition.zero_of_nonpos (by linarith : 2 * s - 1 ≤ 0), hF0]
  have h0 : ∀ q, Φ 0 q = q := hz (by norm_num)
  have h1 : ∀ q, (Φ 1).symm q = Ψ.symm q := fun q => by
    refine (Φ 1).symm_apply_eq.2 ?_
    show q = F (smoothTransition (2 * 1 - 1)) (Ψ.symm q)
    rw [smoothTransition.one_of_one_le (by norm_num : (1 : ℝ) ≤ 2 * 1 - 1), hF1,
      Diffeomorph.apply_symm_apply]
  set H' := m.isotopyFlow hΦ hΦ' h0
  set c : m.surface.carrier × ℝ → M.carrier := m.collar ∘ collarTwistMap Φ hΦ hΦ'
  have hlow : ∀ p t, t ≤ 1 / 2 → c (p, t) = m.collar (p, t) := fun p t ht => by
    refine congrArg m.collar ((collarTwistMap_apply (p, t)).trans (Prod.ext ?_ rfl))
    exact (Φ _).symm_apply_eq.2 (hz (smoothTransition_le_half ht) p).symm
  have hhigh : ∀ p t, 1 ≤ t → c (p, t) = m.collar (Ψ.symm p, t) := fun p t ht => by
    refine congrArg m.collar ((collarTwistMap_of_one_le (z := (p, t)) ht).trans ?_)
    simp [h1]
  have hflow : ∀ p s t, H'.flow t (c (p, s)) = c (p, t + s) := m.isotopyFlow_collar hΦ hΦ' h0
  have hside : (m.isotopySurface hΦ hΦ' h0).lowSide = m.lowSide := by
    rw [lowSide, lowSide, m.isotopyFlow_lowGraph hΦ hΦ' h0]
    exact congrArg (H.lowGraph ∪ ·) (image_congr fun z hz => hlow z.1 z.2 (by
      linarith [(show z.2 < 0 from hz.2)]))
  have hsm : ∀ {G : HeegaardFlow M} (t : ℝ), ContMDiff (𝓡 3) (𝓡 3) ∞ (G.flow t) := fun {G} t =>
    G.isFlow.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  have hinv : ∀ (G : HeegaardFlow M) (t : ℝ) (x : M.carrier), G.flow t (G.flow (-t) x) = x :=
    fun G t x => by rw [← G.isFlow.map_add, add_neg_cancel, G.isFlow.map_zero]
  let G : ℝ → M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier := fun a =>
    { toFun := fun x => H'.flow (-a) (H.flow a x)
      invFun := fun x => H.flow (-a) (H'.flow a x)
      left_inv := fun x => by
        simpa [hinv H' a] using hinv H (-a) x
      right_inv := fun x => by
        simpa [hinv H a] using hinv H' (-a) x
      contMDiff_toFun := (hsm _).comp (hsm _)
      contMDiff_invFun := (hsm _).comp (hsm _) }
  set S := G 2
  have hiso : Manifold.IsSmoothlyIsotopicRefl S := by
    have hG : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × M.carrier =>
        H'.flow (-(2 * p.1)) (H.flow (2 * p.1) p.2) :=
      H'.isFlow.contMDiff.comp
        (((contDiff_const.mul contDiff_id).neg.contMDiff.comp contMDiff_fst).prodMk
          (H.isFlow.contMDiff.comp
            (((contDiff_const.mul contDiff_id).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)))
    exact .of_family (Ψ := fun s => G (2 * s)) hG
      (fun x => by show H'.flow (-(2 * 0)) (H.flow (2 * 0) x) = x; simp [H'.isFlow.map_zero,
        H.isFlow.map_zero]) fun x => by show G (2 * 1) x = G 2 x; rw [mul_one]
  have hS : ∀ q t, -1 ≤ t → S (m.collar (q, t)) = c (Ψ q, t) := fun q t ht => by
    show H'.flow (-2) (H.flow 2 (m.collar (q, t))) = _
    rw [m.flow_collar, show m.collar (q, 2 + t) = c (Ψ q, 2 + t) by
      rw [hhigh _ _ (by linarith), Ψ.symm_apply_apply], hflow]
    ring_nf
  have hfix : ∀ x ∈ H.highGraph, S x = x := fun x hx => by
    have hn : H.flow 2 x ∉ range m.collar := fun h =>
      (m.mem_range_iff.1 h).2 ((H.flow_mem_highGraph_iff 2).2 hx)
    show H'.flow (-2) (H.flow 2 x) = x
    rw [m.isotopyFlow_of_notMem hΦ hΦ' h0 hn]
    simpa using hinv H (-2) x
  refine ⟨⟨H', m.isotopySurface hΦ hΦ' h0⟩, c, S, m.isotopyFlow_zeros hΦ hΦ' h0, hside, hflow,
    hlow, hhigh, hS, hfix, ?_, hiso⟩
  -- the complement of the side below is kept
  suffices h : S '' m.lowSideᶜ = m.lowSideᶜ by
    rw [image_compl_eq (show Bijective S from S.bijective)] at h
    exact compl_injective h
  have hc : ∀ z, c z ∈ m.lowSideᶜ ↔ c z ∈ H.highGraph ∨ 0 ≤ z.2 := fun z => by
    obtain ⟨q, hq⟩ : ∃ q, c z = m.collar (q, z.2) :=
      ⟨_, congrArg m.collar (collarTwistMap_apply z)⟩
    have hn := m.mem_range_iff.1 (hq ▸ mem_range_self (q, z.2) : c z ∈ range m.collar)
    rw [hq] at hn ⊢
    simp [lowSide, hn.1, hn.2, m.injective.eq_iff]
  have hcompl : ∀ y, y ∈ m.lowSideᶜ ↔ y ∈ H.highGraph ∨ ∃ z, 0 ≤ z.2 ∧ c z = y := fun y => by
    constructor
    · intro hy
      by_cases hg : y ∈ H.highGraph
      · exact .inl hg
      have hr : y ∈ range m.collar := m.mem_range_iff.2 ⟨fun h => hy (.inl h), hg⟩
      obtain ⟨z, rfl⟩ : ∃ z, c z = y := by
        obtain ⟨w, rfl⟩ := hr
        exact ⟨_, congrArg m.collar ((collarTwistMap Φ hΦ hΦ').apply_symm_apply w)⟩
      exact .inr ⟨z, ((hc z).1 hy).resolve_left hg, rfl⟩
    · rintro (hy | ⟨z, hz, rfl⟩)
      · exact (m.compl_lowSide ▸ .inr (.inl hy) : y ∈ m.lowSideᶜ)
      · exact (hc z).2 (.inr hz)
  refine Subset.antisymm ?_ fun y hy => ?_
  · rintro _ ⟨x, hx, rfl⟩
    rcases (hcompl x).1 hx with hg | ⟨⟨p, t⟩, ht : 0 ≤ t, rfl⟩
    · exact (hfix x hg).symm ▸ hx
    · have he : c (p, t) = m.collar ((collarTwistMap Φ hΦ hΦ' (p, t)).1, t) :=
        congrArg m.collar (Prod.ext rfl (by rw [collarTwistMap_apply]))
      rw [he, hS _ _ (by linarith)]
      exact (hc _).2 (.inr ht)
  · rcases (hcompl y).1 hy with hg | ⟨⟨p, t⟩, ht : 0 ≤ t, rfl⟩
    · exact ⟨y, hy, hfix y hg⟩
    · refine ⟨m.collar (Ψ.symm p, t), ?_, by rw [hS _ _ (by linarith), Ψ.apply_symm_apply]⟩
      have hn := m.mem_range_iff.1 (mem_range_self (Ψ.symm p, t))
      simp [lowSide, hn.1, m.injective.eq_iff, ht]

end FloerAnalysis.MOV

end
