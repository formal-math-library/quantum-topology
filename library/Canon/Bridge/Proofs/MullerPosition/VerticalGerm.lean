/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.MullerPosition.CurledShadows
import Canon.Lemmas.Skein.MullerPosition.EndDirections
import Canon.Bridge.Proofs.MullerPosition.GeneralPosition
import Canon.Lemmas.Skein.Wall.GermOfTangle

/-!
# Every stated tangle is a vertical ribbon over generic shadows

A stated tangle is isotopic to the thin bands of a germ whose bands are vertical ribbons near
the cores, with generic shadows which leave the boundary transversally along different rays:
the ends are made vertical and pushed apart, the shadows are moved into general position, and
the turns of the framing are traded for curls.

## Main results

* `Skein.KRel.IsTangleGerm.exists_thinIsotopic_verticalGerm`: the same for germs.
* `Skein.StatedTangle.exists_verticalGerm`: the normal form.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold

noncomputable section

namespace Skein

namespace KRel

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [SigmaCompactSpace S] {n m : ℕ} {X : Set S}
  {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}

/-- **Vertical ribbons over generic shadows.**  A germ of a tangle has thin bands isotopic to
those of a germ which is vertical near its cores and has generic shadows with transverse ends. -/
theorem IsTangleGerm.exists_thinIsotopic_verticalGerm (o : Manifold.Orientation (𝓡∂ 2) S)
    (hg : IsTangleGerm (𝓡∂ 2) X c a) (hX : X ⊆ (𝓡∂ 2).boundary S) (L : Type*) :
    ∃ (c' : Fin n → ℝ × ℝ → S × ℝ) (a' : Fin m → ℝ × ℝ → S × ℝ) (τ : ℝ),
      IsTangleGerm (𝓡∂ 2) X c' a' ∧ IsTransverseEnds a' ∧ IsGenericShadows c' a' ∧ 0 < τ ∧
      (∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, ∀ t, |t| ≤ τ →
        Sum.elim c' a' k (s, t) = ((core c' a' k s).1, (core c' a' k s).2 + t)) ∧
      ThinIsotopic (𝓡∂ 2) X L c c' a a' := by
  obtain ⟨c₁, a₁, w₁, hg₁, hw₁, -, hvert₁, hends₁, hiso₁⟩ :=
    hg.exists_thinIsotopic_transverseEnds hX L
  obtain ⟨c₂, a₂, w₂, hg₂, hw₂, hw₂', hvert₂, hends₂, hgen₂, hiso₂⟩ :=
    hg₁.exists_thinIsotopic_genericShadows hends₁ hw₁ hvert₁ L
  obtain ⟨N, σ, ℓ, e, ψ, ν, h, c₃, a₃, τ, hW, hmarg, hν, hg₃, hiso₃, hform, hcore, hτ, hτv⟩ :=
    hg₂.exists_curledGerm o hgen₂ hw₂ hw₂' hvert₂ L
  have hends₃ : IsTransverseEnds a₃ := by
    refine hends₂.of_core_eq (w := 1 / 8) (by norm_num) fun j b τ hτ => ?_
    refine congrArg Prod.fst (hcore (Sum.inr j) (fromEnd b τ)
      (fromEnd_mem_Icc b ⟨hτ.1, hτ.2.trans (by norm_num)⟩) ?_)
    rintro i ⟨s', hs', -, hsame | ⟨hl, -⟩⟩
    · have hℓ := (hW.window i).len_pos
      cases b <;> simp [fromEnd] at hsame <;>
        linarith [hs'.1, hs'.2, hτ.1, hτ.2, (hmarg i).1, (hmarg i).2]
    · exact absurd hl (by simp)
  exact ⟨c₃, a₃, τ, hg₃, hends₃,
    hW.isGenericShadows_curled hgen₂ hν hg₃ (fun i => (hform i).1) (fun i => (hform i).2) hcore,
    hτ, hτv, (hiso₁.trans hg₁ hiso₂).trans hg₂ hiso₃⟩

end KRel

open KRel

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [SigmaCompactSpace S] {X : Set S} {L : Type*}

/-- **Normal form of stated tangles.**  Every stated tangle is isotopic to the thin bands, of
every small width, of a germ which is a vertical ribbon near its cores and whose shadows are
generic and leave the boundary transversally along different rays. -/
theorem StatedTangle.exists_verticalGerm (o : Manifold.Orientation (𝓡∂ 2) S)
    (hX : X ⊆ (𝓡∂ 2).boundary S) (T : StatedTangle (𝓡∂ 2) X L) :
    ∃ (n m : ℕ) (c : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ)
      (σ : Fin m → Bool → L) (τ : ℝ),
      IsTangleGerm (𝓡∂ 2) X c a ∧ IsTransverseEnds a ∧ IsGenericShadows c a ∧ 0 < τ ∧
      (∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, ∀ t, |t| ≤ τ →
        Sum.elim c a k (s, t) = ((core c a k s).1, (core c a k s).2 + t)) ∧
      ∀ w : ℝ, 0 < w → w ≤ τ →
        ∃ h : IsTangleParam (𝓡∂ 2) X (thinBand w c) (thinBand w a),
          T.IsotopicB (StatedTangle.ofParam h σ) := by
  obtain ⟨n, m, c, a, σ, hg, hT⟩ := T.exists_isTangleGerm
  obtain ⟨c', a', τ, hg', hends, hgen, hτ, hv, w₀, hw₀, hiso⟩ :=
    hg.exists_thinIsotopic_verticalGerm o hX L
  obtain ⟨ε, hε, hpar⟩ := hg'.isTangleGermFamily_const.exists_pos_forall_isTangleParam_thinBand
  have hpar := hpar 0 (left_mem_Icc.2 zero_le_one)
  refine ⟨n, m, c', a', σ, min (min τ (1 / 2)) (min w₀ ε), hg', hends, hgen,
    lt_min (lt_min hτ (by norm_num)) (lt_min hw₀ hε),
    fun k s hs t ht => hv k s hs t (ht.trans ((min_le_left _ _).trans (min_le_left _ _))),
    fun w hw hwle => ?_⟩
  have h1 : w ≤ 1 / 2 := hwle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have h2 : w ≤ w₀ := hwle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h3 : w ≤ ε := hwle.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨h, hTh⟩ := hT w hw h1
  exact ⟨hpar w hw h3, hTh.trans (hiso w hw h2 σ (StatedTangle.ofParam h σ) _ rfl rfl)⟩

end Skein
