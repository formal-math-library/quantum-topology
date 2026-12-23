/-
Births on based cobordisms with the chart named.
-/
import Canon.Lemmas.Bordism.MorseNormalise
import Canon.Lemmas.FloerAnalysis.CobordismMaps.Proofs.Pieces.Defs
import Canon.Lemmas.HandleCalculus.Proofs.Ends.OrderedSteps.SmallBirth
import Canon.Lemmas.Manifold.FiberwiseCritical
import Canon.Lemmas.Manifold.MorseInvariance

/-!
# Births with the chart named

A birth on a based cobordism as in `FloerAnalysis.Piece.IsBirth`, with its chart, scale and
centre as data, so that conditions can be put on the chart: its values lie in a short interval,
or it lies in one part of a cut.

## Main definitions

* `FloerAnalysis.Piece.IsBirthVia`.

## Main results

* `FloerAnalysis.Piece.isBirth_iff`: a birth is one by some chart.
* `FloerAnalysis.Piece.IsBirthVia.isLocalDiffeomorphAt`: the chart is a local diffeomorphism.
* `FloerAnalysis.Piece.IsBirthVia.index_of_isCriticalPoint`: the new critical points.
-/

open scoped Manifold ContDiff
open Set Manifold Metric HandleCalculus.BirthModel

noncomputable section

namespace FloerAnalysis.Piece

variable {X X' : BasedThreeManifold}

/-- A birth, as in `IsBirth`, with the scale, the centre and the chart named. -/
structure IsBirthVia (W : BasedCobordism X X') (f g : W.bordism.carrier → ℝ) (j : ℕ) (a c : ℝ)
    (ψ : OpenPartialHomeomorph W.bordism.carrier (Space 3)) : Prop where
  /-- The lower index. -/
  le : j ≤ 3
  /-- The scale. -/
  scale_pos : 0 < a
  /-- The chart lies in the interior. -/
  source_subset : ψ.source ⊆ (𝓡∂ 4).interior W.bordism.carrier
  /-- The chart is smooth. -/
  contMDiffOn : ContMDiffOn (𝓡∂ 4) (𝓡 4) ∞ ψ ψ.source
  /-- Its inverse is smooth. -/
  contMDiffOn_symm : ContMDiffOn (𝓡 4) (𝓡∂ 4) ∞ ψ.symm ψ.target
  /-- The chart is large. -/
  closedBall_subset : closedBall 0 128 ⊆ ψ.target
  /-- The old function in the chart. -/
  eq_flat : ∀ x ∈ ψ.source, f x = a * flat (Canon.morseSign j) (ψ x) + c
  /-- The new function in the chart. -/
  eq_height : ∀ x ∈ ψ.source, g x = a * height (Canon.morseSign j) 0 (ψ x) + c
  /-- The functions agree outside. -/
  eq_outside : ∀ x ∉ ψ.source, g x = f x

/-- A birth is a birth by some chart. -/
theorem isBirth_iff {W : BasedCobordism X X'} {f g : W.bordism.carrier → ℝ} {j : ℕ} :
    IsBirth W f g j ↔ ∃ a c ψ, IsBirthVia W f g j a c ψ :=
  ⟨fun ⟨a, c, ψ, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ =>
      ⟨a, c, ψ, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩,
    fun ⟨a, c, ψ, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ =>
      ⟨a, c, ψ, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩⟩

variable {W : BasedCobordism X X'} {f g : W.bordism.carrier → ℝ} {j : ℕ} {a c : ℝ}
  {ψ : OpenPartialHomeomorph W.bordism.carrier (Space 3)}

/-- The chart of a birth is a local diffeomorphism at each of its points. -/
theorem IsBirthVia.isLocalDiffeomorphAt (h : IsBirthVia W f g j a c ψ) {x : W.bordism.carrier}
    (hx : x ∈ ψ.source) : IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡 4) ∞ ψ x :=
  ⟨{ toPartialEquiv := ψ.toPartialEquiv
     open_source := ψ.open_source
     open_target := ψ.open_target
     contMDiffOn_toFun := h.contMDiffOn
     contMDiffOn_invFun := h.contMDiffOn_symm }, hx, fun _ _ => rfl⟩

/-- A critical point of the new function in the chart has one of the two indices of the birth;
outside the chart the two functions agree near every point. -/
theorem IsBirthVia.index_of_isCriticalPoint (h : IsBirthVia W f g j a c ψ)
    {x : W.bordism.carrier} (hx : IsCriticalPoint (𝓡∂ 4) g x) :
    (x ∈ ψ.source ∧ (morseIndexB (𝓡∂ 4) g x = j ∨ morseIndexB (𝓡∂ 4) g x = j + 1)) ∨
      (x ∉ ψ.source ∧ g =ᶠ[nhds x] f) := by
  by_cases hxs : x ∈ ψ.source
  · refine .inl ⟨hxs, ?_⟩
    set G : Space 3 → ℝ := fun y => a * height (Canon.morseSign j) 0 y + c
    have hid : OpenPartialHomeomorph.refl (Space 3) ∈
        IsManifold.maximalAtlas (𝓡 4) ∞ (Space 3) :=
      IsManifold.subset_maximalAtlas (by simp)
    have hb : HandleCalculus.IsBirth (fun y => a * flat (Canon.morseSign j) y + c) G j a c
        (OpenPartialHomeomorph.refl (Space 3)) :=
      ⟨h.le, h.scale_pos, hid, by simp, fun _ _ => rfl, fun _ _ => rfl,
        fun y hy => absurd (mem_univ y) hy⟩
    have hG : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ G :=
      ((contDiff_const.mul (contDiff_height _ 0)).add contDiff_const).contMDiff
    have hl := h.isLocalDiffeomorphAt hxs
    have hev : g =ᶠ[nhds x] G ∘ ψ :=
      Filter.eventually_of_mem (ψ.open_source.mem_nhds hxs) h.eq_height
    have hc : IsCriticalPoint (𝓡 4) G (ψ x) :=
      (isCriticalPoint_comp_iff_of_isLocalDiffeomorphAt hl (hG.mdifferentiable (by simp) _)).1
        ((isCriticalPoint_congr_of_eventuallyEq hev).1 hx)
    rw [morseIndex_congr_of_eventuallyEq hev,
      morseIndex_comp_of_isLocalDiffeomorphAt hl (hG _) hc (h.source_subset hxs)
        BoundarylessManifold.isInteriorPoint]
    have key : ∀ u : ℝ, u = 1 ∨ u = -1 → ψ x = axisPoint 3 u →
        morseIndexB (𝓡 4) G (ψ x) = if u = 1 then j else j + 1 := fun u hu e => by
      obtain ⟨-, A, hA⟩ := hb.exists_chartHessian_eq hG hu
      rw [e]
      exact HandleCalculus.morseIndexB_eq_of_chartHessian
        (by have := h.le; split_ifs <;> omega) hA
    rcases (hb.isCriticalPoint_iff hG (mem_univ _)).1 hc with e | e
    · exact .inl ((key 1 (.inl rfl) e).trans (if_pos rfl))
    · exact .inr ((key (-1) (.inr rfl) e).trans (if_neg (by norm_num)))
  · refine .inr ⟨hxs, ?_⟩
    have hK : IsClosed (ψ.symm '' closedBall 0 46) :=
      ((isCompact_closedBall (0 : Space 3) 46).image_of_continuousOn (ψ.continuousOn_symm.mono
        ((closedBall_subset_closedBall (by norm_num)).trans h.closedBall_subset))).isClosed
    have hx' : x ∉ ψ.symm '' closedBall 0 46 := by
      rintro ⟨y, hy, rfl⟩
      exact hxs (ψ.map_target
        (h.closedBall_subset (closedBall_subset_closedBall (by norm_num) hy)))
    filter_upwards [hK.isOpen_compl.mem_nhds hx'] with y hy
    by_cases hys : y ∈ ψ.source
    · have hn : (46 : ℝ) ≤ ‖ψ y‖ := not_lt.1 fun hlt =>
        hy ⟨ψ y, mem_closedBall_zero_iff.2 hlt.le, ψ.left_inv hys⟩
      rw [h.eq_height y hys, h.eq_flat y hys, height_zero_eq_flat]
      nlinarith
    · exact h.eq_outside y hys

end FloerAnalysis.Piece
