/-
Rearrangements of heights which keep the set of indices, and the cut in the swapped order.
-/
import Canon.Lemmas.FloerAnalysis.CobordismMaps.Proofs.Pieces.CutExists
import Canon.Lemmas.FloerAnalysis.CobordismMaps.Proofs.Pieces.Interior
import Canon.Lemmas.FloerAnalysis.CobordismMaps.Proofs.Pieces.OrderedHeights

/-!
# The topological half of an exchange

A height has an ordered rearrangement: an ordered height of the same based cobordism whose
indices are among those of the height.  So a piece with the two indices `i < j`, neither of them
an extremum, is cut into a piece of index `i` followed by one of index `j`, whatever their order
was before.

## Main results

* `FloerAnalysis.Piece.HasIndices.exists_isOrdered`: the ordered rearrangement;
* `FloerAnalysis.Piece.IsCut.exists_swapped`: the cut in the swapped order.
-/

noncomputable section

open Set Filter Function Topology HandleCalculus
open scoped Manifold ContDiff

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {f g : M → ℝ} {x : M}

/-- The index depends on the germ alone. -/
theorem morseIndexB_congr_of_eventuallyEq (h : f =ᶠ[𝓝 x] g) :
    morseIndexB I f x = morseIndexB I g x := by
  have h1 : Tendsto (extChartAt I x).symm (𝓝[range I] (extChartAt I x x)) (𝓝 x) :=
    (map_extChartAt_symm_nhdsWithin_range (I := I) x).le
  have h2 : f ∘ (extChartAt I x).symm =ᶠ[𝓝[range I] (extChartAt I x x)]
      g ∘ (extChartAt I x).symm := h1.eventually h
  simp only [morseIndexB, chartHessianB,
    h2.fderivWithin.fderivWithin_eq_of_mem (mem_range_self _)]

end Manifold

namespace FloerAnalysis

namespace Piece

variable {X X' Z : BasedThreeManifold} {P : Piece X X'} {s : Set ℕ}

/-- **Ordered rearrangement.**  A height has an ordered height of the same based cobordism
all of whose indices are indices of the height. -/
theorem HasIndices.exists_isOrdered (h : P.HasIndices s) :
    ∃ g, IsOrdered ⟨P.cob, g⟩ ∧ HasIndices ⟨P.cob, g⟩ s := by
  have : Nonempty X.toClosedOrientedManifold.carrier := ⟨X.basepoint⟩
  have : Nonempty X'.toClosedOrientedManifold.carrier := ⟨X'.basepoint⟩
  obtain ⟨U, _, _, _, _, _, ι, E, f₀, hM⟩ := P.cob.bordism.exists_isInteriorModel
  obtain ⟨hPm, hPc⟩ := h.1.endCoord_comp hM.isLocalDiffeomorph
  have hf : E.IsMorse fun u => endCoord (P.fn (ι u)) := by
    refine ⟨hPm, ?_⟩
    have ht := (IsHeight.isEndFunction (W := P.cob) (g := P.fn) h.1).isTame hM (c := 0) one_pos
    simpa using ht
  obtain ⟨k, Z₀, φ, N, hX, hN, -, hk, hkX⟩ := hf.exists_isRearrangement
  obtain ⟨g, hg⟩ := exists_isModelOf (W := P.cob) (ι := ι) (f₀ := f₀) hk
  have hgo := hg.isOrdered hM
  refine ⟨g, hgo, hgo.1, fun x hx => ?_⟩
  obtain ⟨u, rfl⟩ := hM.exists_eq (hgo.1.isInteriorPoint x hx)
  have hgs := hgo.1.contMDiff
  obtain ⟨-, a, C, hr, hgdef⟩ := hg
  have hks : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (level ∘ k) :=
    contDiff_level.contMDiff.comp hk.isMorse.isMorse.1
  -- the critical point is one of the ordered function, of the same index
  have hbs : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (E.blend a C (level ∘ k)) := Ends.contMDiff_blend hks a C
  have hsig : ∀ z, ContDiffAt ℝ 2 Real.sigmoid z := fun z =>
    (contDiff_sigmoid.of_le le_top).contDiffAt
  have hu := (hM.isCriticalPoint_comp_iff hgs u).2 hx
  have hidx := hM.morseIndexB_comp hgs hx
  have hcomp : g ∘ ι = Real.sigmoid ∘ E.blend a C (level ∘ k) := by
    rw [hgdef, hM.extend_comp]
  rw [show (⟨P.cob, g⟩ : Piece X X').fn ∘ ι = _ from hcomp] at hu hidx
  have hb2 : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) 2 (E.blend a C (level ∘ k)) u :=
    (hbs u).of_le (WithTop.coe_le_coe.2 le_top)
  have hub := (Manifold.isCriticalPoint_postcomp_iff (hb2.mdifferentiableAt (by norm_num))
    ((hsig _).differentiableAt (by norm_num)) (deriv_sigmoid_pos _).ne').1 hu
  rw [Manifold.morseIndexB_postcomp hb2 (hsig _) (deriv_sigmoid_pos _) hub] at hidx
  have hev : E.blend a C (level ∘ k) =ᶠ[𝓝 u] level ∘ k := by
    rcases lt_or_ge |E.height u| a with ha | ha
    · exact Ends.blend_eventuallyEq ha
    · have hp := Ends.differential_blend_pos hr.nonneg hks hr.bound (hr.height_pos u ha)
        (hr.pos u ha)
      rw [show Canon.differential (𝓡 4) 𝓘(ℝ, ℝ) (E.blend a C (level ∘ k)) u = 0 from hub.2] at hp
      exact absurd hp (lt_irrefl (0 : ℝ))
  have hk2 : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) 2 k u :=
    (hk.isMorse.isMorse.1 u).of_le (WithTop.coe_le_coe.2 le_top)
  have hl2 : ContDiffAt ℝ 2 level (k u) :=
    contDiff_level.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)
  have hkc : Manifold.IsCriticalPoint (𝓡 4) k u :=
    (Manifold.isCriticalPoint_postcomp_iff (hk2.mdifferentiableAt (by norm_num))
      (hl2.differentiableAt (by norm_num)) (deriv_level_pos _).ne').1
      ⟨hub.1.congr_of_eventuallyEq hev.symm, hev.symm.mfderiv_eq.trans hub.2⟩
  rw [Manifold.morseIndexB_congr_of_eventuallyEq hev,
    Manifold.morseIndexB_postcomp hk2 hl2 (deriv_level_pos _) hkc] at hidx
  -- it is a linear zero of the common pseudo-gradient
  obtain ⟨i, hi⟩ := hN.isLinearZero u (hkX.pseudo.eq_zero u hkc)
  obtain ⟨i₁, A₁, hi₁, rfl, hA₁⟩ := exists_index_eq hk.isMorse.isMorse hkX.pseudo hi
  obtain ⟨i₂, A₂, hi₂, hi12, hA₂⟩ := exists_index_eq hf.isMorse hX.pseudo hi
  obtain ⟨hcP, hiP⟩ := hPc u (isCriticalPoint_of_field_eq_zero hX.pseudo hi.field_eq_zero)
  rw [Manifold.morseIndexB_eq_of_chartHessian hi₁ A₁ hA₁, hi12,
    ← Manifold.morseIndexB_eq_of_chartHessian hi₂ A₂ hA₂, hiP] at hidx
  rw [← hidx]
  exact h.2 _ hcP

/-- **The cut in the swapped order.**  A piece cut into one of index `j` followed by one of index
`i`, where `1 ≤ i < j ≤ 3`, has a height cut into a piece of index `i` followed by one of index
`j`. -/
theorem IsCut.exists_swapped {Q₁ : Piece X Z} {Q₂ : Piece Z X'} {v : ℝ} {i j : ℕ}
    (hP : P.IsHeight) (hc : P.IsCut Q₁ Q₂ v) (h₁ : Q₁.HasIndices {j}) (h₂ : Q₂.HasIndices {i})
    (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ 3) :
    ∃ (g : P.cob.bordism.carrier → ℝ) (Y : BasedThreeManifold) (Q₁' : Piece X Y)
      (Q₂' : Piece Y X') (v' : ℝ), IsOrdered ⟨P.cob, g⟩ ∧ IsCut ⟨P.cob, g⟩ Q₁' Q₂' v' ∧
        Q₁'.HasIndices {i} ∧ Q₂'.HasIndices {j} := by
  have hs : P.HasIndices ({i, j} : Set ℕ) :=
    hc.hasIndices hP (h₁.mono (by simp)) (h₂.mono (by simp))
  obtain ⟨g, hgo, hgi⟩ := hs.exists_isOrdered
  obtain ⟨hl, hm, hh⟩ : (∀ x, Manifold.IsCriticalPoint (𝓡∂ 4) g x →
      Manifold.morseIndexB (𝓡∂ 4) g x ≤ 1 → g x < 1 / 3) ∧
      (∀ x, Manifold.IsCriticalPoint (𝓡∂ 4) g x → Manifold.morseIndexB (𝓡∂ 4) g x = 2 →
        1 / 3 < g x ∧ g x < 2 / 3) ∧
      ∀ x, Manifold.IsCriticalPoint (𝓡∂ 4) g x → 3 ≤ Manifold.morseIndexB (𝓡∂ 4) g x →
        2 / 3 < g x :=
    ⟨fun x hx => (hgo.2 x hx).1, fun x hx => (hgo.2 x hx).2.1, fun x hx => (hgo.2 x hx).2.2⟩
  -- the level between the two indices
  obtain ⟨v', hv', hlow⟩ : ∃ v' ∈ Ioo (0 : ℝ) 1,
      ∀ x, Manifold.IsCriticalPoint (𝓡∂ 4) g x →
        (Manifold.morseIndexB (𝓡∂ 4) g x = i → g x < v') ∧
          (Manifold.morseIndexB (𝓡∂ 4) g x = j → v' < g x) := by
    rcases (show i = 1 ∨ i = 2 by omega) with rfl | rfl
    · refine ⟨1 / 3, by norm_num, fun x hx => ⟨fun e => hl x hx e.le, fun e => ?_⟩⟩
      rcases (show j = 2 ∨ j = 3 by omega) with rfl | rfl
      · exact (hm x hx e).1
      · linarith [hh x hx e.ge]
    · refine ⟨2 / 3, by norm_num, fun x hx => ⟨fun e => (hm x hx e).2, fun e => hh x hx ?_⟩⟩
      omega
  obtain ⟨Y, Q₁', Q₂', hcut, h₁', h₂'⟩ := hgi.1.exists_isCut_of_indices (P := ⟨P.cob, g⟩) hv'
    (fun x hxv hx => by
      rcases hgi.2 x hx with e | e
      · exact ((hlow x hx).1 e).ne hxv
      · exact ((hlow x hx).2 e).ne' hxv)
    (s := {i}) (t := {j}) (by rintro k rfl; omega) (by rintro k rfl; omega)
    (fun x hx hxv => (hgi.2 x hx).resolve_right fun e => ((hlow x hx).2 e).not_gt hxv)
    (fun x hx hxv => (hgi.2 x hx).resolve_left fun e => ((hlow x hx).1 e).not_gt hxv)
  exact ⟨g, Y, Q₁', Q₂', v', hgo, hcut, h₁', h₂'⟩

end Piece

end FloerAnalysis

end
