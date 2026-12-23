/-
The calculus of cuts of pieces holds.
-/
import Canon.Lemmas.FloerAnalysis.CobordismMaps.Proofs.Pieces.Assoc
import Canon.Lemmas.FloerAnalysis.CobordismMaps.Proofs.Pieces.Composite
import Canon.Lemmas.FloerAnalysis.CobordismMaps.Proofs.Pieces.Replace
import Canon.Lemmas.Tangle.ProductClass

/-!
# The calculus of cuts

Cuts re-associate, the function of a part can be replaced, indices are those of the parts, and a
piece cut into the three classes is ordered by an increasing change of the value.

## Main results

* `FloerAnalysis.Piece.exists_isOrdered_reparam`: the change of the value;
* `FloerAnalysis.cutRules`: the calculus.
-/

open scoped Manifold ContDiff
open Set Function Manifold

noncomputable section

namespace FloerAnalysis

namespace Piece

variable {X X' Y Z : BasedThreeManifold}

/-- A piece cut into the three classes is ordered by a change of the value, which carries the
upper cut to two thirds. -/
theorem exists_isOrdered_reparam {P : Piece X X'} {Q : Piece X Z} {H : Piece Z X'}
    {L : Piece X Y} {N : Piece Y Z} {v u : ℝ} (hP : P.IsHeight) (hQ : Q.IsHeight)
    (hPc : P.IsCut Q H v) (hQc : Q.IsCut L N u) (hL : L.HasIndices {1}) (hN : N.HasIndices {2})
    (hH : H.HasIndices {3}) :
    ∃ g : P.cob.bordism.carrier → ℝ,
      IsOrdered ⟨P.cob, g⟩ ∧ IsCut ⟨P.cob, g⟩ Q H (2 / 3) := by
  obtain ⟨j₁, j₂, hc⟩ := isCut_iff.1 hPc
  obtain ⟨k₁, k₂, hd⟩ := isCut_iff.1 hQc
  obtain ⟨hv0, hv1⟩ := hc.mem_Ioo hP hQ hH.1
  obtain ⟨hu0, hu1⟩ := hd.mem_Ioo hQ hL.1 hN.1
  obtain ⟨φ, -, hφd, hf⟩ := hc.left.reparam
  have hm : StrictMono φ := strictMono_of_deriv_pos hφd
  have hφ1 : φ 1 = v := by rw [← hQ.apply_outEnd Z.basepoint, ← hf, hc.fn_seam]
  have hφ0 : φ 0 = 0 := by
    rw [show φ 0 = φ (Q.fn (Q.cob.bordism.inEnd X.basepoint)) by rw [hQ.apply_inEnd], ← hf,
      hc.apply_inEnd, hP.apply_inEnd]
  set w := φ u
  have hw0 : 0 < w := hφ0 ▸ hm hu0
  have hwv : w < v := hφ1 ▸ hm hu1
  have hpw : List.Pairwise (fun a b => a < b) [(0 : ℝ), w, v, 1] := by
    simp [hw0, hwv, hv0, hv1, hwv.trans hv1]
  obtain ⟨χ, ⟨hχ, hχd, -⟩, hχc, hχm⟩ := TangleB.exists_isIncrDiffeo_map_eq [w, v, 1]
    [1 / 3, 2 / 3, 1] 0 rfl hpw (by norm_num)
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hχm
  obtain ⟨hχw, hχv, hχ1⟩ := hχm
  have hχ0 : χ 0 = 0 := hχc 0 le_rfl
  have hχs : StrictMono χ := strictMono_of_deriv_pos hχd
  refine ⟨χ ∘ P.fn, ⟨hP.reparam hχ hχd hχ0 hχ1, fun x hx => ?_⟩, hχv ▸ hPc.reparam hχ hχd⟩
  have hx' := (hP.isCriticalPoint_reparam_iff hχ hχd x).1 hx
  show (morseIndexB (𝓡∂ 4) (χ ∘ P.fn) x ≤ 1 → χ (P.fn x) < 1 / 3) ∧
    (morseIndexB (𝓡∂ 4) (χ ∘ P.fn) x = 2 → 1 / 3 < χ (P.fn x) ∧ χ (P.fn x) < 2 / 3) ∧
    (3 ≤ morseIndexB (𝓡∂ 4) (χ ∘ P.fn) x → 2 / 3 < χ (P.fn x))
  rw [hP.morseIndexB_reparam hχ hχd hx', ← hχw, ← hχv]
  simp only [hχs.lt_iff_lt]
  have hregP : ∀ y, P.fn y = v → ¬ IsCriticalPoint (𝓡∂ 4) P.fn y :=
    fun y hy => hc.not_isCriticalPoint hQ hy
  have hregQ : ∀ y, Q.fn y = u → ¬ IsCriticalPoint (𝓡∂ 4) Q.fn y :=
    fun y hy => hd.not_isCriticalPoint hL.1 hy
  rcases le_total (P.fn x) v with hxv | hxv
  · obtain ⟨y, rfl⟩ : x ∈ range j₁ := hc.left.range_eq.ge hxv
    obtain ⟨hiff, hside⟩ := hc.isCriticalPoint_left hP hregP hQ y
    obtain ⟨hlt, hidx⟩ := hside (hiff.2 hx')
    rw [← hidx]
    rcases le_total (Q.fn y) u with hyu | hyu
    · obtain ⟨z, rfl⟩ : y ∈ range k₁ := hd.left.range_eq.ge hyu
      obtain ⟨hiff₁, hside₁⟩ := hd.isCriticalPoint_left hQ hregQ hL.1 z
      have hz := hiff₁.2 (hiff.2 hx')
      obtain ⟨hlt₁, hidx₁⟩ := hside₁ hz
      rw [← hidx₁, mem_singleton_iff.1 (hL.2 z hz)]
      exact ⟨fun _ => by rw [hf]; exact hm hlt₁, fun e => absurd e (by norm_num),
        fun e => absurd e (by norm_num)⟩
    · obtain ⟨z, rfl⟩ : y ∈ range k₂ := hd.right.range_eq.ge hyu
      obtain ⟨hiff₁, hside₁⟩ := hd.isCriticalPoint_right hQ hregQ hN.1 z
      have hz := hiff₁.2 (hiff.2 hx')
      obtain ⟨hlt₁, hidx₁⟩ := hside₁ hz
      rw [← hidx₁, mem_singleton_iff.1 (hN.2 z hz)]
      exact ⟨fun e => absurd e (by norm_num), fun _ => ⟨by rw [hf]; exact hm hlt₁, hlt⟩,
        fun e => absurd e (by norm_num)⟩
  · obtain ⟨y, rfl⟩ : x ∈ range j₂ := hc.right.range_eq.ge hxv
    obtain ⟨hiff, hside⟩ := hc.isCriticalPoint_right hP hregP hH.1 y
    have hy := hiff.2 hx'
    obtain ⟨hlt, hidx⟩ := hside hy
    rw [← hidx, mem_singleton_iff.1 (hH.2 y hy)]
    exact ⟨fun e => absurd e (by norm_num), fun e => absurd e (by norm_num), fun _ => hlt⟩

end Piece

open Piece

/-- **The calculus of cuts holds.** -/
theorem cutRules : CutRules where
  assoc_left P A B C D v u hP hA hB hC hD h h' := by
    obtain ⟨j₁, j₂, hc⟩ := isCut_iff.1 h
    obtain ⟨k₁, k₂, hd⟩ := isCut_iff.1 h'
    obtain ⟨E, l, b, m₁, m₂, hE, he, he'⟩ := hc.exists_assoc_left hP hA hB hC hD hd
    exact ⟨E, _, b, hE, isCut_iff.2 ⟨_, _, he⟩, isCut_iff.2 ⟨_, _, he'⟩⟩
  assoc_right P A B C D v u hP hA hB hC hD h h' := by
    obtain ⟨j₁, j₂, hc⟩ := isCut_iff.1 h
    obtain ⟨k₁, k₂, hd⟩ := isCut_iff.1 h'
    obtain ⟨E, l, b, m₁, m₂, hE, he, he'⟩ := hc.exists_assoc_right hP hA hB hC hD hd
    exact ⟨E, _, b, hE, isCut_iff.2 ⟨_, _, he⟩, isCut_iff.2 ⟨_, _, he'⟩⟩
  replace_left P A B g C D v u hP hA hB h hg hC hD h' := by
    obtain ⟨j₁, j₂, hc⟩ := isCut_iff.1 h
    obtain ⟨k₁, k₂, hd⟩ := isCut_iff.1 h'
    obtain ⟨g', g₁, d, u', hg', hg₁, he, he', hh⟩ :=
      hc.exists_replace_left hP hA hB hg hC hD hd
    exact ⟨g', g₁, d, v, u', hg', hg₁, isCut_iff.2 ⟨_, _, he⟩, isCut_iff.2 ⟨_, _, he'⟩, hh⟩
  replace_right P A B g C D v u hP hA hB h hg hC hD h' := by
    obtain ⟨j₁, j₂, hc⟩ := isCut_iff.1 h
    obtain ⟨k₁, k₂, hd⟩ := isCut_iff.1 h'
    obtain ⟨g', g₁, c, u', hg', hg₁, he, he', hh⟩ :=
      hc.exists_replace_right hP hA hB hg hC hD hd
    exact ⟨g', g₁, c, v, u', hg', hg₁, isCut_iff.2 ⟨_, _, he⟩, isCut_iff.2 ⟨_, _, he'⟩, hh⟩
  hasIndices P A B v s hP h hA hB := h.hasIndices hP hA hB
  exists_isOrdered P Q H L N v u hP hQ h h' hL hN hH :=
    exists_isOrdered_reparam hP hQ h h' hL hN hH

end FloerAnalysis

end
