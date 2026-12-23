import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.KeepSquareCode
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.KeepSquareLabels

/-!
# A kept square gives a strip of a gadget

In a code read as the map of the nice system, a square of the starting system between two
parallel strands of one alpha circle, with four crossings at its corners, has become the strip of
a gadget. The hypotheses on the kept square are the conclusions of
`Canon.Floer.Heegaard.PointedHeegaardDiagram.exists_isNice_keepSquares`.

## Main results

* `FloerAnalysis.BDC.exists_isStrip_of_keptSquare`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace FloerAnalysis.BDC

open CodeDarts (IsDartCode)
open Gadget (IsStrip pos)
open Canon Canon.Floer.Heegaard Canon.Floer.Heegaard.CurveSystem

attribute [local implicit_reducible] CurveFrame.toSquareMap

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] {g k : ℕ} {H H' : CurveSystem S g k}
  {o : ManifoldOrientation (𝓡 2) S} {F : H.CurveFrame o} {F' : H'.CurveFrame o}
  {O : H.Dart → H'.Dart} {m n : ℕ} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
  {circ : Fin m × Bool → Fin n} {P : Finset (Fin m × ZMod 4)}

/-- A kept square between parallel strands gives a strip of the code. -/
theorem exists_isStrip_of_keptSquare {σ : Fin m × ZMod 4 ≃ H'.Dart}
    (hσ : ReadsAs F'.toSquareMap edge P σ) (hσ₁ : ∀ d d', (σ d).1 = (σ d').1 ↔ d.1 = d'.1)
    (hc : IsDartCode edge circ) (hO : F.SamePlaces F' O) {x : H.Dart}
    (hst : F'.toSquareMap.IsStack (range O) (O x) (O (F.edgeStep true x)))
    (hx : F'.toSquareMap.sB (O x) = O (F.edgeStep false x))
    (hz : F'.toSquareMap.sB (O (F.edgeStep true x)) = O (F.edgeStep false (F.edgeStep true x)))
    (hxm : F'.toSquareMap.marked (F'.toSquareMap.fB (O x)))
    (hzm : F'.toSquareMap.marked (F'.toSquareMap.fB (O (F.edgeStep true x))))
    (hdist : x.1 ≠ (F.edgeStep false x).1 ∧ (F.edgeStep false x).1 ≠ (F.edgeStep true x).1 ∧
      x.1 ≠ (F.edgeStep false (F.edgeStep true x)).1)
    (hpar : ∃ i t t' τ v, F.DartAt true i t τ v (H.flipDart true x) ∧
      F.DartAt true i t' τ v (F.edgeStep false x)) :
    ∃ (d : Fin m × ZMod 4) (L l N : ℕ), IsStrip hc d P L l N ∧
      ((σ d = O (H.flipDart true x) ∧ σ (pos hc d l) = O (F.edgeStep false x) ∧
          σ (pos hc d N) = O (H.flipDart true (H.flipDart false (F.edgeStep true x)))) ∨
        (σ d = O (H.flipDart true (F.edgeStep false x)) ∧ σ (pos hc d l) = O x ∧
          σ (pos hc d N) = O (H.flipDart true (H.flipDart false
            (F.edgeStep false (F.edgeStep true x)))))) := by
  have hmem : ∀ a D, H'.flipDart a D ∈ range O ↔ D ∈ range O := by
    refine fun a D => ⟨fun ⟨y, hy⟩ => ⟨H.flipDart a y, ?_⟩, fun ⟨y, hy⟩ =>
      ⟨H.flipDart a y, by rw [hO.flipDart, hy]⟩⟩
    rw [hO.flipDart, hy]
    exact Prod.ext rfl (flipSide_flipSide a _)
  have hne : ∀ {y y' : H.Dart}, y.1 ≠ y'.1 → (σ.symm (O y)).1 ≠ (σ.symm (O y')).1 :=
    fun h e => h (Subtype.ext ((hO _).1.symm.trans ((congrArg Subtype.val (by
      simpa using (hσ₁ _ _).2 e)).trans (hO _).1)))
  obtain ⟨i, t, t', τ, v, ha, hb⟩ := hpar
  have hpar' : ∃ j, F'.toSquareMap.walk^[j] (F'.toSquareMap.fA (O x)) =
      F'.toSquareMap.sB (O x) := by
    have := F'.exists_walk_eq ((hO _).2 i t τ v ha) ((hO _).2 i t' τ v hb)
    rwa [hO.flipDart, ← hx] at this
  obtain ⟨d, L, l, N, hs, hcases⟩ := hσ.exists_isStrip hc (hmem true) (hmem false) hst hxm hzm
    ⟨mem_range_self x, hx ▸ mem_range_self _⟩
    (by rw [hx, hz]; exact ⟨hne hdist.1, hne hdist.2.1, hne hdist.2.2⟩) hpar'
  refine ⟨d, L, l, N, hs, hcases.imp (fun ⟨h₁, h₂, h₃⟩ => ⟨?_, h₂.trans hx, ?_⟩)
    fun ⟨h₁, h₂, h₃⟩ => ⟨?_, h₂, ?_⟩⟩
  · exact h₁.trans (hO.flipDart true x).symm
  · rw [h₃, hO.flipDart, hO.flipDart]
    rfl
  · rw [h₁, hx, hO.flipDart]
    rfl
  · rw [h₃, hz, hO.flipDart, hO.flipDart]
    rfl

end FloerAnalysis.BDC

end
