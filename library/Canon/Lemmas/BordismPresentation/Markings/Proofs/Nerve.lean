/-
The curve complexes of the pieces, hence their nerves.
-/
import Canon.Lemmas.BordismPresentation.Markings.CurveComplex.Proofs.Literal
import Canon.Lemmas.BordismPresentation.Markings.Nerve.Main
import Canon.Lemmas.Skein.Centre.PeripheralCentral

/-!
# Curve complexes of pieces

A piece with `k` curves inside is a closed surface of genus `h` less `b` points, `3h + b = k + 3`,
so its graph of essential curves is that of such a punctured surface.

## Main results

* `BordismPresentation.Markings.hasCurveComplex`
* `BordismPresentation.Markings.hasNerve_of_hasCompletion`
-/

open scoped Manifold ContDiff
open Set Surface SimpleGraph

noncomputable section

namespace BordismPresentation.Markings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S]

/-- A surface of type `(h, 0, b)` has the graph of essential curves of a punctured surface in the
lowest universe. -/
theorem exists_literalGraph_iso {F : Type*} [TopologicalSpace F] {h b : ℕ}
    (hT : IsOfType F h 0 b) : ∃ (T : Type) (_ : TopologicalSpace T) (ι : T → standard h),
      IsPuncturedSurface ι h b ∧
        Nonempty (CurveComplex.literalGraph F ≃g CurveComplex.literalGraph T) := by
  have hT' := hT
  obtain ⟨D, P, -, -, -, -, ⟨e⟩⟩ := hT'
  obtain ⟨ι, hι⟩ := IsOfType.exists_isPuncturedSurface (hT.of_homeomorph e)
  exact ⟨_, _, ι, hι, ⟨CurveComplex.literalGraphCongr e⟩⟩

/-- **The curve complexes of the pieces** are connected, and simply connected, in the range of
the induction. -/
theorem hasCurveComplex (X : ESurface I S) : HasCurveComplex X := by
  intro U M hU
  obtain ⟨h, b, hT, hb⟩ := exists_isOfType hU
  obtain ⟨T, _, ι, hι, ⟨f⟩⟩ := exists_literalGraph_iso hT
  refine ⟨fun hk => f.connected_iff.2 (CurveComplex.literalGraph_connected hι (by omega)),
    fun hk c p => ?_⟩
  exact (FlagWalks.isSimplyConnectedWith_of_iso
    (CurveComplex.literalGraph_isSimplyConnectedWith hι (by omega)) f.symm).2 c p

/-- **The nerves of the pieces**, given completion. -/
theorem hasNerve_of_hasCompletion {X : ESurface I S} {g n : ℕ} (hS : IsOfType S g n 0)
    (hC : HasCompletion X) : HasNerve X :=
  hasNerve hS (isPieceCount X) hC (hasCurveComplex X)

end BordismPresentation.Markings
