/-
The surgery formulas of Ozsváth and Szabó in knot Floer homology: proofs.
-/
import Canon.KnotFloer.MappingCone.Proofs.AnyFlip
import Canon.KnotFloer.MappingCone.Statements
import Canon.Lemmas.FurtherTheory.KnotFloer.FilteredComplex
import Canon.Lemmas.KnotFloer.SurgeryFormula.Proofs.LevelChoices
import Canon.Lemmas.KnotFloer.SurgeryFormula.Proofs.LevelExistence

/-!
# The mapping cone formulas for surgeries on a knot: proofs

Both formulas follow from the comparisons of the classes of the surgery with the cones at
arbitrarily high levels, which are made from the targets of all levels.
-/

open scoped Manifold ContDiff DirectSum ENNReal Polynomial

open Metric (sphere)

namespace KnotFloer

open HeegaardFloer SurgeryFormula

/-- **The integer surgery formula of Ozsváth and Szabó**, proved.

Route: as in the source, from the surgery exact triangle with coefficients twisted modulo a large
multiple of `n` (`SurgeryGeometry.exists_twistedSide`), which makes the complex of the surgery the
cone of the second map (`IsTwistedTriangle.hasRelativelyGradedEquiv`), and the formula for large
surgeries: their classes are the complexes `A⁺ₛ` (`SurgeryGeometry.exists_levelHooks`,
`bijective_regionMap_aRegion`), with `vₛ` and `hₛ` for the maps (`exists_isPlusComparison`).  The
moves from the large surgery to the knot are `IsBridgeChain.exists_generic_levelBridge` and
`exists_levelSweep`, and together these give the targets of every level
(`SurgeryGeometry.hasLevelTargets`).  The cone of the knot is truncated by `hasPlusWindow_cone` and
that of the triangle by `CyclicCone.IsLawful.exists_far_boundary`; so the kernels of the powers of
`U` agree (`SurgeryGeometry.hasLevelComparisons_of_target`), and they determine the plus groups
(`hasRelativelyGradedEquiv_of_delta`).  The change of the path is `exists_piece_of_levels`, the
invariance of the knot complex `exists_knotComplex_model`, the flip and its uniqueness
`exists_flipEquivalence` and `flip_homotopic`.  Departures: the generators ordered by levels of
relation domains, in place of an area filtration on a thin triple, make the map into the cone
triangular; gradings come from indices of periodic and triangle classes, in place of estimates for
`Spin^c` structures on cobordisms and the example of the unknot; for large `s` the maps `vₛ` and
`h₋ₛ` are quasi-isomorphisms since the knot complex is finitely generated (`isPlusQuasiIso_first`,
`isPlusQuasiIso_second`), in place of the exact sequence of the zero surgery; the integer case is
the case `q = 1` of the rational one. -/
theorem exists_bijective_integerSurgery_proved
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (T : Knot.Tube K)
    (hT : T.IsZeroFramed) (n : ℤ) (hn : n ≠ 0)
    (Y : Type) [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    (o : Manifold.Orientation (𝓡 3) Y)
    (hY : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => n)
      (fun _ => 1) o) :
    (∃ (D₀ : AnalyticDiagram (Manifold.sphereOrientation 3)) (z₀ : D₀.Surface),
      0 < D₀.genus ∧ IsSecondBasepoint K D₀ z₀) ∧
    ∃ t : ZMod n.natAbs → SmoothEulerStructure (𝓡 3) Y, Function.Bijective t ∧
      ∀ (D₀ : AnalyticDiagram (Manifold.sphereOrientation 3)) (z₀ : D₀.Surface), 0 < D₀.genus →
        IsSecondBasepoint K D₀ z₀ → HoldsForKnotComplex K D₀ z₀ fun C =>
          (∃ e, IsFlipEquivalence C e) ∧ ∀ e, ∀ he : IsFlipEquivalence C e,
            IsTotalPlusHomology o (coneHomology C ⟨e, he⟩ id n) ∧
            ∀ i : ℤ, IsSpinPlusHomology o (t (i : ZMod n.natAbs))
              (coneHomologyDegree C ⟨e, he⟩ (fun k => i + n * k) 1) := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨hdiag, t, ht, h⟩ := integerSurgery_of_classComparisons hT hn hY
    (hasClassComparisons_of_targets hT hn (by simpa using hY) (fun i k => by simp)
      fun G _ _ _ _ κ hW hM hH hR ⟨_, hHw⟩ _ _ _ _ hc₁ _ =>
        G.hasLevelTargets hY.2.1 hT hn hW hM hH hR hHw κ hc₁)
  exact ⟨hdiag, t, ht, fun D₀ z₀ hg hK => FurtherTheory.holdsForKnotComplex_iff.2 ⟨hK,
    holdsForGenericPath_mono (h D₀ z₀ hg hK) fun J hJ => ⟨hJ.1, fun C hC =>
      let ⟨hF, htot, hspin⟩ := hJ.2 C hC
      ⟨⟨_, (flipEquivalence C hF).2⟩, fun e he => ⟨isTotalPlusHomology_anyFlip hF ⟨e, he⟩ htot,
        fun i => isSpinPlusHomology_anyFlip hF ⟨e, he⟩ (hspin i)⟩⟩⟩⟩⟩

-- The statement reads the scalars as the commutative ring of integers modulo two: the routes to
-- their semiring that start from a field are tried last here.
attribute [local instance 10] DivisionSemiring.toSemiring DivisionRing.toRing
  Semifield.toCommSemiring Field.toCommRing

/-- **The rational surgery formula of Ozsváth and Szabó**, proved.

Route: the surgery curve of slope `p / q` is drawn on the frame of the knot
(`exists_isTwistedSystem`, `exists_surgeryGeometry`), and the proof of the integer formula is
carried out there for all `q` at once: the large surgeries (`SurgeryGeometry.exists_levelHooks`),
the twisted exact triangle (`SurgeryGeometry.exists_twistedSide`), the moves to the knot
(`IsBridgeChain.exists_generic_levelBridge`, `exists_levelSweep`), the targets of every level
(`SurgeryGeometry.hasLevelTargets`), the comparison below each level
(`SurgeryGeometry.hasLevelComparisons_of_target`), the truncated groups
(`hasRelativelyGradedEquiv_of_delta`), the change of path (`exists_piece_of_levels`) and the
invariance of the knot complex (`exists_knotComplex_model`); then any flip serves, all being
homotopic (`SurgeryFormula.surgery_anyFlip`). Departures: the source writes the surgery as a Morse
surgery on the sum of the knot with the core of a lens space, and uses the formula for Morse
surgeries, the Künneth formula for sums of knots and the simplicity of that core; none of them is
used here. As for integers, levels of relation domains take the place of an area filtration, and
indices of periodic and triangle classes that of the gradings of cobordism maps. -/
theorem exists_bijective_rationalSurgery_forall_flip_proved
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (T : Knot.Tube K)
    (hT : T.IsZeroFramed) (p q : ℤ) (hp : p ≠ 0) (hq : 1 ≤ q) (hpq : Int.gcd p q = 1)
    (Y : Type) [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    (o : Manifold.Orientation (𝓡 3) Y)
    (hY : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => p)
      (fun _ => q) o) :
    (∃ (D₀ : AnalyticDiagram (Manifold.sphereOrientation 3)) (z₀ : D₀.Surface),
      0 < D₀.genus ∧ IsSecondBasepoint K D₀ z₀) ∧
    ∃ t : Fin p.natAbs → SmoothEulerStructure (𝓡 3) Y, Function.Bijective t ∧
      ∀ (D₀ : AnalyticDiagram (Manifold.sphereOrientation 3)) (z₀ : D₀.Surface), 0 < D₀.genus →
        IsSecondBasepoint K D₀ z₀ → HoldsForKnotComplex K D₀ z₀ fun C =>
          (∃ e, IsFlipEquivalence C e) ∧ ∀ e, ∀ he : IsFlipEquivalence C e,
            IsTotalPlusHomology o (ModuleCat.of (ZMod 2)[X]
              (⨁ i : Fin p.natAbs, coneHomology C ⟨e, he⟩ (fun k => ((i : ℤ) + p * k) / q) 1)) ∧
            ∀ i : Fin p.natAbs, IsSpinPlusHomology o (t i)
              (coneHomologyDegree C ⟨e, he⟩ (fun k => ((i : ℤ) + p * k) / q) 1) := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hq' : ((q.toNat : ℕ) : ℤ) = q := Int.toNat_of_nonneg (zero_le_one.trans hq)
  obtain ⟨hdiag, t, ht, h⟩ := rationalSurgery_of_classComparisons hT hp hq hpq hY
    (hasClassComparisons_of_targets hT hp (by rw [hq']; exact hY) (fun i k => by rw [hq'])
      fun G _ _ _ _ κ hW hM hH hR ⟨_, hHw⟩ _ _ _ _ hc₁ _ =>
        G.hasLevelTargets hY.2.1 hT hp hW hM hH hR hHw κ hc₁)
  exact ⟨hdiag, t, ht, fun D₀ z₀ hg hK => FurtherTheory.holdsForKnotComplex_iff.2 ⟨hK,
    holdsForGenericPath_mono (h D₀ z₀ hg hK) fun J hJ =>
      ⟨hJ.1, fun C hC => surgery_anyFlip (hJ.2 C hC)⟩⟩⟩

end KnotFloer
