/-
The odd-colour state sum of the exterior of the figure-eight knot as a Reshetikhin–Turaev value.
-/
import Canon.Bridge.Proofs.TuraevViro.ExteriorDouble
import Canon.Other.Proofs.QuantumInvariant.TuraevViro.Double.Proofs

/-!
# The state sum of the figure-eight exterior and the zero surgery on `K # -K`

## Main results

* `Knot.exists_stateSum_figureEight_eq_so3RTValue`.
-/

noncomputable section

open Set Topology Metric
open scoped Manifold ContDiff

namespace Knot

/-- For odd `r ≥ 3` the state sum of even colours of every triangulation of an exterior of the
figure-eight knot is the value at level `r` of the zero surgery on the connected sum of the knot
and its mirror image, computed from any diagram of it. -/
theorem exists_stateSum_figureEight_eq_so3RTValue (T : Tube figureEight.toSphere)
    (h0 : T.IsZeroFramed) (hT : T.PreservesOrientation (Manifold.sphereOrientation 3)) :
    Nonempty (Canon.GluedTriangulation T.exterior) ∧
    ∃ (K : Canon.Knot) (F : Canon.SpatialFramedLink),
      Canon.Knot.IsConnectedSum figureEight.toPeriodOneKnot
        ⟨figureEight.toPeriodOneKnot.1.mirror, figureEight.toPeriodOneKnot.2⟩ K ∧
      F.toLink = K.1 ∧ (∀ i, F.framingNumber i = 0) ∧
      ∀ D : Canon.LinkDiagram, D.RepresentsFramed F → ∀ r : ℕ, 3 ≤ r → Odd r →
        ∀ q a : ℂˣ, (q : ℂ) = Complex.exp (2 * Real.pi * Complex.I / r) →
          (a : ℂ) = Complex.exp (Real.pi * Complex.I / r) →
          ∀ T' : Canon.GluedTriangulation T.exterior,
            T'.so3TuraevViroSum r q = D.so3RTValue r a := by
  obtain ⟨cs, hM, o, hbd⟩ := T.exists_orientedAtlas
  have : CompactSpace T.exterior := isCompact_iff_compactSpace.1 T.isCompact_exterior
  have : PathConnectedSpace ↥figureEight.toSphere.complement :=
    Link.pathConnectedSpace_complement_knot figureEight.toSphere
  have : PathConnectedSpace T.exterior :=
    Function.Surjective.pathConnectedSpace
      (fun y => ⟨T.exteriorInclusion y, T.exteriorRetraction_exteriorInclusion y⟩)
      T.exteriorRetraction.continuous
  refine ⟨Canon.nonempty_gluedTriangulation _, ?_⟩
  obtain ⟨K, F, N, hK, hF, hf, hN, g₁, g₂, h₁, h₂, hun, heq⟩ :=
    exists_doubledExterior_presentation T h0 hT
  rw [← hbd] at heq
  obtain ⟨o', D, hD, hDN⟩ := Canon.exists_isDouble_of_copies o
    (hbd ▸ range_nonempty T.exteriorPoint) N h₁ h₂ hun heq
  refine ⟨K, F, hK, hF, hf, fun D' hD' r hr hodd q a hq ha T' => ?_⟩
  obtain ⟨-, -, -, hall⟩ :=
    Canon.so3TuraevViroSum_eq_rtInvariant_double_proved _ o' r hr hodd q hq a ha
  obtain ⟨x, -, hx⟩ := hall D hD
  have hprim : IsPrimitiveRoot (a : ℂ) (2 * r) := by
    rw [ha, show (Real.pi : ℂ) * Complex.I / r = 2 * Real.pi * Complex.I / (2 * r : ℕ) by
      push_cast; field_simp]
    exact Complex.isPrimitiveRoot_exp _ (by omega)
  have hval : N.IsSO3RTInvariant r a (D'.so3RTValue r a) :=
    ⟨⟨hr, hodd, hprim⟩, F, ⟨N, hN, .refl _⟩, D', hD', rfl⟩
  rw [hx _ (.of_isSO3RTInvariant (hval.of_areOrientedHomeomorphic hDN.symm)) T',
    T.eulerCharacteristic_exterior, neg_zero, zpow_zero, one_mul]

end Knot
