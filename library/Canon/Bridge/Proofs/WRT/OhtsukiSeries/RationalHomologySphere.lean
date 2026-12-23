/-
The `SO(3)` invariant of a rational homology sphere as a surgery ratio.
-/
import Canon.Bridge.Proofs.WRT.OhtsukiSeries.DeterminantSeries
import Canon.Bridge.Proofs.WRT.PSUTwoValue

/-!
# The `SO(3)` invariant of a rational homology sphere as a surgery ratio

One framed link presents a given rational homology sphere, and at every odd `r ≥ 3` the surgery
ratio of its diagrams in the colours of odd dimension is the only value of the `PSU(2)` invariant.

## Main results

* `Manifold3.IsRationalHomologySphere.exists_isPSUValue_two_iff_oddColourValue`
* `Manifold3.firstHomologyOrder_congr`
-/

noncomputable section

open scoped Manifold ContDiff

namespace Manifold3

universe u

/-- The order of the first homology is invariant under homeomorphisms. -/
theorem firstHomologyOrder_congr {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    (e : M ≃ₜ N) : firstHomologyOrder M = firstHomologyOrder N :=
  Nat.card_congr ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).mapIso (TopCat.isoOfHomeo (X := TopCat.of M)
      (Y := TopCat.of N) e)).toLinearEquiv.toEquiv)

/-- A diagram of a presentation of nonzero determinant of a rational homology sphere gives, in
the colours of odd dimension, the only value of the `PSU(2)` invariant. -/
theorem IsRationalHomologySphere.isPSUValue_two_iff_oddColourValue {M : Type}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (hM : IsRationalHomologySphere (𝓡 3) M) {o : Manifold.Orientation (𝓡 3) M}
    {T : Canon.ClosedOrientedManifold 3}
    (hT : o.Diffeomorphic (Manifold.Orientation.ofOther T.orientation))
    {F : Canon.SpatialFramedLink} (h0 : F.linkingMatrix.det ≠ 0) (hF : T.IsPresentedBy F) {p : ℕ}
    (hp : Odd p) (h3 : 3 ≤ p) {a : ℂˣ} (ha : IsPrimitiveRoot (a : ℂ) (2 * p))
    (ha4 : (a : ℂ) ^ 4 = Complex.exp (2 * Real.pi * Complex.I / p)) {D : Canon.LinkDiagram}
    (hD : D.RepresentsFramed F) (s : ℂ) :
    WRT.IsPSUValue 2 p M o s ↔ s = D.oddColourValue p a := by
  obtain ⟨-, -, -, -, hcon, -⟩ := id hM
  have hv : ∀ s, WRT.IsPSUValue 2 p M o s → s = D.oddColourValue p a := fun s hs =>
    mul_left_cancel₀ (Canon.LinkDiagram.eta_ne_zero ha h3)
      (((hs.isSO3RTInvariant hp h3 hM ha ha4 hT).eq
        ⟨⟨h3, hp, ha⟩, F, hF, D, hD, rfl⟩).trans
          (hD.so3RTValue_eq_eta_mul_oddColourValue h0 h3 hp ha))
  obtain ⟨s₀, hs₀⟩ := WRT.exists_isPSUValue_two hp h3 o
  exact ⟨hv s, fun e => by rwa [e, ← hv s₀ hs₀]⟩

/-- A rational homology sphere has a presentation, of linking determinant `± |H₁(M; ℤ)|`, whose
surgery ratio in the colours of odd dimension is at every odd `r ≥ 3` the only value of the
`PSU(2)` invariant. -/
theorem IsRationalHomologySphere.exists_isPSUValue_two_iff_oddColourValue {M : Type}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (hM : IsRationalHomologySphere (𝓡 3) M) (o : Manifold.Orientation (𝓡 3) M) :
    ∃ F : Canon.SpatialFramedLink, F.linkingMatrix.det ≠ 0 ∧
      F.linkingMatrix.det.natAbs = firstHomologyOrder M ∧
      ∀ p : ℕ, Odd p → 3 ≤ p → ∀ a : ℂˣ, IsPrimitiveRoot (a : ℂ) (2 * p) →
        (a : ℂ) ^ 4 = Complex.exp (2 * Real.pi * Complex.I / p) →
          ∀ D : Canon.LinkDiagram, D.RepresentsFramed F → ∀ s : ℂ,
            WRT.IsPSUValue 2 p M o s ↔ s = D.oddColourValue p a := by
  obtain ⟨-, -, -, -, hcon, -⟩ := id hM
  obtain ⟨T, Φ, hΦ⟩ := o.exists_closedOrientedManifold_other finrank_euclideanSpace_fin
  have : ConnectedSpace T.carrier := Φ.toHomeomorph.surjective.connectedSpace Φ.continuous
  obtain ⟨F, hF⟩ := T.exists_isPresentedBy
  obtain ⟨h0, hdet⟩ := hM.natAbs_det_linkingMatrix Φ.toHomeomorph hF
  exact ⟨F, h0, hdet, fun p hp h3 a ha ha4 D hD =>
    hM.isPSUValue_two_iff_oddColourValue ⟨Φ, hΦ⟩ h0 hF hp h3 ha ha4 hD⟩

end Manifold3

namespace WRT

/-- At every odd `p ≥ 3` a primitive `2 p`-th root has the fourth power `exp (2 π i / p)`. -/
theorem exists_primitiveRoot_pow_four_eq_exp {p : ℕ} (hp : Odd p) (h3 : 3 ≤ p) :
    ∃ a : ℂˣ, IsPrimitiveRoot (a : ℂ) (2 * p) ∧
      (a : ℂ) ^ 4 = Complex.exp (2 * Real.pi * Complex.I / p) := by
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 2 := ⟨p - 2, by omega⟩
  obtain ⟨a, ha, ha4⟩ := Canon.LinkDiagram.exists_primitiveRoot_two_mul hp
    (IsPSUValue.isPrimitiveRoot_suLevelRoot_two k)
  exact ⟨a, ha, by rw [← IsPSUValue.suLevelRoot_two_pow_four, ← Units.val_pow_eq_pow_val, ha4,
    Units.val_pow_eq_pow_val]⟩

end WRT

end
