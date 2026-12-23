/-
The bound at a boundary slope reduced to the split of a surface with fewest circles.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Assembly.Coordinates
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Peripheral.Periods
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Presentation.PairGenerators
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Straight.Minimal
import Canon.Surface.Basic

/-!
# The bound at a boundary slope, in the coordinates of a split

A separating π₁-injective surface of slope `±r₁` on the torus that is not boundary parallel gives
the split of one with fewest circles.  In the coordinates of the split the filling along `r₁` is
the one along the first
circle, the filling along `r₂` is the one along a straight circle whose second exponent is the
distance of the two slopes, and the periods are malnormal.  So the bound follows from a bound on
that exponent.

## Main results

* `Manifold3.CyclicSurgery.slopeDistance_le_one_of_split`
-/

open Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.CyclicSurgery

open _root_.CyclicSurgery (Split HasSlope)

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

/-- **The bound from a minimal split.** The distance of two slopes, the first that of a separating
π₁-injective surface that is not boundary parallel, is at most one if, for a split of genus `g`
with fewest circles and malnormal periods, straight in coordinates whose first circle has the
first slope, the fillings along the two slopes force the second exponent of the second slope to
be at most one. -/
theorem slopeDistance_le_one_of_split (hM : Manifold.IsOrientableB (𝓡∂ 3) M)
    (T : BoundaryTori M 1) (C : Hyperbolic.CompleteStructure ((𝓡∂ 3).interior M))
    (hvol : C.volume < ⊤) {r₁ r₂ : ℤ × ℤ} (h₁ : IsCoprime r₁.1 r₁.2) (h₂ : IsCoprime r₂.1 r₂.2)
    {W₁ W₂ : Type} [TopologicalSpace W₁] [TopologicalSpace W₂]
    (hW₁ : IsDehnFilling M (fun _ : Unit => range (T.torus 0))
      (fun _ => T.curve 0 r₁.1 r₁.2) W₁)
    (hW₂ : IsDehnFilling M (fun _ : Unit => range (T.torus 0))
      (fun _ => T.curve 0 r₂.1 r₂.2) W₂)
    {F : Set M} (hF : TopManifold.IsProperSubmanifold 3 2 F) (hFc : IsConnected F)
    (hne : (F ∩ range (T.torus 0)).Nonempty) (hslope : HasSlope (T.torus 0) r₁.1 r₁.2 F)
    (hFi : IsPi1Injective F) (hFp : ¬ IsBoundaryParallel F) (hsep : ¬ IsPreconnected Fᶜ)
    (hsplit : ∀ (G : Set M) (P : Split M) (R : C(M, M)) (Ψ : Circle × Circle ≃ₜ Circle × Circle)
      (g : ℕ) (a b : ℤ),
      TopManifold.IsProperSubmanifold 3 2 G → IsConnected G →
      HasSlope (T.torus 0) r₁.1 r₁.2 G → ¬ IsBoundaryParallel G → ¬ IsPreconnected Gᶜ →
      (∀ q, P.torus q = T.torus 0 (Ψ q)) →
      (((Ψ : C(Circle × Circle, Circle × Circle)).comp ⟨fun u => (u, 1), by fun_prop⟩).Homotopic
          ⟨fun z => (z ^ r₁.1, z ^ r₁.2), by fun_prop⟩ ∨
        ((Ψ : C(Circle × Circle, Circle × Circle)).comp ⟨fun u => (u, 1), by fun_prop⟩).Homotopic
          ⟨fun z => (z ^ (-r₁.1), z ^ (-r₁.2)), by fun_prop⟩) →
      P.surface = R ⁻¹' G → (∀ q, R (T.torus 0 q) = T.torus 0 q) →
      R.HomotopicRel (ContinuousMap.id M) (range (T.torus 0)) →
      (∃ e : C(M, M), ∀ y, R (e y) = y) →
      range P.torus = TopManifold.boundary 3 M →
      2 * P.num ≤ Nat.card (ConnectedComponents (T.torus 0 ⁻¹' F)) →
      IsPathConnected P.surface → IsPathConnected P.pieceOne → IsPathConnected P.pieceTwo →
      IsPi1Injective P.surface →
      (∀ n ∈ P.surface, n ∉ range P.collar →
        ∃ Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2) × ℝ), n ∈ Φ.source ∧
          ∀ y ∈ Φ.source, (y ∈ P.pieceOne ↔ 0 ≤ (Φ y).2) ∧ (y ∈ P.pieceTwo ↔ (Φ y).2 ≤ 0)) →
      (∀ G' : Set M, TopManifold.IsProperSubmanifold 3 2 G' → IsConnected G' →
        (G' ∩ range (T.torus 0)).Nonempty → HasSlope (T.torus 0) r₁.1 r₁.2 G' →
        IsPi1Injective G' → ¬ IsPreconnected G'ᶜ →
        Nat.card (ConnectedComponents (T.torus 0 ⁻¹' G')) < 2 * P.num → IsBoundaryParallel G') →
      Surface.IsOfType P.surface g (2 * P.num) 0 →
      (∀ [PathConnectedSpace P.surface] (x₀ : P.surface), Function.Injective (P.periodHom x₀) ∧
        ∀ v ≠ 1, ∀ h, h * P.periodHom x₀ v * h⁻¹ ∈ (P.periodHom x₀).range →
          h ∈ (P.periodHom x₀).range) →
      IsCoprime a b →
      IsDehnFilling M (fun _ : Unit => range P.torus) (fun _ u => P.torus (u, 1)) W₁ →
      IsDehnFilling M (fun _ : Unit => range P.torus) (fun _ u => P.torus (u ^ a, u ^ b)) W₂ →
      b.natAbs ≤ 1) :
    slopeDistance r₁ r₂ ≤ 1 := by
  have hbd : range (T.torus 0) = TopManifold.boundary 3 M := by
    rw [TopManifold.boundary_eq_modelBoundary, ← T.iUnion_range]
    exact (iUnion_eq_const fun i => by rw [Subsingleton.elim i 0]).symm
  obtain ⟨G, P, R, Ψ, hG, hGc, hGs, hGp, hGsep, htorus, hΨ, hsurf, hRτ, hR, hsec,
      hrange, hcard, hpc, hpc₁, hpc₂,
      hinj, hflat, hmin⟩ := _root_.CyclicSurgery.exists_minimal_split
    TopManifold.IsTopologicalManifold.of_chartedSpace (T.isEmbedding 0) hbd h₁ hF hFc
    hne hslope hFi hFp hsep
  obtain ⟨g, hg, -⟩ := P.exists_pairGenerators
    (Bridge.isOrientableManifold_of_isOrientableB_halfSpace hM)
    hrange hpc hflat
  -- both fillings in the coordinates of the split
  obtain ⟨a, b, hab, hb, hfill₁, hfill₂⟩ :=
    exists_fillings_of_coordinates P htorus h₁ h₂ hΨ hW₁ hW₂
  rw [← hb]
  exact hsplit G P R Ψ g a b hG hGc hGs hGp hGsep htorus hΨ hsurf hRτ hR hsec hrange hcard hpc hpc₁
    hpc₂ hinj hflat
    hmin hg (fun x₀ => P.periodHom_malnormal x₀ hM T C hvol Ψ htorus) hab hfill₁
    hfill₂

end Manifold3.CyclicSurgery

end
