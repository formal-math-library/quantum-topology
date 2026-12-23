/-
The surgery formula of a level and the Kirby colour value of the older part of the library.
-/
import Canon.Bridge.Proofs.Export.Invariant.LevelColour
import Canon.Bridge.Proofs.Surface.ClosedModel
import Canon.Bridge.Proofs.ReshetikhinTuraev.Surgery

/-!
# The value of a level in the two parts of the library

The surgery formula of this library at a level, for the whole weight lattice, is the normalised
value of the colour of the alcove of a presenting link of the older part of the library, which is unchanged
under Kirby moves; so the formula is an invariant of the manifold.

## Main statements

* `Export.exists_isKirbyColourValue_formula`
* `Export.formula_eq_of_isClosureSurgery`
* `Export.exists_isModule_isClosureSurgery`
-/

noncomputable section

open scoped Manifold ContDiff
open Metric QuantumGroup QuantumInvariant WRT.Lie

namespace Export

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k N : ℕ}
  {ρ : Uq (RatFunc ℂ) (ratParam ^ C.index) (RootDatum.rootLattice C) →ₐ[RatFunc ℂ]
    Matrix (Fin N) (Fin N) (RatFunc ℂ)}
  {col : Fin N → I → ℤ} {w₀ : List I}

/-- The number `F (L; Ω)` of a level is the value in the colour of the level. -/
theorem linkValue_eq_value {n : ℕ} (c : Matrix (Fin N × Fin N) (Fin N × Fin N) (RatFunc ℂ))
    (w : List (Fin (n - 1) × Bool)) :
    IsLevelValue.linkValue C k ⊤ ρ col c w =
      IsStrongKirbyColor.value C (IsLevelValue.param C k) ρ col c
        (IsLevelValue.colour C k ⊤ ρ col) w :=
  rfl

/-- The surgery formula of a word is the normalised value of the colour of the alcove of a link
presenting every bundled copy of the manifold, with the components and inertia of the word. -/
theorem exists_isKirbyColourValue_formula (hC : C.IsSimple)
    (hmod : IsLevelValue.IsModule C k ρ col w₀) {n : ℕ} {w : List (Fin (n - 1) × Bool)}
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
    (hs : Braid.IsClosureSurgery w M o) {T : Canon.ClosedOrientedManifold 3}
    (hT : o.Diffeomorphic (Manifold.Orientation.ofOther T.orientation)) :
    ∃ F : Canon.SpatialFramedLink, T.IsPresentedBy F ∧
      F.numComponents = Fintype.card (ReshetikhinTuraev.Component w) ∧
      F.sigmaPos = ((ReshetikhinTuraev.linkingMatrix w).map (Int.cast : ℤ → ℝ)).posInertia ∧
      F.sigmaNeg = ((ReshetikhinTuraev.linkingMatrix w).map (Int.cast : ℤ → ℝ)).negInertia ∧
      F.IsKirbyColourValue C.toOther (C.toOther.shiftedLevelRoot k) (C.toOther.alcoveColour k)
        (IsLevelValue.formula C k ⊤ ρ col (braiding C ratParam ρ ρ w₀) w) := by
  simp only [IsLevelValue.formula, linkValue_eq_value, param_eq_shiftedLevelRoot hC]
  exact exists_isKirbyColourValue_quotient hmod.1 hmod.2.1 hC.2.2
    (colourMatches_alcoveColour hC hmod.1 hmod.2.2 hmod.1 hmod.2.1 hmod.2.2)
    ((C.isNormalisedSimple_toOther hC).isKirbyColour_alcoveColour k) hs hT

/-- **The surgery formula of a level does not depend on the presentation.** Two presentations of
one manifold, each computed in a module with the weights of the level, give one number. -/
theorem formula_eq_of_isClosureSurgery (hC : C.IsSimple) {M : Type*} [TopologicalSpace M]
    [T2Space M] [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {N' : ℕ}
    {ρ' : Uq (RatFunc ℂ) (ratParam ^ C.index) (RootDatum.rootLattice C) →ₐ[RatFunc ℂ]
      Matrix (Fin N') (Fin N') (RatFunc ℂ)} {col' : Fin N' → I → ℤ} {w₀' : List I}
    (hmod : IsLevelValue.IsModule C k ρ col w₀) (hmod' : IsLevelValue.IsModule C k ρ' col' w₀')
    {n n' : ℕ} {w : List (Fin (n - 1) × Bool)} {w' : List (Fin (n' - 1) × Bool)}
    (hs : Braid.IsClosureSurgery w M o) (hs' : Braid.IsClosureSurgery w' M o) :
    IsLevelValue.formula C k ⊤ ρ col (braiding C ratParam ρ ρ w₀) w =
      IsLevelValue.formula C k ⊤ ρ' col' (braiding C ratParam ρ' ρ' w₀') w' := by
  obtain ⟨T, Φ, hΦ⟩ := o.exists_closedOrientedManifold_other finrank_euclideanSpace_fin
  obtain ⟨F, hF, -, -, -, hv⟩ := exists_isKirbyColourValue_formula hC hmod hs (T := T) ⟨Φ, hΦ⟩
  obtain ⟨F', hF', -, -, -, hv'⟩ := exists_isKirbyColourValue_formula hC hmod' hs' (T := T) ⟨Φ, hΦ⟩
  exact (hF.isKirbyEquivalent hF').isKirbyColourValue_eq
    ((C.isNormalisedSimple_toOther hC).isKirbyColour_alcoveColour k) hv hv'

/-- Every closed connected oriented manifold has a presentation and a module for each level. -/
theorem exists_isModule_isClosureSurgery (hC : C.IsSimple) (k : ℕ) {M : Type} [TopologicalSpace M]
    [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) :
    ∃ (N : ℕ)
      (ρ : Uq (RatFunc ℂ) (ratParam ^ C.index) (RootDatum.rootLattice C) →ₐ[RatFunc ℂ]
        Matrix (Fin N) (Fin N) (RatFunc ℂ))
      (col : Fin N → I → ℤ) (w₀ : List I) (n : ℕ) (w : List (Fin (n - 1) × Bool)),
      IsLevelValue.IsModule C k ρ col w₀ ∧ Braid.IsClosureSurgery w M o := by
  obtain ⟨n, w, hw⟩ := Braid.exists_isClosureSurgery o
  obtain ⟨w₀, hw₀⟩ := hC.1.exists_isLongestWord
  have hfin := C.finite_levelWeights ⟨_, hC.1.isGreatest_highestRoot hC.2.1⟩ k
  obtain ⟨N, ρ, col, hρ, hcol⟩ := exists_isHighestWeightSum C ratParam hC.1
    (QuantumInvariant.pow_index_pow_ne_one C ratParam hC.1 not_isOfFinOrder_ratFuncX)
    hfin.toFinset fun μ hμ => (hfin.mem_toFinset.1 hμ).2.2.1
  exact ⟨N, ρ, col, w₀, n, w, ⟨hρ, hw₀, fun μ hμ => (hcol μ).1 (hfin.mem_toFinset.2 hμ)⟩, hw⟩

end Export

end
