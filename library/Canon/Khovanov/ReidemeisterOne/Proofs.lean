/-
Invariance of Khovanov homology under the first Reidemeister move: proof.
-/
import Canon.Khovanov.ReidemeisterOne.Statements
import Canon.Lemmas.Khovanov.KinkDecomposition

/-!
# Khovanov homology and the first Reidemeister move: proof

The proof follows Lee's treatment of the type I move.  The chains of the diagram `D'` with the
kink are three copies of the chains of the diagram `D` without it
(`KhovanovB.isParts_kink`), the differential of `D'` is computed on each of them
(`KhovanovB.isKinkDifferential_kink`), and the rest is linear algebra
(`Canon.Lemmas.Khovanov.ReidemeisterI`).
-/

open Diagram TensorProduct

namespace KhovanovB

set_option linter.unusedVariables false in
/-- **Invariance of Khovanov homology under the first Reidemeister move.**

Route: Lee's decomposition for the type I move.  The direct sum of the two smoothings of `a`
and the components of the differential on them are `KhovanovB.isCompl_range_resolveIncl`,
`KhovanovB.resolveIncl_mem_bracketPiece_iff`, `KhovanovB.bracketPiece_le_map_resolveIncl_sup`,
`KhovanovB.differential_resolveIncl_false_sub_mem` and
`KhovanovB.differential_resolveIncl_true_of_last`, and the identification of the chains of
the `0`-smoothing with the chains of `D` tensor `A` is `KhovanovB.circleTensor_bijective`.  The
three copies of the chains of `D` inside the chains of `D'` are `KhovanovB.isParts_kink`; the
three components of the differential are `KhovanovB.isKinkDifferential_kink`, where the
component along the edges at `a` is computed in `KhovanovB.incidence_kink` (the small circle
labelled `1` is merged by the unit law) and the components inside the two smoothings in
`KhovanovB.incidence_kinkLift` and `KhovanovB.differential_resolveIncl_true_of_last`; the
bidegrees are `KhovanovB.isGraded_kink`.
The subcomplexes, the direct sum and the formula for the elements of `X₁` are
`ReidemeisterI.mem_X₁_iff_πₛ`, `ReidemeisterI.d'_mem_X₁`, `ReidemeisterI.d'_mem_X₂`,
`ReidemeisterI.isCompl_X₁_X₂`, `ReidemeisterI.exists_eq_κ₁_add_κₓ`.  Departures: the acyclicity
of `X₂` is proved by an explicit contracting homotopy (`ReidemeisterI.IsGraded.acyclic_X₂`), and
the isomorphism on homology is induced by `ρ` on all cycles of `D'`, which is a chain map on the
whole complex (`ReidemeisterI.exists_homologyEquiv`).  The standing assumption `hm`, that `D'` is
`D` with a curl added, is not needed: the type of the curl, `h`, is all that the proof uses. -/
theorem exists_reidemeisterOne_decomposition_proved (R : Type*) [CommRing R] (D' : PD)
    (a : Fin D'.numCrossings) (ha : ∀ c, c ≤ a) (pos : Bool)
    (hm : PD.AddsCurl pos (D'.resolve a true) D')
    (h : D'.resolve a false = (D'.resolve a true).addLoop) :
    (Function.Injective (resolveIncl R D' a false) ∧
      Function.Injective (resolveIncl R D' a true) ∧
      IsCompl (LinearMap.range (resolveIncl R D' a false))
        (LinearMap.range (resolveIncl R D' a true)) ∧
      (∀ (i j : ℤ) y, resolveIncl R D' a false y ∈ bracketPiece R D' i j ↔
        y ∈ bracketPiece R (D'.resolve a false) i j) ∧
      (∀ (i j : ℤ) z, resolveIncl R D' a true z ∈ bracketPiece R D' (i + 1) (j + 1) ↔
        z ∈ bracketPiece R (D'.resolve a true) i j) ∧
      (∀ i j : ℤ, bracketPiece R D' i j ≤
        (bracketPiece R (D'.resolve a false) i j).map (resolveIncl R D' a false) ⊔
          (bracketPiece R (D'.resolve a true) (i - 1) (j - 1)).map (resolveIncl R D' a true)) ∧
      (∀ y, differential R D' (resolveIncl R D' a false y) -
          resolveIncl R D' a false (differential R (D'.resolve a false) y) ∈
        LinearMap.range (resolveIncl R D' a true)) ∧
      (∀ z, differential R D' (resolveIncl R D' a true z) =
        resolveIncl R D' a true (differential R (D'.resolve a true) z)) ∧
      Function.Bijective fun t : (EnhancedState (D'.resolve a true) → R) ⊗[R] DualNumber R =>
        (h ▸ circleTensor R (D'.resolve a true) t : EnhancedState (D'.resolve a false) → R)) ∧
    ∃ (X₁ X₂ : Submodule R (EnhancedState D' → R))
      (ρ : (EnhancedState D' → R) →ₗ[R] (EnhancedState (D'.resolve a true) → R)),
      (∀ x, x ∈ X₁ ↔ x ∈ LinearMap.range (resolveIncl R D' a false) ∧
          ∀ S : EnhancedState D', S.state a = true → differential R D' x S = 0) ∧
      (∀ x, x ∈ X₂ ↔ ∃ y z, x =
          resolveIncl R D' a false (h ▸ circleTensor R (D'.resolve a true) (y ⊗ₜ[R] 1)) +
            resolveIncl R D' a true z) ∧
      (∀ x ∈ X₁, differential R D' x ∈ X₁) ∧ (∀ x ∈ X₂, differential R D' x ∈ X₂) ∧
      IsCompl X₁ X₂ ∧
      (∀ i j : ℤ, bracketPiece R D' i j ≤
          X₁ ⊓ bracketPiece R D' i j ⊔ X₂ ⊓ bracketPiece R D' i j) ∧
      (∀ i j : ℤ, ∀ x ∈ X₂ ⊓ bracketPiece R D' i j, differential R D' x = 0 →
          ∃ y ∈ X₂ ⊓ bracketPiece R D' (i - 1) j, differential R D' y = x) ∧
      (∀ x ∈ X₁, ∃ y z, x = resolveIncl R D' a false
          (h ▸ circleTensor R (D'.resolve a true) (y ⊗ₜ[R] 1 + z ⊗ₜ[R] DualNumber.eps))) ∧
      (∀ y z, ρ (resolveIncl R D' a false
          (h ▸ circleTensor R (D'.resolve a true) (y ⊗ₜ[R] 1 + z ⊗ₜ[R] DualNumber.eps))) = z) ∧
      (∀ x ∈ X₁, ρ (differential R D' x) = differential R (D'.resolve a true) (ρ x)) ∧
      (∀ x ∈ X₁, ρ x = 0 → x = 0) ∧
      (∀ i j : ℤ, ∀ x ∈ X₁ ⊓ bracketPiece R D' i j,
          ρ x ∈ bracketPiece R (D'.resolve a true) i (j + 1)) ∧
      (∀ i j : ℤ, ∀ w ∈ bracketPiece R (D'.resolve a true) i (j + 1),
          ∃ x ∈ X₁ ⊓ bracketPiece R D' i j, ρ x = w) ∧
      ∀ i j : ℤ, ∃ e : bracketHomology R D' i j ≃ₗ[R]
          bracketHomology R (D'.resolve a true) i (j + 1),
        ∀ (z : ↥(LinearMap.ker (differential R D') ⊓ bracketPiece R D' i j))
          (hz : ρ z.1 ∈ LinearMap.ker (differential R (D'.resolve a true)) ⊓
            bracketPiece R (D'.resolve a true) i (j + 1)),
          z.1 ∈ X₁ → e (Submodule.Quotient.mk z) = Submodule.Quotient.mk ⟨ρ z.1, hz⟩ := by
  have hD' := D'.isPlanar
  have hp := isParts_kink R h
  have hd := isKinkDifferential_kink R h hD' ha
  have hg := fun j : ℤ => isGraded_kink R h hD' j
  have hκ₁ : ∀ y : EnhancedState (D'.resolve a true) → R,
      resolveIncl R D' a false (h ▸ circleTensor R (D'.resolve a true) (y ⊗ₜ[R] 1)) =
        kinkIncl R h 1 y := fun y => resolveIncl_eqRec_circleTensor R h _
  have hκ : ∀ y z : EnhancedState (D'.resolve a true) → R,
      resolveIncl R D' a false (h ▸ circleTensor R (D'.resolve a true)
        (y ⊗ₜ[R] 1 + z ⊗ₜ[R] DualNumber.eps)) =
        kinkIncl R h 1 y + kinkIncl R h DualNumber.eps z := fun y z =>
    (resolveIncl_eqRec_circleTensor R h _).trans (map_add (kinkChain R h) _ _)
  refine ⟨⟨resolveIncl_injective R, resolveIncl_injective R, isCompl_range_resolveIncl R D' a,
    fun i j y => ?_, fun i j z => ?_, bracketPiece_le_map_resolveIncl_sup R D' a,
    differential_resolveIncl_false_sub_mem R hD' a,
    differential_resolveIncl_true_of_last R (isMergeSplit_of_isPlanar hD') ha,
    (bijective_eqRec R h).comp (circleTensor_bijective R _)⟩, ?_⟩
  · have hy := resolveIncl_mem_bracketPiece_iff R (D := D') (c := a) (e := false) y i j
    rwa [if_neg Bool.false_ne_true, add_zero, add_zero] at hy
  · have hz := resolveIncl_mem_bracketPiece_iff R (D := D') (c := a) (e := true) z i j
    rwa [if_pos rfl] at hz
  refine ⟨ReidemeisterI.X₁ (kinkIncl R h 1) (kinkIncl R h DualNumber.eps) (kinkXi R h),
    ReidemeisterI.X₂ (kinkIncl R h 1) (resolveIncl R D' a true), kinkCoeff R h true,
    fun x => ?_, fun x => ?_, fun x hx => ReidemeisterI.d'_mem_X₁ hp hd hx,
    fun x hx => ReidemeisterI.d'_mem_X₂ hp hd hx, ReidemeisterI.isCompl_X₁_X₂ hp,
    fun i j => (hg j).le_sup hp i, fun i j x hx hdx => (hg j).acyclic_X₂ hp hd i hx hdx,
    fun x hx => ?_, fun y z => ?_, fun x _ => ReidemeisterI.πₓ_d' hp hd x,
    fun x hx h0 => ReidemeisterI.eq_zero_of_mem_X₁_of_πₓ hp hx h0,
    fun i j x hx => (hg j).πₓ_mem i x hx.2, fun i j w hw => (hg j).exists_mem_X₁ hp i hw,
    fun i j => ?_⟩
  · rw [ReidemeisterI.mem_X₁_iff_πₛ hp hd, resolveCoeff_true_eq_zero_iff,
      resolveCoeff_eq_zero_iff]
  · rw [ReidemeisterI.mem_X₂]
    exact exists_congr fun y => exists_congr fun z => by rw [hκ₁]
  · obtain ⟨y, z, rfl⟩ := ReidemeisterI.exists_eq_κ₁_add_κₓ hx
    exact ⟨y, z, (hκ y z).symm⟩
  · rw [hκ]
    exact ReidemeisterI.πₓ_κ₁_add_κₓ hp y z
  · obtain ⟨e, he⟩ := ReidemeisterI.exists_homologyEquiv hp hd (hg j) i
    exact ⟨e, fun z hz _ => he z hz⟩

end KhovanovB
