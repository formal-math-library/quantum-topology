import Canon.Lemmas.Algebra.LeadingKoszul.Complex
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.CategoryTheory.Abelian.Projective.Dimension

/-!
# The projective dimension of the trivial module

For an algebra with a leading basis `x α * K μ` over a torus, the complex of induced modules of
`Canon.Lemmas.Algebra.LeadingKoszul.Complex` has as many steps as there are variables, and every
induced module has a projective dimension at most the rank of the torus.

## Main results

* `LeadingPBW.hasProjectiveDimensionLT_torusQuotient`: the dimension of the modules induced from
  the torus.
* `LeadingPBW.hasProjectiveDimensionLT_augmentationModule`: the trivial module has a projective
  dimension at most the number of variables plus the rank of the torus.
-/

universe w v u

open CategoryTheory Abelian Limits

/-- A finite product of modules of projective dimension `< n` has projective dimension `< n`. -/
theorem ModuleCat.hasProjectiveDimensionLT_pi {A : Type u} [Ring A] {ι : Type w} [Finite ι]
    (M : ι → ModuleCat.{max w v} A) (n : ℕ) (h : ∀ i, HasProjectiveDimensionLT (M i) n) :
    HasProjectiveDimensionLT (ModuleCat.of A (∀ i, M i)) n := by
  have := Fintype.ofFinite ι
  have := Abelian.hasFiniteBiproducts (C := ModuleCat.{max w v} A)
  let := HasExt.standard (ModuleCat.{max w v} A)
  have : HasProjectiveDimensionLT (⨁ M) n := HasProjectiveDimensionLT.mk fun q hq Y e =>
    (Ext.biproductAddEquiv (biproduct.isBilimit M) Y q).injective
      (funext fun i => (HasProjectiveDimensionLT.subsingleton (M i) n q hq Y).elim _ _)
  exact hasProjectiveDimensionLT_of_iso (biproduct.isoProduct M ≪≫ ModuleCat.piIsoPi M) n

namespace LeadingPBW

variable {k A σ τ O : Type u} [Field k] [Ring A] [Algebra k A] [DecidableEq τ] [AddCommMonoid O]
  [LinearOrder O] (P : LeadingPBW k A σ τ O)

/-- The quotient by the `K_l - χ_l`, `l` in a set, has a projective dimension at most the size of
the set. -/
theorem hasProjectiveDimensionLT_torusQuotient (χ : Multiplicative (τ → ℤ) →* k) (L : Finset τ) :
    HasProjectiveDimensionLT (ModuleCat.of A (P.TorusQuotient χ L)) (L.card + 1) := by
  induction L using Finset.induction_on with
  | empty => exact hasProjectiveDimensionLT_of_iso (P.torusQuotientEmptyIso χ) 1
  | @insert l L hl ih =>
    obtain ⟨i, p, w, hS⟩ := P.exists_shortExact_torusQuotient χ hl
    rw [Finset.card_insert_of_notMem hl]
    exact hS.hasProjectiveDimensionLT_X₃ _ ih (hasProjectiveDimensionLT_of_ge _ _ _ (Nat.le_succ _))

variable [Fintype τ] [Fintype σ] [LinearOrder σ]

/-- The terms of the complex have a projective dimension at most the rank of the torus. -/
theorem hasProjectiveDimensionLT_chain (j : ℕ) :
    HasProjectiveDimensionLT (ModuleCat.of A (P.Chain j)) (Fintype.card τ + 1) :=
  ModuleCat.hasProjectiveDimensionLT_pi (fun S : Face σ j =>
    ModuleCat.of A (P.Induced (P.twistChar (faceExp S.1)))) _
    fun _ => P.hasProjectiveDimensionLT_torusQuotient _ Finset.univ

variable [IsOrderedCancelAddMonoid O]

/-- The projective dimension of the cycles of a normalised map. -/
theorem hasProjectiveDimensionLT_ker : ∀ (d j : ℕ), Fintype.card σ ≤ j + d →
    ∀ {Q : Type u} [AddCommGroup Q] [Module A Q] (D : P.Chain j →ₗ[A] Q), P.IsNormalised D →
      HasProjectiveDimensionLT (ModuleCat.of A (LinearMap.ker D)) (Fintype.card τ + d)
  | 0, j, hj, Q, _, _, D, hD => by
    obtain ⟨i, p, w, hS⟩ := P.exists_shortExact_ker hD
    have : IsEmpty (Face σ (j + 1)) := ⟨fun S => by
      have := S.1.card_le_univ
      rw [S.2] at this
      omega⟩
    have := hS.epi_g
    have := (IsZero.of_epi p (ModuleCat.isZero_of_subsingleton _)).hasProjectiveDimensionLT_zero
    exact hasProjectiveDimensionLT_of_ge _ 0 _ (Nat.zero_le _)
  | d + 1, j, hj, Q, _, _, D, hD => by
    obtain ⟨i, p, w, hS⟩ := P.exists_shortExact_ker hD
    have := P.hasProjectiveDimensionLT_chain (j + 1)
    exact hS.hasProjectiveDimensionLT_X₃ (Fintype.card τ + d)
      (hasProjectiveDimensionLT_ker d (j + 1) (by omega) (P.step hD) (P.isNormalised_step hD))
      (hasProjectiveDimensionLT_of_ge _ (Fintype.card τ + 1) _ (by omega))

/-- **The trivial module of an algebra with a leading basis over a torus** has a projective
dimension at most the number of variables plus the rank of the torus. -/
theorem hasProjectiveDimensionLT_augmentationModule (ε : A →ₐ[k] k)
    (hK : ∀ μ, ε (P.K (.ofAdd μ)) = 1) :
    HasProjectiveDimensionLT ε.augmentationModule (Fintype.card σ + Fintype.card τ + 1) := by
  obtain ⟨D, hD, hs⟩ := P.exists_isNormalised_augmentationModule ε hK
  have := P.hasProjectiveDimensionLT_chain 0
  rw [add_comm (Fintype.card σ)]
  exact (LinearMap.shortExact_shortComplexKer hs).hasProjectiveDimensionLT_X₃ _
    (P.hasProjectiveDimensionLT_ker (Fintype.card σ) 0 (by omega) D hD)
    (hasProjectiveDimensionLT_of_ge _ (Fintype.card τ + 1) _ (by omega))

end LeadingPBW
