import Canon.AlgebraicTopology.EllipticCohomology.TMF.Descent

/-!
# Collapsing spectral sequences

A graded group with complete filtrations is the abutment of the spectral sequence that starts from
its graded pieces and has no differentials.
-/

universe v w

open CategoryTheory Limits

noncomputable section

namespace ComplementaryLemmas

variable (E₂ : ℤ → ℤ → AddCommGrpCat.{v})

/-- The page with zero differentials. -/
def collapsingPage (r : ℤ) :
    HomologicalComplex AddCommGrpCat.{v} (ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)) where
  X pq := E₂ pq.1 pq.2
  d _ _ := 0

/-- The spectral sequence with `E₂`-term `E₂` and zero differentials. -/
def collapsing : E₂CohomologicalSpectralSequence AddCommGrpCat.{v} where
  page r _ := collapsingPage E₂ r
  iso r _ pq _ _ :=
    (ShortComplex.LeftHomologyData.ofZeros ((collapsingPage E₂ r).sc pq) rfl rfl).homologyIso

variable {E₂} {H : ℤ → AddCommGrpCat.{w}}

/-- The collapsing spectral sequence of a graded group `H` with complete filtrations `F`, from the
graded pieces `F^s H_n / F^{s+1} H_n ≅ E₂^{s,-n-s}`. -/
def collapsingConvergent (hE₂ : ∀ p q, p < 0 → IsZero (E₂ p q)) (F : ∀ n, ℕ → AddSubgroup (H n))
    (F_zero : ∀ n, F n 0 = ⊤) (F_succ_le : ∀ n s, F n (s + 1) ≤ F n s)
    (iInf_F : ∀ n, ⨅ s, F n s = ⊥)
    (complete : ∀ n (x : ℕ → H n), (∀ s, x (s + 1) - x s ∈ F n s) → ∃ y, ∀ s, y - x s ∈ F n s)
    (e : ∀ n (s : ℕ), (F n s ⧸ (F n (s + 1)).addSubgroupOf (F n s)) ≃+ E₂ s (-n - s)) :
    ConvergentSpectralSequence E₂ H where
  E := collapsing E₂
  e₂Iso _ _ := Iso.refl _
  isZero := hE₂
  F := F
  F_zero := F_zero
  F_succ_le := F_succ_le
  iInf_F := iInf_F
  complete := complete
  r₀ _ _ := 2
  two_le_r₀ _ _ := le_rfl
  d_from_eq_zero _ _ _ _ _ := rfl
  d_to_eq_zero _ _ _ _ _ := rfl
  eInftyIso := e

end ComplementaryLemmas
