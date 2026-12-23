import Canon.AlgebraicGeometry.Perverse.Weil
import Mathlib.GroupTheory.Index
import Mathlib.RepresentationTheory.Invariants

universe u v w

open CategoryTheory

namespace Representation

variable {Λ Γ V : Type*} [Field Λ] [Group Γ] [AddCommGroup V] [Module Λ V]

/-- An admissible filtration of a representation `ρ` of `Γ` relative to `I ≤ Γ` (the inertia
subgroup `Γ_p^0` of `Γ_p`): a finite increasing `Γ`-stable filtration
`0 = V_0 ⊆ V_1 ⊆ ⋯ ⊆ V_m = V` such that `I` acts on `⊕_k gr_k` through a finite quotient, i.e. some
subgroup `N ≤ I` of finite index in `I` acts trivially on every `gr_k = V_{k+1}/V_k`. For `V` a
finite-dimensional continuous `ℓ`-adic representation of `Γ_p` one exists (Grothendieck).
See more: clay-harmonic-analysis-trace-formula, §9.3.1, unnumbered (p. 616-617, prose).
Catalogue: nt-def-admissible-filtration. -/
structure AdmissibleFiltration (ρ : Representation Λ Γ V) (I : Subgroup Γ) where
  /-- The length `m` of the filtration. -/
  length : ℕ
  /-- The steps `V_k`, `0 ≤ k ≤ m`. -/
  step : Fin (length + 1) → Submodule Λ V
  /-- The filtration is increasing: `V_k ⊆ V_{k+1}`. -/
  monotone : Monotone step
  /-- `V_0 = 0`. -/
  step_zero : step 0 = ⊥
  /-- `V_m = V`. -/
  step_last : step (Fin.last length) = ⊤
  /-- Every `V_k` is `Γ`-stable. -/
  le_comap : ∀ k g, step k ≤ (step k).comap (ρ g)
  /-- `I` acts on `⊕ gr_k` through a finite quotient: a subgroup `N ≤ I` of finite index in `I`
  acts trivially on every `gr_k = V_{k+1}/V_k`. -/
  finite_quotient : ∃ N : Subgroup Γ, N ≤ I ∧ (N.subgroupOf I).FiniteIndex ∧
    ∀ n ∈ N, ∀ (k : Fin length), ∀ v ∈ step k.succ, ρ n v - v ∈ step k.castSucc

namespace AdmissibleFiltration

variable {ρ : Representation Λ Γ V} {I : Subgroup Γ} (F : ρ.AdmissibleFiltration I)

/-- The graded piece `gr_k = V_{k+1}/V_k` of an admissible filtration (`0 ≤ k < m`; the source's
`gr_{k+1}`), the quotient of the subrepresentation `V_{k+1}` by `V_k`, with its `Γ`-action.
See more: clay-harmonic-analysis-trace-formula, §9.3.1, unnumbered (p. 616-617, prose).
Catalogue: nt-def-admissible-filtration. -/
def graded (k : Fin F.length) :
    Representation Λ Γ (F.step k.succ ⧸ (F.step k.castSucc).comap (F.step k.succ).subtype) :=
  Representation.quotient (Representation.subrepresentation ρ _ (F.le_comap k.succ)) _
    fun g _ hv => F.le_comap k.castSucc g hv

/-- Rapoport's semi-simple trace `Tr^ss(Φ; V) = Σ_k Tr(Φ | gr_k(V_•)^I)` of `Φ ∈ Γ` (the Frobenius
`Φ_p`, or a power `Φ_p^r`) computed from an admissible filtration `V_•`: `Φ` acts on the
`I`-invariants of every graded piece since `I` is normal. `Λ` is a field of characteristic `0`
(the source's `Q̄_ℓ`); then the value does not depend on the filtration, and `V ↦ Tr^ss(Φ; In characteristic `p` both fail.
See more: clay-harmonic-analysis-trace-formula, §9.3.1, unnumbered (p. 617, prose).
Catalogue: nt-def-semi-simple-trace. -/
noncomputable def semisimpleTrace [CharZero Λ] [I.Normal] (Φ : Γ) : Λ :=
  ∑ k : Fin F.length, LinearMap.trace Λ _ ((F.graded k).toInvariants I Φ)

end AdmissibleFiltration

end Representation

namespace AlgebraicGeometry.Scheme

variable {F : Type v} [Field F] {X : Scheme.{v}} {Λ : Type u} [Field Λ] {Γ : Type*} [Group Γ]

/-- The semi-simple Lefschetz number `Lef^ss(Φ) = Σ_{x ∈ X(F)} Tr^ss(Φ; RΨ_x)` of `s : X → Spec F`
(`X = Sh ⊗ k_r`, `F = k_r` the degree-`r` extension of the residue field, `Φ = Φ_p^r`), where
`Tr^ss(Φ; RΨ_x) = Σ_i (-1)^i Tr^ss(Φ; H^i(RΨ_x))` for the stalk `Ψ x` of the nearby cycles at
`x`, a complex of representations of `Γ` (Galois group of `Q_{p^r}`, inertia `I`), and `filt x i`
an admissible filtration of its `i`-th cohomology, over a field `Λ` of characteristic `0` (the
source's `Q̄_ℓ`).
See more: clay-harmonic-analysis-trace-formula, equation (11.0.1), unnumbered prose.
Catalogue: nt-def-semi-simple-lefschetz-number. -/
noncomputable def semisimpleLefschetzNumber [CharZero Λ] (s : X ⟶ Spec (.of F))
    [Fintype (rationalPoints s)] {I : Subgroup Γ} [I.Normal]
    (Ψ : rationalPoints s → CochainComplex (Rep.{w} Λ Γ) ℤ)
    (filt : ∀ x i, ((Ψ x).homology i).ρ.AdmissibleFiltration I) (Φ : Γ) : Λ :=
  ∑ x, ∑ᶠ i : ℤ, (i.negOnePow : ℤ) • (filt x i).semisimpleTrace Φ

end AlgebraicGeometry.Scheme
