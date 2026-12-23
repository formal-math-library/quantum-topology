import Canon.AlgebraicTopology.TQFT.OpenClosed.BulkBoundary
import Mathlib.Algebra.DirectSum.Module

open DirectSum

noncomputable section

universe v w

namespace OpenClosedTFT

variable {L : Type w} (H : L → L → Type v) [∀ a b, AddCommGroup (H a b)]
  [∀ a b, Module ℂ (H a b)]

/-- The total open state space `H_o := ⊕_{(a,b)} H_ab`, the direct sum over ordered pairs of
boundary labels of the boundary sectors (the total morphism space of the category of boundary
conditions); `0` when there are no labels.
See more: Lazaroiu, On the structure of open-closed TFT in two dimensions, §4.4, unnumbered.
Catalogue: qt-con-total-morphism-space-of-the-category-of-boundary-conditions. -/
abbrev TotalBoundarySpace : Type (max w v) := ⨁ p : L × L, H p.1 p.2

/-- The diagonal subspace `H_d = H_od := ⊕_a H_aa ⊆ H_o`: the states whose components in every
off-diagonal sector `H_ab`, `a ≠ b`, vanish.
See more: Lazaroiu, On the structure of open-closed TFT in two dimensions, §4.5, p. 21, prose.
See more: Lazaroiu, On the structure of open-closed TFT in two dimensions, §4.7, p. 24, prose.
Catalogue: qt-def-diagonal-subspace-of-the-total-boundary-space. -/
def diagonalSubspace : Submodule ℂ (TotalBoundarySpace H) :=
  ⨅ (p : L × L) (_ : p.1 ≠ p.2), LinearMap.ker (component ℂ (L × L) (fun p => H p.1 p.2) p)

variable {H} [DecidableEq L]

/-- The total boundary product `B` on `H_o`: `B(ψ₁^ab, ψ₂^bc) := B(abc)(ψ₁, ψ₂) ∈ H_ac`, zero on
pure states `ψ₁ ∈ H_ab`, `ψ₂ ∈ H_b'c` with `b ≠ b'`, extended bilinearly.
See more: Lazaroiu, On the structure of open-closed TFT in two dimensions, §4.4, unnumbered.
Catalogue: qt-con-total-boundary-product. -/
def totalBoundaryProduct (B : ∀ c b a, H c b →ₗ[ℂ] H b a →ₗ[ℂ] H c a) :
    TotalBoundarySpace H →ₗ[ℂ] TotalBoundarySpace H →ₗ[ℂ] TotalBoundarySpace H :=
  toModule ℂ (L × L) _ fun p => (toModule ℂ (L × L) _ fun q =>
    (if h : p.2 = q.1 then
      Eq.rec (motive := fun x _ => H p.1 p.2 →ₗ[ℂ] H x q.2 →ₗ[ℂ] TotalBoundarySpace H)
        ((B p.1 p.2 q.2).compr₂ (lof ℂ (L × L) (fun p => H p.1 p.2) (p.1, q.2))) h
    else 0).flip).flip

/-- The total boundary topological metric `ρ` on `H_o`: `ρ(ψ₁, ψ₂) := ρ(ab)(ψ₁, ψ₂)` for
`ψ₁ ∈ H_ab`, `ψ₂ ∈ H_ba`, zero on pure states `ψ₁ ∈ H_{a₁b₁}`, `ψ₂ ∈ H_{a₂b₂}` unless `a₂ = b₁`
and `b₂ = a₁`, extended bilinearly.
See more: Lazaroiu, On the structure of open-closed TFT in two dimensions, §4.4, unnumbered.
Catalogue: qt-con-total-boundary-topological-metric. -/
def totalBoundaryMetric (ρ : ∀ a b, H a b →ₗ[ℂ] H b a →ₗ[ℂ] ℂ) :
    TotalBoundarySpace H →ₗ[ℂ] TotalBoundarySpace H →ₗ[ℂ] ℂ :=
  toModule ℂ (L × L) _ fun p => (toModule ℂ (L × L) _ fun q =>
    (if h : p.swap = q then
      Eq.rec (motive := fun (x : L × L) _ => H p.1 p.2 →ₗ[ℂ] H x.1 x.2 →ₗ[ℂ] ℂ) (ρ p.1 p.2) h
    else 0).flip).flip

/-- `Σ_a g(a)`, extended by zero: the linear map `H_o → N` equal to `g(a)` on each diagonal sector
`H_aa` and to `0` on each `H_ab`, `a ≠ b`. With `g = f` it is the total boundary-bulk map on `H_o`;
with `g = Tr_a` the total boundary trace.
See more: Lazaroiu, On the structure of open-closed TFT in two dimensions, §4.7, p. 24, prose.
Catalogue: qt-def-total-boundary-bulk-map-and-diagonal-part-of-the-total-bound. -/
def totalDiagonalMap {N : Type*} [AddCommGroup N] [Module ℂ N] (g : ∀ a, H a a →ₗ[ℂ] N) :
    TotalBoundarySpace H →ₗ[ℂ] N :=
  toModule ℂ (L × L) _ fun p =>
    if h : p.1 = p.2 then Eq.rec (motive := fun x _ => H p.1 x →ₗ[ℂ] N) (g p.1) h else 0

/-- The total boundary-bulk map `f := Σ_a f(a) : H_od → H` on the diagonal part `H_od = ⊕_a H_aa`.
See more: Lazaroiu, On the structure of open-closed TFT in two dimensions, §4.7, p. 24, prose.
Catalogue: qt-def-total-boundary-bulk-map-and-diagonal-part-of-the-total-bound. -/
def totalBoundaryBulkMap {M : Type*} [AddCommGroup M] [Module ℂ M] (f : ∀ a, H a a →ₗ[ℂ] M) :
    diagonalSubspace H →ₗ[ℂ] M :=
  (totalDiagonalMap f).domRestrict (diagonalSubspace H)

/-- The total boundary trace `Tr := Σ_a Tr_a : H_o → ℂ`, `Tr_a` the trace on the diagonal sector
`H_aa`; `Tr` vanishes on every off-diagonal sector.
See more: Lazaroiu, On the structure of open-closed TFT in two dimensions, §4.4, footnote 14, p. 21.
Catalogue: qt-def-total-boundary-trace-and-total-boundary-correlator. -/
def totalBoundaryTrace (θ : ∀ a, H a a →ₗ[ℂ] ℂ) : TotalBoundarySpace H →ₗ[ℂ] ℂ :=
  totalDiagonalMap θ

/-- The total boundary correlator `⟨ψ₁, ψ₂, ψ₃⟩ := Tr(ψ₁ψ₂ψ₃)`, the product being the total
boundary product `B` (bracketed `(ψ₁ψ₂)ψ₃`); it vanishes on pure states `ψ_i ∈ H_{a_i b_i}` unless
`b₁ = a₂`, `b₂ = a₃`, `b₃ = a₁`.
See more: Lazaroiu, On the structure of open-closed TFT in two dimensions, §4.4, footnote 14, p. 21.
Catalogue: qt-def-total-boundary-trace-and-total-boundary-correlator. -/
def totalBoundaryCorrelator (θ : ∀ a, H a a →ₗ[ℂ] ℂ) (B : ∀ c b a, H c b →ₗ[ℂ] H b a →ₗ[ℂ] H c a)
    (ψ₁ ψ₂ ψ₃ : TotalBoundarySpace H) : ℂ :=
  totalBoundaryTrace θ (totalBoundaryProduct B (totalBoundaryProduct B ψ₁ ψ₂) ψ₃)

variable [Fintype L]

/-- The total boundary vacuum `|0⟩_o := Σ_a |0⟩_a ∈ H_o`: the sum of the boundary vacua
`|0⟩_a ∈ H_aa` over the (finitely many) boundary labels, each included into the total boundary
space at the diagonal component `(a, a)`.
See more: Lazaroiu, On the structure of open-closed TFT in two dimensions, §4.4, p. 21, prose.
Catalogue: qt-def-total-boundary-vacuum. -/
def totalBoundaryVacuum (v : ∀ a, H a a) : TotalBoundarySpace H :=
  ∑ a, lof ℂ (L × L) (fun p => H p.1 p.2) (a, a) (v a)

/-- The total bulk-boundary map `e := ⊕_a e(a) : H → H_o`, `φ ↦ Σ_a e(a)φ` with `e(a)φ ∈ H_aa`.
See more: Lazaroiu, On the structure of open-closed TFT in two dimensions, §4.5, p. 21, prose.
Catalogue: qt-def-total-bulk-boundary-map. -/
def totalBulkBoundaryMap {M : Type*} [AddCommGroup M] [Module ℂ M] (e : ∀ a, M →ₗ[ℂ] H a a) :
    M →ₗ[ℂ] TotalBoundarySpace H :=
  ∑ a, lof ℂ (L × L) (fun p => H p.1 p.2) (a, a) ∘ₗ e a

/-- The action `φψ := B(e(φ), ψ)` of the bulk space `H` on the total boundary space `H_o`,
defined by composing the total bulk-boundary map built from `e` with the total boundary product
built from `B`.
See more: Lazaroiu, On the structure of open-closed TFT in two dimensions, §4.5, eq. (57), p. 21-22.
Catalogue: qt-def-bulk-ring-module-structure-on-the-boundary-ring. -/
def bulkAction {M : Type*} [AddCommGroup M] [Module ℂ M] (e : ∀ a, M →ₗ[ℂ] H a a)
    (B : ∀ c b a, H c b →ₗ[ℂ] H b a →ₗ[ℂ] H c a) :
    M →ₗ[ℂ] TotalBoundarySpace H →ₗ[ℂ] TotalBoundarySpace H :=
  totalBoundaryProduct B ∘ₗ totalBulkBoundaryMap e

end OpenClosedTFT
