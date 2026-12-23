import Canon.AlgebraicTopology.EllipticCohomology.TMF.Descent
import Canon.AlgebraicTopology.SteenrodAlgebra.Ext.MinimalResolution

/-!
# Multiplicative spectral sequences that start from Ext

The groups `Ext_R^{s,t}(𝔽, 𝔽)` of a graded augmented algebra `R` as the `E₂`-term of a strongly
convergent spectral sequence that takes Yoneda products to products.
-/

universe u v w

open CategoryTheory Finsupp

noncomputable section

namespace ComplementaryLemmas

section Ext

variable {k : Type u} [CommRing k] {R : Type v} [Ring R] [Algebra k R] {ε : R →ₐ[k] k}
  {𝒜 : ℕ → Submodule k R} (P : MinimalFreeResolution k R ε 𝒜)

/-- The cochains `C_s → 𝔽` of a minimal resolution of `𝔽`. All of them are cocycles, and all
coboundaries are `0`. -/
abbrev Cochain (s : ℕ) : Type v :=
  ({g : ℕ // (g : ℕ∞) < P.rank s} →₀ R) →ₗ[R] (⊤ : Subalgebra k R).HopfQuotient ε

/-- The group `Ext_R^{s,t}(𝔽, 𝔽)`: the cochains `C_s → 𝔽` of a minimal resolution that vanish on
the generators of internal degree other than `t`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §1.2, unnumbered. -/
def ext (s : ℕ) (t : ℤ) : AddSubgroup (Cochain P s) where
  carrier := {φ | ∀ g, (P.deg s g : ℤ) ≠ t → φ (single g 1) = 0}
  zero_mem' _ _ := rfl
  add_mem' hφ hψ g hg := by rw [LinearMap.add_apply, hφ g hg, hψ g hg, add_zero]
  neg_mem' hφ g hg := by rw [LinearMap.neg_apply, hφ g hg, neg_zero]

/-- `Ext_R^{s,t}(𝔽, 𝔽)` at `(p, q) = (s, -t)`, and `0` for `p < 0`. -/
def extTerm : ℤ → ℤ → AddCommGrpCat.{v}
  | .ofNat s, q => AddCommGrpCat.of (ext P s (-q))
  | .negSucc _, _ => AddCommGrpCat.of PUnit

end Ext

/-- The class `x ∈ E₂^{p,q}` *survives* to `y ∈ E_r^{p,q}`: it is a cycle for `d₂, …, d_{r-1}`, and
`y` is its class. -/
inductive SurvivesTo (E : E₂CohomologicalSpectralSequence AddCommGrpCat.{v}) {pq : ℤ × ℤ}
    (x : (E.page 2).X pq) : (r : ℤ) → (hr : 2 ≤ r) → (E.page r hr).X pq → Prop
  | start : SurvivesTo E x 2 le_rfl x
  | next (r : ℤ) (hr : 2 ≤ r) (c : (E.page r hr).cycles pq) :
    SurvivesTo E x r hr ((E.page r hr).iCycles pq c) →
      SurvivesTo E x (r + 1) (by omega) ((E.iso r (r + 1) pq).hom ((E.page r hr).homologyπ pq c))

variable {k : Type u} [CommRing k] {R : Type v} [Ring R] [Algebra k R] {ε : R →ₐ[k] k}
  {𝒜 : ℕ → Submodule k R} {P : MinimalFreeResolution k R ε 𝒜} {H : ℤ → AddCommGrpCat.{w}}

/-- In a spectral sequence `Ext_R^{s,t}(𝔽, 𝔽) ⟹ H_{t-s}`, the class `φ ∈ Ext^{s,s+n}` *represents*
`x ∈ H_n`: `x` lies in `F^s`, and `φ` survives to the class of `x` in `E_∞^{s,s+n} ≅ F^s/F^{s+1}`.
This class may be `0`; then `x` lies in `F^{s+1}`. -/
def Represents (S : ConvergentSpectralSequence (extTerm P) H) {n : ℤ} {s : ℕ} (φ : Cochain P s)
    (x : H n) : Prop :=
  ∃ (hφ : φ ∈ ext P s (-(-n - s))) (hx : x ∈ S.F n s),
    SurvivesTo S.E ((S.e₂Iso s (-n - s)).inv (⟨φ, hφ⟩ : ext P s (-(-n - s)))) (S.r₀ n s)
      (S.two_le_r₀ n s) (S.eInftyIso n s (QuotientAddGroup.mk ⟨x, hx⟩))

/-- A *multiplicative spectral sequence* `Ext_R^{s,t}(𝔽, 𝔽) ⟹ H_{t-s}`, for a graded ring `H` with
product `mul`: if `φ` represents `x` and `ψ` represents `y`, then the Yoneda product `φ·ψ`
represents `xy`, up to sign. The source also has products on each page `E_r`, with `d_r` a
derivation; these are not part of the structure.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §0.5, p. 9, prose. -/
structure ExtSpectralSequence (P : MinimalFreeResolution k R ε 𝒜) (H : ℤ → AddCommGrpCat.{w})
    (mul : ∀ {a b c : ℤ}, a + b = c → (H a →+ H b →+ H c)) extends
    ConvergentSpectralSequence (extTerm P) H where
  represents_mul {a b c : ℤ} (h : a + b = c) {s s' : ℕ} {φ : Cochain P s} {ψ : Cochain P s'}
    (ψl : P.CocycleLift s' ψ) {x : H a} {y : H b} :
    Represents toConvergentSpectralSequence φ x → Represents toConvergentSpectralSequence ψ y →
      ∃ e : ℤˣ, Represents toConvergentSpectralSequence (P.yonedaProduct φ ψl) ((e : ℤ) • mul h x y)

end ComplementaryLemmas
